module Compiler.Frontend.TypeChecker.Phases.BodyCheck.BindingRules

import Compiler.Helper
import Data.List1

import Control.Monad.State
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Pattern
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.LiteralAndNameRules
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Pass B: let bindings
--------------------------------------------------------------------------------

reportPatternShapeMismatch : (patternKind : String) -> SourceSpan -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportPatternShapeMismatch patternKind sourceSpan valueType = do
  resolvedValueType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences valueType)
  checkerState <- get
  case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedValueType of
    Just valueLeafType => liftTypeError (PatternShapeMismatch patternKind valueLeafType sourceSpan)
    Nothing => liftTypeError (CannotInferType sourceSpan)

||| A name that resolved to a constant, written where a binder could stand (in a `let`
||| pattern, as a `for` binder or as a parameter name), is a pattern that compares the
||| value with the constant. As in Rust, the constant must have the value's type, and the
||| pattern must match every value: only a unit constant does, so any other is
||| RefutableBindingPattern. It introduces no local and never retypes the constant. A
||| value of type `!` never exists, so it is not compared with the constant's type.
export
checkConstantPattern : (patternSpan : SourceSpan) -> (constantSymbolId : SymbolId) -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkConstantPattern patternSpan constantSymbolId valueType = do
  constantType <- inferNameType patternSpan constantSymbolId
  resolvedValueType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences valueType)
  case resolvedValueType of
    TcNeverType => pure ()
    _ => unify patternSpan valueType constantType
  case constantType of
    TcUnitType => pure ()
    _ => liftTypeError (RefutableBindingPattern patternSpan)

||| Gives a `let` pattern the type of the value it binds. A tuple or array pattern splits
||| that type across its sub-patterns, which must match the value's element count, and a
||| unit pattern matches only `()`. A value whose type is still open takes the pattern's
||| shape, with fresh variables for the parts, and a value of any other shape is
||| `PatternShapeMismatch`. As in Rust, a value of type `!` matches every pattern, since it
||| never exists, and each sub-pattern then gets `!` too. A `for` binder, a bare name, gets
||| its element type the same way.
export
recordLetPatternType : Pattern ResolvedAstPhase -> TcType -> StateT TypeCheckerState (Either CheckFailure) ()
recordLetPatternType (MkAstNode patternInfo patternMetadata patternNode) bindingType =
  case patternNode of
    PatternWildcard => recordPatternType patternInfo.nodeId bindingType
    PatternName mutability (MkAstNode binderInfo binderMetadata binderName) => do
      recordPatternType patternInfo.nodeId bindingType
      recordBinderType binderName.nameNodeSymbolId bindingType
    PatternPath (MkAstNode _ _ constantPath) => do
      recordPatternType patternInfo.nodeId bindingType
      checkConstantPattern patternInfo.span constantPath.referencedSymbolId bindingType
    PatternLiteral (MkAstNode _ _ LiteralUnit) => do
      recordPatternType patternInfo.nodeId bindingType
      resolvedBindingType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences bindingType)
      case resolvedBindingType of
        TcNeverType => pure ()
        _ => unify patternInfo.span bindingType TcUnitType
    PatternLiteral _ => liftTypeError (RefutableBindingPattern patternInfo.span)
    PatternParenthesized innerPattern => unreachable __FILE__ {function = "recordLetPatternType"} {reason = "parenthesized patterns should have been removed during the desugaring phase"}
    PatternTuple elementPatterns => do
      recordPatternType patternInfo.nodeId bindingType
      resolvedBindingType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences bindingType)
      case resolvedBindingType of
        TcTupleType componentTypes =>
          if length componentTypes == length elementPatterns
            then traverse_ recordElementPatternType (zip elementPatterns componentTypes)
            else liftTypeError (WrongPatternArity (length componentTypes) (length elementPatterns) patternInfo.span)
        TcNeverType => traverse_ (\elementPattern => recordElementPatternType (elementPattern, TcNeverType)) elementPatterns
        _ => do
          componentTypes <- traverse (\_ => liftInferenceOperationIntoTypeChecker (freshTypeVariable patternInfo.span AnyTypeDomain)) elementPatterns
          valueTakesTheTupleShape <- unifyAndReturnWhetherTypesMatch patternInfo.span False bindingType (TcTupleType componentTypes)
          unless valueTakesTheTupleShape $ reportPatternShapeMismatch "tuple" patternInfo.span bindingType
          traverse_ recordElementPatternType (zip elementPatterns componentTypes)
    PatternArray elementPatterns => do
      recordPatternType patternInfo.nodeId bindingType
      resolvedBindingType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences bindingType)
      case resolvedBindingType of
        TcArrayType elementType arrayLength =>
          if arrayLength == length elementPatterns
            then traverse_ (\elementPattern => recordElementPatternType (elementPattern, elementType)) elementPatterns
            else liftTypeError (WrongPatternArity arrayLength (length elementPatterns) patternInfo.span)
        TcNeverType => traverse_ (\elementPattern => recordElementPatternType (elementPattern, TcNeverType)) elementPatterns
        _ => do
          elementType <- liftInferenceOperationIntoTypeChecker (freshTypeVariable patternInfo.span AnyTypeDomain)
          valueTakesTheArrayShape <- unifyAndReturnWhetherTypesMatch patternInfo.span False bindingType (TcArrayType elementType (length elementPatterns))
          unless valueTakesTheArrayShape $ reportPatternShapeMismatch "array" patternInfo.span bindingType
          traverse_ (\elementPattern => recordElementPatternType (elementPattern, elementType)) elementPatterns
    PatternStruct structPath fieldPatterns => notImplemented __FILE__ {function = "recordLetPatternType"} {feature = "struct patterns"}
    PatternEnumTuple variantPath argumentPatterns => notImplemented __FILE__ {function = "recordLetPatternType"} {feature = "enum tuple patterns"}
  where
    recordElementPatternType : (Pattern ResolvedAstPhase, TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
    recordElementPatternType (elementPattern, elementType) =
      recordLetPatternType (assert_smaller patternNode elementPattern) elementType

export
checkStageOneLetQualifier: (patternNodeId : NodeId) -> AstNode ResolvedAstPhase QuantumStorageQualifier -> StateT TypeCheckerState (Either CheckFailure) ()
checkStageOneLetQualifier patternNodeId (MkAstNode qualifierInfo qualifierMetadata qualifier) =
  case qualifier of
    QualifierLinear => recordLinearQualifier qualifierInfo.span patternNodeId
    QualifierAffine => liftTypeError (UnsupportedFeature "affine" qualifierInfo.span)
    QualifierScratch => liftTypeError (UnsupportedFeature "scratch" qualifierInfo.span)

export
checkStageOneInitializerMarker : LetInitializerNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
checkStageOneInitializerMarker (MkLetInitializerNode (MkAstNode markerInfo markerMetadata marker) initializerValue) =
  case marker of
    InitializerEquals => pure ()
    InitializerAutoUncompute => liftTypeError (UnsupportedFeature ":=" markerInfo.span)
