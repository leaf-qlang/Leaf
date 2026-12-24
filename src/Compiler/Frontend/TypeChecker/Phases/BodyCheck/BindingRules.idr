module Compiler.Frontend.TypeChecker.Phases.BodyCheck.BindingRules

import Compiler.Helper
import Data.List1
import Data.Maybe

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
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Syntax.Pattern
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.LiteralAndNameRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ReferenceRules
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Pass B: let bindings
--------------------------------------------------------------------------------

reportPatternShapeMismatch : (patternKind : String) -> SourceSpan -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportPatternShapeMismatch patternKind sourceSpan valueType = do
  resolvedValueType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables valueType)
  case resolvedTcTypeToDiagnosticLeafType resolvedValueType of
    Just valueLeafType => liftTypeError (PatternShapeMismatch patternKind valueLeafType sourceSpan)
    Nothing => liftTypeError (CannotInferType sourceSpan)

-- Whether a constant's type has only one value: `()`, a tuple or an array of such types, a
-- reference to one, and an array of length 0. A slice's length is not in its type, so a
-- slice type has more than one value, even `[()]`.
constantTypeHasOnlyOneValue : (constantType : TcType) -> Bool
constantTypeHasOnlyOneValue constantType =
  case constantType of
    TcUnitType => True
    TcTupleType componentTypes => all recur (forget componentTypes)
    TcArrayType _ Z => True
    TcArrayType elementType _ => recur elementType
    TcReferenceType _ referencedType => recur referencedType
    _ => False
  where
    recur : TcType -> Bool
    recur componentType = constantTypeHasOnlyOneValue (assert_smaller constantType componentType)

||| A name that resolved to a constant, written where a binder could stand (in a `let`
||| pattern, as a `for` binder or as a parameter name), is a pattern that compares the
||| value with the constant. As in Rust, the constant must have the value's type, and the
||| pattern must match every value: a constant does when its type has only one value, such as
||| `()`, `((), ())` or `[i32; 0]`, and any other is RefutableBindingPattern. The pattern
||| introduces no local and never retypes the constant.
export
checkConstantPattern : (patternSpan : SourceSpan) -> (constantSymbolId : SymbolId) -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkConstantPattern patternSpan constantSymbolId valueType = do
  constantType <- inferNameType patternSpan constantSymbolId
  unify patternSpan valueType constantType
  unless (constantTypeHasOnlyOneValue constantType) $
    liftTypeError (RefutableBindingPattern patternSpan)

||| The type behind every reference around a matched type, and the kind of reference that a
||| name in the pattern binds there: shared once any reference passed so far is shared, and
||| Nothing while none has been passed. `passedBorrowKind` is that kind for the references
||| that the enclosing patterns looked through.
typeBehindReferencesAndPassedBorrowKind : (passedBorrowKind : Maybe BorrowKind) -> (resolvedMatchedType : TcType) -> (TcType, Maybe BorrowKind)
typeBehindReferencesAndPassedBorrowKind passedBorrowKind resolvedMatchedType =
  case resolvedMatchedType of
    TcReferenceType borrowKind referencedType =>
      case passedBorrowKind of
        Just SharedBorrow => typeBehindReferencesAndPassedBorrowKind (Just SharedBorrow) referencedType
        _ => typeBehindReferencesAndPassedBorrowKind (Just borrowKind) referencedType
    _ => (resolvedMatchedType, passedBorrowKind)

||| recordLetPatternType for a pattern that matches a part of a value. With a
||| `passedBorrowKind`, the enclosing patterns looked through a reference to reach the
||| part, so the pattern sees a reference of that kind to it.
recordPatternTypeBehindReferences : (referenceTypesToReachValue : List TcType) -> (passedBorrowKind : Maybe BorrowKind) -> Pattern ResolvedAstPhase -> (matchedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
recordPatternTypeBehindReferences referenceTypesToReachValue passedBorrowKind (MkAstNode patternInfo patternMetadata patternNode) matchedType = do
  resolvedMatchedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables matchedType)
  let patternType : TcType
      patternType =
        case passedBorrowKind of
          Nothing => matchedType
          Just borrowKind => TcReferenceType borrowKind (removeQuantumUsageFromResolvedType resolvedMatchedType)
  let (typeBehindReferences, elementBorrowKind) = typeBehindReferencesAndPassedBorrowKind passedBorrowKind resolvedMatchedType
  case patternNode of
    PatternWildcard => recordPatternType patternInfo.nodeId patternType
    PatternName mutability (MkAstNode binderInfo binderMetadata binderName) => do
      when (isJust mutability && isJust passedBorrowKind) $
        liftTypeError (UnsupportedFeature "mut on a name that a pattern binds to a reference" patternInfo.span)
      when (passedBorrowKind == Just MutableBorrow) $
        checkMutableBorrowThroughReferences patternInfo.span referenceTypesToReachValue
      recordPatternType patternInfo.nodeId patternType
      recordBinderType binderName.nameNodeSymbolId patternType
    PatternPath (MkAstNode _ _ constantPath) => do
      recordPatternType patternInfo.nodeId patternType
      checkConstantPattern patternInfo.span constantPath.referencedSymbolId matchedType
    PatternLiteral (MkAstNode _ _ LiteralUnit) => do
      recordPatternType patternInfo.nodeId patternType
      unify patternInfo.span typeBehindReferences TcUnitType
    PatternLiteral _ => liftTypeError (RefutableBindingPattern patternInfo.span)
    PatternParenthesized innerPattern => unreachable __FILE__ {function = "recordPatternTypeBehindReferences"} {reason = "parenthesized patterns should have been removed during the desugaring phase"}
    PatternTuple elementPatterns => do
      recordPatternType patternInfo.nodeId patternType
      case (typeBehindReferences, elementBorrowKind) of
        (TcTupleType componentTypes, _) =>
          if length componentTypes == length elementPatterns
            then traverse_ (recordElementPatternType elementBorrowKind) (zip elementPatterns componentTypes)
            else liftTypeError (WrongPatternArity (length componentTypes) (length elementPatterns) patternInfo.span)
        _ => do
          componentTypes <- traverse (\_ => liftInferenceOperationIntoTypeChecker (freshTypeVariable patternInfo.span AnyTypeDomain)) elementPatterns
          valueTakesTheTupleShape <- unifyAndReturnWhetherTypesMatch patternInfo.span (isJust elementBorrowKind) typeBehindReferences (TcTupleType componentTypes)
          unless valueTakesTheTupleShape $ reportPatternShapeMismatch "tuple" patternInfo.span matchedType
          traverse_ (recordElementPatternType elementBorrowKind) (zip elementPatterns componentTypes)
    PatternArray elementPatterns => do
      recordPatternType patternInfo.nodeId patternType
      case (typeBehindReferences, elementBorrowKind) of
        (TcArrayType elementType arrayLength, _) =>
          if arrayLength == length elementPatterns
            then traverse_ (\elementPattern => recordElementPatternType elementBorrowKind (elementPattern, elementType)) elementPatterns
            else liftTypeError (WrongPatternArity arrayLength (length elementPatterns) patternInfo.span)
        _ => do
          elementType <- liftInferenceOperationIntoTypeChecker (freshTypeVariable patternInfo.span AnyTypeDomain)
          valueTakesTheArrayShape <- unifyAndReturnWhetherTypesMatch patternInfo.span (isJust elementBorrowKind) typeBehindReferences (TcArrayType elementType (length elementPatterns))
          unless valueTakesTheArrayShape $ reportPatternShapeMismatch "array" patternInfo.span matchedType
          traverse_ (\elementPattern => recordElementPatternType elementBorrowKind (elementPattern, elementType)) elementPatterns
    PatternStruct structPath fieldPatterns => notImplemented __FILE__ {function = "recordPatternTypeBehindReferences"} {feature = "struct patterns"}
    PatternEnumTuple variantPath argumentPatterns => notImplemented __FILE__ {function = "recordPatternTypeBehindReferences"} {feature = "enum tuple patterns"}
  where
    recordElementPatternType : (elementBorrowKind : Maybe BorrowKind) -> (Pattern ResolvedAstPhase, TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
    recordElementPatternType elementBorrowKind (elementPattern, elementType) =
      recordPatternTypeBehindReferences referenceTypesToReachValue elementBorrowKind (assert_smaller patternNode elementPattern) elementType

-- What matchedTypeWithNeverTypesOpened returns once it knows the resolved type.
openNeverTypesOfResolvedType : Pattern ResolvedAstPhase -> (resolvedMatchedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
openNeverTypesOfResolvedType matchingPattern@(MkAstNode patternInfo _ patternNode) resolvedMatchedType =
  case (patternNode, resolvedMatchedType) of
    (PatternWildcard, _) => pure resolvedMatchedType
    (PatternName _ _, _) => pure resolvedMatchedType
    (_, TcNeverType) => liftInferenceOperationIntoTypeChecker (freshTypeVariable patternInfo.span AnyTypeDomain)
    (_, TcReferenceType _ TcNeverType) => pure resolvedMatchedType
    (_, TcReferenceType borrowKind referencedType) =>
      TcReferenceType borrowKind <$> openNeverTypesOfResolvedType matchingPattern (assert_smaller resolvedMatchedType referencedType)
    (PatternTuple elementPatterns, TcTupleType componentTypes) =>
      if length componentTypes == length elementPatterns
        then TcTupleType <$> traverse openNeverTypesOfElement (zip elementPatterns componentTypes)
        else pure resolvedMatchedType
    -- The elements share one type, so what one element pattern opens is open for them all.
    (PatternArray elementPatterns, TcArrayType elementType arrayLength) => do
      openedElementType <- foldlM (\openedSoFar, elementPattern => openNeverTypesOfElement (elementPattern, openedSoFar)) elementType elementPatterns
      pure (TcArrayType openedElementType arrayLength)
    -- A constant gives a shape to every part of the value, so each `!` in it is opened.
    (PatternPath _, TcTupleType componentTypes) =>
      TcTupleType <$> traverse openNeverTypesOfPart componentTypes
    (PatternPath _, TcArrayType elementType arrayLength) => do
      openedElementType <- openNeverTypesOfPart elementType
      pure (TcArrayType openedElementType arrayLength)
    _ => pure resolvedMatchedType
  where
    openNeverTypesOfElement : (Pattern ResolvedAstPhase, TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
    openNeverTypesOfElement (elementPattern, elementType) =
      openNeverTypesOfResolvedType (assert_smaller matchingPattern elementPattern) elementType

    openNeverTypesOfPart : (partType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
    openNeverTypesOfPart partType =
      openNeverTypesOfResolvedType matchingPattern (assert_smaller resolvedMatchedType partType)

||| The type of a value that a pattern matches, with a fresh general variable for each `!`
||| in it that a tuple, array, unit or constant pattern matches. As in Rust, `!` coerces to
||| any type, so such a pattern gives it a shape, and other code must decide the types of the
||| parts: `let (a, b) = return;` is CannotInferType at the pattern, unless code such as
||| `let c: (i32, i32) = (a, b);` follows. A name or `_` leaves the `!` it matches as it is.
||| So does any pattern when the `!` is the type of a borrowed value itself, which is not
||| coerced: `let (a, b) = &return;` is a PatternShapeMismatch.
export
matchedTypeWithNeverTypesOpened : Pattern ResolvedAstPhase -> (matchedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
matchedTypeWithNeverTypesOpened matchingPattern matchedType = do
  resolvedMatchedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables matchedType)
  openNeverTypesOfResolvedType matchingPattern resolvedMatchedType

||| Gives a `let` pattern the type of the value it binds, in which
||| matchedTypeWithNeverTypesOpened has opened each `!` that the pattern gives a shape. A
||| tuple or array pattern splits that type across its sub-patterns: a tuple or an array with
||| another element count is WrongPatternArity, and a value of another shape is
||| PatternShapeMismatch. A unit pattern matches only `()`, and any other value is a
||| TypeMismatch. A value whose type is still open takes the pattern's shape, with fresh
||| variables for the parts. A `for` binder, a bare name, gets its element type the same way.
|||
||| A tuple, array or unit pattern looks through the references around the value it
||| matches, as in Rust, and each name in it then binds a reference to its part:
||| `let (a, b) = p;` with `p: &(i32, bool)` gives `a: &i32` and `b: &bool`. The reference is
||| `&mut` only when every reference looked through is. A name bound that way cannot be
||| `mut`, as in Rust 2024. Each pattern node inside is recorded with the type of the
||| reference to its part. A constant pattern looks through no reference, but is compared
||| with the part itself.
|||
||| A name bound to a `&mut` that way borrows its part mutably, so the value must not be
||| reached through a shared or a qbit reference: `let (a, _) = rs[0];` with `rs: &[&mut
||| (i32, i32)]` is MutableBorrowThroughSharedReference at `a`, as rustc reports E0596.
||| `let (_, _) = rs[0];` borrows nothing and is accepted. `referenceTypesToReachValue` are
||| the references that the matched value's place is reached through, not those around the
||| value itself.
export
recordLetPatternType : (referenceTypesToReachValue : List TcType) -> Pattern ResolvedAstPhase -> TcType -> StateT TypeCheckerState (Either CheckFailure) ()
recordLetPatternType referenceTypesToReachValue letPattern bindingType =
  recordPatternTypeBehindReferences referenceTypesToReachValue Nothing letPattern bindingType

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
