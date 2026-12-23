module Compiler.Frontend.TypeChecker.Phases.BodyCheck.ControlFlowRules

import Compiler.Helper
import Data.Maybe

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Pass B: conditionals
--------------------------------------------------------------------------------

reportInvalidConditionType : (constructName : String) -> (conditionSpan : SourceSpan) -> (conditionType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportInvalidConditionType constructName conditionSpan conditionType = do
  resolvedConditionType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences conditionType)
  checkerState <- get
  case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedConditionType of
    Just conditionLeafType => liftTypeError (InvalidConditionType constructName conditionLeafType conditionSpan)
    Nothing => liftTypeError (CannotInferType conditionSpan)

export
checkConditionType : (constructName : String) ->
                     (conditionSpan : SourceSpan) ->
                     (conditionNodeId : NodeId) ->
                     (conditionType : TcType) ->
                     StateT TypeCheckerState (Either CheckFailure) ()
checkConditionType constructName conditionSpan conditionNodeId conditionType = do
  checkOperandTypeCanBeInferred conditionType
  resolvedConditionType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences conditionType)
  case resolvedConditionType of
    TcPrimitiveType TypPrimBool => pure ()
    TcPrimitiveType TypPrimBit => recordCoercion conditionNodeId BitToBool
    TcNeverType => pure ()
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable IntegerLiteralDomain =>
          recordDeferredTypeRuleCheck (DeferredConditionCheck constructName conditionSpan conditionNodeId resolvedConditionType)
        OpenTypeVariable FloatLiteralDomain => reportInvalidConditionType constructName conditionSpan conditionType
        _ => unreachable __FILE__ {function = "checkConditionType"} {reason = "type variable " ++ show rootId ++ " is not an open literal root after the operand check"}
    _ => reportInvalidConditionType constructName conditionSpan conditionType

||| Where a block's value comes from, for a diagnostic about that value: its tail expression, or the whole block when it has no tail.
export
blockTailSpanOrBlockSpan : Block ResolvedAstPhase -> SourceSpan
blockTailSpanOrBlockSpan (MkAstNode blockInfo _ (MkBlockNode _ _ finalExpression)) =
  case finalExpression of
    Just (MkAstNode tailInfo _ _) => tailInfo.span
    Nothing => blockInfo.span

||| The node of a block's value, where a coercion of that value is recorded: its tail expression, or the whole block when it has no tail.
export
blockTailNodeIdOrBlockNodeId : Block ResolvedAstPhase -> NodeId
blockTailNodeIdOrBlockNodeId (MkAstNode blockInfo _ (MkBlockNode _ _ finalExpression)) =
  case finalExpression of
    Just (MkAstNode tailInfo _ _) => tailInfo.nodeId
    Nothing => blockInfo.nodeId

||| Where an else branch's value comes from: the else block's tail or block, or the chained `if`.
export
elseBranchValueSpan : ClassicalElseNode ResolvedAstPhase -> SourceSpan
elseBranchValueSpan elseBranch =
  case elseBranch of
    ElseBlock elseBlock => blockTailSpanOrBlockSpan elseBlock
    ElseChainedIf chainedIf => chainedIf.astInfo.span

--------------------------------------------------------------------------------
-- Pass B: for loops
--------------------------------------------------------------------------------

reportNotIterable : (iterableSpan : SourceSpan) -> (iterableType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportNotIterable iterableSpan iterableType = do
  resolvedIterableType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences iterableType)
  checkerState <- get
  case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedIterableType of
    Just iterableLeafType => liftTypeError (NotIterable iterableLeafType iterableSpan)
    Nothing => liftTypeError (CannotInferType iterableSpan)

||| As in Rust, only a range of integers can be iterated: a range of floats, angles, `bool`
||| or `bit` is NotIterable. An {integer} element may still become `bit`, so it is recorded
||| and checked at writeback, once its type is final.
export
checkForRangeElementType : (iterableSpan : SourceSpan) -> (rangeType : TcType) -> (elementType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkForRangeElementType iterableSpan rangeType elementType = do
  resolvedElementType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences elementType)
  case resolvedElementType of
    TcPrimitiveType elementPrimitive =>
      unless (isJust (integerBitWidth elementPrimitive)) $ reportNotIterable iterableSpan rangeType
    TcNeverType => pure ()
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable AnyTypeDomain => reportCouldNotInferOperandType rootId
        OpenTypeVariable IntegerLiteralDomain =>
          recordDeferredTypeRuleCheck (DeferredForRangeCheck iterableSpan rangeType elementType)
        OpenTypeVariable FloatLiteralDomain => reportNotIterable iterableSpan rangeType
        _ => unreachable __FILE__ {function = "checkForRangeElementType"} {reason = "type variable " ++ show rootId ++ " is not an open root after resolution"}
    _ => reportNotIterable iterableSpan rangeType

||| The type a `for` binder takes from the value it iterates. A range with a start gives its
||| integer elements, and so does a range that `rev` reversed. An owned array gives its
||| elements, which the loop takes over. A reference to an array or a slice gives references
||| of the same kind to its elements: `&T`, or `&mut T` through a mutable reference, which is
||| always classical; qbit elements give Leaf's exclusive `&qbit`. A range without a start is
||| MissingRangeEndpoint "for", and any other type is NotIterable at the iterable expression.
||| A value of type `!` never exists, so the binder gets `!`.
export
forLoopElementType : (iterableSpan : SourceSpan) -> (iterableType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
forLoopElementType iterableSpan iterableType = do
  resolvedIterableType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences iterableType)
  case resolvedIterableType of
    TcRangeType (BoundedRange _) elementType => do
      checkForRangeElementType iterableSpan resolvedIterableType elementType
      pure elementType
    TcRangeType (ReversedRange _) elementType => do
      checkForRangeElementType iterableSpan resolvedIterableType elementType
      pure elementType
    TcRangeType FromRange elementType => do
      checkForRangeElementType iterableSpan resolvedIterableType elementType
      pure elementType
    TcRangeType (ToRange _) _ => liftTypeError (MissingRangeEndpoint "for" iterableSpan)
    TcRangeType FullRange _ => liftTypeError (MissingRangeEndpoint "for" iterableSpan)
    TcArrayType elementType _ => pure elementType
    TcNeverType => pure TcNeverType
    TcReferenceType borrowKind referencedType =>
      case referencedType of
        TcArrayType elementType _ => pure (TcReferenceType borrowKind (removeQuantumUsageFromResolvedType elementType))
        TcSliceType elementType => pure (TcReferenceType borrowKind (removeQuantumUsageFromResolvedType elementType))
        TcVariable rootId => do
          (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
          case rootState of
            OpenTypeVariable AnyTypeDomain => reportCouldNotInferOperandType rootId
            _ => reportNotIterable iterableSpan resolvedIterableType
        _ => reportNotIterable iterableSpan resolvedIterableType
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable AnyTypeDomain => reportCouldNotInferOperandType rootId
        _ => reportNotIterable iterableSpan resolvedIterableType
    _ => reportNotIterable iterableSpan resolvedIterableType

--------------------------------------------------------------------------------
-- Pass B: returns
--------------------------------------------------------------------------------

||| Whether a return value is the `()` of the `return ();` that desugaring appends to a
||| function body without a final expression. Written code never carries these provenances.
export
isUnitValueOfDesugaredReturn : ResolvedExpr -> Bool
isUnitValueOfDesugaredReturn returnValue =
  case returnValue of
    MkAstNode _ (MkProvenanceMetadata DesugaredExpression) (ExprLiteral (MkAstNode _ (MkProvenanceMetadata DesugaredUnitValue) LiteralUnit)) => True
    _ => False
