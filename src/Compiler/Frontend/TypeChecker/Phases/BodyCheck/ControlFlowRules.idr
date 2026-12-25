module Compiler.Frontend.TypeChecker.Phases.BodyCheck.ControlFlowRules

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
  shownConditionType <- liftInferenceOperationIntoTypeChecker (leafTypeToShowInError conditionType)
  case shownConditionType of
    Just conditionLeafType => liftTypeError (InvalidConditionType constructName conditionLeafType conditionSpan)
    Nothing => liftTypeError (CannotInferType conditionSpan)

||| The condition of an `if` or a `while` is a `bool`, or a `bit`, which is coerced to one. As
||| in Rust, a condition of type `!` never finishes, so it fits, and an open type becomes
||| `bool`. An {integer} variable may still become `bit`, so it is checked at writeback, once
||| its type is final. So is a reference to a value of open type: no reference is a condition,
||| but by then the diagnostic can show the type that this one refers to.
export
checkConditionType : (constructName : String) ->
                     (conditionSpan : SourceSpan) ->
                     (conditionNodeId : NodeId) ->
                     (conditionType : TcType) ->
                     StateT TypeCheckerState (Either CheckFailure) ()
checkConditionType constructName conditionSpan conditionNodeId conditionType = do
  giveExpectedTypeToOpenType conditionSpan (TcPrimitiveType TypPrimBool) conditionType
  resolvedConditionType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables conditionType)
  case resolvedConditionType of
    TcPrimitiveType TypPrimBool => pure ()
    TcPrimitiveType TypPrimBit => recordCoercion conditionNodeId BitToBool
    TcNeverType => pure ()
    TcVariable IntegerLiteralDomain _ =>
      recordDeferredTypeRuleCheck (DeferredConditionCheck constructName conditionSpan conditionNodeId resolvedConditionType)
    TcReferenceType _ (TcVariable AnyTypeDomain _) =>
      recordDeferredTypeRuleCheck (DeferredConditionCheck constructName conditionSpan conditionNodeId resolvedConditionType)
    TcVariable FloatLiteralDomain _ => reportInvalidConditionType constructName conditionSpan conditionType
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
  shownIterableType <- liftInferenceOperationIntoTypeChecker (leafTypeToShowInError iterableType)
  case shownIterableType of
    Just iterableLeafType => liftTypeError (NotIterable iterableLeafType iterableSpan)
    Nothing => liftTypeError (CannotInferType iterableSpan)

||| As in Rust, only a range of integers can be iterated: a range of floats, angles, `bool`
||| or `bit` is NotIterable, and so is one whose endpoints all have type `!`. An {integer}
||| element may still become `bit`, and code after the start of the loop may still decide an
||| element's open type, so both are recorded and checked at writeback, once the type is final.
export
checkForRangeElementType : (iterableSpan : SourceSpan) -> (rangeType : TcType) -> (elementType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkForRangeElementType iterableSpan rangeType elementType = do
  resolvedElementType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables elementType)
  case resolvedElementType of
    TcPrimitiveType elementPrimitive =>
      unless (isJust (integerBitWidth elementPrimitive)) $ reportNotIterable iterableSpan rangeType
    TcVariable AnyTypeDomain _ =>
      recordDeferredTypeRuleCheck (DeferredForRangeCheck iterableSpan rangeType elementType)
    TcVariable IntegerLiteralDomain _ =>
      recordDeferredTypeRuleCheck (DeferredForRangeCheck iterableSpan rangeType elementType)
    TcVariable FloatLiteralDomain _ => reportNotIterable iterableSpan rangeType
    _ => reportNotIterable iterableSpan rangeType

||| The type that a `for` pattern takes from the value it iterates. A range with a start gives its
||| integer elements, and so does a range that `rev` reversed. An owned array gives its
||| elements, which the loop takes over. A reference to an array or a slice gives references
||| of the same kind to its elements: `&T`, or `&mut T` through a mutable reference, which is
||| always classical; qbit elements give Leaf's exclusive `&qbit`. A range without a start is
||| MissingRangeEndpoint "for", and any other type is NotIterable at the iterable expression.
||| As in Rust, `!` is one of those: `for i in return 1 { }` is rejected and
||| `for i in { return 1; 0..3 } { }` is not. While the iterated type, or the type that a
||| reference refers to, is open, the elements have an open type and the loop is recorded as a
||| pending operation: after `let v = [];`, `for j in v[i] { }` waits for the type of `v`.
export
forLoopElementType : (iterableSpan : SourceSpan) -> (iterableType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
forLoopElementType iterableSpan iterableType = do
  resolvedIterableType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables iterableType)
  let waitForIteratedType : StateT TypeCheckerState (Either CheckFailure) TcType
      waitForIteratedType = do
        openElementType <- liftInferenceOperationIntoTypeChecker (freshTypeVariable iterableSpan AnyTypeDomain)
        recordPendingOperation (PendingForIteration iterableSpan iterableType openElementType)
        pure openElementType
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
    TcReferenceType borrowKind referencedType =>
      case referencedType of
        TcArrayType elementType _ => pure (TcReferenceType borrowKind (removeQuantumUsageFromResolvedType elementType))
        TcSliceType elementType => pure (TcReferenceType borrowKind (removeQuantumUsageFromResolvedType elementType))
        TcVariable AnyTypeDomain _ => waitForIteratedType
        _ => reportNotIterable iterableSpan resolvedIterableType
    TcVariable AnyTypeDomain _ => waitForIteratedType
    _ => reportNotIterable iterableSpan resolvedIterableType

--------------------------------------------------------------------------------
-- Pass B: returns
--------------------------------------------------------------------------------

||| Whether a return value is the `()` of the `return ();` that desugaring appends to a
||| function body that ends neither in an expression nor in a written `return`. Written code
||| never carries these provenances, and neither does the `()` that desugaring gives a
||| written `return;`.
export
isUnitValueOfDesugaredReturn : ResolvedExpr -> Bool
isUnitValueOfDesugaredReturn returnValue =
  case returnValue of
    MkAstNode _ (MkProvenanceMetadata DesugaredReturnStatement) (ExprLiteral (MkAstNode _ (MkProvenanceMetadata DesugaredUnitValue) LiteralUnit)) => True
    _ => False
