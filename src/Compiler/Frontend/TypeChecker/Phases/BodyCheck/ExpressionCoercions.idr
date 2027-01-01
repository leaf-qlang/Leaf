module Compiler.Frontend.TypeChecker.Phases.BodyCheck.ExpressionCoercions

import Compiler.Helper

import Control.Monad.State
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Assignability
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.MathCallRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.PendingOperations
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ReferenceRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.TypeExpectations

%default total

--------------------------------------------------------------------------------
-- Pass B: coercing an expression to the type expected of it
--------------------------------------------------------------------------------

||| Checks that a typed expression fits the type expected of it, and records its coercions at
||| its node. Every caller passes the expected type of a coercion site (such as an argument, an
||| annotated `let`, an assigned value, a constant's initializer, a returned value, a `break`
||| value or the right operand of a comparison) or of a part of one, so, as in Rust, a
||| reference in a place is implicitly reborrowed where a reference is expected, and an
||| exclusive one is recorded as such: `inc(rs[0])` borrows `&mut *rs[0]`. The explicit
||| borrow's rule applies to a `&mut`: with `rs: &[&mut i32]` it is
||| MutableBorrowThroughSharedReference at the place, as `inc(&mut *rs[0])` is. The place's own
||| reference is the `&mut` that the expected type requires, and
||| checkAssignabilityAndRecordCoercions checks any reference inside it, so only the references
||| the place is reached through are checked here. When the expected type or the place's own
||| type is still open, the place is moved instead, as in Rust; a move out of a place behind a
||| reference is pass C's check. A direct call of `turns` returns the angle type that is
||| expected of it.
export
coerceExpressionToExpectedType : (expectedType : TcType) -> (typedExpression : ResolvedExpr) -> (expressionType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
coerceExpressionToExpectedType expectedType typedExpression@(MkAstNode expressionInfo _ expressionNode) expressionType =
  case expressionNode of
    ExprBlock _ => checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType expressionType
    ExprIf _ => checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType expressionType
    ExprLoop _ => checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType expressionType
    ExprUnary _ _ => checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType expressionType
    ExprMatch _ => notImplemented __FILE__ {function = "coerceExpressionToExpectedType"} {feature = "match"}
    -- Only this arm coerces a place, so it alone can reborrow one. A local's name or a call
    -- is reached through no reference, so the reborrow check accepts it. A literal, a tuple,
    -- an array or a repetition is no reference, so it has nothing to reborrow. Both types are
    -- resolved before the assignability check, which may fix an open one.
    _ => do
      inferredType <- giveTurnsCallItsExpectedAngleType expectedType typedExpression expressionType
      resolvedInferredType <- resolveTcTypeThroughFixedVariables inferredType
      resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
      checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType inferredType
      case (resolvedInferredType, resolvedExpectedType) of
        (TcReferenceType _ _, TcReferenceType expectedBorrowKind _) => do
          recordReborrowOfExclusiveReference expressionInfo.nodeId
          when (expectedBorrowKind == MutableBorrow) $ do
            referenceTypesReborrowedThrough <- referenceTypesToReachPlace typedExpression
            recordAccessThroughReferencesCheck (MutableBorrowThroughReferencesCheck expressionInfo.span referenceTypesReborrowedThrough)
        _ => pure ()

||| Lets a typed part of a value that is joined with others decide `openExpectedType`, the type
||| expected of the part, which is still open as a whole. The part is coerced to that type, as in
||| Rust, and the result is the type that the part then has. A function, a gate or an owned qubit
||| decides nothing and keeps its own type, as partLeavesExpectedTypeOpen says. So, unlike in Rust,
||| with `k: classical fn()`, `h: fn()` and a `y` whose type is open, after `let mut e = (y, 1);`,
||| `e = if c { (k, 1) } else { (h, 1) };` is accepted.
export
decideOpenTypeExpectedOfPart : (openExpectedType : TcType) -> (typedPart : ResolvedExpr) -> (partType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
decideOpenTypeExpectedOfPart openExpectedType typedPart partType = do
  expectedTypeIsLeftOpen <- partLeavesExpectedTypeOpen partType
  if expectedTypeIsLeftOpen
    then do
      ignore (applyTypingRule (ValueHeldByValueRule typedPart.astInfo.span partType))
      pure partType
    else do
      coerceExpressionToExpectedType openExpectedType typedPart partType
      pure openExpectedType
