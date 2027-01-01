module Compiler.Frontend.TypeChecker.Phases.BodyCheck.PendingOperations

import Compiler.Helper

import Control.Monad.State
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.AggregateRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ControlFlowRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.GateCallRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.MathCallRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.OperatorRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ReferenceRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification

%default total

--------------------------------------------------------------------------------
-- Pass B: applying typing rules whose operand types may still be open
--------------------------------------------------------------------------------

||| The answer of a typing rule on what is known about its operand types by now. It records
||| nothing about the rule: applyTypingRule, completePendingOperations and writeback do that.
export
answerOfTypingRule : TypingRule -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
answerOfTypingRule typingRule =
  case typingRule of
    NegationRule negationSpan operandType => typeNegation negationSpan operandType
    LogicalNotRule logicalNotSpan operandType => typeLogicalNot logicalNotSpan operandType
    BinaryOperationRule operationSpan writtenOperator binaryOperator leftType rightType =>
      typeBinaryOperation writtenOperator binaryOperator operationSpan leftType rightType
    CompoundAssignmentRule assignmentSpan writtenOperator binaryOperator placeType valueType =>
      typeCompoundAssignment writtenOperator binaryOperator assignmentSpan placeType valueType
    IndexingRule indexingSpan indexedType index indexType => typeIndexing indexingSpan indexedType index indexType
    DereferenceRule dereferenceSpan operandType => typeDereference dereferenceSpan operandType
    BorrowRule borrowSpan borrowKind borrowedType => typeBorrow borrowSpan borrowKind borrowedType
    ConditionRule constructName conditionSpan conditionNodeId conditionType =>
      typeCondition constructName conditionSpan conditionNodeId conditionType
    ForIterationRule iterableSpan iterableType => typeForIteration iterableSpan iterableType
    ValueHeldByValueRule valueSpan valueType => typeValueHeldByValue valueSpan valueType
    GateAngleRule argumentSpan argumentType => typeGateAngle argumentSpan argumentType
    MathArgumentRule argumentSpan functionName overloadTypes argumentType => typeMathArgument argumentSpan functionName overloadTypes argumentType
    TurnsArgumentRule argumentSpan integerTypes argumentType => typeTurnsArgument argumentSpan integerTypes argumentType

spanOfTypingRule : TypingRule -> SourceSpan
spanOfTypingRule typingRule =
  case typingRule of
    NegationRule negationSpan _ => negationSpan
    LogicalNotRule logicalNotSpan _ => logicalNotSpan
    BinaryOperationRule operationSpan _ _ _ _ => operationSpan
    CompoundAssignmentRule assignmentSpan _ _ _ _ => assignmentSpan
    IndexingRule indexingSpan _ _ _ => indexingSpan
    DereferenceRule dereferenceSpan _ => dereferenceSpan
    BorrowRule borrowSpan _ _ => borrowSpan
    ConditionRule _ conditionSpan _ _ => conditionSpan
    ForIterationRule iterableSpan _ => iterableSpan
    ValueHeldByValueRule valueSpan _ => valueSpan
    GateAngleRule argumentSpan _ => argumentSpan
    MathArgumentRule argumentSpan _ _ _ => argumentSpan
    TurnsArgumentRule argumentSpan _ _ => argumentSpan

||| The type of an operation's result while its rule waits for a type. A comparison is `bool`
||| whatever its operands are, and the result of a compound assignment goes into the assigned
||| place. Any other result has an open type, which may become a slice when an index turns out
||| to be a range.
resultTypeOfWaitingOperation : TypingRule -> StateT TypeCheckerState (Either CheckFailure) TcType
resultTypeOfWaitingOperation typingRule =
  case typingRule of
    BinaryOperationRule operationSpan _ binaryOperator _ _ =>
      if binaryOperator `elem` [BinaryEqual, BinaryNotEqual, BinaryLess, BinaryLessEqual, BinaryGreater, BinaryGreaterEqual]
        then pure (TcPrimitiveType TypPrimBool)
        else freshTypeVariable operationSpan GeneralTypeDomain
    CompoundAssignmentRule _ _ _ placeType _ => pure placeType
    IndexingRule indexingSpan _ _ _ => freshTypeVariableThatMayBecomeSlice indexingSpan
    _ => freshTypeVariable (spanOfTypingRule typingRule) GeneralTypeDomain

||| Applies a typing rule to an operation where pass B meets it, and returns the type of the
||| operation's result. A rule that waits for a type is recorded as a pending operation, which
||| completePendingOperations completes, and a rule that must be confirmed as a deferred check,
||| which writeback runs.
export
applyTypingRule : TypingRule -> StateT TypeCheckerState (Either CheckFailure) TcType
applyTypingRule typingRule = do
  answer <- answerOfTypingRule typingRule
  case answer of
    WaitsForAType => do
      resultType <- resultTypeOfWaitingOperation typingRule
      recordPendingOperation (MkPendingOperation typingRule resultType)
      pure resultType
    GivesType resultType => pure resultType
    GivesTypeToConfirm resultType => do
      recordDeferredTypeRuleCheck (DeferredTypingRule typingRule)
      pure resultType

||| Applies the rule of a pending operation again, and records the operation again while the
||| rule still waits. The type that the rule gives must be the one that the operation's result
||| has had so far, so other code that gave the result another type first is a TypeMismatch at
||| the operation: after `let b = v[i] + 1; if b { }`, an `i32` addition does not fit.
completeOperationOrKeepItPending : PendingOperation -> StateT TypeCheckerState (Either CheckFailure) ()
completeOperationOrKeepItPending pendingOperation = do
  let operationSpan = spanOfTypingRule pendingOperation.typingRule
  answer <- answerOfTypingRule pendingOperation.typingRule
  case answer of
    WaitsForAType => recordPendingOperation pendingOperation
    GivesType resultType => unify operationSpan pendingOperation.resultType resultType
    GivesTypeToConfirm resultType => do
      recordDeferredTypeRuleCheck (DeferredTypingRule pendingOperation.typingRule)
      unify operationSpan pendingOperation.resultType resultType

||| Applies the rule of every pending operation whose operand types are known by now. One
||| completed operation may decide the operand types of another, so the operations are gone
||| through until none is completed. It runs after every statement, after the expressions and the
||| joins that completePendingOperationsAfterExpression names, before an expression is checked
||| against a type with an open part or joined with the values before it, before a component or an
||| element of which a type is expected only in part, and at writeback. So a rule or an expression
||| that needs a type sees it as soon as other code has decided it, as in Rust.
export
completePendingOperations : StateT TypeCheckerState (Either CheckFailure) ()
completePendingOperations = do
  checkerState <- get
  completeWithFuel (length checkerState.inferenceState.pendingOperations)
  where
    -- Each round but the last completes at least one operation, and none adds one, so as many
    -- rounds as there are pending operations suffice.
    completeWithFuel : (fuel : Nat) -> StateT TypeCheckerState (Either CheckFailure) ()
    completeWithFuel Z = pure ()
    completeWithFuel (S remainingFuel) = do
      checkerStateBeforeRound <- get
      let operationsBeforeRound = checkerStateBeforeRound.inferenceState.pendingOperations
      put $ { inferenceState.pendingOperations := [] } checkerStateBeforeRound
      -- The list was built by prepending, so reversing it goes through the operations in the order they were recorded.
      traverse_ completeOperationOrKeepItPending (reverse operationsBeforeRound)
      checkerStateAfterRound <- get
      when (length checkerStateAfterRound.inferenceState.pendingOperations < length operationsBeforeRound) $
        completeWithFuel remainingFuel

||| Completes the pending operations after an expression is typed, since it may have decided
||| their operand types.
|||
||| A tuple, an array, a repetition, a block, an `if`, a `loop` or a borrow of which a type is
||| expected leaves them to the next expression, or to the end of the statement or of the body.
||| Its parts were checked against that type, so, as in Rust, a mismatch of the whole is reported
||| before an error of such an operation: with `a: [i32; 1]` and a `k` whose type is open,
||| `let x = a[k];` and then `let t: [bool; 2] = [k; 1];` is an error at `[k; 1]`. Where the
||| elements of an array or the branches of an `if` are joined instead, the join may decide a type
||| that the value is then coerced to, so the traversal completes the operations right after it.
||| Where the `break` values of a `loop` are joined, it completes them after each `break`.
|||
||| Each construct has an arm of its own and there is no wildcard arm, so a new construct must
||| say whether it leaves the operations where a type is expected of it.
export
completePendingOperationsAfterExpression : (expected : TypeExpectation) -> (typedExpressionNode : ExpressionNode ResolvedAstPhase) -> StateT TypeCheckerState (Either CheckFailure) ()
completePendingOperationsAfterExpression expected typedExpressionNode =
  case expected of
    NoTypeExpected => completePendingOperations
    ConditionExpected => completePendingOperations
    -- A type is expected of the expression, as a whole or only in part.
    _ =>
      case typedExpressionNode of
        ExprTuple _ => pure ()
        ExprArray _ => pure ()
        ExprRepeatedArray _ _ => pure ()
        ExprBlock _ => pure ()
        ExprIf _ => pure ()
        ExprLoop _ => pure ()
        ExprUnary (MkAstNode _ _ (UnaryBorrow _)) _ => pure ()
        ExprUnary (MkAstNode _ _ UnaryNegate) _ => completePendingOperations
        ExprUnary (MkAstNode _ _ UnaryLogicalNot) _ => completePendingOperations
        ExprLiteral _ => completePendingOperations
        ExprPlace _ => completePendingOperations
        ExprCall _ _ => completePendingOperations
        ExprBinary _ _ _ => completePendingOperations
        ExprRange _ _ _ => completePendingOperations
        ExprCast _ _ => completePendingOperations
        ExprWhile _ _ => completePendingOperations
        ExprFor _ _ _ => completePendingOperations
        ExprBreak _ => completePendingOperations
        ExprContinue => completePendingOperations
        ExprReturn _ => completePendingOperations
        ExprBuiltin _ => unreachable __FILE__ {function = "completePendingOperationsAfterExpression"} {reason = "typing a builtin outside the callee position never succeeds"}
        ExprMethodCall _ _ _ => unreachable __FILE__ {function = "completePendingOperationsAfterExpression"} {reason = "typing a method call never succeeds"}
        ExprPath _ => notImplemented __FILE__ {function = "completePendingOperationsAfterExpression"} {feature = "expression paths"}
        ExprSelf _ => notImplemented __FILE__ {function = "completePendingOperationsAfterExpression"} {feature = "self"}
        ExprStructLiteral _ _ => notImplemented __FILE__ {function = "completePendingOperationsAfterExpression"} {feature = "struct literals"}
        ExprQIf _ => notImplemented __FILE__ {function = "completePendingOperationsAfterExpression"} {feature = "qif"}
        ExprSIf _ => notImplemented __FILE__ {function = "completePendingOperationsAfterExpression"} {feature = "sif"}
        ExprMatch _ => notImplemented __FILE__ {function = "completePendingOperationsAfterExpression"} {feature = "match"}
        ExprQMatch _ => notImplemented __FILE__ {function = "completePendingOperationsAfterExpression"} {feature = "qmatch"}
        ExprSMatch _ => notImplemented __FILE__ {function = "completePendingOperationsAfterExpression"} {feature = "smatch"}
        ExprCtrl _ => notImplemented __FILE__ {function = "completePendingOperationsAfterExpression"} {feature = "ctrl blocks and stored controlled callables"}
        ExprAdjoint _ => notImplemented __FILE__ {function = "completePendingOperationsAfterExpression"} {feature = "adjoint"}
