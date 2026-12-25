module Compiler.Frontend.TypeChecker.Phases.BodyCheck.PendingOperations

import Compiler.Helper
import Data.List

import Control.Monad.State
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.AggregateRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ControlFlowRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.OperatorRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification

%default total

--------------------------------------------------------------------------------
-- Pass B: operations that wait for an operand type
--------------------------------------------------------------------------------

||| Applies the rule of a pending operation when its operand types are known by now, and
||| otherwise records the operation again. The type that the rule gives must be the one that
||| the operation's expression has had so far, so other code that gave the expression another
||| type first is a TypeMismatch at the operation: after `let b = v[i] + 1; if b { }`, an
||| `i32` addition does not fit.
completeOperationOrKeepItPending : PendingOperation -> StateT TypeCheckerState (Either CheckFailure) ()
completeOperationOrKeepItPending pendingOperation =
  case pendingOperation of
    PendingUnaryOperation operationSpan unaryOperator operandType resultType => do
      operandIsKnown <- unaryOperandTypeIsKnown operandType
      if operandIsKnown
        then
          case unaryOperator of
            UnaryNegate => typeNegation operationSpan operandType >>= unify operationSpan resultType
            UnaryLogicalNot => typeLogicalNot operationSpan operandType >>= unify operationSpan resultType
            UnaryBorrow _ => unreachable __FILE__ {function = "completeOperationOrKeepItPending"} {reason = "a borrow never waits for its operand's type"}
            UnaryDereference => unreachable __FILE__ {function = "completeOperationOrKeepItPending"} {reason = "a dereference never waits for its operand's type"}
        else recordPendingOperation pendingOperation
    PendingBinaryOperation operationSpan writtenOperator binaryOperator leftType rightType resultType => do
      bothOperandTypesAreKnown <- decideOpenOperandTypesAndReturnWhetherBothAreKnown binaryOperator operationSpan leftType rightType
      if bothOperandTypesAreKnown
        then typeBinaryOperation writtenOperator binaryOperator operationSpan leftType rightType >>= unify operationSpan resultType
        else recordPendingOperation pendingOperation
    PendingCompoundAssignment assignmentSpan writtenOperator binaryOperator placeType valueType =>
      -- The rule itself records the assignment again while a type is open.
      checkCompoundAssignmentOperands writtenOperator binaryOperator assignmentSpan placeType valueType
    PendingIndexing indexingSpan indexedType index indexType resultType => do
      indexIsKnown <- operandTypeIsKnown indexType
      if indexIsKnown
        then typeIndexing indexingSpan indexedType index indexType >>= unify indexingSpan resultType
        else recordPendingOperation pendingOperation
    PendingForIteration iterableSpan iterableType elementType => do
      iterableIsKnown <- operandTypeIsKnown iterableType
      if iterableIsKnown
        then forLoopElementType iterableSpan iterableType >>= unify iterableSpan elementType
        else recordPendingOperation pendingOperation

||| Applies the rule of every pending operation whose operand types are known by now. One
||| completed operation may decide the operand types of another, so the operations are gone
||| through until none is completed. It runs after every expression and statement, so a rule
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
