module Compiler.Frontend.TypeChecker.ConstEval

import Compiler.Helper
import Control.Monad.State
import Data.List1
import Data.SortedMap

import Compiler.Frontend.TypeChecker.ArrayValue
import Compiler.Frontend.TypeChecker.ConstEligibility
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.TypeChecker.ConstEval.Values
import Compiler.Frontend.TypeChecker.ConstEval.Memory
import Compiler.Frontend.TypeChecker.ConstEval.Evaluation
import Compiler.Frontend.TypeChecker.ConstEval.Interpreter
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Constant evaluation
--------------------------------------------------------------------------------
-- Evaluates a checked expression that ConstEligibility finds const-eligible: a
-- constant's initializer, an array length, a repeat count or the count of
-- `qalloc(n)`, or a part of a body whose value a check needs, such as the
-- denominator of `turns`. The interpreter keeps its state apart from
-- TypeCheckerState. A call's scope maps the SymbolId of each local to a location
-- in storage, where the local's value is read and written. Calls share storage
-- and fuel, but each gets its own bindings. Blocks and calls release their
-- locations on exit. A reference is the place it borrows, so it reaches the same
-- storage wherever it is copied, and reading or writing through it after that
-- storage is released is EscapingReference.
-- An index, a tuple index or an assignment's target is evaluated as a place, a
-- local or a temporary value and the elements reached from it, so its value is
-- read or written only once its indexes are evaluated, as in Rust. The
-- interpreter performs no inference: each number carries the type pass B recorded
-- for it, which the operations follow, and each expression's recorded coercions
-- apply to its value.
--
-- ConstEval.Interpreter says what each construct does, as an evaluation: data
-- that requests the values of nested expressions instead of computing them.
-- `runEvaluation` answers the requests: it runs the evaluation of a requested
-- expression, and keeps what waits for the answer as data, PendingWork. This is a
-- CESK machine, a standard way to run a program in small steps, named after its
-- four parts:
-- control, the evaluation being run;
-- environment, `memory.currentScope`: the names of the running call only, since
-- `FinishCall` keeps the caller's scope while a call runs;
-- store, `memory.valuesByStorageLocation`: shared by all calls, so a reference
-- passed to a callee reaches the caller's local;
-- continuation, the pending work.
-- An interpreter that called itself on nested expressions was not an option:
--   * A constant expression may loop or recurse forever, so such an interpreter
--     has no argument that gets smaller, and is not total. Here an evaluation is
--     finite, and only the runner repeats, on its fuel.
--   * Every answer takes fuel, and so does every request but reading or replacing
--     the memory, so the step limit is exact, however deeply expressions and calls
--     are nested, and one step budget bounds a whole top-level evaluation,
--     publishing its value included.
--   * Deep recursion in a Leaf program makes the pending work longer, and cannot
--     overflow the compiler's call stack.
--   * A break, continue or return is a jump that drops pending work up to the loop
--     or the call that takes it, so an operator or a literal that it interrupts
--     needs no case for it.
-- The machine differs from the textbook one where Leaf needs it to: it has no
-- closures, since a `const fn` is a top-level function; it evaluates some
-- expressions as places instead of values; and it releases storage when a block
-- or a call ends instead of collecting garbage, which is how a reference that
-- outlives its referent is found.
--
-- The interpreter is split into layers, each built only on those before it:
--   * ConstEval.Values: the values and places it computes with.
--   * ConstEval.Memory: its storage, and reading, writing and borrowing places.
--   * ConstEval.Operations: operators, casts and the other operations on values.
--   * ConstEval.Evaluation: evaluations, and the requests they are made of.
--   * ConstEval.Interpreter: the evaluation of each expression and place.
-- This module runs an evaluation on its step budget and publishes the result.
--------------------------------------------------------------------------------

--------------------------------------------------------------------------------
-- Running an evaluation
--------------------------------------------------------------------------------

||| What remains to be done with the result of the evaluation being run,
||| innermost first. Its type says which result it waits for.
data PendingWork : (awaited : Type) -> Type where
  NothingLeft         : PendingWork MachineValue                                   -- the result is the evaluated expression's value
  ContinueWith        : (awaited -> Evaluation next) -> PendingWork next -> PendingWork awaited
  ReleaseBlockStorage : (enclosingScope : MachineScope) -> PendingWork MachineValue -> PendingWork MachineValue
  FinishCall          : (callerScope : MachineScope) -> PendingWork MachineValue -> PendingWork MachineValue
  RepeatLoopBody      : (loopBody : Evaluation MachineValue) -> PendingWork MachineValue -> PendingWork MachineValue

||| The number of steps one top-level evaluation may take, nested calls included.
constEvaluationStepBudget : Nat
constEvaluationStepBudget = 1000000

||| Runs the evaluation of an expression with fresh local storage, until it has
||| a value, it stops with an error or on a symbol that is not checked yet, or
||| the step budget runs out, which is ConstEvaluationLimitExceeded at the
||| expression. The value comes with the memory, whose storage its references
||| reach, and the fuel left. A jump that leaves the expression gives it no
||| value, so it is NotAConstantExpression at the expression. A constant context
||| holds no such jump, since it is rejected before evaluation, but a part of a
||| body may, as in `turns(1, return)`.
runEvaluation : TypeCheckerState -> (evaluatedExpression : ResolvedExpr) -> Either CheckFailure (MachineValue, MachineMemory, Nat)
runEvaluation checkerState evaluatedExpression =
  run constEvaluationStepBudget (evaluateExpression checkerState evaluatedExpression) NothingLeft (MkMachineMemory (MkMachineScope empty []) empty 0)
  where
    -- Reading and replacing the memory takes no fuel: what follows is a part of the
    -- same evaluation. A jump drops the pending work it leaves, and releases the
    -- storage of each block and call among it. The innermost loop takes a break,
    -- which ends it, or a continue, which starts its next iteration; the innermost
    -- call takes a return.
    run : (fuel : Nat) -> Evaluation awaited -> PendingWork awaited -> MachineMemory -> Either CheckFailure (MachineValue, MachineMemory, Nat)
    run fuel (ReadMemory withMemory) pendingWork memory = run fuel (withMemory memory) pendingWork memory
    run fuel (ReplaceMemory newMemory afterReplacing) pendingWork _ = run fuel (afterReplacing ()) pendingWork newMemory
    run _ (Stop checkFailure) _ _ = Left checkFailure
    run Z _ _ _ = Left (Failed (ConstEvaluationLimitExceeded evaluatedExpression.astInfo.span))
    run (S fuel) (ValueOf expression withValue) pendingWork memory =
      run fuel (evaluateExpression checkerState expression) (ContinueWith withValue pendingWork) memory
    run (S fuel) (PlaceOf expression withPlace) pendingWork memory =
      run fuel (evaluatePlace checkerState.typeTables expression) (ContinueWith withPlace pendingWork) memory
    run (S fuel) (InBlockScope blockBody withValue) pendingWork memory =
      run fuel blockBody (ReleaseBlockStorage memory.currentScope (ContinueWith withValue pendingWork)) ({ currentScope.ownedStorageLocations := [] } memory)
    run (S fuel) (InCallScope functionBody withValue) pendingWork memory =
      run fuel functionBody (FinishCall memory.currentScope (ContinueWith withValue pendingWork)) ({ currentScope := MkMachineScope empty [] } memory)
    run (S fuel) (RepeatUntilBreak loopBody withValue) pendingWork memory =
      run fuel loopBody (RepeatLoopBody loopBody (ContinueWith withValue pendingWork)) memory
    run (S fuel) (Produce result) pendingWork memory =
      case pendingWork of
        NothingLeft => Right (result, memory, fuel)
        ContinueWith withResult laterWork => run fuel (withResult result) laterWork memory
        ReleaseBlockStorage enclosingScope laterWork => run fuel (Produce result) laterWork (releaseScopeStorage enclosingScope memory)
        FinishCall _ _ => unreachable
                            __FILE__
                            {function = "runEvaluation"}
                            {reason = "the desugarer ends every function body with a return, so a call ends by a return, never with its body's value"}
        RepeatLoopBody loopBody _ => run fuel loopBody pendingWork memory
    run (S fuel) (JumpOut jump) pendingWork memory =
      case (pendingWork, jump) of
        (ContinueWith _ laterWork, _) => run fuel (JumpOut jump) laterWork memory
        (ReleaseBlockStorage enclosingScope laterWork, _) => run fuel (JumpOut jump) laterWork (releaseScopeStorage enclosingScope memory)
        (FinishCall callerScope laterWork, ReturnJump returnedValue) => run fuel (Produce returnedValue) laterWork (releaseScopeStorage callerScope memory)
        (FinishCall _ _, _) => unreachable __FILE__ {function = "runEvaluation"} {reason = "a break or continue cannot leave a function body"}
        (RepeatLoopBody _ laterWork, BreakJump breakValue) => run fuel (Produce breakValue) laterWork memory
        (RepeatLoopBody loopBody laterWork, ContinueJump) => run fuel loopBody (RepeatLoopBody loopBody laterWork) memory
        (RepeatLoopBody _ laterWork, ReturnJump _) => run fuel (JumpOut jump) laterWork memory
        (NothingLeft, _) => Left (Failed (NotAConstantExpression evaluatedExpression.astInfo.span))

--------------------------------------------------------------------------------
-- Publishing the result
--------------------------------------------------------------------------------

||| The published form of a machine value, converted with the fuel the
||| evaluation left: converting a value takes one step, and an aggregate's
||| elements are converted one by one, an array's fill once whatever its
||| length. An element that several aggregates share, as `x` in `[x, x]`, is
||| converted once for each, so the fuel bounds the size of every published
||| value, though the machine built it in a few steps. Running out is
||| ConstEvaluationLimitExceeded at the evaluated expression.
||| A reference is published with the value it reaches in the finished
||| machine's storage, so no storage location is published. A constant is
||| copied wherever it is used, so its references must be shared: a mutable one
||| is NotAConstantExpression at the borrow that created it.
||| `remainingDepth` bounds how deep values may nest, so that the recursion is
||| total: a referent is no part of its reference, and the fuel, which sibling
||| elements share, does not visibly decrease. It starts as the fuel left, and
||| each level takes at least one step, so it never runs out before the fuel.
constValueOfMachineValue : (evaluatedExpressionSpan : SourceSpan) -> (finishedMemory : MachineMemory) -> (remainingDepth : Nat) -> MachineValue -> StateT Nat (Either TypeError) ConstValue
constValueOfMachineValue evaluatedExpressionSpan finishedMemory Z _ = lift (Left (ConstEvaluationLimitExceeded evaluatedExpressionSpan))
constValueOfMachineValue evaluatedExpressionSpan finishedMemory (S remainingDepth) machineValue = do
  fuel <- get
  case fuel of
    Z => lift (Left (ConstEvaluationLimitExceeded evaluatedExpressionSpan))
    S remainingFuel => put remainingFuel
  case machineValue of
    MachineInteger _ integerValue => pure (ConstInteger integerValue)
    MachineFloat _ floatValue => pure (ConstFloat floatValue)
    MachineAngle _ (numerator, denominator) => pure (ConstAngle numerator denominator)
    MachineBool booleanValue => pure (ConstBool booleanValue)
    MachineUnit => pure ConstUnit
    MachineTuple elementValues =>
      ConstTuple <$> traverse (constValueOfMachineValue evaluatedExpressionSpan finishedMemory remainingDepth) elementValues
    MachineArray elementValues =>
      ConstArray <$> traverseArrayValueStoredElements (constValueOfMachineValue evaluatedExpressionSpan finishedMemory remainingDepth) elementValues
    MachineRange _ _ _ => unreachable __FILE__ {function = "constValueOfMachineValue"} {reason = "no type syntax names a range, so no constant's value holds one"}
    MachineReference (MutableReference creatingBorrowSpan) _ => lift (Left (NotAConstantExpression creatingBorrowSpan))
    MachineReference SharedReference referencedPlace => do
      referencedValue <- lift (readPlace referencedPlace finishedMemory)
      ConstReference <$> constValueOfMachineValue evaluatedExpressionSpan finishedMemory remainingDepth referencedValue
    MachineFunction functionSymbolId => pure (ConstFunction functionSymbolId)

||| Evaluates a checked expression with fresh local storage and one step budget,
||| following the types and coercions pass B recorded. An expression that is not
||| const-eligible is NotAConstantExpression and is not evaluated. The expression
||| may also be a part of a body, which is NotAConstantExpression when its value
||| depends on a local declared outside it or when it jumps out of itself. A missing
||| constant value or unchecked callee blocks only when reached. Publishing the
||| result takes steps from the same budget.
export
evaluateConstantExpression : TypeCheckerState -> ResolvedExpr -> Either CheckFailure ConstValue
evaluateConstantExpression checkerState expression = do
  mapFst Failed (checkConstEligibilityOfExpression checkerState.typeTables checkerState.topLevelItems expression)
  (finalValue, finishedMemory, fuelLeft) <- runEvaluation checkerState expression
  mapFst Failed (evalStateT fuelLeft (constValueOfMachineValue expression.astInfo.span finishedMemory fuelLeft finalValue))
