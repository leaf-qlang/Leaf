module Compiler.Frontend.TypeChecker.Phases.ConstEval.Evaluation

import Control.Monad.State

import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.TypeChecker.Phases.ConstEval.Values
import Compiler.Frontend.TypeChecker.Phases.ConstEval.Memory
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Constant evaluation: evaluations
--------------------------------------------------------------------------------
-- What evaluating an expression does, written as data. An evaluation does not
-- compute the value of a nested expression: it requests the value, and holds what
-- to do with it once ConstEval, which answers the requests, has it. So the
-- evaluation of one expression is finite, even in a program that never ends.
-- ConstEval.Interpreter writes evaluations in `do` blocks, where each request
-- reads as if it returned its answer.
--------------------------------------------------------------------------------

||| What a `return`, a `break` or a `continue` hands to the call or the loop that
||| takes it.
public export
data MachineJump
  = ReturnJump MachineValue
  | BreakJump MachineValue                                                         -- a `break` without a value breaks with unit
  | ContinueJump

||| An evaluation that produces a result of the given type. A request ends with
||| what to do with its answer.
public export
data Evaluation result
  = Produce result
  | ValueOf ResolvedExpr (MachineValue -> Evaluation result)
  | PlaceOf ResolvedExpr (MachinePlace -> Evaluation result)                       -- the expression's place, not its value
  | ReadMemory (MachineMemory -> Evaluation result)
  | ReplaceMemory MachineMemory (() -> Evaluation result)
  | InBlockScope (Evaluation MachineValue) (MachineValue -> Evaluation result)     -- the body's value; the locals it binds are released however it ends
  | InCallScope (Evaluation MachineValue) (MachineValue -> Evaluation result)      -- the value a function's body returns; it sees none of the caller's names
  | RepeatUntilBreak (Evaluation MachineValue) (MachineValue -> Evaluation result) -- the value of the break that ends the loop; the body runs again when it ends or continues
  | JumpOut MachineJump                                                            -- leaves everything up to the call or the loop that takes the jump
  | Stop CheckFailure                                                              -- ends the whole evaluation: an error, or a symbol that is not checked yet

bindEvaluation : Evaluation first -> (first -> Evaluation result) -> Evaluation result
bindEvaluation (Produce result) next = next result
bindEvaluation (ValueOf expression withValue) next = ValueOf expression (\value => bindEvaluation (withValue value) next)
bindEvaluation (PlaceOf expression withPlace) next = PlaceOf expression (\place => bindEvaluation (withPlace place) next)
bindEvaluation (ReadMemory withMemory) next = ReadMemory (\memory => bindEvaluation (withMemory memory) next)
bindEvaluation (ReplaceMemory newMemory afterReplacing) next = ReplaceMemory newMemory (\unit => bindEvaluation (afterReplacing unit) next)
bindEvaluation (InBlockScope blockBody withValue) next = InBlockScope blockBody (\value => bindEvaluation (withValue value) next)
bindEvaluation (InCallScope functionBody withValue) next = InCallScope functionBody (\value => bindEvaluation (withValue value) next)
bindEvaluation (RepeatUntilBreak loopBody withValue) next = RepeatUntilBreak loopBody (\value => bindEvaluation (withValue value) next)
bindEvaluation (JumpOut jump) _ = JumpOut jump
bindEvaluation (Stop checkFailure) _ = Stop checkFailure

export
Functor Evaluation where
  map function evaluation = bindEvaluation evaluation (\result => Produce (function result))

export
Applicative Evaluation where
  pure = Produce
  functionEvaluation <*> argumentEvaluation =
    bindEvaluation functionEvaluation (\function => bindEvaluation argumentEvaluation (\argument => Produce (function argument)))

export
Monad Evaluation where
  (>>=) = bindEvaluation

||| `get` and `put` read and replace the memory.
export
MonadState MachineMemory Evaluation where
  get = ReadMemory Produce
  put newMemory = ReplaceMemory newMemory Produce

-- The other requests, each an evaluation that produces the answer.

export
valueOf : ResolvedExpr -> Evaluation MachineValue
valueOf expression = ValueOf expression Produce

export
placeOf : ResolvedExpr -> Evaluation MachinePlace
placeOf expression = PlaceOf expression Produce

export
inBlockScope : (blockBody : Evaluation MachineValue) -> Evaluation MachineValue
inBlockScope blockBody = InBlockScope blockBody Produce

export
inCallScope : (functionBody : Evaluation MachineValue) -> Evaluation MachineValue
inCallScope functionBody = InCallScope functionBody Produce

export
repeatUntilBreak : (loopBody : Evaluation MachineValue) -> Evaluation MachineValue
repeatUntilBreak loopBody = RepeatUntilBreak loopBody Produce

||| The result of an operation on values or memory, or the end of the whole
||| evaluation with its error.
export
orStop : Either TypeError result -> Evaluation result
orStop (Left typeError) = Stop (Failed typeError)
orStop (Right result) = Produce result
