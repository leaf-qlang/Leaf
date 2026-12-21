module Compiler.Frontend.TypeChecker.Phases.ConstEval

import Compiler.Helper
import Control.Monad.State
import Data.SortedMap

import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Pattern
import Compiler.Frontend.Token

%default total

--------------------------------------------------------------------------------
-- Constant evaluation
--------------------------------------------------------------------------------
-- Interprets a checked expression that ConstRules found const-eligible: a
-- constant's initializer, an array length or a repeat count. The interpreter
-- is a machine kept apart from TypeCheckerState. Its call frame maps the
-- SymbolId of each local to a location in the machine's storage, where the
-- local's value is read and written. The machine either starts evaluating an
-- expression or hands a control result to the innermost continuation on its
-- stack, which holds what remains to be done with that result, such as the
-- rest of a block. The runner makes one transition per step, so no evaluation
-- is recursive, and one step budget bounds a whole top-level evaluation.
--------------------------------------------------------------------------------

||| A value the machine computes. An integer of any integer type, or a `bit`, is
||| held as its mathematical value; the checked type of the node that uses it
||| gives its width.
data MachineValue
  = MachineInteger Integer
  | MachineBool Bool
  | MachineUnit

||| What evaluating an expression produced: a value, or a jump that passes every
||| continuation that does not take it, until its loop or its call takes it.
data ControlResult
  = NormalResult MachineValue
  | ReturnResult MachineValue
  | BreakResult MachineValue                                                   -- a `break` without a value breaks with unit
  | ContinueResult

||| What remains to be done once the expression being evaluated produces its result.
data Continuation
  = ContinueBlockAfterStatement (List ResolvedStatement) (Maybe ResolvedExpr)  -- a block's statements still to run, and its final expression
  | BindLetPattern ResolvedPattern                                             -- a let's pattern, to bind to its initializer's value

data MachineAction
  = EvaluateExpression ResolvedExpr                                            -- an expression whose evaluation has not started
  | DeliverControlResult ControlResult                                         -- a result for the innermost continuation

record ConstEvaluationMachine where
  constructor MkConstEvaluationMachine
  localStorageLocations   : SortedMap SymbolId Nat                             -- the storage location of each local bound by the running code
  valuesByStorageLocation : SortedMap Nat MachineValue                         -- the value held at each storage location
  nextFreeStorageLocation : Nat                                                -- the storage location the next binding gets
  nextAction              : MachineAction
  continuationStack       : List Continuation                                  -- innermost first

data MachineStep
  = MachineFinished MachineValue
  | MachineContinues ConstEvaluationMachine

--------------------------------------------------------------------------------
-- Transitions
--------------------------------------------------------------------------------

||| Binds a let's pattern to its initializer's value: a name gets a new storage
||| location holding the value. The let statement's own result is unit.
bindLetPattern : ResolvedPattern -> MachineValue -> ConstEvaluationMachine -> ConstEvaluationMachine
bindLetPattern (MkAstNode _ _ patternNode) boundValue machine =
  case patternNode of
    PatternName _ (MkAstNode _ _ binderName) =>
      let bindingLocation = machine.nextFreeStorageLocation
      in { localStorageLocations $= insert binderName.nameNodeSymbolId bindingLocation
         , valuesByStorageLocation $= insert bindingLocation boundValue
         , nextFreeStorageLocation := S bindingLocation
         , nextAction := DeliverControlResult (NormalResult MachineUnit)
         } machine
    PatternWildcard => notImplemented __FILE__ {function = "bindLetPattern"} {feature = "wildcard let patterns in constant evaluation"}
    PatternPath _ => notImplemented __FILE__ {function = "bindLetPattern"} {feature = "constant let patterns in constant evaluation"}
    PatternLiteral _ => notImplemented __FILE__ {function = "bindLetPattern"} {feature = "unit let patterns in constant evaluation"}
    PatternParenthesized _ => unreachable __FILE__ {function = "bindLetPattern"} {reason = "parenthesized patterns should have been removed during the desugaring phase"}
    PatternTuple _ => notImplemented __FILE__ {function = "bindLetPattern"} {feature = "tuple let patterns in constant evaluation"}
    PatternArray _ => notImplemented __FILE__ {function = "bindLetPattern"} {feature = "array let patterns in constant evaluation"}
    PatternStruct _ _ => notImplemented __FILE__ {function = "bindLetPattern"} {feature = "struct patterns"}
    PatternEnumTuple _ _ => notImplemented __FILE__ {function = "bindLetPattern"} {feature = "enum tuple patterns"}

||| Starts a statement of a block whose remaining part is already on the
||| continuation stack. That continuation discards the statement's value.
startStatement : ResolvedStatement -> ConstEvaluationMachine -> ConstEvaluationMachine
startStatement (MkAstNode _ _ statementNode) machine =
  case statementNode of
    StatementLet (MkLetBindingNode _ letPattern _ letInitializer) =>
      case letInitializer of
        Just (MkLetInitializerNode (MkAstNode _ _ InitializerEquals) initializerValue) =>
          { nextAction := EvaluateExpression initializerValue, continuationStack $= (BindLetPattern letPattern ::) } machine
        Just (MkLetInitializerNode (MkAstNode _ _ InitializerAutoUncompute) _) =>
          unreachable __FILE__ {function = "startStatement"} {reason = "ConstRules rejects a := initializer"}
        Nothing => notImplemented __FILE__ {function = "startStatement"} {feature = "a let without an initializer in constant evaluation"}
    StatementAssignment _ => notImplemented __FILE__ {function = "startStatement"} {feature = "assignment in constant evaluation"}
    StatementSemiExpression statementExpression => { nextAction := EvaluateExpression statementExpression } machine
    StatementExpression statementExpression => { nextAction := EvaluateExpression statementExpression } machine

||| Continues a block: starts its next statement, after pushing what remains of
||| the block, or else evaluates its final expression, whose value is the
||| block's. A block without a final expression has the value unit.
startRemainingBlock : List ResolvedStatement -> Maybe ResolvedExpr -> ConstEvaluationMachine -> ConstEvaluationMachine
startRemainingBlock blockStatements finalExpression machine =
  case blockStatements of
    statement :: remainingStatements =>
      startStatement statement ({ continuationStack $= (ContinueBlockAfterStatement remainingStatements finalExpression ::) } machine)
    [] =>
      case finalExpression of
        Just finalValueExpression => { nextAction := EvaluateExpression finalValueExpression } machine
        Nothing => { nextAction := DeliverControlResult (NormalResult MachineUnit) } machine

||| A local's value is read from the storage location its binding recorded.
readLocal : SymbolId -> ConstEvaluationMachine -> ConstEvaluationMachine
readLocal symbolId machine =
  case lookup symbolId machine.localStorageLocations of
    Just storageLocation =>
      case lookup storageLocation machine.valuesByStorageLocation of
        Just storedValue => { nextAction := DeliverControlResult (NormalResult storedValue) } machine
        Nothing => unreachable __FILE__ {function = "readLocal"} {reason = "a binding records a location only together with its value"}
    Nothing => notImplemented __FILE__ {function = "readLocal"} {feature = "names other than locals bound earlier in the same constant expression"}

startEvaluatingExpression : ResolvedExpr -> ConstEvaluationMachine -> ConstEvaluationMachine
startEvaluatingExpression (MkAstNode _ _ expressionNode) machine =
  case expressionNode of
    ExprLiteral (MkAstNode _ _ literalNode) =>
      case literalNode of
        LiteralIntegerRaw rawLiteralText =>
          case integerLiteralValue rawLiteralText of
            Just literalValue => deliverValue (MachineInteger (cast literalValue))
            Nothing => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "the lexer accepted a malformed integer literal: " ++ rawLiteralText}
        LiteralFloatRaw _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "float literals in constant evaluation"}
        LiteralStringRaw _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "pass B accepts a string literal only as the argument of Param, which ConstRules rejects"}
        LiteralByteRaw _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "byte literals"}
        LiteralByteStringRaw _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "byte string literals"}
        LiteralBasisStringRaw _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects basis-string literals"}
        LiteralBoolean booleanValue => deliverValue (MachineBool booleanValue)
        LiteralUnit => deliverValue MachineUnit
        LiteralQuantumState _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects quantum state literals"}
    ExprName (MkAstNode _ _ resolvedName) => readLocal resolvedName.nameNodeSymbolId machine
    ExprPath _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "paths in constant evaluation"}
    ExprBuiltin _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "pass B accepts a builtin only as a callee"}
    ExprSelf _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "self in constant evaluation"}
    ExprParenthesized _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "parenthesized expressions should have been removed during the desugaring phase"}
    ExprTuple _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "tuples in constant evaluation"}
    ExprArray _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "arrays in constant evaluation"}
    ExprRepeatedArray _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "repeat expressions in constant evaluation"}
    ExprStructLiteral _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "struct literals in constant evaluation"}
    ExprCall _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "calls in constant evaluation"}
    ExprMethodCall _ _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "method calls in constant evaluation"}
    ExprField _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "field access in constant evaluation"}
    ExprTupleIndex _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "tuple fields in constant evaluation"}
    ExprIndex _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "indexing in constant evaluation"}
    ExprUnary _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "unary operators in constant evaluation"}
    ExprBinary _ _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "binary operators in constant evaluation"}
    ExprRange _ _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "ranges in constant evaluation"}
    ExprCast _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "casts in constant evaluation"}
    ExprBlock (MkAstNode _ _ (MkBlockNode _ blockStatements finalExpression)) => startRemainingBlock blockStatements finalExpression machine
    ExprIf _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "if in constant evaluation"}
    ExprQIf _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects qif"}
    ExprSIf _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects sif"}
    ExprMatch _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "match in constant evaluation"}
    ExprQMatch _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects qmatch"}
    ExprSMatch _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects smatch"}
    ExprLoop _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "loop in constant evaluation"}
    ExprWhile _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "while in constant evaluation"}
    ExprFor _ _ _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects for loops"}
    ExprBreak _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "break in constant evaluation"}
    ExprContinue => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "continue in constant evaluation"}
    ExprReturn _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "return in constant evaluation"}
    ExprCtrl _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects ctrl"}
    ExprAdjoint _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects adjoint"}
  where
    deliverValue : MachineValue -> ConstEvaluationMachine
    deliverValue producedValue = { nextAction := DeliverControlResult (NormalResult producedValue) } machine

||| Hands a control result to the innermost continuation. A jump passes a
||| continuation that does not take it; with no continuation left, a normal
||| result is the value of the whole evaluation.
deliverControlResult : ControlResult -> ConstEvaluationMachine -> MachineStep
deliverControlResult controlResult machine =
  case machine.continuationStack of
    [] =>
      case controlResult of
        NormalResult finalValue => MachineFinished finalValue
        _ => unreachable __FILE__ {function = "deliverControlResult"} {reason = "a return, break or continue that would leave a constant expression is rejected before evaluation"}
    continuation :: outerContinuations =>
      let machineAfterContinuation = { continuationStack := outerContinuations } machine
      in case (continuation, controlResult) of
           (ContinueBlockAfterStatement remainingStatements finalExpression, NormalResult _) =>
             MachineContinues (startRemainingBlock remainingStatements finalExpression machineAfterContinuation)
           (BindLetPattern letPattern, NormalResult initializerValue) =>
             MachineContinues (bindLetPattern letPattern initializerValue machineAfterContinuation)
           (ContinueBlockAfterStatement _ _, _) => MachineContinues machineAfterContinuation
           (BindLetPattern _, _) => MachineContinues machineAfterContinuation

stepConstEvaluationMachine : ConstEvaluationMachine -> MachineStep
stepConstEvaluationMachine machine =
  case machine.nextAction of
    EvaluateExpression expression => MachineContinues (startEvaluatingExpression expression machine)
    DeliverControlResult controlResult => deliverControlResult controlResult machine

--------------------------------------------------------------------------------
-- The runner
--------------------------------------------------------------------------------

||| The number of steps one top-level evaluation may take, nested calls included.
constEvaluationStepBudget : Nat
constEvaluationStepBudget = 1000000

||| Makes one transition per step until the machine finishes or the fuel runs
||| out, which is ConstEvaluationLimitExceeded at the evaluated expression.
runConstEvaluationMachine : (evaluatedExpressionSpan : SourceSpan) -> (fuel : Nat) -> ConstEvaluationMachine -> Either TypeError MachineValue
runConstEvaluationMachine evaluatedExpressionSpan Z _ = Left (ConstEvaluationLimitExceeded evaluatedExpressionSpan)
runConstEvaluationMachine evaluatedExpressionSpan (S fuel) machine =
  case stepConstEvaluationMachine machine of
    MachineFinished finalValue => Right finalValue
    MachineContinues nextMachine => runConstEvaluationMachine evaluatedExpressionSpan fuel nextMachine

constValueOfMachineValue : MachineValue -> ConstValue
constValueOfMachineValue machineValue =
  case machineValue of
    MachineInteger integerValue => ConstInteger integerValue
    MachineBool booleanValue => ConstBool booleanValue
    MachineUnit => ConstUnit

||| Evaluates a checked expression that ConstRules found const-eligible, with
||| fresh local storage and one step budget: its value, or the error that
||| stopped the evaluation.
export
evaluateConstantExpression : ResolvedExpr -> Either TypeError ConstValue
evaluateConstantExpression expression =
  let initialMachine = MkConstEvaluationMachine empty empty 0 (EvaluateExpression expression) []
  in constValueOfMachineValue <$> runConstEvaluationMachine expression.astInfo.span constEvaluationStepBudget initialMachine
