module Compiler.Frontend.TypeChecker.Phases.ConstEval

import Compiler.Helper
import Control.Monad.State
import Data.Bits
import Data.Maybe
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
import Compiler.Frontend.Syntax.Operator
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
-- is recursive, and one step budget bounds a whole top-level evaluation. The
-- machine performs no inference: each operation follows the types pass B
-- recorded, and each expression's recorded coercions apply to its value.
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
  | BreakResult MachineValue                                                       -- a `break` without a value breaks with unit
  | ContinueResult

||| What remains to be done once the expression being evaluated produces its result.
data Continuation
  = ContinueBlockAfterStatement (List ResolvedStatement) (Maybe ResolvedExpr)      -- a block's statements still to run, and its final expression
  | BindLetPattern ResolvedPattern                                                 -- a let's pattern, to bind to its initializer's value
  | ApplyCoercions (List Coercion)                                                 -- the coercions pass B recorded for the expression, in the order they apply
  | ApplyUnaryOperator SourceSpan UnaryOperator LeafType                           -- operation span, operator, operand type
  | EvaluateRightOperand SourceSpan BinaryOperator LeafType LeafType ResolvedExpr  -- operation span, operator, left and right operand types, right operand
  | ApplyBinaryOperator SourceSpan BinaryOperator LeafType MachineValue LeafType   -- operation span, operator, left operand type and value, right operand type
  | ApplyCast SourceSpan LeafType LeafType                                         -- cast span, source type, target type

data MachineAction
  = EvaluateExpression ResolvedExpr                                                -- an expression whose evaluation has not started
  | DeliverControlResult ControlResult                                             -- a result for the innermost continuation

record ConstEvaluationMachine where
  constructor MkConstEvaluationMachine
  localStorageLocations   : SortedMap SymbolId Nat                                 -- the storage location of each local bound by the running code
  valuesByStorageLocation : SortedMap Nat MachineValue                             -- the value held at each storage location
  nextFreeStorageLocation : Nat                                                    -- the storage location the next binding gets
  nextAction              : MachineAction
  continuationStack       : List Continuation                                      -- innermost first

data MachineStep
  = MachineFinished MachineValue
  | MachineContinues ConstEvaluationMachine

--------------------------------------------------------------------------------
-- Values and types
--------------------------------------------------------------------------------

||| The type pass B recorded for an expression, before any coercion.
recordedExpressionType : TypeTables -> NodeId -> LeafType
recordedExpressionType typeTables expressionNodeId =
  case lookup expressionNodeId typeTables.expressionTypes of
    Just expressionType => expressionType
    Nothing => unreachable __FILE__ {function = "recordedExpressionType"} {reason = "pass B records the type of every expression it checks"}

booleanOfMachineValue : MachineValue -> Bool
booleanOfMachineValue machineValue =
  case machineValue of
    MachineBool booleanValue => booleanValue
    _ => unreachable __FILE__ {function = "booleanOfMachineValue"} {reason = "a value of type bool is a MachineBool"}

integerOfMachineValue : MachineValue -> Integer
integerOfMachineValue machineValue =
  case machineValue of
    MachineInteger integerValue => integerValue
    _ => unreachable __FILE__ {function = "integerOfMachineValue"} {reason = "a value of an integer type or of type bit is a MachineInteger"}

||| The result of one of Numeric's integer operations: an integer, or a `bool`
||| for a comparison.
machineValueOfIntegerOperationResult : ConstValue -> MachineValue
machineValueOfIntegerOperationResult operationResult =
  case operationResult of
    ConstInteger integerValue => MachineInteger integerValue
    ConstBool booleanValue => MachineBool booleanValue
    _ => unreachable __FILE__ {function = "machineValueOfIntegerOperationResult"} {reason = "Numeric's integer operations produce an integer or a bool"}

--------------------------------------------------------------------------------
-- Operators, casts and coercions
--------------------------------------------------------------------------------

||| `!b` negates a `bool`. On a `bit` or an integer, `evalIntegerUnary` flips the
||| bit, complements the integer at its width, or negates a signed integer and
||| reports ArithmeticOverflow for the signed minimum.
applyUnaryOperator : (operationSpan : SourceSpan) -> UnaryOperator -> (operandType : LeafType) -> MachineValue -> Either TypeError MachineValue
applyUnaryOperator operationSpan unaryOperator operandType operandValue =
  case operandType of
    LeafPrimitiveType TypPrimBool =>
      case unaryOperator of
        UnaryLogicalNot => Right (MachineBool (not (booleanOfMachineValue operandValue)))
        _ => unreachable __FILE__ {function = "applyUnaryOperator"} {reason = "pass B applies only ! to a bool"}
    LeafPrimitiveType operandPrimitive =>
      if operandPrimitive == TypPrimBit || isJust (integerBitWidth operandPrimitive)
        then machineValueOfIntegerOperationResult <$> evalIntegerUnary unaryOperator operandPrimitive (integerOfMachineValue operandValue) operationSpan
        else notImplemented __FILE__ {function = "applyUnaryOperator"} {feature = "float and angle operators in constant evaluation"}
    _ => notImplemented __FILE__ {function = "applyUnaryOperator"} {feature = "operators reading through references in constant evaluation"}

||| `&`, `|`, `^` and the comparisons on two `bool`s, where `false < true`.
applyBoolOperator : BinaryOperator -> (leftValue : Bool) -> (rightValue : Bool) -> MachineValue
applyBoolOperator binaryOperator leftValue rightValue =
  case binaryOperator of
    BinaryBitAnd => MachineBool (leftValue && rightValue)
    BinaryBitOr => MachineBool (leftValue || rightValue)
    BinaryBitXor => MachineBool (leftValue /= rightValue)
    BinaryEqual => MachineBool (leftValue == rightValue)
    BinaryNotEqual => MachineBool (leftValue /= rightValue)
    BinaryGreater => MachineBool (leftValue > rightValue)
    BinaryGreaterEqual => MachineBool (leftValue >= rightValue)
    BinaryLess => MachineBool (leftValue < rightValue)
    BinaryLessEqual => MachineBool (leftValue <= rightValue)
    _ => unreachable __FILE__ {function = "applyBoolOperator"} {reason = "pass B applies only &, |, ^ and comparisons to two bools, and && and || are applied when their left operand's value arrives"}

||| `&`, `|`, `^` and the comparisons on two `bit`s, each 0 or 1, so a bitwise
||| result is 0 or 1 too.
applyBitOperator : BinaryOperator -> (leftValue : Integer) -> (rightValue : Integer) -> MachineValue
applyBitOperator binaryOperator leftValue rightValue =
  case binaryOperator of
    BinaryBitAnd => MachineInteger (leftValue .&. rightValue)
    BinaryBitOr => MachineInteger (leftValue .|. rightValue)
    BinaryBitXor => MachineInteger (leftValue `xor` rightValue)
    BinaryEqual => MachineBool (leftValue == rightValue)
    BinaryNotEqual => MachineBool (leftValue /= rightValue)
    BinaryGreater => MachineBool (leftValue > rightValue)
    BinaryGreaterEqual => MachineBool (leftValue >= rightValue)
    BinaryLess => MachineBool (leftValue < rightValue)
    BinaryLessEqual => MachineBool (leftValue <= rightValue)
    _ => unreachable __FILE__ {function = "applyBitOperator"} {reason = "pass B applies only &, |, ^ and comparisons to two bits"}

||| A binary operator other than `&&` and `||` on its two operands' values. On
||| integers, `evalIntegerBinaryOperation` follows the operands' types and
||| reports overflow, division by zero and invalid shifts at the operation.
applyBinaryOperator : (operationSpan : SourceSpan) -> BinaryOperator -> (leftType : LeafType) -> (leftValue : MachineValue) -> (rightType : LeafType) -> (rightValue : MachineValue) -> Either TypeError MachineValue
applyBinaryOperator operationSpan binaryOperator leftType leftValue rightType rightValue =
  case (leftType, rightType) of
    (LeafPrimitiveType TypPrimBool, LeafPrimitiveType TypPrimBool) =>
      Right (applyBoolOperator binaryOperator (booleanOfMachineValue leftValue) (booleanOfMachineValue rightValue))
    (LeafPrimitiveType TypPrimBit, LeafPrimitiveType TypPrimBit) =>
      Right (applyBitOperator binaryOperator (integerOfMachineValue leftValue) (integerOfMachineValue rightValue))
    (LeafPrimitiveType leftPrimitive, LeafPrimitiveType rightPrimitive) =>
      if isJust (integerBitWidth leftPrimitive) && isJust (integerBitWidth rightPrimitive)
        then machineValueOfIntegerOperationResult <$>
               evalIntegerBinaryOperation binaryOperator leftPrimitive (integerOfMachineValue leftValue) rightPrimitive (integerOfMachineValue rightValue) operationSpan
        else notImplemented __FILE__ {function = "applyBinaryOperator"} {feature = "float and angle operators in constant evaluation"}
    _ => notImplemented __FILE__ {function = "applyBinaryOperator"} {feature = "operators reading through references in constant evaluation"}

||| `e as T` under the cast rules of pass B: a value cast to its own type is
||| unchanged, and an integer cast to another integer type is truncated or
||| extended by `castInteger`. A `bool` casts to 0 or 1, and a `bit`, which is
||| already 0 or 1, keeps its value; pass B casts both only to integer types.
applyCast : (castSpan : SourceSpan) -> (sourceType : LeafType) -> (targetType : LeafType) -> MachineValue -> Either TypeError MachineValue
applyCast castSpan sourceType targetType sourceValue =
  case (sourceType, targetType) of
    (LeafPrimitiveType sourcePrimitive, LeafPrimitiveType targetPrimitive) =>
      if sourcePrimitive == targetPrimitive
        then Right sourceValue
        else if sourcePrimitive == TypPrimBool
          then Right (MachineInteger (if booleanOfMachineValue sourceValue then 1 else 0))
          else if sourcePrimitive == TypPrimBit
            then Right (MachineInteger (integerOfMachineValue sourceValue))
            else if isJust (integerBitWidth sourcePrimitive) && isJust (integerBitWidth targetPrimitive)
              then MachineInteger <$> castInteger sourcePrimitive targetPrimitive (integerOfMachineValue sourceValue) castSpan
              else notImplemented __FILE__ {function = "applyCast"} {feature = "casts from or to floats and angles in constant evaluation"}
    _ => unreachable __FILE__ {function = "applyCast"} {reason = "pass B casts a non-primitive type only between qbit qualifiers, and no constant expression produces a qbit"}

||| `BitToBool` turns a `bit` condition into the `bool` `b == 1`.
applyCoercion : MachineValue -> Coercion -> MachineValue
applyCoercion coercedValue coercion =
  case coercion of
    BitToBool => MachineBool (integerOfMachineValue coercedValue == 1)
    FloatToAngle _ => notImplemented __FILE__ {function = "applyCoercion"} {feature = "float-to-angle coercions in constant evaluation"}
    ArrayToSlice _ => notImplemented __FILE__ {function = "applyCoercion"} {feature = "array-to-slice coercions in constant evaluation"}
    MutableToSharedReference => notImplemented __FILE__ {function = "applyCoercion"} {feature = "mutable-to-shared reference coercions in constant evaluation"}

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

||| Starts an expression. An operator or a cast evaluates its operands first,
||| left to right, and is applied by the continuation it pushes.
startEvaluatingExpression : TypeTables -> ResolvedExpr -> ConstEvaluationMachine -> ConstEvaluationMachine
startEvaluatingExpression typeTables (MkAstNode expressionInfo _ expressionNode) machine =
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
    ExprUnary (MkAstNode _ _ unaryOperator) operand =>
      case unaryOperator of
        UnaryBorrow _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "borrows in constant evaluation"}
        UnaryDereference => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "dereferences in constant evaluation"}
        _ =>
          let operandType = recordedExpressionType typeTables operand.astInfo.nodeId
          in { nextAction := EvaluateExpression operand
             , continuationStack $= (ApplyUnaryOperator expressionInfo.span unaryOperator operandType ::)
             } machine
    ExprBinary (MkAstNode _ _ binaryOperator) leftOperand rightOperand =>
      let leftType = recordedExpressionType typeTables leftOperand.astInfo.nodeId
          rightType = recordedExpressionType typeTables rightOperand.astInfo.nodeId
      in { nextAction := EvaluateExpression leftOperand
         , continuationStack $= (EvaluateRightOperand expressionInfo.span binaryOperator leftType rightType rightOperand ::)
         } machine
    ExprRange _ _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "ranges in constant evaluation"}
    -- The cast's own recorded type is its target type.
    ExprCast operand _ =>
      let sourceType = recordedExpressionType typeTables operand.astInfo.nodeId
          targetType = recordedExpressionType typeTables expressionInfo.nodeId
      in { nextAction := EvaluateExpression operand
         , continuationStack $= (ApplyCast expressionInfo.span sourceType targetType ::)
         } machine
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

||| Carries out a continuation, already popped from the machine's stack, with the
||| value its expression produced.
resumeContinuationWithValue : Continuation -> MachineValue -> ConstEvaluationMachine -> Either TypeError ConstEvaluationMachine
resumeContinuationWithValue continuation producedValue machine =
  case continuation of
    ContinueBlockAfterStatement remainingStatements finalExpression => Right (startRemainingBlock remainingStatements finalExpression machine)
    BindLetPattern letPattern => Right (bindLetPattern letPattern producedValue machine)
    ApplyCoercions recordedCoercions => Right (deliverValue (foldl applyCoercion producedValue recordedCoercions))
    ApplyUnaryOperator operationSpan unaryOperator operandType =>
      deliverValue <$> applyUnaryOperator operationSpan unaryOperator operandType producedValue
    -- `&&` and `||` short-circuit: when the left operand decides the result, the
    -- right one is not evaluated; otherwise the right operand's value is the result.
    EvaluateRightOperand operationSpan binaryOperator leftType rightType rightOperand =>
      case binaryOperator of
        BinaryLogicalAnd =>
          if booleanOfMachineValue producedValue
            then Right ({ nextAction := EvaluateExpression rightOperand } machine)
            else Right (deliverValue (MachineBool False))
        BinaryLogicalOr =>
          if booleanOfMachineValue producedValue
            then Right (deliverValue (MachineBool True))
            else Right ({ nextAction := EvaluateExpression rightOperand } machine)
        _ =>
          Right ({ nextAction := EvaluateExpression rightOperand
                 , continuationStack $= (ApplyBinaryOperator operationSpan binaryOperator leftType producedValue rightType ::)
                 } machine)
    ApplyBinaryOperator operationSpan binaryOperator leftType leftValue rightType =>
      deliverValue <$> applyBinaryOperator operationSpan binaryOperator leftType leftValue rightType producedValue
    ApplyCast castSpan sourceType targetType =>
      deliverValue <$> applyCast castSpan sourceType targetType producedValue
  where
    deliverValue : MachineValue -> ConstEvaluationMachine
    deliverValue resultValue = { nextAction := DeliverControlResult (NormalResult resultValue) } machine

||| Hands a control result to the innermost continuation. A jump passes a
||| continuation that does not take it; with no continuation left, a normal
||| result is the value of the whole evaluation.
deliverControlResult : ControlResult -> ConstEvaluationMachine -> Either TypeError MachineStep
deliverControlResult controlResult machine =
  case (machine.continuationStack, controlResult) of
    ([], NormalResult finalValue) => Right (MachineFinished finalValue)
    ([], _) => unreachable __FILE__ {function = "deliverControlResult"} {reason = "a return, break or continue that would leave a constant expression is rejected before evaluation"}
    (continuation :: outerContinuations, NormalResult producedValue) =>
      MachineContinues <$> resumeContinuationWithValue continuation producedValue ({ continuationStack := outerContinuations } machine)
    (_ :: outerContinuations, _) => Right (MachineContinues ({ continuationStack := outerContinuations } machine))

||| One transition. An expression's recorded coercions are pushed before the
||| expression starts, so they apply to its value after everything it does.
stepConstEvaluationMachine : TypeTables -> ConstEvaluationMachine -> Either TypeError MachineStep
stepConstEvaluationMachine typeTables machine =
  case machine.nextAction of
    EvaluateExpression expression@(MkAstNode expressionInfo _ _) =>
      let machineAwaitingCoercions =
            case lookup expressionInfo.nodeId typeTables.coercions of
              Just recordedCoercions => { continuationStack $= (ApplyCoercions recordedCoercions ::) } machine
              Nothing => machine
      in Right (MachineContinues (startEvaluatingExpression typeTables expression machineAwaitingCoercions))
    DeliverControlResult controlResult => deliverControlResult controlResult machine

--------------------------------------------------------------------------------
-- The runner
--------------------------------------------------------------------------------

||| The number of steps one top-level evaluation may take, nested calls included.
constEvaluationStepBudget : Nat
constEvaluationStepBudget = 1000000

||| Makes one transition per step until the machine finishes, an operation
||| fails, or the fuel runs out, which is ConstEvaluationLimitExceeded at the
||| evaluated expression.
runConstEvaluationMachine : TypeTables -> (evaluatedExpressionSpan : SourceSpan) -> (fuel : Nat) -> ConstEvaluationMachine -> Either TypeError MachineValue
runConstEvaluationMachine typeTables evaluatedExpressionSpan Z _ = Left (ConstEvaluationLimitExceeded evaluatedExpressionSpan)
runConstEvaluationMachine typeTables evaluatedExpressionSpan (S fuel) machine =
  case stepConstEvaluationMachine typeTables machine of
    Left typeError => Left typeError
    Right (MachineFinished finalValue) => Right finalValue
    Right (MachineContinues nextMachine) => runConstEvaluationMachine typeTables evaluatedExpressionSpan fuel nextMachine

constValueOfMachineValue : MachineValue -> ConstValue
constValueOfMachineValue machineValue =
  case machineValue of
    MachineInteger integerValue => ConstInteger integerValue
    MachineBool booleanValue => ConstBool booleanValue
    MachineUnit => ConstUnit

||| Evaluates a checked expression that ConstRules found const-eligible, with
||| fresh local storage and one step budget, following the types and coercions
||| pass B recorded in the tables: its value, or the error that stopped the
||| evaluation.
export
evaluateConstantExpression : TypeTables -> ResolvedExpr -> Either TypeError ConstValue
evaluateConstantExpression typeTables expression =
  let initialMachine = MkConstEvaluationMachine empty empty 0 (EvaluateExpression expression) []
  in constValueOfMachineValue <$> runConstEvaluationMachine typeTables expression.astInfo.span constEvaluationStepBudget initialMachine
