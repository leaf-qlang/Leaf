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
-- local's value is read and written; a block releases the locations its
-- bindings got when it ends. The machine either starts evaluating an
-- expression or hands a control result to the innermost continuation on its
-- stack, which holds what remains to be done with that result, such as the
-- rest of a block. The runner makes one transition per step, so no evaluation
-- is recursive, and one step budget bounds a whole top-level evaluation. The
-- machine performs no inference: each operation follows the types pass B
-- recorded, and each expression's recorded coercions apply to its value.
--------------------------------------------------------------------------------

||| A value the machine computes. An integer of any integer type, or a `bit`, is
||| held as its mathematical value; the checked type of the node that uses it
||| gives its width. A float of either type is a Double, which holds an `f32`
||| value exactly.
data MachineValue
  = MachineInteger Integer
  | MachineFloat Double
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
  | ReleaseBlockStorage Nat                                                        -- the first storage location a block's bindings could get, released from when the block ends
  | BindLetPattern ResolvedPattern                                                 -- a let's pattern, to bind to its initializer's value
  | ApplyCoercions (List Coercion)                                                 -- the coercions pass B recorded for the expression, in the order they apply
  | ApplyUnaryOperator SourceSpan UnaryOperator LeafType                           -- operation span, operator, operand type
  | EvaluateRightOperand SourceSpan BinaryOperator LeafType LeafType ResolvedExpr  -- operation span, operator, left and right operand types, right operand
  | ApplyBinaryOperator SourceSpan BinaryOperator LeafType MachineValue LeafType   -- operation span, operator, left operand type and value, right operand type
  | ApplyCast SourceSpan LeafType LeafType                                         -- cast span, source type, target type
  | AssignToLocal SourceSpan AssignmentOperator ResolvedName LeafType LeafType      -- statement span, operator, target local, its type, the value's type
  | ChooseIfBranch ResolvedBlock (ClassicalElseNode ResolvedAstPhase)              -- an if's then block and else branch, awaiting the condition
  | RepeatLoopBody ResolvedBlock                                                   -- a loop's body, run again when it finishes or continues; a break ends the loop
  | CheckWhileCondition ResolvedExpr ResolvedBlock                                 -- a while's condition and body, awaiting the condition
  | RepeatWhileBody ResolvedExpr ResolvedBlock                                     -- a while's condition and body, awaiting the body's end; a break ends the loop
  | BreakWithValue                                                                 -- a break, awaiting its value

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

||| The type pass B recorded for a local.
recordedLocalType : TypeTables -> SymbolId -> LeafType
recordedLocalType typeTables localSymbolId =
  case map (.symbolType) (lookup localSymbolId typeTables.symbols) of
    Just (ResolvedType localType) => localType
    _ => unreachable __FILE__ {function = "recordedLocalType"} {reason = "pass B records the type of every local it binds"}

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

floatOfMachineValue : MachineValue -> Double
floatOfMachineValue machineValue =
  case machineValue of
    MachineFloat floatValue => floatValue
    _ => unreachable __FILE__ {function = "floatOfMachineValue"} {reason = "a value of type f32 or f64 is a MachineFloat"}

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
||| reports ArithmeticOverflow for the signed minimum. `-x` on a float flips its
||| sign, which is exact for an `f32` too, and makes `-0.0` from `0.0`.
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
        else if operandPrimitive `elem` [TypPrimF32, TypPrimF64]
          then case unaryOperator of
                 UnaryNegate => Right (MachineFloat (negate (floatOfMachineValue operandValue)))
                 _ => unreachable __FILE__ {function = "applyUnaryOperator"} {reason = "pass B applies only - to a float"}
          else notImplemented __FILE__ {function = "applyUnaryOperator"} {feature = "angle operators in constant evaluation"}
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

||| `+`, `-`, `*`, `/`, `%` and the comparisons on two floats of one type, with
||| IEEE behaviour on Double: dividing by zero gives an infinity or NaN, and NaN
||| is unequal to every value, itself included. An `f32` operation is computed on
||| the Doubles, which hold its operands exactly, and its result is rounded once
||| to `f32`. For `+`, `-`, `*` and `/` that is the correctly rounded `f32`
||| result, since 53 >= 2 * 24 + 2; `%` is exact, so rounding keeps its result.
applyFloatOperator : BinaryOperator -> (operandType : TypPrimName) -> (leftValue : Double) -> (rightValue : Double) -> MachineValue
applyFloatOperator binaryOperator operandType leftValue rightValue =
  case binaryOperator of
    BinaryAdd => roundedToOperandType (leftValue + rightValue)
    BinarySubtract => roundedToOperandType (leftValue - rightValue)
    BinaryMultiply => roundedToOperandType (leftValue * rightValue)
    BinaryDivide => roundedToOperandType (leftValue / rightValue)
    BinaryRemainder => roundedToOperandType (floatRemainder leftValue rightValue)
    BinaryEqual => MachineBool (leftValue == rightValue)
    BinaryNotEqual => MachineBool (leftValue /= rightValue)
    BinaryGreater => MachineBool (leftValue > rightValue)
    BinaryGreaterEqual => MachineBool (leftValue >= rightValue)
    BinaryLess => MachineBool (leftValue < rightValue)
    BinaryLessEqual => MachineBool (leftValue <= rightValue)
    _ => unreachable __FILE__ {function = "applyFloatOperator"} {reason = "pass B applies only +, -, *, /, % and comparisons to two floats"}
  where
    roundedToOperandType : Double -> MachineValue
    roundedToOperandType resultValue = MachineFloat (if operandType == TypPrimF32 then roundDoubleToFloat32 resultValue else resultValue)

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
        else if (leftPrimitive `elem` [TypPrimF32, TypPrimF64]) && rightPrimitive == leftPrimitive
          then Right (applyFloatOperator binaryOperator leftPrimitive (floatOfMachineValue leftValue) (floatOfMachineValue rightValue))
          else notImplemented __FILE__ {function = "applyBinaryOperator"} {feature = "angle operators in constant evaluation"}
    _ => notImplemented __FILE__ {function = "applyBinaryOperator"} {feature = "operators reading through references in constant evaluation"}

||| An integer cast to a type other than its own: to an integer type, truncated
||| or extended by `castInteger`; to `f64`, through the backend's conversion,
||| which rounds to the nearest `f64`, ties to even; and to `f32`, rounded once
||| from the integer itself, since rounding through `f64` first is wrong in rare
||| cases.
castIntegerValue : (castSpan : SourceSpan) -> (sourceType : TypPrimName) -> (targetType : TypPrimName) -> Integer -> Either TypeError MachineValue
castIntegerValue castSpan sourceType targetType integerValue =
  case targetType of
    TypPrimF64 => Right (MachineFloat (cast integerValue))
    TypPrimF32 => Right (MachineFloat (roundFractionToFloat32 integerValue 1))
    TypPrimAngle32 => notImplemented __FILE__ {function = "castIntegerValue"} {feature = "integer-to-angle casts in constant evaluation"}
    TypPrimAngle64 => notImplemented __FILE__ {function = "castIntegerValue"} {feature = "integer-to-angle casts in constant evaluation"}
    _ => MachineInteger <$> castInteger sourceType targetType integerValue castSpan

||| A float cast to a type other than its own: an `f32` widens to `f64`
||| exactly, an `f64` narrows to `f32` rounded once, and a cast to an integer
||| type truncates toward zero, saturates at the type's bounds and makes NaN 0,
||| through `castFloatToInteger`.
castFloatValue : (castSpan : SourceSpan) -> (sourceType : TypPrimName) -> (targetType : TypPrimName) -> Double -> Either TypeError MachineValue
castFloatValue castSpan sourceType targetType floatValue =
  case targetType of
    TypPrimF64 => Right (MachineFloat floatValue)
    TypPrimF32 => Right (MachineFloat (roundDoubleToFloat32 floatValue))
    TypPrimAngle32 => notImplemented __FILE__ {function = "castFloatValue"} {feature = "float-to-angle casts in constant evaluation"}
    TypPrimAngle64 => notImplemented __FILE__ {function = "castFloatValue"} {feature = "float-to-angle casts in constant evaluation"}
    _ => MachineInteger <$> castFloatToInteger sourceType targetType floatValue castSpan

||| `e as T` under the cast rules of pass B: a value cast to its own type is
||| unchanged. A `bool` casts to 0 or 1, and a `bit`, which is already 0 or 1,
||| keeps its value; pass B casts both only to integer types. Integers and
||| floats cast to integers and floats as `castIntegerValue` and
||| `castFloatValue` say.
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
            else if isJust (integerBitWidth sourcePrimitive)
              then castIntegerValue castSpan sourcePrimitive targetPrimitive (integerOfMachineValue sourceValue)
              else if sourcePrimitive `elem` [TypPrimF32, TypPrimF64]
                then castFloatValue castSpan sourcePrimitive targetPrimitive (floatOfMachineValue sourceValue)
                else unreachable __FILE__ {function = "applyCast"} {reason = "pass B casts an angle only to its own type"}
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

||| Binds a let's pattern to its initializer's value: a name, `mut` or not, gets
||| a new storage location holding the value, and `_`, `()` and a unit constant
||| bind nothing and take no storage. Without an
||| initializer, a name's new location holds no value until an assignment
||| writes one. The let statement's own result is unit.
bindLetPattern : ResolvedPattern -> (initializerValue : Maybe MachineValue) -> ConstEvaluationMachine -> ConstEvaluationMachine
bindLetPattern (MkAstNode _ _ patternNode) initializerValue machine =
  case patternNode of
    PatternName _ (MkAstNode _ _ binderName) =>
      let bindingLocation = machine.nextFreeStorageLocation
          storageAfterBinding : SortedMap Nat MachineValue
          storageAfterBinding =
            case initializerValue of
              Just boundValue => insert bindingLocation boundValue machine.valuesByStorageLocation
              Nothing => machine.valuesByStorageLocation
      in { localStorageLocations $= insert binderName.nameNodeSymbolId bindingLocation
         , valuesByStorageLocation := storageAfterBinding
         , nextFreeStorageLocation := S bindingLocation
         , nextAction := DeliverControlResult (NormalResult MachineUnit)
         } machine
    PatternWildcard => { nextAction := DeliverControlResult (NormalResult MachineUnit) } machine
    -- Pass B accepts a constant pattern in a let only for a constant of type
    -- (), which matches the one value of that type, so the constant is not read.
    PatternPath _ => { nextAction := DeliverControlResult (NormalResult MachineUnit) } machine
    PatternLiteral (MkAstNode _ _ LiteralUnit) => { nextAction := DeliverControlResult (NormalResult MachineUnit) } machine
    PatternLiteral _ => unreachable __FILE__ {function = "bindLetPattern"} {reason = "pass B rejects a literal let pattern other than () as RefutableBindingPattern"}
    PatternParenthesized _ => unreachable __FILE__ {function = "bindLetPattern"} {reason = "parenthesized patterns should have been removed during the desugaring phase"}
    PatternTuple _ => notImplemented __FILE__ {function = "bindLetPattern"} {feature = "tuple let patterns in constant evaluation"}
    PatternArray _ => notImplemented __FILE__ {function = "bindLetPattern"} {feature = "array let patterns in constant evaluation"}
    PatternStruct _ _ => notImplemented __FILE__ {function = "bindLetPattern"} {feature = "struct patterns"}
    PatternEnumTuple _ _ => notImplemented __FILE__ {function = "bindLetPattern"} {feature = "enum tuple patterns"}

||| The binary operator a compound assignment applies, or Nothing for `=`.
compoundAssignmentBinaryOperator : AssignmentOperator -> Maybe BinaryOperator
compoundAssignmentBinaryOperator assignmentOperator =
  case assignmentOperator of
    AssignValue => Nothing
    AssignAdd => Just BinaryAdd
    AssignSubtract => Just BinarySubtract
    AssignMultiply => Just BinaryMultiply
    AssignDivide => Just BinaryDivide
    AssignRemainder => Just BinaryRemainder
    AssignBitAnd => Just BinaryBitAnd
    AssignBitOr => Just BinaryBitOr
    AssignBitXor => Just BinaryBitXor
    AssignShiftLeft => Just BinaryShiftLeft
    AssignShiftRight => Just BinaryShiftRight

||| Writes an assignment's value, already evaluated, to its target local. A
||| compound assignment reads the local only then, so it sees an assignment the
||| value made, as Rust does for primitive types, and applies its operator at
||| the local's type, with any error at the statement. A compound assignment to
||| a local that holds no value yet is UninitializedPlace at the target.
assignToLocal : (statementSpan : SourceSpan) -> AssignmentOperator -> (target : ResolvedName) -> (targetType : LeafType) -> (valueType : LeafType) -> MachineValue -> ConstEvaluationMachine -> Either TypeError ConstEvaluationMachine
assignToLocal statementSpan assignmentOperator (MkAstNode targetInfo _ targetName) targetType valueType assignedValue machine =
  case lookup targetName.nameNodeSymbolId machine.localStorageLocations of
    Nothing => notImplemented __FILE__ {function = "assignToLocal"} {feature = "assignment to names other than locals bound earlier in the same constant expression"}
    Just storageLocation =>
      case compoundAssignmentBinaryOperator assignmentOperator of
        Nothing => Right (writeValueAndDeliverUnit storageLocation assignedValue)
        Just binaryOperator =>
          case lookup storageLocation machine.valuesByStorageLocation of
            Nothing => Left (UninitializedPlace targetName.nameNodeText targetInfo.span)
            Just currentValue =>
              writeValueAndDeliverUnit storageLocation <$> applyBinaryOperator statementSpan binaryOperator targetType currentValue valueType assignedValue
  where
    writeValueAndDeliverUnit : (storageLocation : Nat) -> MachineValue -> ConstEvaluationMachine
    writeValueAndDeliverUnit storageLocation storedValue =
      { valuesByStorageLocation $= insert storageLocation storedValue
      , nextAction := DeliverControlResult (NormalResult MachineUnit)
      } machine

||| Starts a statement of a block whose remaining part is already on the
||| continuation stack. That continuation discards the statement's value. An
||| assignment evaluates its value before its target, as in Rust.
startStatement : TypeTables -> ResolvedStatement -> ConstEvaluationMachine -> ConstEvaluationMachine
startStatement typeTables (MkAstNode statementInfo _ statementNode) machine =
  case statementNode of
    StatementLet (MkLetBindingNode _ letPattern _ letInitializer) =>
      case letInitializer of
        Just (MkLetInitializerNode (MkAstNode _ _ InitializerEquals) initializerValue) =>
          { nextAction := EvaluateExpression initializerValue, continuationStack $= (BindLetPattern letPattern ::) } machine
        Just (MkLetInitializerNode (MkAstNode _ _ InitializerAutoUncompute) _) =>
          unreachable __FILE__ {function = "startStatement"} {reason = "ConstRules rejects a := initializer"}
        Nothing => bindLetPattern letPattern Nothing machine
    StatementAssignment (MkAssignmentNode (MkAstNode _ _ assignmentTarget) (MkAstNode _ _ assignmentOperator) assignmentValue) =>
      case assignmentTarget of
        AssignTargetName target@(MkAstNode _ _ targetName) =>
          let targetType = recordedLocalType typeTables targetName.nameNodeSymbolId
              valueType = recordedExpressionType typeTables assignmentValue.astInfo.nodeId
          in { nextAction := EvaluateExpression assignmentValue
             , continuationStack $= (AssignToLocal statementInfo.span assignmentOperator target targetType valueType ::)
             } machine
        AssignTargetIndex _ _ => notImplemented __FILE__ {function = "startStatement"} {feature = "assignment to array elements in constant evaluation"}
        AssignTargetField _ _ => notImplemented __FILE__ {function = "startStatement"} {feature = "assignment to struct fields in constant evaluation"}
        AssignTargetTupleIndex _ _ => notImplemented __FILE__ {function = "startStatement"} {feature = "assignment to tuple fields in constant evaluation"}
        AssignTargetDereference _ => notImplemented __FILE__ {function = "startStatement"} {feature = "assignment through references in constant evaluation"}
    StatementSemiExpression statementExpression => { nextAction := EvaluateExpression statementExpression } machine
    StatementExpression statementExpression => { nextAction := EvaluateExpression statementExpression } machine

||| Continues a block: starts its next statement, after pushing what remains of
||| the block, or else evaluates its final expression, whose value is the
||| block's. A block without a final expression has the value unit.
startRemainingBlock : TypeTables -> List ResolvedStatement -> Maybe ResolvedExpr -> ConstEvaluationMachine -> ConstEvaluationMachine
startRemainingBlock typeTables blockStatements finalExpression machine =
  case blockStatements of
    statement :: remainingStatements =>
      startStatement typeTables statement ({ continuationStack $= (ContinueBlockAfterStatement remainingStatements finalExpression ::) } machine)
    [] =>
      case finalExpression of
        Just finalValueExpression => { nextAction := EvaluateExpression finalValueExpression } machine
        Nothing => { nextAction := DeliverControlResult (NormalResult MachineUnit) } machine

||| Starts a block: a block expression, a branch of an if or a loop's body.
||| Below its statements it pushes the release of the storage locations its
||| bindings will get, from the next free one on.
startBlock : TypeTables -> ResolvedBlock -> ConstEvaluationMachine -> ConstEvaluationMachine
startBlock typeTables (MkAstNode _ _ (MkBlockNode _ blockStatements finalExpression)) machine =
  startRemainingBlock typeTables blockStatements finalExpression
    ({ continuationStack $= (ReleaseBlockStorage machine.nextFreeStorageLocation ::) } machine)

||| Releases the storage locations a block gave out, once the block ends with a
||| value or a jump: every location from the first one its bindings could get
||| up to the next free one, those of the blocks it ran included. So a loop does
||| not keep the values of earlier iterations' locals. The next free location
||| stays where it is, so no location is given out twice.
releaseBlockStorage : (firstBlockStorageLocation : Nat) -> ConstEvaluationMachine -> ConstEvaluationMachine
releaseBlockStorage firstBlockStorageLocation machine =
  let blockStorageLocationCount = minus machine.nextFreeStorageLocation firstBlockStorageLocation
  in { valuesByStorageLocation := deleteStorageLocations firstBlockStorageLocation blockStorageLocationCount machine.valuesByStorageLocation } machine
  where
    deleteStorageLocations : (firstLocation : Nat) -> (locationCount : Nat) -> SortedMap Nat MachineValue -> SortedMap Nat MachineValue
    deleteStorageLocations _ Z storage = storage
    deleteStorageLocations location (S remainingLocationCount) storage =
      deleteStorageLocations (S location) remainingLocationCount (delete location storage)

||| Starts an if with its condition, whose value picks the branch. The desugarer
||| gives every if an else branch, `else { () }` when none is written.
startIf : ClassicalIfNode ResolvedAstPhase -> ConstEvaluationMachine -> ConstEvaluationMachine
startIf (MkClassicalIfNode ifCondition ifThenBlock ifElseBranch) machine =
  case ifElseBranch of
    Just elseBranch => { nextAction := EvaluateExpression ifCondition, continuationStack $= (ChooseIfBranch ifThenBlock elseBranch ::) } machine
    Nothing => unreachable __FILE__ {function = "startIf"} {reason = "the desugarer gives every if an else block"}

||| Runs a loop's body once more, with the loop waiting for it to finish.
startLoopIteration : TypeTables -> ResolvedBlock -> ConstEvaluationMachine -> ConstEvaluationMachine
startLoopIteration typeTables loopBody machine =
  startBlock typeTables loopBody ({ continuationStack $= (RepeatLoopBody loopBody ::) } machine)

||| Evaluates a while's condition, whose value decides whether the body runs.
startWhileCondition : (whileCondition : ResolvedExpr) -> (whileBody : ResolvedBlock) -> ConstEvaluationMachine -> ConstEvaluationMachine
startWhileCondition whileCondition whileBody machine =
  { nextAction := EvaluateExpression whileCondition, continuationStack $= (CheckWhileCondition whileCondition whileBody ::) } machine

||| A local's value is read from the storage location its binding recorded. A
||| local declared without an initializer and not assigned since holds no
||| value: reading it is UninitializedPlace at the read.
readLocal : (readSpan : SourceSpan) -> ResolvedNameNode -> ConstEvaluationMachine -> Either TypeError ConstEvaluationMachine
readLocal readSpan localName machine =
  case lookup localName.nameNodeSymbolId machine.localStorageLocations of
    Just storageLocation =>
      case lookup storageLocation machine.valuesByStorageLocation of
        Just storedValue => Right ({ nextAction := DeliverControlResult (NormalResult storedValue) } machine)
        Nothing => Left (UninitializedPlace localName.nameNodeText readSpan)
    Nothing => notImplemented __FILE__ {function = "readLocal"} {feature = "names other than locals bound earlier in the same constant expression"}

||| Starts an expression. An operator or a cast evaluates its operands first,
||| left to right, and is applied by the continuation it pushes. A `loop` or a
||| `while` waits below its body for the body to finish, and takes the `break`
||| or `continue` its body produces.
startEvaluatingExpression : TypeTables -> ResolvedExpr -> ConstEvaluationMachine -> Either TypeError ConstEvaluationMachine
startEvaluatingExpression typeTables (MkAstNode expressionInfo _ expressionNode) machine =
  case expressionNode of
    ExprLiteral (MkAstNode _ _ literalNode) =>
      case literalNode of
        LiteralIntegerRaw rawLiteralText =>
          case integerLiteralValue rawLiteralText of
            Just literalValue => deliverValue (MachineInteger (cast literalValue))
            Nothing => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "the lexer accepted a malformed integer literal: " ++ rawLiteralText}
        -- An `f64` literal is the nearest `f64`; an `f32` literal is rounded once
        -- from its exact decimal value, since rounding through `f64` first is
        -- wrong in rare cases.
        LiteralFloatRaw rawLiteralText =>
          case recordedExpressionType typeTables expressionInfo.nodeId of
            LeafPrimitiveType TypPrimF64 =>
              case floatLiteralValue rawLiteralText of
                Just literalValue => deliverValue (MachineFloat literalValue)
                Nothing => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "the lexer accepted a malformed float literal: " ++ rawLiteralText}
            LeafPrimitiveType TypPrimF32 =>
              case floatLiteralExactValue rawLiteralText of
                Just (significand, decimalExponent) => deliverValue (MachineFloat (roundDecimalToFloat32 significand decimalExponent))
                Nothing => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "the lexer accepted a malformed float literal: " ++ rawLiteralText}
            LeafPrimitiveType TypPrimAngle32 => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "angle literals in constant evaluation"}
            LeafPrimitiveType TypPrimAngle64 => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "angle literals in constant evaluation"}
            _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "pass B gives a float literal the type f32, f64, angle32 or angle64"}
        LiteralStringRaw _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "pass B accepts a string literal only as the argument of Param, which ConstRules rejects"}
        LiteralByteRaw _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "byte literals"}
        LiteralByteStringRaw _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "byte string literals"}
        LiteralBasisStringRaw _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects basis-string literals"}
        LiteralBoolean booleanValue => deliverValue (MachineBool booleanValue)
        LiteralUnit => deliverValue MachineUnit
        LiteralQuantumState _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects quantum state literals"}
    ExprName (MkAstNode _ _ resolvedName) => readLocal expressionInfo.span resolvedName machine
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
          in Right ({ nextAction := EvaluateExpression operand
                    , continuationStack $= (ApplyUnaryOperator expressionInfo.span unaryOperator operandType ::)
                    } machine)
    ExprBinary (MkAstNode _ _ binaryOperator) leftOperand rightOperand =>
      let leftType = recordedExpressionType typeTables leftOperand.astInfo.nodeId
          rightType = recordedExpressionType typeTables rightOperand.astInfo.nodeId
      in Right ({ nextAction := EvaluateExpression leftOperand
                , continuationStack $= (EvaluateRightOperand expressionInfo.span binaryOperator leftType rightType rightOperand ::)
                } machine)
    ExprRange _ _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "ranges in constant evaluation"}
    -- The cast's own recorded type is its target type.
    ExprCast operand _ =>
      let sourceType = recordedExpressionType typeTables operand.astInfo.nodeId
          targetType = recordedExpressionType typeTables expressionInfo.nodeId
      in Right ({ nextAction := EvaluateExpression operand
                , continuationStack $= (ApplyCast expressionInfo.span sourceType targetType ::)
                } machine)
    ExprBlock block => Right (startBlock typeTables block machine)
    ExprIf ifNode => Right (startIf ifNode machine)
    ExprQIf _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects qif"}
    ExprSIf _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects sif"}
    ExprMatch _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "match in constant evaluation"}
    ExprQMatch _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects qmatch"}
    ExprSMatch _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects smatch"}
    ExprLoop loopBody => Right (startLoopIteration typeTables loopBody machine)
    ExprWhile whileCondition whileBody => Right (startWhileCondition whileCondition whileBody machine)
    ExprFor _ _ _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects for loops"}
    -- A `break` without a value breaks with unit.
    ExprBreak Nothing => Right ({ nextAction := DeliverControlResult (BreakResult MachineUnit) } machine)
    ExprBreak (Just breakValue) => Right ({ nextAction := EvaluateExpression breakValue, continuationStack $= (BreakWithValue ::) } machine)
    ExprContinue => Right ({ nextAction := DeliverControlResult ContinueResult } machine)
    ExprReturn _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "return in constant evaluation"}
    ExprCtrl _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects ctrl"}
    ExprAdjoint _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "ConstRules rejects adjoint"}
  where
    deliverValue : MachineValue -> Either TypeError ConstEvaluationMachine
    deliverValue producedValue = Right ({ nextAction := DeliverControlResult (NormalResult producedValue) } machine)

||| Carries out a continuation, already popped from the machine's stack, with the
||| value its expression produced.
resumeContinuationWithValue : TypeTables -> Continuation -> MachineValue -> ConstEvaluationMachine -> Either TypeError ConstEvaluationMachine
resumeContinuationWithValue typeTables continuation producedValue machine =
  case continuation of
    ContinueBlockAfterStatement remainingStatements finalExpression => Right (startRemainingBlock typeTables remainingStatements finalExpression machine)
    -- The block ended with its value, which passes on once its storage is released.
    ReleaseBlockStorage firstBlockStorageLocation =>
      Right ({ nextAction := DeliverControlResult (NormalResult producedValue) } (releaseBlockStorage firstBlockStorageLocation machine))
    BindLetPattern letPattern => Right (bindLetPattern letPattern (Just producedValue) machine)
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
    AssignToLocal statementSpan assignmentOperator target targetType valueType =>
      assignToLocal statementSpan assignmentOperator target targetType valueType producedValue machine
    ChooseIfBranch ifThenBlock elseBranch =>
      if booleanOfMachineValue producedValue
        then Right (startBlock typeTables ifThenBlock machine)
        else case elseBranch of
               ElseBlock elseBlock => Right (startBlock typeTables elseBlock machine)
               ElseChainedIf (MkAstNode _ _ chainedIf) => Right (startIf chainedIf machine)
    -- The body finished, so it runs again; its value is unit.
    RepeatLoopBody loopBody => Right (startLoopIteration typeTables loopBody machine)
    CheckWhileCondition whileCondition whileBody =>
      if booleanOfMachineValue producedValue
        then Right (startBlock typeTables whileBody ({ continuationStack $= (RepeatWhileBody whileCondition whileBody ::) } machine))
        else Right (deliverValue MachineUnit)
    RepeatWhileBody whileCondition whileBody => Right (startWhileCondition whileCondition whileBody machine)
    BreakWithValue => Right ({ nextAction := DeliverControlResult (BreakResult producedValue) } machine)
  where
    deliverValue : MachineValue -> ConstEvaluationMachine
    deliverValue resultValue = { nextAction := DeliverControlResult (NormalResult resultValue) } machine

||| Hands a `break` or a `continue` to a continuation, already popped from the
||| machine's stack. The innermost loop takes it: a `break` ends the loop with
||| the break's value, and a `continue` starts the loop's next iteration, after
||| a while's condition. A block the jump leaves releases its storage and lets
||| the jump pass. Any other continuation lets it pass, so the machine delivers
||| it to the next one.
resumeContinuationWithJump : TypeTables -> Continuation -> (jump : ControlResult) -> ConstEvaluationMachine -> ConstEvaluationMachine
resumeContinuationWithJump typeTables continuation jump machine =
  case (continuation, jump) of
    (ReleaseBlockStorage firstBlockStorageLocation, _) => releaseBlockStorage firstBlockStorageLocation machine
    (RepeatLoopBody _, BreakResult breakValue) => { nextAction := DeliverControlResult (NormalResult breakValue) } machine
    (RepeatLoopBody loopBody, ContinueResult) => startLoopIteration typeTables loopBody machine
    (RepeatWhileBody _ _, BreakResult breakValue) => { nextAction := DeliverControlResult (NormalResult breakValue) } machine
    (RepeatWhileBody whileCondition whileBody, ContinueResult) => startWhileCondition whileCondition whileBody machine
    _ => machine

||| Hands a control result to the innermost continuation: a value resumes it,
||| and a jump goes to it, which takes the jump or lets it pass. With no
||| continuation left, a normal result is the value of the whole evaluation.
deliverControlResult : TypeTables -> ControlResult -> ConstEvaluationMachine -> Either TypeError MachineStep
deliverControlResult typeTables controlResult machine =
  case (machine.continuationStack, controlResult) of
    ([], NormalResult finalValue) => Right (MachineFinished finalValue)
    ([], _) => unreachable __FILE__ {function = "deliverControlResult"} {reason = "a return, break or continue that would leave a constant expression is rejected before evaluation"}
    (continuation :: outerContinuations, NormalResult producedValue) =>
      MachineContinues <$> resumeContinuationWithValue typeTables continuation producedValue ({ continuationStack := outerContinuations } machine)
    (continuation :: outerContinuations, jump) =>
      Right (MachineContinues (resumeContinuationWithJump typeTables continuation jump ({ continuationStack := outerContinuations } machine)))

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
      in MachineContinues <$> startEvaluatingExpression typeTables expression machineAwaitingCoercions
    DeliverControlResult controlResult => deliverControlResult typeTables controlResult machine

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
    MachineFloat floatValue => ConstFloat floatValue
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
