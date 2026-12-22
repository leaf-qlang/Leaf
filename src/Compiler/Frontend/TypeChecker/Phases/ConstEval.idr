module Compiler.Frontend.TypeChecker.Phases.ConstEval

import Compiler.Helper
import Control.Monad.Identity
import Control.Monad.State
import Data.Bits
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.SortedSet

import Compiler.Frontend.TypeChecker.ArrayValue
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
-- local's value is read and written. Calls share storage and fuel, but each
-- gets its own bindings. Blocks and calls release their locations on exit.
-- The machine starts evaluating an expression or hands a control result to
-- the innermost continuation on its stack. This holds what remains to be
-- done with that result, such as the
-- rest of a block. An index, a tuple index or an assignment's target is
-- evaluated as a place, a local or a temporary value and the elements reached
-- from it, so its value is read or written only once its indexes are
-- evaluated, as in Rust. The runner makes one transition per step, so no evaluation
-- is recursive, and one step budget bounds a whole top-level evaluation,
-- converting its value to the published ConstValue included. The
-- machine performs no inference: each operation follows the types pass B
-- recorded, and each expression's recorded coercions apply to its value.
--------------------------------------------------------------------------------

||| A value the machine computes. An integer of any integer type, or a `bit`, is
||| held as its mathematical value; the checked type of the node that uses it
||| gives its width. A float of either type is a Double, which holds an `f32`
||| value exactly. A tuple or an array holds its elements' values, so a copy of
||| it, made by reading it, changes independently of the original. An array is
||| held compactly, so a repeat expression takes the same memory for any length.
||| A tuple or an array read from a published constant stays as it was
||| published: reading one of its elements converts only that element, and
||| writing one converts only the tuples and arrays on the way to it.
data MachineValue
  = MachineInteger Integer
  | MachineFloat Double
  | MachineBool Bool
  | MachineUnit
  | MachineTuple (List1 MachineValue)
  | MachineArray (ArrayValue MachineValue)
  | MachinePublishedAggregate ConstValue                                           -- a ConstTuple or a ConstArray of a published constant, or a part of one

||| Where a place's value is held: a local's storage location, or a temporary
||| holding the value of an expression that is not a place, such as the array
||| in `[1, 2][i]`.
data MachinePlaceRoot
  = LocalPlaceRoot Nat String SourceSpan                                           -- storage location, the local's name and the span naming it, for UninitializedPlace
  | TemporaryPlaceRoot MachineValue

||| A step from a tuple or an array to one of its elements.
data MachinePlaceProjection
  = TupleElementProjection Nat
  | ArrayElementProjection Nat                                                     -- an index already checked against the array's length

||| A place an expression names: its root, then the projections that reach the
||| place from the root's value.
record MachinePlace where
  constructor MkMachinePlace
  placeRoot        : MachinePlaceRoot
  placeProjections : List MachinePlaceProjection                                   -- applied in order, starting from the root's value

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
  | ReleaseBlockStorage (SortedMap SymbolId Nat) (List Nat)                        -- the enclosing scope's bindings and locations
  | CollectCallArguments SymbolId (List MachineValue) (List ResolvedExpr)          -- callee, argument values so far, last first, and arguments still to evaluate
  | FinishCall (SortedMap SymbolId Nat) (List Nat)                                 -- the caller's bindings and the locations of its current scope
  | ReturnWithValue                                                                -- a return, awaiting its value
  | BindLetPattern ResolvedPattern                                                 -- a let's pattern, to bind to its initializer's value
  | ApplyCoercions (List Coercion)                                                 -- the coercions pass B recorded for the expression, in the order they apply
  | ApplyUnaryOperator SourceSpan UnaryOperator LeafType                           -- operation span, operator, operand type
  | EvaluateRightOperand SourceSpan BinaryOperator LeafType LeafType ResolvedExpr  -- operation span, operator, left and right operand types, right operand
  | ApplyBinaryOperator SourceSpan BinaryOperator LeafType MachineValue LeafType   -- operation span, operator, left operand type and value, right operand type
  | ApplyCast SourceSpan LeafType LeafType                                         -- cast span, source type, target type
  | CollectTupleElements (List MachineValue) (List ResolvedExpr)                   -- a tuple's element values so far, last first, and its elements still to evaluate
  | CollectArrayElements (List MachineValue) (List ResolvedExpr)                   -- an array's element values so far, last first, and its elements still to evaluate
  | RepeatArrayElement Nat                                                         -- a repeat expression's length, from its recorded type, awaiting the element
  | MakeTemporaryPlace                                                             -- awaiting the value of an expression that is used as a place but is not one
  | ProjectTupleElementOfPlace Nat                                                 -- a tuple index, awaiting the tuple's place
  | EvaluateIndexOfPlace SourceSpan Nat ResolvedExpr                               -- indexing span, array length and index, awaiting the array's place
  | ProjectArrayElementOfPlace SourceSpan Nat MachinePlace                         -- indexing span, array length and the array's place, awaiting the index
  | ReadPlace                                                                      -- awaiting a place, whose value is the expression's
  | EvaluateAssignmentTarget SourceSpan AssignmentOperator ResolvedAssignmentTarget LeafType LeafType  -- statement span, operator, target, its place's type and the value's type, awaiting the value
  | AssignToPlace SourceSpan AssignmentOperator LeafType LeafType MachineValue     -- statement span, operator, the place's type, the value's type and the value, awaiting the target's place
  | ChooseIfBranch ResolvedBlock (ClassicalElseNode ResolvedAstPhase)              -- an if's then block and else branch, awaiting the condition
  | RepeatLoopBody ResolvedBlock                                                   -- a loop's body, run again when it finishes or continues; a break ends the loop
  | CheckWhileCondition ResolvedExpr ResolvedBlock                                 -- a while's condition and body, awaiting the condition
  | RepeatWhileBody ResolvedExpr ResolvedBlock                                     -- a while's condition and body, awaiting the body's end; a break ends the loop
  | BreakWithValue                                                                 -- a break, awaiting its value

data MachineAction
  = EvaluateExpression ResolvedExpr                                                -- an expression whose evaluation has not started
  | EvaluatePlace ResolvedExpr                                                     -- an expression whose place, not its value, is wanted
  | ReadConstant SymbolId                                                          -- a top-level constant whose value may still be missing
  | EnterCall SymbolId (List MachineValue)                                         -- a direct call with arguments evaluated in the caller's frame
  | DeliverControlResult ControlResult                                             -- a result for the innermost continuation
  | DeliverPlace MachinePlace                                                      -- a place for the innermost continuation, which awaits one

record ConstEvaluationMachine where
  constructor MkConstEvaluationMachine
  localStorageLocations   : SortedMap SymbolId Nat                                 -- the storage location of each local bound by the running code
  valuesByStorageLocation : SortedMap Nat MachineValue                             -- the value held at each storage location
  nextFreeStorageLocation : Nat                                                    -- the storage location the next binding gets
  scopeStorageLocations   : List Nat                                               -- only locations allocated directly in this block or function
  stepsToCharge           : Nat                                                    -- work the last transition did beyond its own step, taken from the fuel before the next one
  nextAction              : MachineAction
  continuationStack       : List Continuation                                      -- innermost first

data MachineStep
  = MachineFinished MachineValue
  | MachineContinues ConstEvaluationMachine
  | MachineBlocked SymbolId

--------------------------------------------------------------------------------
-- Values and types
--------------------------------------------------------------------------------

||| A published value, or an element of one, as the machine holds it: a scalar
||| becomes the machine's own value, and a tuple or an array stays as it was
||| published, so this takes the same time for a value of any size.
machineValueOfConstant : ConstValue -> MachineValue
machineValueOfConstant constant =
  case constant of
    ConstInteger value => MachineInteger value
    ConstFloat value => MachineFloat value
    ConstBool value => MachineBool value
    ConstUnit => MachineUnit
    ConstTuple _ => MachinePublishedAggregate constant
    ConstArray _ => MachinePublishedAggregate constant
    ConstAngle _ _ => notImplemented __FILE__ {function = "machineValueOfConstant"} {feature = "angles in constant evaluation"}

||| A value with a published tuple or array converted one level deep, so that
||| one of its elements can be replaced, and the number of elements converted.
||| Each element becomes a machine value as `machineValueOfConstant` makes it,
||| keeping its own tuples and arrays as published. Any other value stays as it
||| is, with nothing converted.
valueWithPublishedLevelConverted : MachineValue -> (MachineValue, Nat)
valueWithPublishedLevelConverted value =
  case value of
    MachinePublishedAggregate (ConstTuple elementValues) =>
      (MachineTuple (map machineValueOfConstant elementValues), length (forget elementValues))
    MachinePublishedAggregate (ConstArray elementValues) =>
      let (convertedElementCount, convertedArray) =
            runState Z (traverseArrayValueStoredElements (\elementValue => do modify S; pure (machineValueOfConstant elementValue)) elementValues)
      in (MachineArray convertedArray, convertedElementCount)
    MachinePublishedAggregate _ => unreachable __FILE__ {function = "valueWithPublishedLevelConverted"} {reason = "only a published tuple or array is held as published"}
    _ => (value, Z)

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

||| The element type and the length of an indexed array, from the type pass B
||| recorded for it.
arrayElementTypeAndLength : TypeTables -> (indexedObject : ResolvedExpr) -> (LeafType, Nat)
arrayElementTypeAndLength typeTables indexedObject =
  case recordedExpressionType typeTables indexedObject.astInfo.nodeId of
    LeafArrayType elementType arrayLength => (elementType, arrayLength)
    LeafSliceType _ => notImplemented __FILE__ {function = "arrayElementTypeAndLength"} {feature = "indexing slices in constant evaluation"}
    LeafReferenceType _ _ => notImplemented __FILE__ {function = "arrayElementTypeAndLength"} {feature = "indexing through references in constant evaluation"}
    _ => unreachable __FILE__ {function = "arrayElementTypeAndLength"} {reason = "pass B indexes only arrays and slices, behind any number of references"}

||| A tuple index, written as a decimal integer that pass B checked.
tupleElementIndex : (tupleIndexRawText : String) -> Nat
tupleElementIndex tupleIndexRawText = cast tupleIndexRawText

||| The type of a tuple's element, from the type pass B recorded for the tuple.
tupleElementType : TypeTables -> (tupleObject : ResolvedExpr) -> (elementIndex : Nat) -> LeafType
tupleElementType typeTables tupleObject elementIndex =
  case recordedExpressionType typeTables tupleObject.astInfo.nodeId of
    LeafTupleType elementTypes =>
      case getAt elementIndex (forget elementTypes) of
        Just elementType => elementType
        Nothing => unreachable __FILE__ {function = "tupleElementType"} {reason = "pass B rejects a tuple index past the tuple's last element"}
    LeafReferenceType _ _ => notImplemented __FILE__ {function = "tupleElementType"} {feature = "tuple fields through references in constant evaluation"}
    _ => unreachable __FILE__ {function = "tupleElementType"} {reason = "pass B takes a tuple index only of a tuple, behind any number of references"}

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
-- Places
--------------------------------------------------------------------------------

||| The part of a value that the projections select, applied in order. Pass B
||| checked each tuple index and the machine each array index. An element of a
||| published tuple or array is converted alone, when the projections reach it.
projectedValue : MachineValue -> List MachinePlaceProjection -> MachineValue
projectedValue value [] = value
projectedValue value (projection :: laterProjections) =
  case (projection, value) of
    (TupleElementProjection elementIndex, MachineTuple elementValues) =>
      case getAt elementIndex (forget elementValues) of
        Just elementValue => projectedValue elementValue laterProjections
        Nothing => unreachable __FILE__ {function = "projectedValue"} {reason = "pass B rejects a tuple index past the tuple's last element"}
    (ArrayElementProjection elementIndex, MachineArray elementValues) =>
      case arrayValueElementAt elementIndex elementValues of
        Just elementValue => projectedValue elementValue laterProjections
        Nothing => unreachable __FILE__ {function = "projectedValue"} {reason = "an array index is checked against the array's length when it is evaluated"}
    (TupleElementProjection elementIndex, MachinePublishedAggregate (ConstTuple elementValues)) =>
      case getAt elementIndex (forget elementValues) of
        Just elementValue => projectedValue (machineValueOfConstant elementValue) laterProjections
        Nothing => unreachable __FILE__ {function = "projectedValue"} {reason = "pass B rejects a tuple index past the tuple's last element"}
    (ArrayElementProjection elementIndex, MachinePublishedAggregate (ConstArray elementValues)) =>
      case arrayValueElementAt elementIndex elementValues of
        Just elementValue => projectedValue (machineValueOfConstant elementValue) laterProjections
        Nothing => unreachable __FILE__ {function = "projectedValue"} {reason = "an array index is checked against the array's length when it is evaluated"}
    _ => unreachable __FILE__ {function = "projectedValue"} {reason = "a tuple index projects a tuple and an array index an array"}

||| A list with the element at an index updated; the index is within the list.
listWithElementUpdated : (elementIndex : Nat) -> (updateElement : a -> a) -> List a -> List a
listWithElementUpdated _ _ [] = []
listWithElementUpdated Z updateElement (firstElement :: laterElements) = updateElement firstElement :: laterElements
listWithElementUpdated (S elementIndex) updateElement (firstElement :: laterElements) =
  firstElement :: listWithElementUpdated elementIndex updateElement laterElements

||| A value with the part that the projections select replaced by a new part,
||| and the number of published elements converted on the way: a published
||| tuple or array on the path is converted one level deep, so the others stay
||| as they were published.
valueWithProjectedPartReplaced : MachineValue -> List MachinePlaceProjection -> (newPart : MachineValue) -> (MachineValue, Nat)
valueWithProjectedPartReplaced _ [] newPart = (newPart, Z)
valueWithProjectedPartReplaced value (projection :: laterProjections) newPart =
  let (convertedValue, convertedElementCount) = valueWithPublishedLevelConverted value
  in case (projection, convertedValue) of
       (TupleElementProjection elementIndex, MachineTuple (firstElement ::: laterElements)) =>
         case getAt elementIndex (firstElement :: laterElements) of
           Just elementValue =>
             let (newElement, laterConvertedElementCount) = valueWithProjectedPartReplaced elementValue laterProjections newPart
                 newTuple = case elementIndex of
                              Z => newElement ::: laterElements
                              S laterElementIndex => firstElement ::: listWithElementUpdated laterElementIndex (const newElement) laterElements
             in (MachineTuple newTuple, convertedElementCount + laterConvertedElementCount)
           Nothing => unreachable __FILE__ {function = "valueWithProjectedPartReplaced"} {reason = "pass B rejects a tuple index past the tuple's last element"}
       (ArrayElementProjection elementIndex, MachineArray elementValues) =>
         case arrayValueElementAt elementIndex elementValues of
           Just elementValue =>
             let (newElement, laterConvertedElementCount) = valueWithProjectedPartReplaced elementValue laterProjections newPart
             in (MachineArray (arrayValueWithElementUpdated elementIndex (const newElement) elementValues), convertedElementCount + laterConvertedElementCount)
           Nothing => unreachable __FILE__ {function = "valueWithProjectedPartReplaced"} {reason = "an array index is checked against the array's length when it is evaluated"}
       _ => unreachable __FILE__ {function = "valueWithProjectedPartReplaced"} {reason = "a tuple index projects a tuple and an array index an array"}

||| The value at a place. A local that holds no value yet is UninitializedPlace
||| at the name that reaches it.
readPlace : MachinePlace -> ConstEvaluationMachine -> Either TypeError MachineValue
readPlace (MkMachinePlace placeRoot placeProjections) machine =
  case placeRoot of
    TemporaryPlaceRoot temporaryValue => Right (projectedValue temporaryValue placeProjections)
    LocalPlaceRoot storageLocation localName nameSpan =>
      case lookup storageLocation machine.valuesByStorageLocation of
        Just storedValue => Right (projectedValue storedValue placeProjections)
        Nothing => Left (UninitializedPlace localName nameSpan)

||| Writes a value to a place. A whole local takes the value even when it holds
||| none yet, while a part of a local that holds no value is UninitializedPlace
||| at the name that reaches it. A write to a temporary is lost with it. Each
||| published element the write converts is a step the runner charges.
writePlace : MachinePlace -> MachineValue -> ConstEvaluationMachine -> Either TypeError ConstEvaluationMachine
writePlace (MkMachinePlace placeRoot placeProjections) newValue machine =
  case placeRoot of
    TemporaryPlaceRoot _ => Right machine
    LocalPlaceRoot storageLocation localName nameSpan =>
      case (placeProjections, lookup storageLocation machine.valuesByStorageLocation) of
        ([], _) => Right ({ valuesByStorageLocation $= insert storageLocation newValue } machine)
        (_, Just storedValue) =>
          let (updatedValue, convertedElementCount) = valueWithProjectedPartReplaced storedValue placeProjections newValue
          in Right ({ valuesByStorageLocation $= insert storageLocation updatedValue, stepsToCharge $= (+ convertedElementCount) } machine)
        (_, Nothing) => Left (UninitializedPlace localName nameSpan)

||| The place of a local: its storage location, with no projection.
localPlace : (nameSpan : SourceSpan) -> ResolvedNameNode -> ConstEvaluationMachine -> MachinePlace
localPlace nameSpan localName machine =
  case lookup localName.nameNodeSymbolId machine.localStorageLocations of
    Just storageLocation => MkMachinePlace (LocalPlaceRoot storageLocation localName.nameNodeText nameSpan) []
    Nothing => unreachable __FILE__ {function = "localPlace"} {reason = "every local or parameter has a location in the running frame"}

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

||| A parameter or a let binding gets a fresh location, even when the same
||| declaration already has a location in a caller's frame.
bindLocal : SymbolId -> Maybe MachineValue -> ConstEvaluationMachine -> ConstEvaluationMachine
bindLocal symbolId initialValue machine =
  let location = machine.nextFreeStorageLocation
      storage : SortedMap Nat MachineValue
      storage = case initialValue of
                  Just value => insert location value machine.valuesByStorageLocation
                  Nothing => machine.valuesByStorageLocation
  in { localStorageLocations $= insert symbolId location
     , valuesByStorageLocation := storage
     , nextFreeStorageLocation := S location
     , scopeStorageLocations $= (location ::)
     } machine

||| Binds the names of a let's pattern to the parts of the value it matches: a
||| name, `mut` or not, gets a new storage location holding its part, and `_`,
||| `()` and a unit constant bind nothing and take no storage. A tuple or an
||| array pattern binds each element pattern, left to right, to its element.
||| Without a value, each name's new location holds no value until an
||| assignment writes one.
bindPatternNames : ResolvedPattern -> (matchedValue : Maybe MachineValue) -> ConstEvaluationMachine -> ConstEvaluationMachine
bindPatternNames (MkAstNode _ _ patternNode) matchedValue machine =
  case patternNode of
    PatternName _ (MkAstNode _ _ binderName) =>
      bindLocal binderName.nameNodeSymbolId matchedValue machine
    PatternWildcard => machine
    -- Pass B accepts a constant pattern in a let only for a constant of type
    -- (), which matches the one value of that type, so the constant is not read.
    PatternPath _ => machine
    PatternLiteral (MkAstNode _ _ LiteralUnit) => machine
    PatternLiteral _ => unreachable __FILE__ {function = "bindPatternNames"} {reason = "pass B rejects a literal let pattern other than () as RefutableBindingPattern"}
    PatternParenthesized _ => unreachable __FILE__ {function = "bindPatternNames"} {reason = "parenthesized patterns should have been removed during the desugaring phase"}
    PatternTuple elementPatterns =>
      case matchedValue of
        Just (MachineTuple elementValues) => bindElementPatterns (forget elementPatterns) (map Just (forget elementValues)) machine
        Just (MachinePublishedAggregate (ConstTuple elementValues)) =>
          bindElementPatterns (forget elementPatterns) (map (Just . machineValueOfConstant) (forget elementValues)) machine
        Just _ => unreachable __FILE__ {function = "bindPatternNames"} {reason = "pass B matches a tuple pattern only with a tuple"}
        Nothing => bindElementPatterns (forget elementPatterns) (replicate (length elementPatterns) Nothing) machine
    PatternArray elementPatterns =>
      case matchedValue of
        Just (MachineArray elementValues) => bindElementPatterns elementPatterns (map Just (arrayValueElementsInOrder elementValues)) machine
        Just (MachinePublishedAggregate (ConstArray elementValues)) =>
          bindElementPatterns elementPatterns (map (Just . machineValueOfConstant) (arrayValueElementsInOrder elementValues)) machine
        Just _ => unreachable __FILE__ {function = "bindPatternNames"} {reason = "pass B matches an array pattern only with an array"}
        Nothing => bindElementPatterns elementPatterns (replicate (length elementPatterns) Nothing) machine
    PatternStruct _ _ => notImplemented __FILE__ {function = "bindPatternNames"} {feature = "struct patterns"}
    PatternEnumTuple _ _ => notImplemented __FILE__ {function = "bindPatternNames"} {feature = "enum tuple patterns"}
  where
    -- Pass B checked that a tuple or an array pattern has one element pattern
    -- per element.
    bindElementPatterns : List ResolvedPattern -> List (Maybe MachineValue) -> ConstEvaluationMachine -> ConstEvaluationMachine
    bindElementPatterns (elementPattern :: laterElementPatterns) (elementValue :: laterElementValues) machineBeforeElement =
      bindElementPatterns laterElementPatterns laterElementValues
        (bindPatternNames (assert_smaller patternNode elementPattern) elementValue machineBeforeElement)
    bindElementPatterns _ _ machineAfterElements = machineAfterElements

||| Binds a let's pattern to its initializer's value, or to no value without an
||| initializer. The let statement's own result is unit.
bindLetPattern : ResolvedPattern -> (initializerValue : Maybe MachineValue) -> ConstEvaluationMachine -> ConstEvaluationMachine
bindLetPattern letPattern initializerValue machine =
  { nextAction := DeliverControlResult (NormalResult MachineUnit) } (bindPatternNames letPattern initializerValue machine)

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

||| The type of the place an assignment target names, from the types pass B
||| recorded: a local's own type, or the element type of the indexed array or
||| tuple.
assignmentTargetPlaceType : TypeTables -> ResolvedAssignmentTarget -> LeafType
assignmentTargetPlaceType typeTables (MkAstNode _ _ targetNode) =
  case targetNode of
    AssignTargetName (MkAstNode _ _ targetName) => recordedLocalType typeTables targetName.nameNodeSymbolId
    AssignTargetIndex indexedObject _ => fst (arrayElementTypeAndLength typeTables indexedObject)
    AssignTargetTupleIndex tupleObject tupleIndexRawText => tupleElementType typeTables tupleObject (tupleElementIndex tupleIndexRawText)
    AssignTargetField _ _ => notImplemented __FILE__ {function = "assignmentTargetPlaceType"} {feature = "assignment to struct fields in constant evaluation"}
    AssignTargetDereference _ => notImplemented __FILE__ {function = "assignmentTargetPlaceType"} {feature = "assignment through references in constant evaluation"}

||| Writes an assignment's value, already evaluated, to its target's place. A
||| compound assignment reads the place only then, so it sees an assignment the
||| value made, as Rust does for primitive types, and applies its operator at
||| the place's type, with any error at the statement. A compound assignment to
||| a local that holds no value yet is UninitializedPlace at the target's name.
assignToPlace : (statementSpan : SourceSpan) -> AssignmentOperator -> (placeType : LeafType) -> (valueType : LeafType) -> MachineValue -> MachinePlace -> ConstEvaluationMachine -> Either TypeError ConstEvaluationMachine
assignToPlace statementSpan assignmentOperator placeType valueType assignedValue targetPlace machine =
  case compoundAssignmentBinaryOperator assignmentOperator of
    Nothing => deliverUnitAfterWrite <$> writePlace targetPlace assignedValue machine
    Just binaryOperator => do
      currentValue <- readPlace targetPlace machine
      resultValue <- applyBinaryOperator statementSpan binaryOperator placeType currentValue valueType assignedValue
      deliverUnitAfterWrite <$> writePlace targetPlace resultValue machine
  where
    deliverUnitAfterWrite : ConstEvaluationMachine -> ConstEvaluationMachine
    deliverUnitAfterWrite machineAfterWrite = { nextAction := DeliverControlResult (NormalResult MachineUnit) } machineAfterWrite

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
    StatementAssignment (MkAssignmentNode assignmentTarget (MkAstNode _ _ assignmentOperator) assignmentValue) =>
      let placeType = assignmentTargetPlaceType typeTables assignmentTarget
          valueType = recordedExpressionType typeTables assignmentValue.astInfo.nodeId
      in { nextAction := EvaluateExpression assignmentValue
         , continuationStack $= (EvaluateAssignmentTarget statementInfo.span assignmentOperator assignmentTarget placeType valueType ::)
         } machine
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

||| A block or function releases only its own bindings. Nested scopes have
||| already released theirs, so returning through many recursive calls never
||| scans the same locations again. Location numbers are never reused.
releaseScopeStorage : (outerBindings : SortedMap SymbolId Nat) -> (outerLocations : List Nat) -> ConstEvaluationMachine -> ConstEvaluationMachine
releaseScopeStorage outerBindings outerLocations machine =
  { localStorageLocations := outerBindings
  , valuesByStorageLocation := foldl (flip delete) machine.valuesByStorageLocation machine.scopeStorageLocations
  , scopeStorageLocations := outerLocations
  } machine

||| Starts a block: a block expression, a branch of an if or a loop's body.
startBlock : TypeTables -> ResolvedBlock -> ConstEvaluationMachine -> ConstEvaluationMachine
startBlock typeTables (MkAstNode _ _ (MkBlockNode _ blockStatements finalExpression)) machine =
  startRemainingBlock typeTables blockStatements finalExpression
    ({ scopeStorageLocations := []
     , continuationStack $= (ReleaseBlockStorage machine.localStorageLocations machine.scopeStorageLocations ::)
     } machine)

||| Arguments are evaluated left to right before entering the callee. A jump
||| from an argument therefore still belongs to the caller.
startCall : TypeTables -> NodeId -> List ResolvedExpr -> ConstEvaluationMachine -> ConstEvaluationMachine
startCall typeTables callNodeId arguments machine =
  case map (.callee) (lookup callNodeId typeTables.calls) of
    Just (FunctionCall symbolId) =>
      case arguments of
        [] => { nextAction := EnterCall symbolId [] } machine
        first :: later =>
          { nextAction := EvaluateExpression first
          , continuationStack $= (CollectCallArguments symbolId [] later ::)
          } machine
    Just (BuiltinCall _ _) => notImplemented __FILE__ {function = "startCall"} {feature = "const builtins"}
    _ => unreachable __FILE__ {function = "startCall"} {reason = "ConstRules accepts only direct function and builtin calls here"}

||| A function's parameters and outermost block share a scope, released
||| together when the body returns. The desugarer ends every body with a
||| return, so a call always ends by one.
enterCall : TypeCheckerState -> SymbolId -> List MachineValue -> ConstEvaluationMachine -> MachineStep
enterCall checkerState symbolId arguments machine =
  case lookup symbolId checkerState.topLevelItems of
    Just (MkAstNode _ _ (ItemFunction declaration)) =>
      if contains symbolId checkerState.checkedBodies
        then let MkAstNode _ _ (MkBlockNode _ statements finalExpression) = declaration.functionBody
                 calleeFrame = { localStorageLocations := empty
                               , scopeStorageLocations := []
                               , continuationStack $= (FinishCall machine.localStorageLocations machine.scopeStorageLocations ::)
                               } machine
                 machineWithParameters = foldl bindParameter calleeFrame (zip declaration.functionParameters arguments)
             in MachineContinues (startRemainingBlock checkerState.typeTables statements finalExpression machineWithParameters)
        else MachineBlocked symbolId
    Nothing => notImplemented __FILE__ {function = "enterCall"} {feature = "const prelude operations"}
    _ => unreachable __FILE__ {function = "enterCall"} {reason = "a direct function call names a function"}
  where
    bindParameter : ConstEvaluationMachine -> (ResolvedFunctionParameter, MachineValue) -> ConstEvaluationMachine
    bindParameter frame (MkAstNode _ _ parameter, argument) =
      case parameter of
        NormalParameter _ _ (MkAstNode _ _ name) _ =>
          case map (.symbolKind) (lookup name.nameNodeSymbolId checkerState.typeTables.symbols) of
            Just SymbolFunctionParameter => bindLocal name.nameNodeSymbolId (Just argument) frame
            Just SymbolConstant => frame  -- an irrefutable unit pattern
            _ => unreachable __FILE__ {function = "enterCall"} {reason = "a parameter binds a name or matches a unit constant"}
        ReceiverParameter _ _ => notImplemented __FILE__ {function = "enterCall"} {feature = "method receivers"}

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

||| Starts the place of an array element `a[i]`: the array's place first, then
||| the index, which is checked against the array's length when it arrives. An
||| index past the end is IndexOutOfBounds at the whole `a[i]`, as rustc reports
||| it.
startArrayElementPlace : TypeTables -> (indexingSpan : SourceSpan) -> (indexedObject : ResolvedExpr) -> (index : ResolvedExpr) -> ConstEvaluationMachine -> ConstEvaluationMachine
startArrayElementPlace typeTables indexingSpan indexedObject index machine =
  case recordedExpressionType typeTables index.astInfo.nodeId of
    LeafRangeType _ _ => notImplemented __FILE__ {function = "startArrayElementPlace"} {feature = "slicing in constant evaluation"}
    _ =>
      let (_, arrayLength) = arrayElementTypeAndLength typeTables indexedObject
      in { nextAction := EvaluatePlace indexedObject
         , continuationStack $= (EvaluateIndexOfPlace indexingSpan arrayLength index ::)
         } machine

||| Starts the place of a tuple element `t.k`: the tuple's place, then the element.
startTupleElementPlace : TypeTables -> (tupleObject : ResolvedExpr) -> (tupleIndexRawText : String) -> ConstEvaluationMachine -> ConstEvaluationMachine
startTupleElementPlace typeTables tupleObject tupleIndexRawText machine =
  case recordedExpressionType typeTables tupleObject.astInfo.nodeId of
    LeafReferenceType _ _ => notImplemented __FILE__ {function = "startTupleElementPlace"} {feature = "tuple fields through references in constant evaluation"}
    _ =>
      { nextAction := EvaluatePlace tupleObject
      , continuationStack $= (ProjectTupleElementOfPlace (tupleElementIndex tupleIndexRawText) ::)
      } machine

||| Starts evaluating an expression as a place. A local is a place of its own;
||| an index or a tuple index is its object's place followed by the element.
||| Any other expression's value is held in a temporary, which is its place.
startEvaluatingPlace : TypeTables -> ResolvedExpr -> ConstEvaluationMachine -> ConstEvaluationMachine
startEvaluatingPlace typeTables placeExpression@(MkAstNode expressionInfo _ expressionNode) machine =
  case expressionNode of
    ExprName (MkAstNode _ _ name) =>
      case map (.symbolKind) (lookup name.nameNodeSymbolId typeTables.symbols) of
        Just SymbolConstant => { nextAction := ReadConstant name.nameNodeSymbolId, continuationStack $= (MakeTemporaryPlace ::) } machine
        _ => { nextAction := DeliverPlace (localPlace expressionInfo.span name machine) } machine
    ExprIndex indexedObject index => startArrayElementPlace typeTables expressionInfo.span indexedObject index machine
    ExprTupleIndex tupleObject tupleIndexRawText => startTupleElementPlace typeTables tupleObject tupleIndexRawText machine
    ExprField _ _ => notImplemented __FILE__ {function = "startEvaluatingPlace"} {feature = "struct fields in constant evaluation"}
    ExprUnary (MkAstNode _ _ UnaryDereference) _ => notImplemented __FILE__ {function = "startEvaluatingPlace"} {feature = "dereferences in constant evaluation"}
    _ => { nextAction := EvaluateExpression placeExpression, continuationStack $= (MakeTemporaryPlace ::) } machine

||| Starts an expression. An operator or a cast evaluates its operands first,
||| left to right, and is applied by the continuation it pushes. A `loop` or a
||| `while` waits below its body for the body to finish, and takes the `break`
||| or `continue` its body produces. A tuple or an array evaluates its elements
||| left to right, and a repeat expression its element once. An index or a tuple
||| index is read from its place, once the place is evaluated.
startEvaluatingExpression : TypeTables -> ResolvedExpr -> ConstEvaluationMachine -> Either TypeError ConstEvaluationMachine
startEvaluatingExpression typeTables expression@(MkAstNode expressionInfo _ expressionNode) machine =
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
    ExprName (MkAstNode _ _ name) =>
      case map (.symbolKind) (lookup name.nameNodeSymbolId typeTables.symbols) of
        Just SymbolConstant => Right ({ nextAction := ReadConstant name.nameNodeSymbolId } machine)
        Just SymbolFunction => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "function values in constant evaluation"}
        _ => readPlace (localPlace expressionInfo.span name machine) machine >>= deliverValue
    ExprPath _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "paths in constant evaluation"}
    ExprBuiltin _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "pass B accepts a builtin only as a callee"}
    ExprSelf _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "self in constant evaluation"}
    ExprParenthesized _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "parenthesized expressions should have been removed during the desugaring phase"}
    ExprTuple (firstElement ::: laterElements) =>
      Right ({ nextAction := EvaluateExpression firstElement, continuationStack $= (CollectTupleElements [] laterElements ::) } machine)
    ExprArray [] => deliverValue (MachineArray (arrayValueOfElements []))
    ExprArray (firstElement :: laterElements) =>
      Right ({ nextAction := EvaluateExpression firstElement, continuationStack $= (CollectArrayElements [] laterElements ::) } machine)
    -- The repeat count is a constant that pass B evaluated into the recorded
    -- array type. The element is evaluated even when the count is 0, as in Rust.
    ExprRepeatedArray repeatedElement _ =>
      case recordedExpressionType typeTables expressionInfo.nodeId of
        LeafArrayType _ arrayLength =>
          Right ({ nextAction := EvaluateExpression repeatedElement, continuationStack $= (RepeatArrayElement arrayLength ::) } machine)
        _ => unreachable __FILE__ {function = "startEvaluatingExpression"} {reason = "pass B gives a repeat expression an array type"}
    ExprStructLiteral _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "struct literals in constant evaluation"}
    ExprCall _ arguments => Right (startCall typeTables expressionInfo.nodeId arguments machine)
    ExprMethodCall _ _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "method calls in constant evaluation"}
    ExprField _ _ => notImplemented __FILE__ {function = "startEvaluatingExpression"} {feature = "field access in constant evaluation"}
    ExprTupleIndex _ _ => Right (startEvaluatingPlace typeTables expression ({ continuationStack $= (ReadPlace ::) } machine))
    ExprIndex _ _ => Right (startEvaluatingPlace typeTables expression ({ continuationStack $= (ReadPlace ::) } machine))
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
    ExprReturn Nothing => Right ({ nextAction := DeliverControlResult (ReturnResult MachineUnit) } machine)
    ExprReturn (Just value) => Right ({ nextAction := EvaluateExpression value, continuationStack $= (ReturnWithValue ::) } machine)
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
    ReleaseBlockStorage bindings locations => Right (releaseScopeStorage bindings locations machine)
    CollectCallArguments symbolId earlierValuesLastFirst remainingArguments =>
      case remainingArguments of
        nextArgument :: laterArguments =>
          Right ({ nextAction := EvaluateExpression nextArgument
                 , continuationStack $= (CollectCallArguments symbolId (producedValue :: earlierValuesLastFirst) laterArguments ::)
                 } machine)
        [] => Right ({ nextAction := EnterCall symbolId (reverse (producedValue :: earlierValuesLastFirst)) } machine)
    FinishCall _ _ => unreachable __FILE__ {function = "resumeContinuationWithValue"} {reason = "the desugarer ends every function body with a return, so a call ends by a return, never with its body's value"}
    ReturnWithValue => Right ({ nextAction := DeliverControlResult (ReturnResult producedValue) } machine)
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
    CollectTupleElements earlierValuesLastFirst remainingElements =>
      case remainingElements of
        nextElement :: laterElements =>
          Right ({ nextAction := EvaluateExpression nextElement
                 , continuationStack $= (CollectTupleElements (producedValue :: earlierValuesLastFirst) laterElements ::)
                 } machine)
        [] => Right (deliverValue (MachineTuple (reverse (producedValue ::: earlierValuesLastFirst))))
    CollectArrayElements earlierValuesLastFirst remainingElements =>
      case remainingElements of
        nextElement :: laterElements =>
          Right ({ nextAction := EvaluateExpression nextElement
                 , continuationStack $= (CollectArrayElements (producedValue :: earlierValuesLastFirst) laterElements ::)
                 } machine)
        [] => Right (deliverValue (MachineArray (arrayValueOfElements (reverse (producedValue :: earlierValuesLastFirst)))))
    RepeatArrayElement arrayLength => Right (deliverValue (MachineArray (repeatedArrayValue arrayLength producedValue)))
    MakeTemporaryPlace => Right ({ nextAction := DeliverPlace (MkMachinePlace (TemporaryPlaceRoot producedValue) []) } machine)
    -- An index selects an element when it is less than the array's length; its
    -- type is usize, so it is never negative.
    ProjectArrayElementOfPlace indexingSpan arrayLength arrayPlace =>
      let indexValue = integerOfMachineValue producedValue
      in if indexValue >= natToInteger arrayLength
           then Left (IndexOutOfBounds indexValue arrayLength indexingSpan)
           else Right ({ nextAction := DeliverPlace ({ placeProjections $= (++ [ArrayElementProjection (integerToNat indexValue)]) } arrayPlace) } machine)
    -- The value is evaluated, so the target's place is evaluated next, and the
    -- value is assigned to it.
    EvaluateAssignmentTarget statementSpan assignmentOperator (MkAstNode targetInfo _ targetNode) placeType valueType =>
      let machineAwaitingTargetPlace : ConstEvaluationMachine
          machineAwaitingTargetPlace = { continuationStack $= (AssignToPlace statementSpan assignmentOperator placeType valueType producedValue ::) } machine
      in case targetNode of
           AssignTargetName (MkAstNode targetNameInfo _ targetName) =>
             assignToPlace statementSpan assignmentOperator placeType valueType producedValue (localPlace targetNameInfo.span targetName machine) machine
           AssignTargetIndex indexedObject index => Right (startArrayElementPlace typeTables targetInfo.span indexedObject index machineAwaitingTargetPlace)
           AssignTargetTupleIndex tupleObject tupleIndexRawText => Right (startTupleElementPlace typeTables tupleObject tupleIndexRawText machineAwaitingTargetPlace)
           AssignTargetField _ _ => notImplemented __FILE__ {function = "resumeContinuationWithValue"} {feature = "assignment to struct fields in constant evaluation"}
           AssignTargetDereference _ => notImplemented __FILE__ {function = "resumeContinuationWithValue"} {feature = "assignment through references in constant evaluation"}
    ProjectTupleElementOfPlace _ => unreachable __FILE__ {function = "resumeContinuationWithValue"} {reason = "a continuation that awaits a place never takes a value"}
    EvaluateIndexOfPlace _ _ _ => unreachable __FILE__ {function = "resumeContinuationWithValue"} {reason = "a continuation that awaits a place never takes a value"}
    ReadPlace => unreachable __FILE__ {function = "resumeContinuationWithValue"} {reason = "a continuation that awaits a place never takes a value"}
    AssignToPlace _ _ _ _ _ => unreachable __FILE__ {function = "resumeContinuationWithValue"} {reason = "a continuation that awaits a place never takes a value"}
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

||| Hands a `break`, `continue` or `return` to a continuation, already popped from the
||| machine's stack. The innermost loop takes it: a `break` ends the loop with
||| the break's value, and a `continue` starts the loop's next iteration, after
||| a while's condition. A block the jump leaves releases its storage and lets
||| the jump pass. A return passes loops and stops at the innermost call.
resumeContinuationWithJump : TypeTables -> Continuation -> (jump : ControlResult) -> ConstEvaluationMachine -> ConstEvaluationMachine
resumeContinuationWithJump typeTables continuation jump machine =
  case (continuation, jump) of
    (ReleaseBlockStorage bindings locations, _) => releaseScopeStorage bindings locations machine
    (FinishCall bindings locations, ReturnResult value) =>
      { nextAction := DeliverControlResult (NormalResult value) } (releaseScopeStorage bindings locations machine)
    (FinishCall _ _, _) => unreachable __FILE__ {function = "resumeContinuationWithJump"} {reason = "a break or continue cannot leave a function body"}
    (RepeatLoopBody _, BreakResult breakValue) => { nextAction := DeliverControlResult (NormalResult breakValue) } machine
    (RepeatLoopBody loopBody, ContinueResult) => startLoopIteration typeTables loopBody machine
    (RepeatWhileBody _ _, BreakResult breakValue) => { nextAction := DeliverControlResult (NormalResult breakValue) } machine
    (RepeatWhileBody whileCondition whileBody, ContinueResult) => startWhileCondition whileCondition whileBody machine
    _ => machine

||| Carries out a continuation, already popped from the machine's stack, with the
||| place its expression named: the place of an element of it, the index of an
||| array element, the value read from it, or an assignment to it.
resumeContinuationWithPlace : Continuation -> MachinePlace -> ConstEvaluationMachine -> Either TypeError ConstEvaluationMachine
resumeContinuationWithPlace continuation place machine =
  case continuation of
    ProjectTupleElementOfPlace elementIndex =>
      Right ({ nextAction := DeliverPlace ({ placeProjections $= (++ [TupleElementProjection elementIndex]) } place) } machine)
    EvaluateIndexOfPlace indexingSpan arrayLength index =>
      Right ({ nextAction := EvaluateExpression index, continuationStack $= (ProjectArrayElementOfPlace indexingSpan arrayLength place ::) } machine)
    ReadPlace => do
      placeValue <- readPlace place machine
      Right ({ nextAction := DeliverControlResult (NormalResult placeValue) } machine)
    AssignToPlace statementSpan assignmentOperator placeType valueType assignedValue =>
      assignToPlace statementSpan assignmentOperator placeType valueType assignedValue place machine
    _ => unreachable __FILE__ {function = "resumeContinuationWithPlace"} {reason = "a place is evaluated only for a continuation that awaits it"}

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
stepConstEvaluationMachine : TypeCheckerState -> ConstEvaluationMachine -> Either TypeError MachineStep
stepConstEvaluationMachine checkerState machine =
  case machine.nextAction of
    EvaluateExpression expression@(MkAstNode expressionInfo _ _) =>
      let machineAwaitingCoercions =
            case lookup expressionInfo.nodeId typeTables.coercions of
              Just recordedCoercions => { continuationStack $= (ApplyCoercions recordedCoercions ::) } machine
              Nothing => machine
      in MachineContinues <$> startEvaluatingExpression typeTables expression machineAwaitingCoercions
    EvaluatePlace placeExpression => Right (MachineContinues (startEvaluatingPlace typeTables placeExpression machine))
    ReadConstant symbolId =>
      case lookup symbolId typeTables.constValues of
        Nothing => Right (MachineBlocked symbolId)
        Just constant => Right (MachineContinues ({ nextAction := DeliverControlResult (NormalResult (machineValueOfConstant constant)) } machine))
    EnterCall symbolId arguments => Right (enterCall checkerState symbolId arguments machine)
    DeliverControlResult controlResult => deliverControlResult typeTables controlResult machine
    DeliverPlace place =>
      case machine.continuationStack of
        continuation :: outerContinuations =>
          MachineContinues <$> resumeContinuationWithPlace continuation place ({ continuationStack := outerContinuations } machine)
        [] => unreachable __FILE__ {function = "stepConstEvaluationMachine"} {reason = "a place is evaluated only for a continuation that awaits it"}
  where
    typeTables : TypeTables
    typeTables = checkerState.typeTables

--------------------------------------------------------------------------------
-- The runner
--------------------------------------------------------------------------------

||| The number of steps one top-level evaluation may take, nested calls included.
constEvaluationStepBudget : Nat
constEvaluationStepBudget = 1000000

||| Makes one transition per step until the machine finishes, an operation
||| fails, or the fuel runs out, which is ConstEvaluationLimitExceeded at the
||| evaluated expression. The steps a transition recorded in `stepsToCharge`,
||| for work beyond its own step, take fuel one by one before the next
||| transition. A finished machine gives its value and the fuel left.
runConstEvaluationMachine : TypeCheckerState -> (evaluatedExpressionSpan : SourceSpan) -> (fuel : Nat) -> ConstEvaluationMachine -> Either CheckFailure (MachineValue, Nat)
runConstEvaluationMachine checkerState evaluatedExpressionSpan Z _ = Left (Failed (ConstEvaluationLimitExceeded evaluatedExpressionSpan))
runConstEvaluationMachine checkerState evaluatedExpressionSpan (S fuel) machine =
  case machine.stepsToCharge of
    S remainingStepsToCharge => runConstEvaluationMachine checkerState evaluatedExpressionSpan fuel ({ stepsToCharge := remainingStepsToCharge } machine)
    Z =>
      case stepConstEvaluationMachine checkerState machine of
        Left typeError => Left (Failed typeError)
        Right (MachineBlocked symbolId) => evalStateT checkerState (blocked symbolId)
        Right (MachineFinished finalValue) => Right (finalValue, fuel)
        Right (MachineContinues nextMachine) => runConstEvaluationMachine checkerState evaluatedExpressionSpan fuel nextMachine

||| Takes one step from the fuel for each value inside a published tuple or
||| array, at any depth, an array's fill once, as converting them would take;
||| the step of the tuple or array itself is already taken. Running out is
||| ConstEvaluationLimitExceeded at the evaluated expression.
chargeStepsForPublishedElements : (evaluatedExpressionSpan : SourceSpan) -> ConstValue -> StateT Nat (Either TypeError) ()
chargeStepsForPublishedElements evaluatedExpressionSpan publishedValue =
  case publishedValue of
    ConstTuple elementValues => traverse_ chargeStepsForElement elementValues
    ConstArray elementValues => ignore (traverseArrayValueStoredElements chargeStepsForElement elementValues)
    _ => pure ()
  where
    chargeStepsForElement : ConstValue -> StateT Nat (Either TypeError) ()
    chargeStepsForElement elementValue = do
      fuel <- get
      case fuel of
        Z => lift (Left (ConstEvaluationLimitExceeded evaluatedExpressionSpan))
        S remainingFuel => put remainingFuel
      chargeStepsForPublishedElements evaluatedExpressionSpan (assert_smaller publishedValue elementValue)

||| The published form of a machine value, converted with the fuel the
||| evaluation left: converting a value takes one step, and an aggregate's
||| elements are converted one by one, an array's fill once whatever its
||| length. An element that several aggregates share, as `x` in `[x, x]`, is
||| converted once for each, so the fuel bounds the size of every published
||| value, though the machine built it in a few steps. A part still held as
||| published takes the same steps and is published as it is, shared with
||| the constant it was read from. Running out is ConstEvaluationLimitExceeded
||| at the evaluated expression.
constValueOfMachineValue : (evaluatedExpressionSpan : SourceSpan) -> MachineValue -> StateT Nat (Either TypeError) ConstValue
constValueOfMachineValue evaluatedExpressionSpan machineValue = do
  fuel <- get
  case fuel of
    Z => lift (Left (ConstEvaluationLimitExceeded evaluatedExpressionSpan))
    S remainingFuel => put remainingFuel
  case machineValue of
    MachineInteger integerValue => pure (ConstInteger integerValue)
    MachineFloat floatValue => pure (ConstFloat floatValue)
    MachineBool booleanValue => pure (ConstBool booleanValue)
    MachineUnit => pure ConstUnit
    MachineTuple elementValues =>
      ConstTuple <$> traverse (\elementValue => constValueOfMachineValue evaluatedExpressionSpan (assert_smaller machineValue elementValue)) elementValues
    MachineArray elementValues =>
      ConstArray <$> traverseArrayValueStoredElements (\elementValue => constValueOfMachineValue evaluatedExpressionSpan (assert_smaller machineValue elementValue)) elementValues
    MachinePublishedAggregate publishedValue => do
      chargeStepsForPublishedElements evaluatedExpressionSpan publishedValue
      pure publishedValue

||| Evaluates a checked expression that ConstRules found const-eligible, with
||| fresh local storage and one step budget, following the types and coercions
||| pass B recorded. A missing constant value or unchecked callee blocks only
||| when reached. Publishing the result takes steps from the same budget.
export
evaluateConstantExpression : TypeCheckerState -> ResolvedExpr -> Either CheckFailure ConstValue
evaluateConstantExpression checkerState expression = do
  let initialMachine = MkConstEvaluationMachine empty empty 0 [] 0 (EvaluateExpression expression) []
  (finalValue, fuelLeft) <- runConstEvaluationMachine checkerState expression.astInfo.span constEvaluationStepBudget initialMachine
  mapFst Failed (evalStateT fuelLeft (constValueOfMachineValue expression.astInfo.span finalValue))
