module Compiler.Frontend.TypeChecker.Phases.ConstEval.Operations

import Compiler.Helper
import Data.Bits

import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.PreludeSignatures
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token
import Compiler.Frontend.TypeChecker.Phases.ConstEval.Values
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Constant evaluation: operators, casts, const operations and coercions
--------------------------------------------------------------------------------
-- What each operation does to values already evaluated and read. Nothing here
-- reads the machine's storage.
--------------------------------------------------------------------------------

||| An integer operation's result, or ArithmeticOverflow at the operation when it
||| does not fit the operands' type.
integerResultInRange : (operationSpan : SourceSpan) -> (operandType : TypPrimName) -> Integer -> Either TypeError MachineValue
integerResultInRange operationSpan operandType resultValue =
  case integerBounds operandType of
    Nothing => unreachable __FILE__ {function = "integerResultInRange"} {reason = "pass B applies arithmetic only to integers, floats and angles"}
    Just (typeMinimum, typeMaximum) =>
      if resultValue >= typeMinimum && resultValue <= typeMaximum
        then Right (MachineInteger operandType resultValue)
        else Left (ArithmeticOverflow (LeafPrimitiveType operandType) operationSpan)

||| `!` negates a `bool`, flips a `bit` and complements an integer at its width.
||| `-` on a signed integer is ArithmeticOverflow for the type's minimum. On a
||| float it flips the sign, which is exact for an `f32` too, and makes `-0.0` from
||| `0.0`. On an angle it is exact, and `-2 pi`, the same angle as `2 pi`, stays as
||| it is.
export
applyUnaryOperator : (operationSpan : SourceSpan) -> UnaryOperator -> MachineValue -> Either TypeError MachineValue
applyUnaryOperator operationSpan unaryOperator operandValue =
  case (unaryOperator, operandValue) of
    (UnaryLogicalNot, MachineBool booleanValue) => Right (MachineBool (not booleanValue))
    (UnaryLogicalNot, MachineInteger TypPrimBit bitValue) => Right (MachineInteger TypPrimBit (1 - bitValue))
    (UnaryLogicalNot, MachineInteger integerType integerValue) => Right (MachineInteger integerType (truncateToIntegerType integerType (complement integerValue)))
    (UnaryNegate, MachineInteger integerType integerValue) => integerResultInRange operationSpan integerType (negate integerValue)
    (UnaryNegate, MachineFloat floatType floatValue) => Right (MachineFloat floatType (negate floatValue))
    (UnaryNegate, MachineAngle angleType (numerator, denominator)) =>
      Right (MachineAngle angleType (angleFromFractionOfPi angleType (negate numerator) denominator))
    _ => unreachable __FILE__ {function = "applyUnaryOperator"} {reason = "pass B applies ! only to a bool, a bit or an integer, and - only to an integer, a float or an angle, and an operand is read through its reference before the operator applies"}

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

||| The binary operators on two integers, or on two `bit`s, which take only `&`,
||| `|`, `^` and the comparisons. A result that does not fit the operand type, a
||| division by zero and a shift by the type's width or more are errors at the
||| operation, as in Rust; the shift count may have an integer type of its own.
applyIntegerOperator : (operationSpan : SourceSpan) -> BinaryOperator -> (operandType : TypPrimName) -> (leftValue : Integer) -> (rightValue : Integer) -> Either TypeError MachineValue
applyIntegerOperator operationSpan binaryOperator operandType leftValue rightValue =
  case binaryOperator of
    BinaryAdd => integerResultInRange operationSpan operandType (leftValue + rightValue)
    BinarySubtract => integerResultInRange operationSpan operandType (leftValue - rightValue)
    BinaryMultiply => integerResultInRange operationSpan operandType (leftValue * rightValue)
    BinaryDivide =>
      if rightValue == 0
        then Left (DivisionByZeroInConstant operationSpan)
        else integerResultInRange operationSpan operandType quotientTowardZero
    -- The remainder has the dividend's sign, and overflows when the quotient does,
    -- as in `i8::MIN % -1`.
    BinaryRemainder =>
      if rightValue == 0
        then Left (DivisionByZeroInConstant operationSpan)
        else do
          _ <- integerResultInRange operationSpan operandType quotientTowardZero
          Right (MachineInteger operandType (leftValue - quotientTowardZero * rightValue))
    BinaryBitAnd => Right (MachineInteger operandType (leftValue .&. rightValue))
    BinaryBitOr => Right (MachineInteger operandType (leftValue .|. rightValue))
    BinaryBitXor => Right (MachineInteger operandType (leftValue `xor` rightValue))
    BinaryShiftLeft =>
      if shiftCountIsInRange
        then Right (MachineInteger operandType (truncateToIntegerType operandType (leftValue `shiftL` cast rightValue)))
        else Left (ArithmeticOverflow (LeafPrimitiveType operandType) operationSpan)
    BinaryShiftRight =>
      if shiftCountIsInRange
        then Right (MachineInteger operandType (leftValue `shiftR` cast rightValue))
        else Left (ArithmeticOverflow (LeafPrimitiveType operandType) operationSpan)
    BinaryEqual => Right (MachineBool (leftValue == rightValue))
    BinaryNotEqual => Right (MachineBool (leftValue /= rightValue))
    BinaryGreater => Right (MachineBool (leftValue > rightValue))
    BinaryGreaterEqual => Right (MachineBool (leftValue >= rightValue))
    BinaryLess => Right (MachineBool (leftValue < rightValue))
    BinaryLessEqual => Right (MachineBool (leftValue <= rightValue))
    _ => unreachable __FILE__ {function = "applyIntegerOperator"} {reason = "&& and || are applied when their left operand's value arrives"}
  where
    quotientTowardZero : Integer
    quotientTowardZero =
      let magnitude = abs leftValue `div` abs rightValue
      in if (leftValue < 0) /= (rightValue < 0) then negate magnitude else magnitude

    shiftCountIsInRange : Bool
    shiftCountIsInRange =
      case integerBitWidth operandType of
        Just bitWidth => rightValue >= 0 && rightValue < natToInteger bitWidth
        Nothing => unreachable __FILE__ {function = "applyIntegerOperator"} {reason = "pass B shifts only integers"}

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
    roundedToOperandType resultValue = MachineFloat operandType (if operandType == TypPrimF32 then roundDoubleToFloat32 resultValue else resultValue)

||| `+`, `-` and the comparisons on two angles of one type. A sum or a difference
||| is exact, modulo 4 pi, unless its denominator exceeds 2^62: then it is
||| rounded to the nearest step of the type. A comparison orders the angles as
||| they are held, in [-2 pi, 2 pi).
applyAngleOperator : BinaryOperator -> (angleType : TypPrimName) -> (leftAngle : (Integer, Integer)) -> (rightAngle : (Integer, Integer)) -> MachineValue
applyAngleOperator binaryOperator angleType (leftNumerator, leftDenominator) (rightNumerator, rightDenominator) =
  let leftScaledNumerator = leftNumerator * rightDenominator
      rightScaledNumerator = rightNumerator * leftDenominator
      commonDenominator = leftDenominator * rightDenominator
  in case binaryOperator of
       BinaryAdd => MachineAngle angleType (angleFromFractionOfPi angleType (leftScaledNumerator + rightScaledNumerator) commonDenominator)
       BinarySubtract => MachineAngle angleType (angleFromFractionOfPi angleType (leftScaledNumerator - rightScaledNumerator) commonDenominator)
       BinaryEqual => MachineBool (leftScaledNumerator == rightScaledNumerator)
       BinaryNotEqual => MachineBool (leftScaledNumerator /= rightScaledNumerator)
       BinaryGreater => MachineBool (leftScaledNumerator > rightScaledNumerator)
       BinaryGreaterEqual => MachineBool (leftScaledNumerator >= rightScaledNumerator)
       BinaryLess => MachineBool (leftScaledNumerator < rightScaledNumerator)
       BinaryLessEqual => MachineBool (leftScaledNumerator <= rightScaledNumerator)
       _ => unreachable __FILE__ {function = "applyAngleOperator"} {reason = "pass B applies only +, - and comparisons to two angles"}

||| A binary operator other than `&&` and `||` on its two operands' values. Only an
||| integer operation can fail.
export
applyBinaryOperator : (operationSpan : SourceSpan) -> BinaryOperator -> (leftValue : MachineValue) -> (rightValue : MachineValue) -> Either TypeError MachineValue
applyBinaryOperator operationSpan binaryOperator leftValue rightValue =
  case (leftValue, rightValue) of
    (MachineBool leftBoolean, MachineBool rightBoolean) => Right (applyBoolOperator binaryOperator leftBoolean rightBoolean)
    (MachineInteger leftType leftInteger, MachineInteger _ rightInteger) => applyIntegerOperator operationSpan binaryOperator leftType leftInteger rightInteger
    (MachineFloat floatType leftFloat, MachineFloat _ rightFloat) => Right (applyFloatOperator binaryOperator floatType leftFloat rightFloat)
    (MachineAngle angleType leftAngle, MachineAngle _ rightAngle) => Right (applyAngleOperator binaryOperator angleType leftAngle rightAngle)
    _ => unreachable __FILE__ {function = "applyBinaryOperator"} {reason = "pass B applies binary operators other than shifts only to two primitives of one type, and an operand is read through its reference before the operator applies"}

||| An integer cast to a type other than its own: to an integer type, truncated
||| or extended by `truncateToIntegerType`; to `f64`, through the backend's conversion,
||| which rounds to the nearest `f64`, ties to even; and to `f32` or an angle type,
||| where the integer is a number of radians, rounded once from the integer
||| itself, since rounding through `f64` first is wrong in rare cases.
castIntegerValue : (targetType : TypPrimName) -> Integer -> MachineValue
castIntegerValue targetType integerValue =
  case targetType of
    TypPrimF64 => MachineFloat targetType (cast integerValue)
    TypPrimF32 => MachineFloat targetType (roundFractionToFloat32 integerValue 1)
    TypPrimAngle32 => MachineAngle targetType (roundRadiansToAngle targetType integerValue 1)
    TypPrimAngle64 => MachineAngle targetType (roundRadiansToAngle targetType integerValue 1)
    _ => MachineInteger targetType (truncateToIntegerType targetType integerValue)

||| A float cast to a type other than its own: an `f32` widens to `f64`
||| exactly, an `f64` narrows to `f32` rounded once, and a cast to an integer
||| type truncates toward zero, saturates at the type's bounds and makes NaN 0,
||| through `castFloatToInteger`. A cast to an angle type reads the float as
||| radians. NaN and the infinities are no angle, so casting one is
||| NotAConstantExpression at the cast.
castFloatValue : (castSpan : SourceSpan) -> (targetType : TypPrimName) -> Double -> Either TypeError MachineValue
castFloatValue castSpan targetType floatValue =
  case targetType of
    TypPrimF64 => Right (MachineFloat targetType floatValue)
    TypPrimF32 => Right (MachineFloat targetType (roundDoubleToFloat32 floatValue))
    TypPrimAngle32 => castToAngle
    TypPrimAngle64 => castToAngle
    _ => Right (MachineInteger targetType (castFloatToInteger targetType floatValue))
  where
    castToAngle : Either TypeError MachineValue
    castToAngle =
      case roundDoubleToAngle targetType floatValue of
        Just angle => Right (MachineAngle targetType angle)
        Nothing => Left (NotAConstantExpression castSpan)

||| `e as T` under the cast rules of pass B: a value cast to its own type is
||| unchanged. A `bool` casts to 0 or 1, and a `bit`, which is already 0 or 1,
||| keeps its value; pass B casts both only to integer types. Integers and
||| floats cast to integers, floats and angles as `castIntegerValue` and
||| `castFloatValue` say.
export
applyCast : (castSpan : SourceSpan) -> (targetType : LeafType) -> MachineValue -> Either TypeError MachineValue
applyCast castSpan targetType sourceValue =
  case (sourceValue, targetType) of
    (MachineBool booleanValue, LeafPrimitiveType targetPrimitive) =>
      Right (if targetPrimitive == TypPrimBool then sourceValue else MachineInteger targetPrimitive (if booleanValue then 1 else 0))
    (MachineInteger TypPrimBit bitValue, LeafPrimitiveType targetPrimitive) => Right (MachineInteger targetPrimitive bitValue)
    (MachineInteger integerType integerValue, LeafPrimitiveType targetPrimitive) =>
      if integerType == targetPrimitive then Right sourceValue else Right (castIntegerValue targetPrimitive integerValue)
    (MachineFloat floatType floatValue, LeafPrimitiveType targetPrimitive) =>
      if floatType == targetPrimitive then Right sourceValue else castFloatValue castSpan targetPrimitive floatValue
    _ => Right sourceValue                                                         -- pass B casts any other value only to its own type

||| `abs`, `floor`, `ceil` or `round` of its argument's value. The magnitude of a
||| signed minimum does not fit its type, which is ArithmeticOverflow at the call,
||| as in Rust.
export
applyOneArgumentOperation : (callSpan : SourceSpan) -> ConstOperation -> MachineValue -> Either TypeError MachineValue
applyOneArgumentOperation callSpan constOperation argumentValue =
  case (constOperation, argumentValue) of
    (ConstOperationAbs, MachineInteger _ integerValue) =>
      if integerValue < 0 then applyUnaryOperator callSpan UnaryNegate argumentValue else Right argumentValue
    (ConstOperationAbs, MachineFloat floatType floatValue) => Right (MachineFloat floatType (floatAbsoluteValue floatValue))
    (ConstOperationFloor, MachineFloat floatType floatValue) => Right (MachineFloat floatType (floor floatValue))
    (ConstOperationCeil, MachineFloat floatType floatValue) => Right (MachineFloat floatType (ceiling floatValue))
    (ConstOperationRound, MachineFloat floatType floatValue) => Right (MachineFloat floatType (roundHalfAwayFromZero floatValue))
    _ => unreachable __FILE__ {function = "applyOneArgumentOperation"} {reason = "abs takes one signed integer or float, floor, ceil and round take one float, and no other operation takes one argument's value"}

||| `min` or `max` of two values of one type, or the angle `turns(n, d)`, whose
||| type is the call's. A denominator of `turns` that is out of range is reported
||| at the second argument.
export
applyTwoArgumentOperation : (secondArgumentSpan : SourceSpan) -> ConstOperation -> (callType : LeafType) -> (firstValue : MachineValue) -> (secondValue : MachineValue) -> Either TypeError MachineValue
applyTwoArgumentOperation secondArgumentSpan constOperation callType firstValue secondValue =
  case (constOperation, firstValue, secondValue) of
    (ConstOperationMin, MachineInteger integerType firstInteger, MachineInteger _ secondInteger) => Right (MachineInteger integerType (min firstInteger secondInteger))
    (ConstOperationMin, MachineFloat floatType firstFloat, MachineFloat _ secondFloat) => Right (MachineFloat floatType (floatMinimum firstFloat secondFloat))
    (ConstOperationMax, MachineInteger integerType firstInteger, MachineInteger _ secondInteger) => Right (MachineInteger integerType (max firstInteger secondInteger))
    (ConstOperationMax, MachineFloat floatType firstFloat, MachineFloat _ secondFloat) => Right (MachineFloat floatType (floatMaximum firstFloat secondFloat))
    (ConstOperationTurns, MachineInteger _ numerator, MachineInteger _ denominator) =>
      case callType of
        LeafPrimitiveType angleType => MachineAngle angleType <$> angleOfTurns angleType numerator denominator secondArgumentSpan
        _ => unreachable __FILE__ {function = "applyTwoArgumentOperation"} {reason = "pass B gives turns the type angle32 or angle64"}
    _ => unreachable __FILE__ {function = "applyTwoArgumentOperation"} {reason = "min and max take two integers or two floats, turns takes two integers, and no other operation takes two arguments"}

||| `BitToBool` turns a `bit` condition into the `bool` `b == 1`. `ArrayToSlice n`
||| turns a reference to an array of length n into a slice reference covering
||| all of it, and `MutableToSharedReference` makes a mutable reference shared.
||| Both keep the reference's storage, so the coerced reference reaches the same
||| place.
export
applyCoercion : MachineValue -> Coercion -> MachineValue
applyCoercion coercedValue coercion =
  case coercion of
    BitToBool => MachineBool (integerOfMachineValue coercedValue == 1)
    ArrayToSlice arrayLength =>
      case coercedValue of
        MachineReference referenceKind referencedPlace => MachineReference referenceKind ({ placeSliceExtent := Just (MkMachineSliceExtent 0 arrayLength) } referencedPlace)
        _ => unreachable __FILE__ {function = "applyCoercion"} {reason = "pass B records ArrayToSlice only on a reference to an array"}
    MutableToSharedReference =>
      case coercedValue of
        MachineReference _ referencedPlace => MachineReference SharedReference referencedPlace
        _ => unreachable __FILE__ {function = "applyCoercion"} {reason = "pass B records MutableToSharedReference only on a mutable reference"}
