module Compiler.Frontend.TypeChecker.Numeric

import Data.Bits
import Data.Maybe

import Compiler.Helper
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token

%default total

public export
integerBitWidth : TypPrimName -> Maybe Nat
integerBitWidth TypPrimI8 = Just 8
integerBitWidth TypPrimI16 = Just 16
integerBitWidth TypPrimI32 = Just 32
integerBitWidth TypPrimI64 = Just 64
integerBitWidth TypPrimI128 = Just 128
integerBitWidth TypPrimU8 = Just 8
integerBitWidth TypPrimU16 = Just 16
integerBitWidth TypPrimU32 = Just 32
integerBitWidth TypPrimU64 = Just 64
integerBitWidth TypPrimU128 = Just 128
integerBitWidth TypPrimUsize = Just usizeBitWidth
integerBitWidth _ = Nothing

public export
isSignedInteger : TypPrimName -> Bool
isSignedInteger TypPrimI8 = True
isSignedInteger TypPrimI16 = True
isSignedInteger TypPrimI32 = True
isSignedInteger TypPrimI64 = True
isSignedInteger TypPrimI128 = True
isSignedInteger _ = False

public export
integerBounds : TypPrimName -> Maybe (Integer, Integer)
integerBounds integerType = do
  bitWidth <- integerBitWidth integerType
  let modulus = the Integer 1 `shiftL` bitWidth
  pure $ if isSignedInteger integerType
    then (negate (modulus `div` 2), modulus `div` 2 - 1)
    else (0, modulus - 1)

fitsInteger : TypPrimName -> Integer -> Bool
fitsInteger integerType value =
  case integerBounds integerType of
    Nothing => False
    Just (lowerBound, upperBound) => (value >= lowerBound) && (value <= upperBound)

literalBounds : TypPrimName -> Maybe (Integer, Integer)
literalBounds TypPrimBit = Just (0, 1)
literalBounds literalType = integerBounds literalType

fitsLiteral : TypPrimName -> Integer -> Bool
fitsLiteral literalType value =
  case literalBounds literalType of
    Nothing => False
    Just (lowerBound, upperBound) => (value >= lowerBound) && (value <= upperBound)

export
checkIntegerLiteralRange : TypPrimName -> Integer -> SourceSpan -> Either TypeError ()
checkIntegerLiteralRange literalType literalValue sourceSpan =
  case literalBounds literalType of
    Nothing => unreachable __FILE__ {function = "checkIntegerLiteralRange"} {reason = "an integer literal has the non-integer type " ++ show literalType}
    Just (lowerBound, upperBound) =>
      if literalValue >= lowerBound && literalValue <= upperBound
        then Right ()
        else Left (IntegerLiteralOutOfRange literalValue (LeafPrimitiveType literalType) sourceSpan)

inferLiteral : (isNegated : Bool) -> Maybe TypPrimName -> String -> SourceSpan -> Either TypeError (TypPrimName, Integer)
inferLiteral isNegated expectedPrimitive rawLiteralText sourceSpan = do
  let expectedLiteralType = do
        primitiveName <- expectedPrimitive
        _ <- literalBounds primitiveName
        pure primitiveName
  let literalType = fromMaybe (fromMaybe TypPrimI32 expectedLiteralType) (integerLiteralSuffixType rawLiteralText)
  case expectedPrimitive of
    Just expectedType =>
      if expectedType /= literalType
        then Left (TypeMismatch (LeafPrimitiveType expectedType) (LeafPrimitiveType literalType) sourceSpan)
        else Right ()
    Nothing => Right ()
  literalMagnitude <- case integerLiteralValue rawLiteralText of
    Nothing => Left (CannotInferType sourceSpan)
    Just digitsValue => Right (the Integer (cast digitsValue))
  if isNegated && not (isSignedInteger literalType)
    then Left (InvalidUnaryOperand (show UnaryNegate) (LeafPrimitiveType literalType) sourceSpan)
    else do
      let literalValue = if isNegated then negate literalMagnitude else literalMagnitude
      checkIntegerLiteralRange literalType literalValue sourceSpan
      Right (literalType, literalValue)

export
inferIntegerLiteral : Maybe TypPrimName -> String -> SourceSpan -> Either TypeError (TypPrimName, Integer)
inferIntegerLiteral = inferLiteral False

export
inferNegatedIntegerLiteral : Maybe TypPrimName -> String -> SourceSpan -> Either TypeError (TypPrimName, Integer)
inferNegatedIntegerLiteral = inferLiteral True

export
checkArrayLength : LeafType -> Integer -> SourceSpan -> Either TypeError Nat
checkArrayLength lengthType lengthValue sourceSpan =
  if lengthType /= LeafPrimitiveType TypPrimUsize
    then Left (IncorrectArrayLengthType lengthType sourceSpan)
    else if lengthValue < 0 || lengthValue > cast usizeMaximum
      then Left (ArrayLengthTooLarge lengthValue sourceSpan)
      else Right (cast lengthValue)

truncateAndInterpretInteger : TypPrimName -> Nat -> Integer -> Integer
truncateAndInterpretInteger integerType bitWidth value =
  let modulus = the Integer 1 `shiftL` bitWidth
      lowBits = value .&. (modulus - 1)
  in if isSignedInteger integerType && lowBits >= modulus `div` 2
       then lowBits - modulus
       else lowBits

checkedResult : TypPrimName -> Integer -> SourceSpan -> Either TypeError ConstValue
checkedResult resultType resultValue sourceSpan =
  if fitsInteger resultType resultValue
    then Right (ConstInteger resultValue)
    else Left (ArithmeticOverflow (LeafPrimitiveType resultType) sourceSpan)

export
evalIntegerUnary : UnaryOperator -> TypPrimName -> Integer -> SourceSpan -> Either TypeError ConstValue
evalIntegerUnary unaryOperator TypPrimBit operandValue sourceSpan =
  case unaryOperator of
    UnaryLogicalNot =>
      if fitsLiteral TypPrimBit operandValue
        then Right (ConstInteger (1 - operandValue))
        else invalidOperand
    _ => invalidOperand
  where
    invalidOperand : Either TypeError ConstValue
    invalidOperand = Left (InvalidUnaryOperand (show unaryOperator) (LeafPrimitiveType TypPrimBit) sourceSpan)
evalIntegerUnary unaryOperator operandType operandValue sourceSpan =
  case integerBitWidth operandType of
    Nothing => Left (InvalidUnaryOperand (show unaryOperator) (LeafPrimitiveType operandType) sourceSpan)
    Just bitWidth => case unaryOperator of
      UnaryNegate =>
        if isSignedInteger operandType
          then checkedResult operandType (negate operandValue) sourceSpan
          else Left (InvalidUnaryOperand (show unaryOperator) (LeafPrimitiveType operandType) sourceSpan)
      UnaryLogicalNot => Right (ConstInteger (truncateAndInterpretInteger operandType bitWidth (complement operandValue)))
      _ => Left (InvalidUnaryOperand (show unaryOperator) (LeafPrimitiveType operandType) sourceSpan)

-- Rust integer division truncates toward zero; remainder has the dividend's sign.
quotient : Integer -> Integer -> Integer
quotient dividend divisor =
  let magnitude = abs dividend `div` abs divisor
  in if (dividend < 0) /= (divisor < 0) then negate magnitude else magnitude

isShiftOperator : BinaryOperator -> Bool
isShiftOperator BinaryShiftLeft = True
isShiftOperator BinaryShiftRight = True
isShiftOperator _ = False

export
evalIntegerBinaryOperation : BinaryOperator -> TypPrimName -> Integer -> TypPrimName -> Integer -> SourceSpan -> Either TypeError ConstValue
evalIntegerBinaryOperation binaryOperator leftType leftValue rightType rightValue sourceSpan =
  case (integerBitWidth leftType, integerBitWidth rightType) of
    (Just leftBitWidth, Just _) =>
      if leftType /= rightType && not (isShiftOperator binaryOperator)
        then invalidOperands
        else evaluateOperation leftBitWidth
    _ => invalidOperands
  where
    invalidOperands : Either TypeError ConstValue
    invalidOperands = Left (InvalidBinaryOperands (show binaryOperator) (LeafPrimitiveType leftType) (LeafPrimitiveType rightType) sourceSpan)

    divideOrTakeRemainder : (isRemainder : Bool) -> Either TypeError ConstValue
    divideOrTakeRemainder isRemainder =
      if rightValue == 0 then Left (DivisionByZeroInConstant sourceSpan)
      else if not (fitsInteger leftType (quotient leftValue rightValue))
        then Left (ArithmeticOverflow (LeafPrimitiveType leftType) sourceSpan)
        else checkedResult leftType (if isRemainder then leftValue - quotient leftValue rightValue * rightValue else quotient leftValue rightValue) sourceSpan

    evaluateOperation : (leftBitWidth : Nat) -> Either TypeError ConstValue
    evaluateOperation leftBitWidth = case binaryOperator of
      BinaryAdd => checkedResult leftType (leftValue + rightValue) sourceSpan
      BinarySubtract => checkedResult leftType (leftValue - rightValue) sourceSpan
      BinaryMultiply => checkedResult leftType (leftValue * rightValue) sourceSpan
      BinaryDivide => divideOrTakeRemainder False
      BinaryRemainder => divideOrTakeRemainder True
      BinaryEqual => Right (ConstBool (leftValue == rightValue))
      BinaryNotEqual => Right (ConstBool (leftValue /= rightValue))
      BinaryGreater => Right (ConstBool (leftValue > rightValue))
      BinaryGreaterEqual => Right (ConstBool (leftValue >= rightValue))
      BinaryLess => Right (ConstBool (leftValue < rightValue))
      BinaryLessEqual => Right (ConstBool (leftValue <= rightValue))
      BinaryBitAnd => Right (ConstInteger (truncateAndInterpretInteger leftType leftBitWidth (leftValue .&. rightValue)))
      BinaryBitOr => Right (ConstInteger (truncateAndInterpretInteger leftType leftBitWidth (leftValue .|. rightValue)))
      BinaryBitXor => Right (ConstInteger (truncateAndInterpretInteger leftType leftBitWidth (leftValue `xor` rightValue)))
      BinaryShiftLeft =>
        if rightValue < 0 || rightValue >= cast leftBitWidth
          then Left (ArithmeticOverflow (LeafPrimitiveType leftType) sourceSpan)
          else Right (ConstInteger (truncateAndInterpretInteger leftType leftBitWidth (leftValue `shiftL` cast rightValue)))
      BinaryShiftRight =>
        if rightValue < 0 || rightValue >= cast leftBitWidth
          then Left (ArithmeticOverflow (LeafPrimitiveType leftType) sourceSpan)
          else Right (ConstInteger (leftValue `shiftR` cast rightValue))
      _ => invalidOperands

export
castInteger : TypPrimName -> TypPrimName -> Integer -> SourceSpan -> Either TypeError Integer
castInteger sourceType targetType integerValue sourceSpan =
  case (integerBitWidth sourceType, integerBitWidth targetType) of
    (Just _, Just targetBitWidth) => Right (truncateAndInterpretInteger targetType targetBitWidth integerValue)
    _ => Left (InvalidCast (LeafPrimitiveType sourceType) (LeafPrimitiveType targetType) sourceSpan)

||| Cast an already-rounded floating-point value to an integer: truncate toward
||| zero, saturate at the destination bounds, and convert NaN to zero. An f32
||| evaluator must round to f32 before calling this helper with its Double carrier.
export
castFloatToInteger : TypPrimName -> TypPrimName -> Double -> SourceSpan -> Either TypeError Integer
castFloatToInteger sourceType targetType floatValue sourceSpan =
  if sourceType /= TypPrimF32 && sourceType /= TypPrimF64
    then invalidCast
    else case integerBounds targetType of
      Nothing => invalidCast
      Just (targetMinimum, targetMaximum) =>
        if floatValue /= floatValue then Right 0
        else if floatValue <= cast targetMinimum then Right targetMinimum
        else if floatValue >= cast targetMaximum then Right targetMaximum
        else Right (cast (if floatValue < 0 then ceiling floatValue else floor floatValue))
  where
    invalidCast : Either TypeError Integer
    invalidCast = Left (InvalidCast (LeafPrimitiveType sourceType) (LeafPrimitiveType targetType) sourceSpan)

--------------------------------------------------------------------------------
-- Rounding to f32
--------------------------------------------------------------------------------
-- Idris has no 32-bit float, so an f32 value is a Double that holds an f32
-- value exactly. It is rounded once, from its exact value, to the nearest f32,
-- ties to even. Rounding through f64 first is wrong in rare cases:
-- 1.000000059604644785390625f32 reads as the f64 1 + 2^-24, halfway between
-- two f32 values, and would become 1.0 instead of 1 + 2^-23.
--------------------------------------------------------------------------------

-- The number of bits of a positive integer, 0 for zero: 1 has one bit, 4 has three.
-- It is the least p with value < 2^p. Doubling p from 1 brackets it, and halving
-- the bracket finds it, so a value of n bits takes about 2 log2(n) comparisons
-- instead of n shifts of the whole value, whose total time grows with n^2.
integerBitLength : Integer -> Nat
integerBitLength value =
  if value <= 0 then 0
  else let upperBound = doubleUntilAboveValue 1
       in searchBitLength (cast (the Integer (cast upperBound) `div` 2)) upperBound
  where
    -- The first of candidate, 2 * candidate, 4 * candidate, ... with value < 2^p.
    doubleUntilAboveValue : (candidate : Nat) -> Nat
    doubleUntilAboveValue candidate =
      if value < 1 `shiftL` candidate then candidate else assert_total (doubleUntilAboveValue (2 * candidate))

    -- The least p with value < 2^p, knowing value >= 2^lowerBound and value < 2^upperBound.
    searchBitLength : (lowerBound : Nat) -> (upperBound : Nat) -> Nat
    searchBitLength lowerBound upperBound =
      if minus upperBound lowerBound <= 1 then upperBound
      else let middle = cast (the Integer (cast (lowerBound + upperBound)) `div` 2)
           in if value < 1 `shiftL` middle
                then assert_total (searchBitLength lowerBound middle)
                else assert_total (searchBitLength middle upperBound)

||| The f32 nearest to numerator / denominator, ties to even, held exactly in a
||| Double; the denominator must be positive. Subnormals reach down to 2^-149,
||| and a magnitude of 2^128 - 2^103 or more is infinite. The sign is applied
||| after rounding the magnitude, so a negative value that rounds to zero is
||| -0.0. Rounding an integer to f32 is this with a denominator of 1.
export
roundFractionToFloat32 : (numerator : Integer) -> (denominator : Integer) -> Double
roundFractionToFloat32 numerator denominator =
  let magnitudeNumerator = abs numerator
      bitLengthDifference = the Integer (cast (integerBitLength magnitudeNumerator)) - cast (integerBitLength denominator)
      -- floor(log2(magnitude)) is the bit length difference, or one less
      magnitudeBinaryExponent =
        if bitLengthDifference >= 0
          then (if magnitudeNumerator >= denominator `shiftL` cast bitLengthDifference then bitLengthDifference else bitLengthDifference - 1)
          else (if magnitudeNumerator `shiftL` cast (negate bitLengthDifference) >= denominator then bitLengthDifference else bitLengthDifference - 1)
      -- the exponent of the last significand bit: 24 significand bits for a normal f32, fewer for a subnormal
      lastBitExponent = max (magnitudeBinaryExponent - 23) (-149)
      (scaledNumerator, scaledDenominator) =
        if lastBitExponent >= 0
          then (magnitudeNumerator, denominator `shiftL` cast lastBitExponent)
          else (magnitudeNumerator `shiftL` cast (negate lastBitExponent), denominator)
      truncatedSignificand = scaledNumerator `div` scaledDenominator
      twiceRemainder = 2 * (scaledNumerator `mod` scaledDenominator)
      roundedSignificand =
        if twiceRemainder > scaledDenominator || (twiceRemainder == scaledDenominator && truncatedSignificand `mod` 2 == 1)
          then truncatedSignificand + 1
          else truncatedSignificand
      magnitude =
        if numerator == 0 then 0.0
        else if lastBitExponent >= 0
          then (if roundedSignificand `shiftL` cast lastBitExponent >= 1 `shiftL` 128
                  then 1.0 / 0.0
                  else cast roundedSignificand * cast (the Integer (1 `shiftL` cast lastBitExponent)))
          else cast roundedSignificand / cast (the Integer (1 `shiftL` cast (negate lastBitExponent)))
  in if numerator < 0 then (-1.0) * magnitude else magnitude

||| The f32 nearest to significand * 10^decimalExponent, ties to even, as
||| `floatLiteralExactValue` gives an f32 literal's value. The exponent is
||| bounded before 10^decimalExponent is computed, since a literal such as
||| 1e99999999999999999999f32 is legal: with a nonzero significand of k
||| digits, k + decimalExponent >= 40 is infinite and k + decimalExponent <= -46
||| is zero.
export
roundDecimalToFloat32 : (significand : Integer) -> (decimalExponent : Integer) -> Double
roundDecimalToFloat32 significand decimalExponent =
  let significandDigitCount = the Integer (cast (length (show (abs significand))))
      significandSign = if significand < 0 then -1 else 1
  in if significand == 0 then 0.0
     else if significandDigitCount + decimalExponent >= 40 then roundFractionToFloat32 (significandSign * powerOfTen 40) 1
     else if significandDigitCount + decimalExponent <= -46 then roundFractionToFloat32 significandSign (powerOfTen 46)
     else if decimalExponent >= 0 then roundFractionToFloat32 (significand * powerOfTen decimalExponent) 1
     else roundFractionToFloat32 significand (powerOfTen (negate decimalExponent))
  where
    -- 10^exponent by squaring, so a long literal's power of ten takes a few
    -- large multiplications instead of one per digit.
    powerOfTen : (exponent : Integer) -> Integer
    powerOfTen exponent =
      if exponent <= 0 then 1
      else let halfPower = assert_total (powerOfTen (exponent `div` 2))
           in if exponent `mod` 2 == 0 then halfPower * halfPower else 10 * halfPower * halfPower

||| The f32 nearest to a Double, ties to even: an f64 cast to f32, or an f32
||| operation computed on Double. NaN, infinities and zeros pass through
||| unchanged, so -0.0 stays -0.0. A finite Double is doubled until it is
||| integral, at most 1074 times, which gives its exact value as a fraction.
export
roundDoubleToFloat32 : Double -> Double
roundDoubleToFloat32 doubleValue =
  let infinity = 1.0 / 0.0
  in if doubleValue /= doubleValue || doubleValue == 0.0 || doubleValue == infinity || doubleValue == negate infinity
       then doubleValue
       else let (integralValue, doublingCount) = doubleUntilIntegral 1074 doubleValue 0
            in roundFractionToFloat32 (cast integralValue) (1 `shiftL` doublingCount)
  where
    doubleUntilIntegral : (remainingDoublings : Nat) -> Double -> (doublingCount : Nat) -> (Double, Nat)
    doubleUntilIntegral Z value doublingCount = (value, doublingCount)
    doubleUntilIntegral (S remainingDoublings) value doublingCount =
      if floor value == value
        then (value, doublingCount)
        else doubleUntilIntegral remainingDoublings (value * 2.0) (S doublingCount)

--------------------------------------------------------------------------------
-- Float remainder
--------------------------------------------------------------------------------

||| `dividend % divisor` on floats, as Rust and C's `fmod` define it: the exact
||| value of dividend - divisor * q, with q the quotient truncated toward zero,
||| so the result has the dividend's sign and a magnitude below the divisor's.
||| It is NaN when an operand is NaN, the dividend is infinite or the divisor is
||| zero, and the dividend itself when the divisor is infinite. The formula
||| dividend - divisor * trunc(dividend / divisor) is not exact: it makes
||| 0.1 % 0.01 zero instead of 3.469446951953614e-18.
export
floatRemainder : (dividend : Double) -> (divisor : Double) -> Double
floatRemainder dividend divisor =
  let infinity = 1.0 / 0.0
  in if dividend /= dividend || divisor /= divisor || abs dividend == infinity || divisor == 0.0
       then 0.0 / 0.0
       else if abs divisor == infinity || dividend == 0.0
         then dividend
         else let (largestScaledDivisor, doublingCount) = doubleWhileAtMostDividend 2098 (abs divisor) 0
                  remainderMagnitude = subtractScaledDivisors doublingCount (abs dividend) largestScaledDivisor
              in if dividend < 0.0 then (-1.0) * remainderMagnitude else remainderMagnitude
  where
    -- The divisor's magnitude times the largest power of two that keeps it at
    -- most the dividend's magnitude, and that power's exponent. Doubling is
    -- exact, and 2098 doublings take the least subnormal past the largest Double.
    doubleWhileAtMostDividend : (remainingDoublings : Nat) -> (scaledDivisor : Double) -> (doublingCount : Nat) -> (Double, Nat)
    doubleWhileAtMostDividend Z scaledDivisor doublingCount = (scaledDivisor, doublingCount)
    doubleWhileAtMostDividend (S remainingDoublings) scaledDivisor doublingCount =
      if scaledDivisor * 2.0 <= abs dividend
        then doubleWhileAtMostDividend remainingDoublings (scaledDivisor * 2.0) (S doublingCount)
        else (scaledDivisor, doublingCount)

    -- Long division in binary: subtract the scaled divisor where it fits, then
    -- halve it, down to the divisor itself. The remainder stays below twice the
    -- scaled divisor, so each subtraction takes a value from one at most twice
    -- its size, which is exact.
    subtractScaledDivisors : (remainingHalvings : Nat) -> (remainder : Double) -> (scaledDivisor : Double) -> Double
    subtractScaledDivisors remainingHalvings remainder scaledDivisor =
      let reducedRemainder = if remainder >= scaledDivisor then remainder - scaledDivisor else remainder
      in case remainingHalvings of
           Z => reducedRemainder
           S halvingsLeft => subtractScaledDivisors halvingsLeft reducedRemainder (scaledDivisor / 2.0)

public export
maxObjectSize : Nat
maxObjectSize = 9223372036854775807

public export
data ArrayLayoutError
  = LayoutCountTooLarge Nat
  | LayoutSizeTooLarge Nat

||| For layout once an element's byte size (including padding) is known.
||| A zero-sized element still permits usizeMaximum elements. This does not
||| impose a byte-size limit on mere lengths or on an unlaid-out quantum type.
export
arrayLayoutSize : Nat -> Nat -> Either ArrayLayoutError Nat
arrayLayoutSize elementSize elementCount =
  if elementCount > usizeMaximum then Left (LayoutCountTooLarge elementCount)
  else let byteSize = elementSize * elementCount in
    if byteSize > maxObjectSize then Left (LayoutSizeTooLarge byteSize)
    else Right byteSize
