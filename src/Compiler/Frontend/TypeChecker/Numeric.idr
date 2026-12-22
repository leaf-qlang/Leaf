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
-- instead of n shifts of the whole value, whose total time grows with n^2. The
-- doubling ends because 2^p outgrows every value, and the halving because each half
-- of a bracket wider than 1 is narrower than the bracket. Idris cannot see either.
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

-- 10^exponent by squaring, so a long literal's power of ten takes a few large
-- multiplications instead of one per digit. The recursion ends because halving
-- a positive exponent reaches zero, which Idris cannot see on an Integer.
powerOfTen : (exponent : Integer) -> Integer
powerOfTen exponent =
  if exponent <= 0 then 1
  else let halfPower = assert_total (powerOfTen (exponent `div` 2))
       in if exponent `mod` 2 == 0 then halfPower * halfPower else 10 * halfPower * halfPower

||| The f32 nearest to significand * 10^decimalExponent, ties to even, as
||| `floatLiteralExactValue` gives an f32 literal's value. The exponent is
||| bounded before 10^decimalExponent is computed, since a literal such as
||| 1e99999999999999999999f32 is well-formed: with a nonzero significand of k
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

||| As in Rust, a float literal that rounds to an infinity of its type, such as 1e39
||| for f32 or 1e400 for f64, is FloatLiteralOutOfRange, while one that rounds to zero
||| is valid. An angle literal has no such bound here: it is reduced modulo two full
||| turns, and constant evaluation rejects one too large for any f64.
export
checkFloatLiteralRange : (literalType : TypPrimName) -> (rawLiteralText : String) -> SourceSpan -> Either TypeError ()
checkFloatLiteralRange literalType rawLiteralText sourceSpan =
  case literalType of
    TypPrimF32 =>
      case floatLiteralExactValue rawLiteralText of
        Just (significand, decimalExponent) => checkLiteralValueIsFinite (roundDecimalToFloat32 significand decimalExponent)
        Nothing => unreachable __FILE__ {function = "checkFloatLiteralRange"} {reason = "the lexer accepted a malformed float literal: " ++ rawLiteralText}
    TypPrimF64 =>
      case floatLiteralValue rawLiteralText of
        Just literalValue => checkLiteralValueIsFinite literalValue
        Nothing => unreachable __FILE__ {function = "checkFloatLiteralRange"} {reason = "the lexer accepted a malformed float literal: " ++ rawLiteralText}
    TypPrimAngle32 => Right ()
    TypPrimAngle64 => Right ()
    _ => unreachable __FILE__ {function = "checkFloatLiteralRange"} {reason = "a float literal has the type " ++ show literalType}
  where
    -- A literal is written without a sign, so only positive infinity can come up.
    checkLiteralValueIsFinite : (literalValue : Double) -> Either TypeError ()
    checkLiteralValueIsFinite literalValue =
      if literalValue == 1.0 / 0.0
        then Left (FloatLiteralOutOfRange rawLiteralText (LeafPrimitiveType literalType) sourceSpan)
        else Right ()

-- The exact value of a finite Double as a fraction, numerator and denominator:
-- the Double is doubled until it is integral, at most 1074 times.
exactFractionOfFiniteDouble : Double -> (Integer, Integer)
exactFractionOfFiniteDouble doubleValue =
  let (integralValue, doublingCount) = doubleUntilIntegral 1074 doubleValue 0
  in (cast integralValue, 1 `shiftL` doublingCount)
  where
    doubleUntilIntegral : (remainingDoublings : Nat) -> Double -> (doublingCount : Nat) -> (Double, Nat)
    doubleUntilIntegral Z value doublingCount = (value, doublingCount)
    doubleUntilIntegral (S remainingDoublings) value doublingCount =
      if floor value == value
        then (value, doublingCount)
        else doubleUntilIntegral remainingDoublings (value * 2.0) (S doublingCount)

||| The f32 nearest to a Double, ties to even: an f64 cast to f32, or an f32
||| operation computed on Double. NaN, infinities and zeros pass through
||| unchanged, so -0.0 stays -0.0.
export
roundDoubleToFloat32 : Double -> Double
roundDoubleToFloat32 doubleValue =
  let infinity = 1.0 / 0.0
  in if doubleValue /= doubleValue || doubleValue == 0.0 || doubleValue == infinity || doubleValue == negate infinity
       then doubleValue
       else let (numerator, denominator) = exactFractionOfFiniteDouble doubleValue
            in roundFractionToFloat32 numerator denominator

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

--------------------------------------------------------------------------------
-- Float math functions
--------------------------------------------------------------------------------
-- abs, min, max and round on an f64, or on an f32 held exactly in a Double. The
-- result for an f32 is an f32 too, so it needs no rounding. floor and ceil are
-- Idris's floor and ceiling, which keep NaN, the infinities and the sign of
-- -0.0, as in Rust.
--------------------------------------------------------------------------------

||| The magnitude of a float. Subtracting from 0.0 makes 0.0 of -0.0, whose sign
||| Idris's abs keeps.
export
floatAbsoluteValue : Double -> Double
floatAbsoluteValue value = if value <= 0.0 then 0.0 - value else value

||| The smaller float. As in Rust, a NaN operand gives the other operand, and two
||| equal operands, such as 0.0 and -0.0, give the left one.
export
floatMinimum : (leftValue : Double) -> (rightValue : Double) -> Double
floatMinimum leftValue rightValue =
  if leftValue /= leftValue || rightValue < leftValue then rightValue else leftValue

||| The larger float, with NaN and equal operands as in `floatMinimum`.
export
floatMaximum : (leftValue : Double) -> (rightValue : Double) -> Double
floatMaximum leftValue rightValue =
  if leftValue /= leftValue || rightValue > leftValue then rightValue else leftValue

||| The integral float nearest to a float, with a value halfway between two going
||| to the one farther from zero, as Rust's round does. floor (value + 0.5) is
||| wrong for 0.49999999999999994, whose sum with 0.5 rounds to 1.0. A value that
||| rounds to zero keeps its sign, and NaN and the infinities stay as they are.
export
roundHalfAwayFromZero : Double -> Double
roundHalfAwayFromZero value =
  let truncatedValue = if value < 0.0 then ceiling value else floor value
  in if abs (value - truncatedValue) >= 0.5
       then (if value < 0.0 then truncatedValue - 1.0 else truncatedValue + 1.0)
       else truncatedValue

--------------------------------------------------------------------------------
-- Angles
--------------------------------------------------------------------------------
-- An angle is a multiple of pi, numerator * pi / denominator, given as the pair
-- (numerator, denominator) that ConstAngle holds: modulo 4 pi in [-2 pi, 2 pi),
-- in lowest terms, with a denominator of at most 2^62. Each angle therefore has
-- one pair. An angle that no such pair gives exactly is rounded to the nearest
-- step of its type, pi / 2^31 for angle32 and pi / 2^62 for angle64.
--------------------------------------------------------------------------------

largestAngleDenominator : Integer
largestAngleDenominator = 4611686018427387904

-- The denominator of an angle type's step: 2^31 for angle32, 2^62 for angle64.
angleStepDenominator : (angleType : TypPrimName) -> Integer
angleStepDenominator angleType =
  case angleType of
    TypPrimAngle32 => 2147483648
    TypPrimAngle64 => 4611686018427387904
    _ => unreachable __FILE__ {function = "angleStepDenominator"} {reason = "only angle32 and angle64 are angle types"}

-- pi * 2^1280, rounded down: pi's integer part, 3, and then the first 1280 bits
-- of its fraction, 64 in each number.
--
-- This is enough to round any f64 or integer. An f64 is less than 2^1085 steps
-- of pi / 2^62, so the error in pi moves its step count by less than 2^-190,
-- while the step count of an f64 is never within 2^-63 of the middle between two
-- steps, nor that of an integer below 2^128 within 2^-130. Only a decimal
-- literal with hundreds of digits can come closer to the middle.
piTimesTwoToThe1280 : Integer
piTimesTwoToThe1280 =
  foldl (\higherBits, nextBits => higherBits * 0x10000000000000000 + nextBits) 3
    [ 0x243f6a8885a308d3, 0x13198a2e03707344, 0xa4093822299f31d0, 0x082efa98ec4e6c89
    , 0x452821e638d01377, 0xbe5466cf34e90c6c, 0xc0ac29b7c97c50dd, 0x3f84d5b5b5470917
    , 0x9216d5d98979fb1b, 0xd1310ba698dfb5ac, 0x2ffd72dbd01adfb7, 0xb8e1afed6a267e96
    , 0xba7c9045f12c7f99, 0x24a19947b3916cf7, 0x0801f2e2858efc16, 0x636920d871574e69
    , 0xa458fea3f4933d7e, 0x0d95748f728eb658, 0x718bcd5882154aee, 0x7b54a41dc25a59b5
    ]

-- The integer nearest to numerator / denominator, for a positive denominator. A
-- value halfway between two integers goes to the greater one.
nearestInteger : (numerator : Integer) -> (denominator : Integer) -> Integer
nearestInteger numerator denominator = (2 * numerator + denominator) `div` (2 * denominator)

-- pi * 2^bitCount, less than 1 away from its exact value, by Machin's formula:
-- pi = 16 arctan(1/5) - 4 arctan(1/239). The sum has 64 more bits than the
-- result, so that the rounding errors of its terms do not reach the result.
piTimesPowerOfTwo : (bitCount : Nat) -> Integer
piTimesPowerOfTwo bitCount =
  let scale = the Integer (1 `shiftL` (bitCount + 64))
  in nearestInteger (16 * scaledArctangentOfReciprocal 5 scale - 4 * scaledArctangentOfReciprocal 239 scale) (1 `shiftL` 64)
  where
    -- Adds the terms scaledPower / oddNumber, with alternating signs, where
    -- scaledPower is scale / argument^oddNumber. The recursion ends because
    -- dividing scaledPower by argument^2 reaches zero, which Idris cannot see on
    -- an Integer.
    addArctangentTerms : (argument : Integer) -> (scaledPower : Integer) -> (oddNumber : Integer) -> (termSign : Integer) -> (partialSum : Integer) -> Integer
    addArctangentTerms argument scaledPower oddNumber termSign partialSum =
      if scaledPower == 0
        then partialSum
        else assert_total (addArctangentTerms argument (scaledPower `div` (argument * argument)) (oddNumber + 2) (negate termSign) (partialSum + termSign * (scaledPower `div` oddNumber)))

    -- scale * arctan(1 / argument), from arctan(x) = x - x^3 / 3 + x^5 / 5 - ...
    scaledArctangentOfReciprocal : (argument : Integer) -> (scale : Integer) -> Integer
    scaledArctangentOfReciprocal argument scale = addArctangentTerms argument (scale `div` argument) 1 1 0

-- Euclid's algorithm. It ends because the remainder is smaller than the divisor
-- and never negative, which Idris cannot see on an Integer.
greatestCommonDivisor : Integer -> Integer -> Integer
greatestCommonDivisor dividend divisor =
  if divisor == 0 then abs dividend else assert_total (greatestCommonDivisor divisor (dividend `mod` divisor))

||| The angle numerator * pi / denominator, for a positive denominator. It is
||| exact when the denominator is at most 2^62 in lowest terms, and otherwise
||| the nearest step of the angle type. A sum or difference of two angles is
||| never halfway between two steps: each denominator has at most 62 factors of
||| two, so theirs has too, while halfway takes a denominator of 2^63, or of
||| 2^32 for angle32, which is not rounded.
export
angleFromFractionOfPi : (angleType : TypPrimName) -> (numerator : Integer) -> (denominator : Integer) -> (Integer, Integer)
angleFromFractionOfPi angleType numerator denominator =
  if denominator `div` greatestCommonDivisor numerator denominator > largestAngleDenominator
    then let stepDenominator = angleStepDenominator angleType
         in inRangeAndLowestTerms (nearestInteger (numerator * stepDenominator) denominator) stepDenominator
    else inRangeAndLowestTerms numerator denominator
  where
    inRangeAndLowestTerms : (unreducedNumerator : Integer) -> (unreducedDenominator : Integer) -> (Integer, Integer)
    inRangeAndLowestTerms unreducedNumerator unreducedDenominator =
      let numeratorInRange = (unreducedNumerator + 2 * unreducedDenominator) `mod` (4 * unreducedDenominator) - 2 * unreducedDenominator
          commonDivisor = greatestCommonDivisor numeratorInRange unreducedDenominator
      in (numeratorInRange `div` commonDivisor, unreducedDenominator `div` commonDivisor)

||| The angle turns(n, d), the fraction n / d of 2 pi. It is exact, so the
||| denominator must be in 1..2^62, or it is TurnsDenominatorOutOfRange at the
||| denominator's span.
export
angleOfTurns : (angleType : TypPrimName) -> (numerator : Integer) -> (denominator : Integer) -> (denominatorSpan : SourceSpan) -> Either TypeError (Integer, Integer)
angleOfTurns angleType numerator denominator denominatorSpan =
  if denominator < 1 || denominator > largestAngleDenominator
    then Left (TurnsDenominatorOutOfRange denominator denominatorSpan)
    else Right (angleFromFractionOfPi angleType (2 * numerator) denominator)

||| The angle of numerator / denominator radians, for a positive denominator,
||| rounded once to the nearest step of the angle type. No number of radians but
||| 0 is a rational multiple of pi, so none is halfway between two steps. An
||| integer cast to an angle is this with a denominator of 1.
|||
||| The step count is computed with a number just below pi and with one just
||| above it. If the two counts differ, the value is too close to the middle
||| between two steps for that many bits of pi, and it is computed again with
||| twice as many.
export
roundRadiansToAngle : (angleType : TypPrimName) -> (numerator : Integer) -> (denominator : Integer) -> (Integer, Integer)
roundRadiansToAngle angleType numerator denominator =
  let stepDenominator = angleStepDenominator angleType
  in angleFromFractionOfPi angleType (nearestStepCount stepDenominator 1280 piTimesTwoToThe1280) stepDenominator
  where
    -- approximatePi is less than 1 away from pi * 2^bitCount. The recursion ends
    -- because pi is irrational: 0 radians are 0 steps with any pi, and any other
    -- value is some distance away from the middle between two steps, so the two
    -- counts agree once pi has enough bits. Idris cannot see this.
    nearestStepCount : (stepDenominator : Integer) -> (bitCount : Nat) -> (approximatePi : Integer) -> Integer
    nearestStepCount stepDenominator bitCount approximatePi =
      let scaledNumerator = (numerator * stepDenominator) `shiftL` bitCount
          stepCountForLowerBoundOfPi = nearestInteger scaledNumerator (denominator * (approximatePi - 1))
          stepCountForUpperBoundOfPi = nearestInteger scaledNumerator (denominator * (approximatePi + 1))
      in if stepCountForLowerBoundOfPi == stepCountForUpperBoundOfPi
           then stepCountForLowerBoundOfPi
           else assert_total (nearestStepCount stepDenominator (2 * bitCount) (piTimesPowerOfTwo (2 * bitCount)))

||| The angle of an f64 or f32 value in radians, rounded once from its exact
||| value. NaN and the infinities have no angle.
export
roundDoubleToAngle : (angleType : TypPrimName) -> Double -> Maybe (Integer, Integer)
roundDoubleToAngle angleType doubleValue =
  let infinity = 1.0 / 0.0
  in if doubleValue /= doubleValue || abs doubleValue == infinity
       then Nothing
       else let (numerator, denominator) = exactFractionOfFiniteDouble doubleValue
            in Just (roundRadiansToAngle angleType numerator denominator)

||| The angle of significand * 10^decimalExponent radians, as
||| `floatLiteralExactValue` gives an angle literal's value, rounded once from
||| that value: near 1.0, two neighbouring f64 values are about 300 angle64 steps
||| apart. The exponent is bounded before 10^decimalExponent is computed: with a
||| nonzero significand of k digits, k + decimalExponent <= -19 is below 10^-19,
||| less than half a step of either type, so the angle is 0, and
||| k + decimalExponent >= 310 is at least 10^309, beyond every f64, and has no
||| angle.
export
roundDecimalToAngle : (angleType : TypPrimName) -> (significand : Integer) -> (decimalExponent : Integer) -> Maybe (Integer, Integer)
roundDecimalToAngle angleType significand decimalExponent =
  let significandDigitCount = the Integer (cast (length (show (abs significand))))
  in if significand == 0 || significandDigitCount + decimalExponent <= -19 then Just (0, 1)
     else if significandDigitCount + decimalExponent >= 310 then Nothing
     else if decimalExponent >= 0 then Just (roundRadiansToAngle angleType (significand * powerOfTen decimalExponent) 1)
     else Just (roundRadiansToAngle angleType significand (powerOfTen (negate decimalExponent)))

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
