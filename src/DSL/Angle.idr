module DSL.Angle

import public Data.So

%default total

--------------------------------------------------------------------------------
-- Angles of gates
--
-- An angle is a rational multiple of π, numerator·π/denominator, kept modulo
-- 4π in [-2π, 2π) and in lowest terms, so each angle has one representation.
-- Arithmetic on angles is exact. The period is 4π, not 2π, because gates such
-- as RX(θ) repeat only every 4π: RX(θ + 2π) = -RX(θ), and under a control that
-- sign is an observable relative phase.
--
-- The denominator is at most 2^62, so the numbers that the OpenQASM output
-- writes for an angle, a numerator below 2^63 and the denominator, fit in a
-- signed 64-bit integer. π/2^62 is two steps of an angle[64].
--
-- The type of an angle carries its bitWidth, the width w, from 32 to 64, of
-- the OpenQASM angle[w] that the angle is written as: an Angle 32 is written
-- as an angle[32]. That angle[w] holds the angle rounded to a step of 2pi/2^w.
-- The width is erased, so code that needs it when the program runs, such as
-- the serializer, takes it as an implicit argument.
--
-- The invariants are erased Bool checks. An angle with literal fields, such as
-- MkAngle {bitWidth = 32} 3 7 Oh Oh Oh Oh Oh, is checked while Idris type
-- checks.
--------------------------------------------------------------------------------

-- The greatest common divisor, by Euclid's algorithm. gcd of Data.Nat does not
-- reduce while Idris type checks, and its Nat remainder takes time
-- proportional to the quotient, which is far too slow for a denominator such
-- as 2^62.
public export
greatestCommonDivisor : Integer -> Integer -> Integer
greatestCommonDivisor a 0 = abs a
greatestCommonDivisor a b = assert_total (greatestCommonDivisor b (a `mod` b))

-- The largest denominator of an angle, 2^62. Types name it qualified, since
-- Idris binds the bare name there as an implicit variable.
public export
largestAngleDenominator : Integer
largestAngleDenominator = 4611686018427387904

-- Represents the angle numerator·π/denominator, in [-2π, 2π), in lowest terms.
-- bitWidth is the target OpenQASM angle width in bits.
public export
record Angle (bitWidth : Nat) where
  constructor MkAngle
  numerator : Integer
  denominator : Integer
  0 denominatorPos : So (denominator > 0)
  0 denominatorBounded : So (denominator <= DSL.Angle.largestAngleDenominator)
  0 inRange : So (-2 * denominator <= numerator && numerator < 2 * denominator)
  0 coprime : So (greatestCommonDivisor numerator denominator == 1)
  0 validBitWidth : So (bitWidth >= 32 && bitWidth <= 64)

-- A proof that condition holds, if it does. Data.So.choose decides the same,
-- but it is not public export, so it does not reduce while Idris type checks.
public export
soIfTrue : (condition : Bool) -> Maybe (So condition)
soIfTrue True  = Just Oh
soIfTrue False = Nothing

-- The angle numerator·π/denominator, reduced modulo 4π into [-2π, 2π) and to
-- lowest terms. Reducing does not raise the denominator, so the reduced
-- fraction always meets the invariants of Angle, and the crash cannot happen;
-- Idris cannot prove this about Integer arithmetic.
public export
angleFromFractionOfPi :
  (0 bitWidth : Nat) -> (numerator, denominator : Integer) ->
  {auto 0 denominatorPos : So (denominator > 0)} ->
  {auto 0 denominatorBounded : So (denominator <= DSL.Angle.largestAngleDenominator)} ->
  {auto 0 validBitWidth : So (bitWidth >= 32 && bitWidth <= 64)} ->
  Angle bitWidth
angleFromFractionOfPi bitWidth numerator denominator =
  let numeratorInRange = (numerator + 2 * denominator) `mod` (4 * denominator) - 2 * denominator
      commonDivisor = greatestCommonDivisor numeratorInRange denominator
      reducedNumerator = numeratorInRange `div` commonDivisor
      reducedDenominator = denominator `div` commonDivisor
  in case ( soIfTrue (reducedDenominator > 0)
          , soIfTrue (reducedDenominator <= largestAngleDenominator)
          , soIfTrue (-2 * reducedDenominator <= reducedNumerator && reducedNumerator < 2 * reducedDenominator)
          , soIfTrue (greatestCommonDivisor reducedNumerator reducedDenominator == 1) ) of
       (Just denominatorPos, Just denominatorBounded, Just inRange, Just coprime) =>
         MkAngle reducedNumerator reducedDenominator denominatorPos denominatorBounded inRange coprime validBitWidth
       _ => assert_total (idris_crash "angleFromFractionOfPi: the reduced fraction breaks an invariant of Angle")

-- Negating -2π gives -2π again, which is 2π modulo 4π.
public export
negateAngle : Angle bitWidth -> Angle bitWidth
negateAngle (MkAngle numerator denominator denominatorPos denominatorBounded _ _ validBitWidth) =
  angleFromFractionOfPi bitWidth (negate numerator) denominator

-- π/2, with the bit width of the given angle.
public export
halfPiAngleWithBitWidthOf : Angle bitWidth -> Angle bitWidth
halfPiAngleWithBitWidthOf (MkAngle _ _ _ _ _ _ validBitWidth) =
  MkAngle 1 2 Oh Oh Oh Oh validBitWidth
