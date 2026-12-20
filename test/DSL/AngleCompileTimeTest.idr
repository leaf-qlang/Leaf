module DSL.AngleCompileTimeTest

-- Compile-time checks for DSL.Angle: angleFromFractionOfPi reduces a fraction
-- of π modulo 4π into [-2π, 2π) and to lowest terms, and the invariants of
-- Angle reject a literal angle that breaks them. The bit width of an angle is
-- part of its type.
--
-- Each equation is proved by Refl, so it must hold by evaluation alone; a test
-- also fails if a function it evaluates stops being public export. Each
-- rejection sits in a failing block, which the compiler accepts only if the
-- code inside fails to type check with the expected error.
--
-- A broken check stops the test package from compiling; nothing runs at test time.

import DSL.Angle

%default total

-- Numerator and denominator are divided by their greatest common divisor.
fractionIsReducedToLowestTerms : angleFromFractionOfPi 32 6 42 = MkAngle {bitWidth = 32} 1 7 Oh Oh Oh Oh
fractionIsReducedToLowestTerms = Refl

-- 0 has the single representation 0/1.
zeroHasDenominatorOne : angleFromFractionOfPi 32 0 5 = MkAngle {bitWidth = 32} 0 1 Oh Oh Oh Oh
zeroHasDenominatorOne = Refl

-- Angles outside [-2π, 2π) are reduced modulo 4π: 9π/4 becomes -7π/4, and
-- -9π/4 becomes 7π/4.
anglesAreReducedModuloFourPi :
  ( angleFromFractionOfPi 32 9 4 = MkAngle {bitWidth = 32} (-7) 4 Oh Oh Oh Oh
  , angleFromFractionOfPi 32 (-9) 4 = MkAngle {bitWidth = 32} 7 4 Oh Oh Oh Oh
  )
anglesAreReducedModuloFourPi = (Refl, Refl)

-- Large denominators, up to the largest one, 2^62, reduce quickly while Idris
-- type checks.
largeDenominatorReduces :
  ( angleFromFractionOfPi 64 2 4611686018427387904 = MkAngle {bitWidth = 64} 1 2305843009213693952 Oh Oh Oh Oh
  , angleFromFractionOfPi 64 (-3) 4611686018427387904 = MkAngle {bitWidth = 64} (-3) 4611686018427387904 Oh Oh Oh Oh
  )
largeDenominatorReduces = (Refl, Refl)

-- Negation negates the angle; -2π, which is 2π modulo 4π, is its own negation.
negationNegatesAngleAndWrapsMinusTwoPi :
  ( negateAngle (MkAngle {bitWidth = 64} 3 7 Oh Oh Oh Oh) = MkAngle {bitWidth = 64} (-3) 7 Oh Oh Oh Oh
  , negateAngle (MkAngle {bitWidth = 32} (-2) 1 Oh Oh Oh Oh) = MkAngle {bitWidth = 32} (-2) 1 Oh Oh Oh Oh
  )
negationNegatesAngleAndWrapsMinusTwoPi = (Refl, Refl)

-- Literal angles that break an invariant of Angle are rejected.
failing "Mismatch between: True and False"
  fractionNotInLowestTerms : Angle 32
  fractionNotInLowestTerms = MkAngle 2 4 Oh Oh Oh Oh

failing "Mismatch between: True and False"
  angleOfTwoPi : Angle 32
  angleOfTwoPi = MkAngle 2 1 Oh Oh Oh Oh

failing "Mismatch between: True and False"
  zeroDenominator : Angle 32
  zeroDenominator = MkAngle 1 0 Oh Oh Oh Oh

failing "Mismatch between: True and False"
  denominatorAbove2To62 : Angle 32
  denominatorAbove2To62 = MkAngle 1 4611686018427387905 Oh Oh Oh Oh

-- angleFromFractionOfPi requires a positive denominator of at most 2^62, even
-- for a fraction that would reduce below 2^62.
failing "Can't find an implementation for So"
  angleWithZeroDenominator : Angle 32
  angleWithZeroDenominator = angleFromFractionOfPi 32 1 0

failing "Can't find an implementation for So"
  angleWithDenominatorAbove2To62 : Angle 64
  angleWithDenominatorAbove2To62 = angleFromFractionOfPi 64 2 9223372036854775808

-- The bit width is part of the type of an angle, so a 32-bit angle is not a
-- 64-bit angle.
failing "Mismatch between"
  angleOfOtherBitWidth : Angle 64
  angleOfOtherBitWidth = angleFromFractionOfPi 32 1 7
