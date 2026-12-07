module DSL.AngleCompileTimeTest

-- Compile-time checks for DSL.Angle: angleFromFractionOfPi reduces a fraction
-- of π modulo 4π into [-2π, 2π) and to lowest terms, and the invariants of
-- Angle reject a literal angle that breaks them.
--
-- Each equation is proved by Refl, so it must hold by evaluation alone; a test
-- also fails if a function it evaluates stops being public export. Each
-- rejection sits in a failing block, which the compiler accepts only if the
-- code inside fails to type check with the expected error.
--
-- A broken check stops the test package from compiling; nothing runs at test time.

import DSL.Angle

%default total

-- A fraction in lowest terms inside [-2π, 2π) is kept as it is.
fractionInLowestTermsIsKept : angleFromFractionOfPi 32 3 7 = MkAngle 3 7 32 Oh Oh Oh Oh Oh
fractionInLowestTermsIsKept = Refl

-- Numerator and denominator are divided by their greatest common divisor.
fractionIsReducedToLowestTerms : angleFromFractionOfPi 32 6 42 = MkAngle 1 7 32 Oh Oh Oh Oh Oh
fractionIsReducedToLowestTerms = Refl

-- 0 has the single representation 0/1.
zeroHasDenominatorOne : angleFromFractionOfPi 32 0 5 = MkAngle 0 1 32 Oh Oh Oh Oh Oh
zeroHasDenominatorOne = Refl

-- Angles outside [-2π, 2π) are reduced modulo 4π: 2π becomes -2π, 9π/4
-- becomes -7π/4, and -9π/4 becomes 7π/4.
anglesAreReducedModuloFourPi :
  ( angleFromFractionOfPi 32 2 1 = MkAngle (-2) 1 32 Oh Oh Oh Oh Oh
  , angleFromFractionOfPi 32 9 4 = MkAngle (-7) 4 32 Oh Oh Oh Oh Oh
  , angleFromFractionOfPi 32 (-9) 4 = MkAngle 7 4 32 Oh Oh Oh Oh Oh
  )
anglesAreReducedModuloFourPi = (Refl, Refl, Refl)

-- Large denominators, up to the largest one, 2^62, reduce quickly while Idris
-- type checks.
largeDenominatorReduces :
  ( angleFromFractionOfPi 64 2 4611686018427387904 = MkAngle 1 2305843009213693952 64 Oh Oh Oh Oh Oh
  , angleFromFractionOfPi 64 (-3) 4611686018427387904 = MkAngle (-3) 4611686018427387904 64 Oh Oh Oh Oh Oh
  )
largeDenominatorReduces = (Refl, Refl)

-- Negation keeps the bit width; -2π, which is 2π modulo 4π, is its own negation.
negationKeepsBitWidthAndWrapsMinusTwoPi :
  ( negateAngle (MkAngle 3 7 64 Oh Oh Oh Oh Oh) = MkAngle (-3) 7 64 Oh Oh Oh Oh Oh
  , negateAngle (MkAngle (-2) 1 32 Oh Oh Oh Oh Oh) = MkAngle (-2) 1 32 Oh Oh Oh Oh Oh
  )
negationKeepsBitWidthAndWrapsMinusTwoPi = (Refl, Refl)

-- π/2 takes the bit width of the given angle.
halfPiTakesBitWidthOfGivenAngle :
  halfPiAngleWithBitWidthOf (MkAngle 3 7 64 Oh Oh Oh Oh Oh) = MkAngle 1 2 64 Oh Oh Oh Oh Oh
halfPiTakesBitWidthOfGivenAngle = Refl

-- Literal angles that break an invariant of Angle are rejected.
failing "Mismatch between: True and False"
  fractionNotInLowestTerms : Angle
  fractionNotInLowestTerms = MkAngle 2 4 32 Oh Oh Oh Oh Oh

failing "Mismatch between: True and False"
  angleOfTwoPi : Angle
  angleOfTwoPi = MkAngle 2 1 32 Oh Oh Oh Oh Oh

failing "Mismatch between: True and False"
  zeroDenominator : Angle
  zeroDenominator = MkAngle 1 0 32 Oh Oh Oh Oh Oh

failing "Mismatch between: True and False"
  denominatorAbove2To62 : Angle
  denominatorAbove2To62 = MkAngle 1 4611686018427387905 32 Oh Oh Oh Oh Oh

failing "Mismatch between: True and False"
  bitWidthBelow32 : Angle
  bitWidthBelow32 = MkAngle 1 7 16 Oh Oh Oh Oh Oh

-- angleFromFractionOfPi requires a positive denominator of at most 2^62 and a
-- valid bit width, even for a fraction that would reduce below 2^62.
failing "Can't find an implementation for So"
  angleWithZeroDenominator : Angle
  angleWithZeroDenominator = angleFromFractionOfPi 32 1 0

failing "Can't find an implementation for So"
  angleWithDenominatorAbove2To62 : Angle
  angleWithDenominatorAbove2To62 = angleFromFractionOfPi 64 2 9223372036854775808

failing "Can't find an implementation for So"
  angleWithBitWidthBelow32 : Angle
  angleWithBitWidthBelow32 = angleFromFractionOfPi 16 1 7

failing "Can't find an implementation for So"
  angleWithBitWidthAbove64 : Angle
  angleWithBitWidthAbove64 = angleFromFractionOfPi 128 1 7
