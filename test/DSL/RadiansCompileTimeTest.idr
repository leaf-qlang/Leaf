module DSL.RadiansCompileTimeTest

-- Compile-time checks for Radians. MkRadians accepts only literal angles in
-- [-2π, 2π), a Radians value is determined by its angle, and radiansFromDouble
-- and Radians arithmetic evaluate while a module type checks. A broken check
-- stops the test package from compiling; nothing runs at test time.
--
-- The module imports only DSL.Core, so it also checks that DSL.Core by itself is
-- enough to build Radians values and to prove facts about them.

import DSL.Core

%default total

-- Keep the Idris constants synchronized with the binary64 constants in RadiansRange.smt2.
0 arithmeticRangeProofConstants :
  (DSL.AngleConstants.twoPi = 6.283185307179586, DSL.AngleConstants.fourPi = 12.566370614359172)
arithmeticRangeProofConstants = (Refl, Refl)

-- Rejects a literal angle outside [-2π, 2π).
failing "Can't find an implementation for So False"
  sevenRadians : Radians
  sevenRadians = MkRadians 7.0

-- Accepts the same literal once it is inside [-2π, 2π).
inRangeRadians : Radians
inRangeRadians = MkRadians 6.0

-- Rejects -0.0: the zero angle has the single representation 0.0. The
-- compiler leaves the bounds check on the literal -0.0 unevaluated, so the
-- error names the check rather than So False.
failing "Can't find an implementation for So"
  negativeZeroRadians : Radians
  negativeZeroRadians = MkRadians (-0.0)

-- Accepts the zero angle written as 0.0.
zeroAngleRadians : Radians
zeroAngleRadians = MkRadians 0.0

-- Equality of Doubles cannot check the sign of zero, because Idris treats
-- -0.0 and 0.0 as equal. This check evaluates isNegativeZero instead. Importing
-- the literal -0.0 does not evaluate at compile time; RadiansTest
-- checks it at run time.
angleOf : Radians -> Double
angleOf (MkRadians angle) = angle

-- Negating zero gives 0.0, not -0.0.
negatedZeroIsPositiveZero : isNegativeZero (angleOf (DSL.Core.negate (MkRadians 0.0))) = False
negatedZeroIsPositiveZero = Refl

-- The compiler must evaluate radiansFromDouble to accept each Refl below.
-- This checks that proofs written in modules that import DSL.Core can
-- still compute radiansFromDouble's results.

-- Keeps an angle inside [-2π, 2π) unchanged.
fromDoubleKeepsAngleInsideRange : radiansFromDouble 0.25 = Just (MkRadians 0.25)
fromDoubleKeepsAngleInsideRange = Refl

-- Reduces an angle outside [-2π, 2π) by one period of 4π.
fromDoubleReducesAngleOutsideRange : radiansFromDouble 7.0 = Just (MkRadians (-5.566370614359173))
fromDoubleReducesAngleOutsideRange = Refl

-- Reduces the excluded upper endpoint 2π to the included lower endpoint -2π.
fromDoubleReducesUpperEndpoint : radiansFromDouble DSL.AngleConstants.twoPi = Just (MkRadians (Prelude.negate DSL.AngleConstants.twoPi))
fromDoubleReducesUpperEndpoint = Refl

-- Gives no angle for NaN.
fromDoubleRejectsNaN : radiansFromDouble (0.0 / 0.0) = Nothing
fromDoubleRejectsNaN = Refl

-- The compiler must evaluate Radians arithmetic, including its bounds checks
-- and reduceByOnePeriodIntoSignedTwoPiRange, to accept each Refl below.

literalAdditionReduces : MkRadians 0.25 + MkRadians 0.5 = MkRadians 0.75
literalAdditionReduces = Refl

literalSubtractionReduces : MkRadians 0.75 - MkRadians 0.5 = MkRadians 0.25
literalSubtractionReduces = Refl

literalNegationReduces : DSL.Core.negate (MkRadians 0.25) = MkRadians (-0.25)
literalNegationReduces = Refl

literalAdditionReducesAcrossBothBounds :
  ( MkRadians 4.0 + MkRadians 4.0 = MkRadians (8.0 - DSL.AngleConstants.fourPi)
  , MkRadians (-4.0) + MkRadians (-4.0) = MkRadians (DSL.AngleConstants.fourPi - 8.0)
  )
literalAdditionReducesAcrossBothBounds = (Refl, Refl)

literalSubtractionReducesAcrossBothBounds :
  ( MkRadians 4.0 - MkRadians (-4.0) = MkRadians (8.0 - DSL.AngleConstants.fourPi)
  , MkRadians (-4.0) - MkRadians 4.0 = MkRadians (DSL.AngleConstants.fourPi - 8.0)
  )
literalSubtractionReducesAcrossBothBounds = (Refl, Refl)

literalAdditionReducesUpperEndpoint : DSL.Core.pi + DSL.Core.pi = MkRadians (Prelude.negate DSL.AngleConstants.twoPi)
literalAdditionReducesUpperEndpoint = Refl

literalNegationReducesUpperEndpoint : DSL.Core.negate (MkRadians (Prelude.negate DSL.AngleConstants.twoPi)) = MkRadians (Prelude.negate DSL.AngleConstants.twoPi)
literalNegationReducesUpperEndpoint = Refl

-- A Radians value is determined by its angle: the range proof has a single
-- constructor, so two proofs for the same angle give the same value.
0 rangeProofsForTheSameAngleAgree : (first, second : So (inBounds 0.25)) ->
  MkRadians 0.25 {prf = first} = MkRadians 0.25 {prf = second}
rangeProofsForTheSameAngleAgree Oh Oh = Refl

-- Adding pi to the lower endpoint gives minus pi.
minusTwoPiPlusPiIsMinusPi :
  MkRadians (Prelude.negate DSL.AngleConstants.twoPi) + DSL.Core.pi = MkRadians (Prelude.negate DSL.AngleConstants.onePi)
minusTwoPiPlusPiIsMinusPi = Refl

-- The two lower endpoints add up to zero.
minusTwoPiEndpointsSumToZero :
  MkRadians (Prelude.negate DSL.AngleConstants.twoPi) + MkRadians (Prelude.negate DSL.AngleConstants.twoPi) = MkRadians 0.0
minusTwoPiEndpointsSumToZero = Refl

-- Near the endpoints, a sum that is reduced loses exactly one stored period.
ulpAboveMinusTwoPiSumsToZero :
  MkRadians (Prelude.negate DSL.AngleConstants.twoPi) + MkRadians (Prelude.negate 6.283185307179585) = MkRadians 0.0
ulpAboveMinusTwoPiSumsToZero = Refl

twiceUlpAboveMinusTwoPiIsTwoUlps :
  MkRadians (Prelude.negate 6.283185307179585) + MkRadians (Prelude.negate 6.283185307179585)
    = MkRadians 1.7763568394002505e-15
twiceUlpAboveMinusTwoPiIsTwoUlps = Refl

twiceUlpBelowTwoPiIsMinusTwoUlps :
  MkRadians 6.283185307179585 + MkRadians 6.283185307179585 = MkRadians (Prelude.negate 1.7763568394002505e-15)
twiceUlpBelowTwoPiIsMinusTwoUlps = Refl

-- An angle one ulp inside either endpoint cancels its negation.
ulpInsideEndpointsCancelNegation :
  ( MkRadians (Prelude.negate 6.283185307179585) + DSL.Core.negate (MkRadians (Prelude.negate 6.283185307179585))
  , MkRadians 6.283185307179585 + DSL.Core.negate (MkRadians 6.283185307179585) )
    = (MkRadians 0.0, MkRadians 0.0)
ulpInsideEndpointsCancelNegation = Refl

-- A sum of two pi cancels its negation, and subtracting it from itself gives zero.
piSumCancelsItsNegation :
  ( (DSL.Core.pi + DSL.Core.pi) + DSL.Core.negate (DSL.Core.pi + DSL.Core.pi)
  , (DSL.Core.pi + DSL.Core.pi) - (DSL.Core.pi + DSL.Core.pi) ) = (MkRadians 0.0, MkRadians 0.0)
piSumCancelsItsNegation = Refl

-- An infinite angle has no Radians representation.
infinityImportIsNothing : radiansFromDouble (1.0 / 0.0) = Nothing
infinityImportIsNothing = Refl

negativeInfinityImportIsNothing : radiansFromDouble (-1.0 / 0.0) = Nothing
negativeInfinityImportIsNothing = Refl
