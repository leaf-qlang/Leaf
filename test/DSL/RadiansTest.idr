module DSL.RadiansTest

-- Compile-time checks of facts that the Radians type in DSL.Core already
-- enforces, so no proof in src/DSL states them. A broken check stops the test
-- package from compiling; nothing runs at test time.

import DSL.Core

%default total

angleOf : Radians -> Double
angleOf (MkRadians angle) = angle

-- Every Radians value carries the range proof of its angle, so code that
-- unpacks one, such as the Radians arithmetic, needs no further range check.
0 everyAngleIsInRange : (value : Radians) -> So (inBounds (angleOf value))
everyAngleIsInRange (MkRadians angle {prf}) = prf

-- A Radians value is determined by its angle: the range proof has a single
-- constructor, so two proofs for the same angle give the same value.
0 rangeProofsForTheSameAngleAgree : (first, second : So (inBounds 0.25)) ->
  MkRadians 0.25 {prf = first} = MkRadians 0.25 {prf = second}
rangeProofsForTheSameAngleAgree Oh Oh = Refl
