module DSL.Core

import Data.Maybe
import public Data.So

import public DSL.AngleConstants
import public DSL.ReduceModulo4Pi

%default total

||| In [-2π, 2π) and not -0.0, so that every angle has one representation.
public export
inBounds : Double -> Bool
inBounds = inCanonicalSignedTwoPiRange

public export
data Radians : Type where
  MkRadians : (angle : Double) -> {auto 0 prf : So (inBounds angle)} -> Radians

public export
radiansFromRemainder : BoundedRemainder -> Radians
radiansFromRemainder (Element angle bounds) = MkRadians angle {prf = bounds}

public export
radiansFromDouble : Double -> Maybe Radians
radiansFromDouble angle with (isFiniteAngle angle) proof finite
  radiansFromDouble angle | True = Just (radiansFromRemainder (reduceFiniteAngle angle (rewrite finite in Oh)))
  radiansFromDouble angle | False = Nothing

export
0 finiteAngleImportSucceeds : (angle : Double) -> So (isFiniteAngle angle) -> IsJust (radiansFromDouble angle)
finiteAngleImportSucceeds angle valid with (isFiniteAngle angle)
  finiteAngleImportSucceeds angle Oh | True = ItIsJust

||| The converse: NaN and the infinities are rejected.
export
0 nonFiniteAngleImportFails : (angle : Double) -> So (not (isFiniteAngle angle)) -> radiansFromDouble angle = Nothing
nonFiniteAngleImportFails angle notFinite with (isFiniteAngle angle) proof finite
  nonFiniteAngleImportFails angle Oh | False = Refl

-- Binary64 arithmetic on bounded inputs produces values in [-4π, 4π].
-- test/DSL/RadiansRange.smt2 proves that one fold by the stored fourPi
-- brings every rounded result into [-2π, 2π). The stored period differs
-- from mathematical 4π by about 4.9e-16.
public export
reduceByOnePeriodIntoSignedTwoPiRange : Double -> Double
reduceByOnePeriodIntoSignedTwoPiRange angle =
  if angle >= twoPi then angle - fourPi
  else if angle < negate twoPi then angle + fourPi
  else angle

-- Preserve native binary64 rounding on the fast path. On a range failure
-- recompute the phase from the operands in fixed-point units of 2^-1152.
public export
reduceArithmeticResult : Double -> Lazy Integer -> Radians
reduceArithmeticResult raw exactTicks =
  radiansFromRemainder (certifyStoredPeriodReduction (reduceByOnePeriodIntoSignedTwoPiRange raw) exactTicks)

public export
(+) : Radians -> Radians -> Radians
(MkRadians x) + (MkRadians y) = reduceArithmeticResult (x + y) (angleTicks x + angleTicks y)

public export
(-) : Radians -> Radians -> Radians
(MkRadians x) - (MkRadians y) = reduceArithmeticResult (x - y) (angleTicks x - angleTicks y)

public export
negate : Radians -> Radians
negate (MkRadians x) = reduceArithmeticResult (Prelude.negate x) (Prelude.negate (angleTicks x))

public export
Eq Radians where
  (MkRadians x) == (MkRadians y) = x == y

public export
Show Radians where
  show (MkRadians angle) = show angle

public export
data QState
  = Zero
  | One
  | Plus
  | Minus
  | PlusI
  | MinusI

public export
pi : Radians
pi = MkRadians onePi
