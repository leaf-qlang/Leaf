module DSL.ReduceModulo4Pi

import Data.Bits
import public Data.DPair
import public Data.So
import DSL.AngleConstants

%default total

-- Standard trick for reducing doubles without losing precision (Cody–Waite).
-- 4π is split into three parts whose sum is closer to the true 4π than a single
-- Double. Removing k periods as three separate subtractions, largest part first,
-- avoids multiplying the rounding error of a single-Double 4π by k. The high and
-- middle parts are short enough that multiplying them by k gives an exact
-- result, with no rounding, as long as the angle is below the 2^35 cutoff used
-- below. Only the product with the tiny low part can round, and that error is
-- negligible.

public export
fourPiHigh : Double
fourPiHigh = 12.566368103027344

public export
fourPiMiddle : Double
fourPiMiddle = 2.511331331334077e-6

public export
fourPiLow : Double
fourPiLow = 4.978697737517291e-13

-- Rotation angles are taken modulo 4π, the period of the rotation gates, and
-- each angle is represented by its unique value in [-2π, 2π). Zero is always
-- 0.0, never -0.0 (see inCanonicalSignedTwoPiRange).
public export
approximateSignedRemainder : Double -> Double
approximateSignedRemainder angle =
  let magnitude = abs angle
      remainder =
        if magnitude <= twoPi then angle
        else if magnitude < 34359738368.0 then -- 2^35, so |periodCount| < 2^32
          let nearestPeriodCount = floor (angle / fourPi + 0.5)
          in ((angle - nearestPeriodCount * fourPiHigh) - nearestPeriodCount * fourPiMiddle)
               - nearestPeriodCount * fourPiLow
        else
          -- tan has period π. Applying atan to the result gives a quarter-angle
          -- between -π/2 and π/2. Scaling back by four gives a period of 4π.
          -- For large inputs, accuracy depends on the platform's math library.
          4.0 * atan (tan (angle / 4.0))
  in -- A result outside [-twoPi, twoPi) needs one final adjustment.
     -- In particular, twoPi reduces to -twoPi.
     if remainder >= twoPi then remainder - fourPi
     else if remainder < negate twoPi then remainder + fourPi
     else remainder

public export
isFiniteAngle : Double -> Bool
isFiniteAngle angle = -1.7976931348623157e308 <= angle && angle <= 1.7976931348623157e308

public export
inSignedTwoPiRange : Double -> Bool
inSignedTwoPiRange angle = negate twoPi <= angle && angle < twoPi

||| True only for the IEEE value -0.0. It compares equal to 0.0, so its
||| reciprocal, negative infinity, tells the two apart.
public export
isNegativeZero : Double -> Bool
isNegativeZero value = value == 0.0 && 1.0 / value < 0.0

||| In [-2π, 2π) and not -0.0, so that every angle, zero included, has exactly
||| one representation.
public export
inCanonicalSignedTwoPiRange : Double -> Bool
inCanonicalSignedTwoPiRange angle = inSignedTwoPiRange angle && not (isNegativeZero angle)

public export
BoundedRemainder : Type
BoundedRemainder = Subset Double (So . inCanonicalSignedTwoPiRange)

-- A binary64 value is an integer multiple of 2^-1074. Splitting at the
-- binary point twice avoids overflow even for the largest finite Double.
-- The extra precision bounds the accumulated error from the period below
-- 2^-128 radians for every finite binary64 input.
export
angleTicks : Double -> Integer
angleTicks angle =
  let scale : Integer = 1 `shiftL` 576
      whole : Integer = cast angle
      highFraction = (angle - cast whole) * cast scale
      high : Integer = cast highFraction
      low : Integer = cast ((highFraction - cast high) * cast scale)
  in (whole * scale + high) * scale + low

-- floor(4π * 2^1152), obtained from π = 16 atan(1/5) - 4 atan(1/239).
truePeriodTicks : Integer
truePeriodTicks = 0xc90fdaa22168c234c4c6628b80dc1cd129024e088a67cc74020bbea63b139b22514a08798e3404ddef9519b3cd3a431b302b0a6df25f14374fe1356d6d51c245e485b576625e7ec6f44c42e9a637ed6b0bff5cb6f406b7edee386bfb5a899fa5ae9f24117c4b1fe649286651ece45b3dc2007cb8a163bf0598da48361c55d39a69163fa8fd24cf5f83655d23dca3ad961

-- The upper endpoint has coordinate +2π for rounding and canonical value -2π.
record RoundingEndpoint where
  constructor Endpoint
  coordinate : Double
  ticks : Integer
  boundedValue : BoundedRemainder

nearestEndpoint : Integer -> RoundingEndpoint -> RoundingEndpoint -> BoundedRemainder
nearestEndpoint target lower upper =
  let low = lower.ticks
      high = upper.ticks
  in case compare (target - low) (high - target) of
       LT => lower.boundedValue
       GT => upper.boundedValue
       EQ => if high <= low || (low `div` (high - low)) `mod` 2 == 0
                then lower.boundedValue else upper.boundedValue

-- Refine a bracket of certified values until its endpoints are adjacent.
-- 1100 halvings cover the binary64 range from 4π down through the subnormals.
roundBetweenEndpoints : Nat -> Integer -> RoundingEndpoint -> RoundingEndpoint -> BoundedRemainder
roundBetweenEndpoints Z target lower upper = nearestEndpoint target lower upper
roundBetweenEndpoints (S fuel) target lower upper =
  let middle = (lower.coordinate + upper.coordinate) / 2
  in if middle <= lower.coordinate || upper.coordinate <= middle then nearestEndpoint target lower upper
     else case decSo (inCanonicalSignedTwoPiRange middle) of
       No _ => nearestEndpoint target lower upper
       Yes bounds =>
         let midpoint = Endpoint middle (angleTicks middle) (Element middle bounds)
         in case compare target midpoint.ticks of
              LT => roundBetweenEndpoints fuel target lower midpoint
              EQ => midpoint.boundedValue
              GT => roundBetweenEndpoints fuel target midpoint upper

||| Round a fixed-point phase on the circle using only certified endpoints.
||| Both the stored binary64 period and the high-precision period use 2^-1152 units.
roundModularAngle : (ticks, period : Integer) -> {auto 0 positive : So (period > 0)} -> BoundedRemainder
roundModularAngle ticks period =
  let unsigned = ticks `mod` period
      signed = if 2 * unsigned >= period then unsigned - period else unsigned
      seam = Element (negate twoPi) Oh
  in roundBetweenEndpoints 1100 signed
       (Endpoint (negate twoPi) (angleTicks (negate twoPi)) seam)
       (Endpoint twoPi (angleTicks twoPi) seam)

||| Accept the fast floating-point result when it is in range. The independent
||| integer reduction is evaluated only if a platform operation misses the range.
||| A result of -0.0 becomes 0.0, the single representation of zero.
public export
certifyAngleReduction : (candidate : Double) -> Lazy BoundedRemainder -> BoundedRemainder
certifyAngleReduction candidate reference with (inCanonicalSignedTwoPiRange candidate) proof bounds
  certifyAngleReduction candidate reference | True = Element candidate (rewrite bounds in Oh)
  certifyAngleReduction candidate reference | False = if isNegativeZero candidate then Element 0.0 Oh else reference

public export
certifyStoredPeriodReduction : Double -> Lazy Integer -> BoundedRemainder
certifyStoredPeriodReduction candidate exactTicks =
  certifyAngleReduction candidate (roundModularAngle exactTicks (angleTicks fourPi))

||| Independent fixed-point reduction for finite inputs, including when a
||| platform math library fails to produce an in-range remainder.
export
referenceSignedRemainder : (angle : Double) -> (0 finite : So (isFiniteAngle angle)) -> BoundedRemainder
referenceSignedRemainder angle finite = roundModularAngle (angleTicks angle) truePeriodTicks

public export
reduceFiniteAngle : (angle : Double) -> (0 finite : So (isFiniteAngle angle)) -> BoundedRemainder
reduceFiniteAngle angle finite =
  certifyAngleReduction (approximateSignedRemainder angle) (referenceSignedRemainder angle finite)

public export
reduceIntoSignedTwoPiRange : Double -> Double
reduceIntoSignedTwoPiRange angle with (isFiniteAngle angle) proof finite
  reduceIntoSignedTwoPiRange angle | True = (reduceFiniteAngle angle (rewrite finite in Oh)).fst
  reduceIntoSignedTwoPiRange angle | False = angle - angle
