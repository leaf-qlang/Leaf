module DSL.Angle

%default total

--------------------------------------------------------------------------------
-- Angles of gates
--
-- An angle is a signed integer whose full range is one period of 4π: the raw
-- value r of a w-bit angle stands for r·4π/2^w. So the raw values
-- [-2^(w-1), 2^(w-1)) cover [-2π, 2π), and integer wrap-around reduces every
-- result modulo 4π. The period is 4π, not 2π, because gates such as RX(θ)
-- repeat only every 4π: RX(θ + 2π) = -RX(θ), and under a control that sign is
-- an observable relative phase.
--------------------------------------------------------------------------------

public export
data Angle32 : Type where
  MkAngle32 : (angle : Int32) -> Angle32

public export
data Angle64 : Type where
  MkAngle64 : (angle : Int64) -> Angle64

public export
interface Int4PiAngle angle where
  -- The width w of the angle in bits.
  angleBitWidth : Nat
  -- The raw value of the angle, in [-2^(w-1), 2^(w-1)).
  rawAngle : angle -> Integer
  -- The angle of a raw value, reduced modulo 2^w, which is modulo 4π.
  angleFromRawAngle : Integer -> angle
  -- π, whose raw value is 2^(w-2).
  piAngle : angle

public export
Int4PiAngle Angle32 where
  angleBitWidth = 32
  rawAngle (MkAngle32 x) = cast x
  angleFromRawAngle x = MkAngle32 (fromInteger x)
  piAngle = MkAngle32 0x40000000

public export
Int4PiAngle Angle64 where
  angleBitWidth = 64
  rawAngle (MkAngle64 x) = cast x
  angleFromRawAngle x = MkAngle64 (fromInteger x)
  piAngle = MkAngle64 0x4000000000000000

-- Idris uses this hint when it needs an Int4PiAngle implementation for an
-- angle type that nothing fixes. That is the case for a circuit without
-- angles, which has the same inverse and the same OpenQASM output for every
-- angle type, so there the choice changes nothing. It is also the case for a
-- circuit whose angles are all generic, such as piAngle, halfPiAngle or
-- angleFromRawAngle r. Such a circuit gets 32-bit angles: its OpenQASM output
-- uses angle[32], and angleFromRawAngle 1 is 4π/2^32, not 4π/2^64. A type
-- annotation, such as Circuit Angle64, selects 64-bit angles instead.
%defaulthint
public export
angle32WhenNoAngleIsUsed : Int4PiAngle Angle32
angle32WhenNoAngleIsUsed = %search

-- Negating -2π gives -2π again, which is 2π modulo 4π.
public export
negateAngle : Int4PiAngle angle => angle -> angle
negateAngle theta = angleFromRawAngle (negate (rawAngle theta))

public export
halfPiAngle : Int4PiAngle angle => angle
halfPiAngle = angleFromRawAngle (rawAngle (the angle piAngle) `div` 2)

-- The angle in radians. The raw value of π is a power of 2, so the only
-- roundings are that of the raw value, for an angle wider than 53 bits, and
-- that of the product with π. So a 64-bit angle just below 2π may give 2π.
public export
angleInRadians : Int4PiAngle angle => angle -> Double
angleInRadians theta = cast (rawAngle theta) / cast (rawAngle (the angle piAngle)) * Prelude.pi
