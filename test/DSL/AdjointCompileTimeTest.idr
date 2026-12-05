module DSL.AdjointCompileTimeTest

-- Compile-time checks for DSL.Adjoint: adjointUnitary maps every gate to its
-- inverse.
--
-- Each equation is proved by Refl, so it must hold by evaluation alone; a test
-- also fails if a function it evaluates stops being public export. Selected
-- wrong equations sit in failing blocks to show that Refl does not accept
-- every equation. Expected values are written out in full: Idris may stop
-- reducing when one side of an equation is the name of a top-level definition.
--
-- A broken check stops the test package from compiling; nothing runs at test time.

import Data.Fin
import Data.Vect
import DSL.Adjoint
import DSL.Angle
import DSL.Core
import DSL.Gates

%default total

-- Self-adjoint single-wire gates are unchanged, for any wire.
adjointOfSelfAdjointSingleWireGates : {n : Nat} -> (q : Fin n) ->
  ( adjointUnitary (Id q) = Id q
  , adjointUnitary (X q) = X q
  , adjointUnitary (Y q) = Y q
  , adjointUnitary (Z q) = Z q
  , adjointUnitary (H q) = H q
  )
adjointOfSelfAdjointSingleWireGates q = (Refl, Refl, Refl, Refl, Refl)

-- Phase-type gates map to their daggered versions and back, for any wire.
adjointOfPhaseGatesSwapsDaggeredVersions : {n : Nat} -> (q : Fin n) ->
  ( adjointUnitary (S q) = SDG q
  , adjointUnitary (SDG q) = S q
  , adjointUnitary (T q) = TDG q
  , adjointUnitary (TDG q) = T q
  , adjointUnitary (SX q) = SXDG q
  , adjointUnitary (SXDG q) = SX q
  )
adjointOfPhaseGatesSwapsDaggeredVersions q = (Refl, Refl, Refl, Refl, Refl, Refl)

-- Rejects an equation claiming that S is self-adjoint.
failing "Mismatch between"
  adjointOfSIsS : adjointUnitary (S {n = 1} 0) = S 0
  adjointOfSIsS = Refl

-- Taking the adjoint twice returns the original phase gate.
adjointOfAdjointOfSIsS : {n : Nat} -> (q : Fin n) ->
  adjointUnitary (adjointUnitary (S q)) = S q
adjointOfAdjointOfSIsS q = Refl

-- Single-wire rotations negate their angle, for any angle type, angle and
-- wire. The angle and its type stay symbolic.
adjointOfRotationsNegateAngle : Int4PiAngle angle => {n : Nat} -> (theta : angle) -> (q : Fin n) ->
  ( adjointUnitary (RX theta q) = RX (negateAngle theta) q
  , adjointUnitary (RY theta q) = RY (negateAngle theta) q
  , adjointUnitary (RZ theta q) = RZ (negateAngle theta) q
  )
adjointOfRotationsNegateAngle theta q = (Refl, Refl, Refl)

-- Concrete rotation adjoints evaluate the integer arithmetic of the angle
-- during type checking, for both angle widths.
adjointOfLiteralRotationsReduces :
  ( adjointUnitary (RX {n = 1} (MkAngle32 1) 0) = RX (MkAngle32 (-1)) 0
  , adjointUnitary (RY {n = 1} (MkAngle32 1) 0) = RY (MkAngle32 (-1)) 0
  , adjointUnitary (RZ {n = 1} (MkAngle32 1) 0) = RZ (MkAngle32 (-1)) 0
  , adjointUnitary (RX {n = 1} (MkAngle64 1) 0) = RX (MkAngle64 (-1)) 0
  )
adjointOfLiteralRotationsReduces = (Refl, Refl, Refl, Refl)

-- -2π, the lowest angle of each width, is 2π modulo 4π, so negating it wraps
-- around to -2π.
adjointOfRotationByMinusTwoPiWrapsAround :
  ( adjointUnitary (RX {n = 1} (MkAngle32 (-2147483648)) 0) = RX (MkAngle32 (-2147483648)) 0
  , adjointUnitary (RX {n = 1} (MkAngle64 (-9223372036854775808)) 0)
      = RX (MkAngle64 (-9223372036854775808)) 0
  )
adjointOfRotationByMinusTwoPiWrapsAround = (Refl, Refl)

-- A global phase negates its angle, for any angle and register width.
adjointOfGlobalPhaseNegatesAngle : Int4PiAngle angle => {n : Nat} -> (theta : angle) ->
  adjointUnitary (GPHASE {n} theta) = GPHASE (negateAngle theta)
adjointOfGlobalPhaseNegatesAngle theta = Refl

-- A phase gate negates its angle and keeps its wire.
adjointOfPhaseGateNegatesAngle : Int4PiAngle angle => {n : Nat} -> (lambda : angle) -> (q : Fin n) ->
  adjointUnitary (P lambda q) = P (negateAngle lambda) q
adjointOfPhaseGateNegatesAngle lambda q = Refl

-- A controlled global phase keeps its controls and negates the angle.
adjointOfControlledGlobalPhaseKeepsControls :
  adjointUnitary (the (UnitaryGate Angle32 1) (Controlled [0] [One] (GPHASE (MkAngle32 1))))
    = Controlled [0] [One] (GPHASE (MkAngle32 (-1)))
adjointOfControlledGlobalPhaseKeepsControls = Refl

-- U and U3 negate their angles and swap φ with λ, for any angle type.
adjointOfUAndU3NegateAnglesAndSwapPhiWithLambda :
  Int4PiAngle angle => {n : Nat} -> (theta, phi, lambda : angle) -> (q : Fin n) ->
  ( adjointUnitary (U theta phi lambda q) = U (negateAngle theta) (negateAngle lambda) (negateAngle phi) q
  , adjointUnitary (U3 theta phi lambda q) = U3 (negateAngle theta) (negateAngle lambda) (negateAngle phi) q
  )
adjointOfUAndU3NegateAnglesAndSwapPhiWithLambda theta phi lambda q = (Refl, Refl)

-- OpenQASM's U2 is U3 with first angle π/2, whose raw value is 2^29 for a 32-bit
-- angle and 2^61 for a 64-bit angle. Both representations have the same adjoint.
adjointOfU2MatchesU3For32BitAngles : {n : Nat} -> (phi, lambda : Angle32) -> (q : Fin n) ->
  adjointUnitary (U2 phi lambda q) = adjointUnitary (U3 (MkAngle32 536870912) phi lambda q)
adjointOfU2MatchesU3For32BitAngles phi lambda q = Refl

adjointOfU2MatchesU3For64BitAngles : {n : Nat} -> (phi, lambda : Angle64) -> (q : Fin n) ->
  adjointUnitary (U2 phi lambda q) = adjointUnitary (U3 (MkAngle64 2305843009213693952) phi lambda q)
adjointOfU2MatchesU3For64BitAngles phi lambda q = Refl

-- The controlled form retains both wires and the U3 phase convention.
adjointOfCU2MatchesCU3For32BitAngles : {n : Nat} -> (phi, lambda : Angle32) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (CU2 phi lambda c t) = adjointUnitary (CU3 (MkAngle32 536870912) phi lambda c t)
adjointOfCU2MatchesCU3For32BitAngles phi lambda c t = Refl

adjointOfCU2MatchesCU3For64BitAngles : {n : Nat} -> (phi, lambda : Angle64) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (CU2 phi lambda c t) = adjointUnitary (CU3 (MkAngle64 2305843009213693952) phi lambda c t)
adjointOfCU2MatchesCU3For64BitAngles phi lambda c t = Refl

-- CU3 negates its angles and swaps φ with λ, keeping both wires.
adjointOfCU3NegatesAnglesAndSwapsPhiWithLambda :
  Int4PiAngle angle => {n : Nat} -> (theta, phi, lambda : angle) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (CU3 theta phi lambda c t) = CU3 (negateAngle theta) (negateAngle lambda) (negateAngle phi) c t
adjointOfCU3NegatesAnglesAndSwapsPhiWithLambda theta phi lambda c t = Refl

-- CU negates all four angles and swaps φ with λ, keeping both wires.
adjointOfCUNegatesAnglesAndSwapsPhiWithLambda :
  Int4PiAngle angle => {n : Nat} -> (theta, phi, lambda, gamma : angle) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (CU theta phi lambda gamma c t)
    = CU (negateAngle theta) (negateAngle lambda) (negateAngle phi) (negateAngle gamma) c t
adjointOfCUNegatesAnglesAndSwapsPhiWithLambda theta phi lambda gamma c t = Refl

-- A controlled phase gate negates its angle and keeps both wires.
adjointOfControlledPhaseGateNegatesAngle : Int4PiAngle angle => {n : Nat} -> (lambda : angle) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (CP lambda c t) = CP (negateAngle lambda) c t
adjointOfControlledPhaseGateNegatesAngle lambda c t = Refl

-- Self-adjoint two-wire gates keep their operands in order.
adjointOfSelfAdjointTwoWireGates : {n : Nat} -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  ( adjointUnitary (CX c t) = CX c t
  , adjointUnitary (CZ c t) = CZ c t
  , adjointUnitary (SWAP c t) = SWAP c t
  )
adjointOfSelfAdjointTwoWireGates c t = (Refl, Refl, Refl)

-- Controlled phase gates map to their daggered versions on the same wires.
adjointOfControlledPhaseGatesSwapsDaggeredVersions : {n : Nat} -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  ( adjointUnitary (CS c t) = CSDG c t
  , adjointUnitary (CT c t) = CTDG c t
  , adjointUnitary (CSX c t) = CSXDG c t
  )
adjointOfControlledPhaseGatesSwapsDaggeredVersions c t = (Refl, Refl, Refl)

-- Two-wire rotations negate their angle and keep their operands.
adjointOfTwoWireRotationsNegateAngle : Int4PiAngle angle => {n : Nat} -> (theta : angle) ->
  (c, t : Fin n) -> {auto 0 neq : Not (c = t)} ->
  ( adjointUnitary (CRZ theta c t) = CRZ (negateAngle theta) c t
  , adjointUnitary (RZZ theta c t) = RZZ (negateAngle theta) c t
  )
adjointOfTwoWireRotationsNegateAngle theta c t = (Refl, Refl)

-- Three-wire primitives are self-adjoint.
adjointOfThreeWirePrimitives :
  ( adjointUnitary (CCX {n = 3} 0 1 2) = CCX 0 1 2
  , adjointUnitary (CSWAP {n = 3} 0 1 2) = CSWAP 0 1 2
  )
adjointOfThreeWirePrimitives = (Refl, Refl)

-- The adjoint of a Controlled gate keeps its controls and takes the adjoint of
-- the inner gate.
adjointOfControlledGateKeepsControls :
  adjointUnitary (the (UnitaryGate Angle32 2) (Controlled [0] [One] (S 1)))
    = Controlled [0] [One] (SDG 1)
adjointOfControlledGateKeepsControls = Refl

-- The adjoint reaches through nested controls to the innermost gate.
adjointOfNestedControlledGateReachesInnermostGate :
  adjointUnitary (the (UnitaryGate Angle32 3) (Controlled [0] [Zero] (Controlled [1] [One] (S 2))))
    = Controlled [0] [Zero] (Controlled [1] [One] (SDG 2))
adjointOfNestedControlledGateReachesInnermostGate = Refl

-- Rejects an equation in which the adjoint drops an outer control.
failing "Mismatch between"
  adjointOfControlledGateDropsControls :
    adjointUnitary (the (UnitaryGate Angle32 2) (Controlled [0] [One] (S 1))) = SDG 1
  adjointOfControlledGateDropsControls = Refl
