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

-- Single-wire rotations negate their angle, for any angle and wire. The angle
-- stays symbolic, so no floating-point arithmetic runs during type checking.
adjointOfRotationsNegateAngle : {n : Nat} -> (theta : Radians) -> (q : Fin n) ->
  ( adjointUnitary (RX theta q) = RX (-theta) q
  , adjointUnitary (RY theta q) = RY (-theta) q
  , adjointUnitary (RZ theta q) = RZ (-theta) q
  )
adjointOfRotationsNegateAngle theta q = (Refl, Refl, Refl)

-- Concrete rotation adjoints evaluate the angle arithmetic and its bounds
-- check during type checking.
adjointOfLiteralRotationsReduces :
  ( adjointUnitary (RX {n = 1} (MkRadians 0.25) 0) = RX (MkRadians (-0.25)) 0
  , adjointUnitary (RY {n = 1} (MkRadians 0.25) 0) = RY (MkRadians (-0.25)) 0
  , adjointUnitary (RZ {n = 1} (MkRadians 0.25) 0) = RZ (MkRadians (-0.25)) 0
  )
adjointOfLiteralRotationsReduces = (Refl, Refl, Refl)

-- A global phase negates its angle, for any angle and register width.
adjointOfGlobalPhaseNegatesAngle : {n : Nat} -> (theta : Radians) ->
  adjointUnitary (GPHASE {n} theta) = GPHASE (-theta)
adjointOfGlobalPhaseNegatesAngle theta = Refl

-- A phase gate negates its angle and keeps its wire.
adjointOfPhaseGateNegatesAngle : {n : Nat} -> (lambda : Radians) -> (q : Fin n) ->
  adjointUnitary (P lambda q) = P (-lambda) q
adjointOfPhaseGateNegatesAngle lambda q = Refl

-- A controlled global phase keeps its controls and negates the angle.
adjointOfControlledGlobalPhaseKeepsControls :
  adjointUnitary (the (UnitaryGate 1) (Controlled [0] [One] (GPHASE (MkRadians 0.25))))
    = Controlled [0] [One] (GPHASE (MkRadians (-0.25)))
adjointOfControlledGlobalPhaseKeepsControls = Refl

-- OpenQASM's U2 is U3 with first angle π/2. Both representations have the same adjoint.
adjointOfU2MatchesU3 : {n : Nat} -> (phi, lambda : Radians) -> (q : Fin n) ->
  adjointUnitary (U2 phi lambda q) = adjointUnitary (U3 (MkRadians (DSL.AngleConstants.onePi / 2)) phi lambda q)
adjointOfU2MatchesU3 phi lambda q = Refl

-- The controlled form retains both wires and the U3 phase convention.
adjointOfCU2MatchesCU3 : {n : Nat} -> (phi, lambda : Radians) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (CU2 phi lambda c t) = adjointUnitary (CU3 (MkRadians (DSL.AngleConstants.onePi / 2)) phi lambda c t)
adjointOfCU2MatchesCU3 phi lambda c t = Refl

-- The input phase 1e-16 survives the first adjoint for both gate forms.
smallU2PhaseIsPreserved :
  ( adjointUnitary (U2 {n = 1} (MkRadians 1.0e-16) (MkRadians 0.0) 0) =
    U3 (MkRadians (Prelude.negate (DSL.AngleConstants.onePi / 2))) (MkRadians 0.0) (MkRadians (-1.0e-16)) 0
  , adjointUnitary (CU2 {n = 2} (MkRadians 1.0e-16) (MkRadians 0.0) 0 1) =
    CU3 (MkRadians (Prelude.negate (DSL.AngleConstants.onePi / 2))) (MkRadians 0.0) (MkRadians (-1.0e-16)) 0 1 )
smallU2PhaseIsPreserved = (Refl, Refl)

-- CU negates all four angles and swaps φ with λ, keeping both wires.
adjointOfCUNegatesAnglesAndSwapsPhiWithLambda : {n : Nat} -> (theta, phi, lambda, gamma : Radians) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (CU theta phi lambda gamma c t) = CU (-theta) (-lambda) (-phi) (-gamma) c t
adjointOfCUNegatesAnglesAndSwapsPhiWithLambda theta phi lambda gamma c t = Refl

-- A controlled phase gate negates its angle and keeps both wires.
adjointOfControlledPhaseGateNegatesAngle : {n : Nat} -> (lambda : Radians) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (CP lambda c t) = CP (-lambda) c t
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
adjointOfTwoWireRotationsNegateAngle : {n : Nat} -> (theta : Radians) ->
  (c, t : Fin n) -> {auto 0 neq : Not (c = t)} ->
  ( adjointUnitary (CRZ theta c t) = CRZ (-theta) c t
  , adjointUnitary (RZZ theta c t) = RZZ (-theta) c t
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
  adjointUnitary (the (UnitaryGate 2) (Controlled [0] [One] (S 1)))
    = Controlled [0] [One] (SDG 1)
adjointOfControlledGateKeepsControls = Refl

-- The adjoint reaches through nested controls to the innermost gate.
adjointOfNestedControlledGateReachesInnermostGate :
  adjointUnitary (the (UnitaryGate 3) (Controlled [0] [Zero] (Controlled [1] [One] (S 2))))
    = Controlled [0] [Zero] (Controlled [1] [One] (SDG 2))
adjointOfNestedControlledGateReachesInnermostGate = Refl

-- Rejects an equation in which the adjoint drops an outer control.
failing "Mismatch between"
  adjointOfControlledGateDropsControls :
    adjointUnitary (the (UnitaryGate 2) (Controlled [0] [One] (S 1))) = SDG 1
  adjointOfControlledGateDropsControls = Refl
