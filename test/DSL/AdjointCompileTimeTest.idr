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
import DSL.Classical
import DSL.Core
import DSL.Gates

%default total

-- Self-adjoint single-wire gates are unchanged, for any wire.
adjointOfSelfAdjointSingleWireGates : {0 ctx : ClassicalContext} -> {n : Nat} -> (q : Fin n) ->
  ( adjointUnitary (Id {ctx} q) = Id q
  , adjointUnitary (X {ctx} q) = X q
  , adjointUnitary (Y {ctx} q) = Y q
  , adjointUnitary (Z {ctx} q) = Z q
  , adjointUnitary (H {ctx} q) = H q
  )
adjointOfSelfAdjointSingleWireGates q = (Refl, Refl, Refl, Refl, Refl)

-- Phase-type gates map to their daggered versions and back, for any wire.
adjointOfPhaseGatesSwapsDaggeredVersions : {0 ctx : ClassicalContext} -> {n : Nat} -> (q : Fin n) ->
  ( adjointUnitary (S {ctx} q) = SDG q
  , adjointUnitary (SDG {ctx} q) = S q
  , adjointUnitary (T {ctx} q) = TDG q
  , adjointUnitary (TDG {ctx} q) = T q
  , adjointUnitary (SX {ctx} q) = SXDG q
  , adjointUnitary (SXDG {ctx} q) = SX q
  )
adjointOfPhaseGatesSwapsDaggeredVersions q = (Refl, Refl, Refl, Refl, Refl, Refl)

-- Rejects an equation claiming that S is self-adjoint.
failing "Mismatch between"
  adjointOfSIsS : adjointUnitary (S {ctx = []} {n = 1} 0) = S 0
  adjointOfSIsS = Refl

-- Taking the adjoint twice returns the original phase gate.
adjointOfAdjointOfSIsS : {0 ctx : ClassicalContext} -> {n : Nat} -> (q : Fin n) ->
  adjointUnitary (adjointUnitary (S {ctx} q)) = S q
adjointOfAdjointOfSIsS q = Refl

-- Single-wire rotations negate their angle, for any angle and wire. The angle
-- stays symbolic.
adjointOfRotationsNegateAngle : {0 ctx : ClassicalContext} -> {n : Nat} -> (theta : AngleExpr ctx) -> (q : Fin n) ->
  ( adjointUnitary (RX theta q) = RX (negateAngleExpr theta) q
  , adjointUnitary (RY theta q) = RY (negateAngleExpr theta) q
  , adjointUnitary (RZ theta q) = RZ (negateAngleExpr theta) q
  )
adjointOfRotationsNegateAngle theta q = (Refl, Refl, Refl)

-- Concrete rotation adjoints evaluate the arithmetic of the angle during type
-- checking, and keep its bit width.
adjointOfLiteralRotationsReduces :
  ( adjointUnitary (RX {ctx = []} {n = 1} (Const (angleFromFractionOfPi 32 1 7)) 0) = RX (Const (MkAngle (-1) 7 32 Oh Oh Oh Oh Oh)) 0
  , adjointUnitary (RY {ctx = []} {n = 1} (Const (angleFromFractionOfPi 32 1 7)) 0) = RY (Const (MkAngle (-1) 7 32 Oh Oh Oh Oh Oh)) 0
  , adjointUnitary (RZ {ctx = []} {n = 1} (Const (angleFromFractionOfPi 32 1 7)) 0) = RZ (Const (MkAngle (-1) 7 32 Oh Oh Oh Oh Oh)) 0
  , adjointUnitary (RX {ctx = []} {n = 1} (Const (angleFromFractionOfPi 64 1 7)) 0) = RX (Const (MkAngle (-1) 7 64 Oh Oh Oh Oh Oh)) 0
  )
adjointOfLiteralRotationsReduces = (Refl, Refl, Refl, Refl)

-- -2π, the lowest angle, is 2π modulo 4π, so negating it wraps around to -2π.
adjointOfRotationByMinusTwoPiWrapsAround :
  adjointUnitary (RX {ctx = []} {n = 1} (Const (angleFromFractionOfPi 32 (-2) 1)) 0) = RX (Const (MkAngle (-2) 1 32 Oh Oh Oh Oh Oh)) 0
adjointOfRotationByMinusTwoPiWrapsAround = Refl

-- A global phase negates its angle, for any angle and register width.
adjointOfGlobalPhaseNegatesAngle : {0 ctx : ClassicalContext} -> {n : Nat} -> (theta : AngleExpr ctx) ->
  adjointUnitary (GPHASE {n} theta) = GPHASE (negateAngleExpr theta)
adjointOfGlobalPhaseNegatesAngle theta = Refl

-- A phase gate negates its angle and keeps its wire.
adjointOfPhaseGateNegatesAngle : {0 ctx : ClassicalContext} -> {n : Nat} -> (lambda : AngleExpr ctx) -> (q : Fin n) ->
  adjointUnitary (P lambda q) = P (negateAngleExpr lambda) q
adjointOfPhaseGateNegatesAngle lambda q = Refl

-- A controlled global phase keeps its controls and negates the angle.
adjointOfControlledGlobalPhaseKeepsControls :
  adjointUnitary (the (UnitaryGate [] 1) (Controlled [0] [One] (GPHASE (Const (angleFromFractionOfPi 32 1 7)))))
    = Controlled [0] [One] (GPHASE (Const (angleFromFractionOfPi 32 (-1) 7)))
adjointOfControlledGlobalPhaseKeepsControls = Refl

-- U and U3 negate their angles and swap φ with λ, for any angles.
adjointOfUAndU3NegateAnglesAndSwapPhiWithLambda :
  {0 ctx : ClassicalContext} -> {n : Nat} -> (theta, phi, lambda : AngleExpr ctx) -> (q : Fin n) ->
  ( adjointUnitary (U theta phi lambda q) = U (negateAngleExpr theta) (negateAngleExpr lambda) (negateAngleExpr phi) q
  , adjointUnitary (U3 theta phi lambda q) = U3 (negateAngleExpr theta) (negateAngleExpr lambda) (negateAngleExpr phi) q
  )
adjointOfUAndU3NegateAnglesAndSwapPhiWithLambda theta phi lambda q = (Refl, Refl)

-- OpenQASM's U2 is U3 with first angle π/2, so both have the same adjoint. The
-- adjoint of U2 takes π/2 with the bit width of φ, here 64 bits. The
-- controlled form also keeps both wires.
adjointOfU2AndCU2MatchU3AndCU3 :
  ( adjointUnitary (U2 {ctx = []} {n = 1} (Const (angleFromFractionOfPi 64 1 7)) (Const (angleFromFractionOfPi 64 2 7)) 0)
      = adjointUnitary (U3 (Const (angleFromFractionOfPi 64 1 2)) (Const (angleFromFractionOfPi 64 1 7)) (Const (angleFromFractionOfPi 64 2 7)) 0)
  , adjointUnitary (CU2 {ctx = []} {n = 2} (Const (angleFromFractionOfPi 64 1 7)) (Const (angleFromFractionOfPi 64 2 7)) 0 1)
      = adjointUnitary (CU3 (Const (angleFromFractionOfPi 64 1 2)) (Const (angleFromFractionOfPi 64 1 7)) (Const (angleFromFractionOfPi 64 2 7)) 0 1)
  )
adjointOfU2AndCU2MatchU3AndCU3 = (Refl, Refl)

-- CU3 negates its angles and swaps φ with λ, keeping both wires.
adjointOfCU3NegatesAnglesAndSwapsPhiWithLambda :
  {0 ctx : ClassicalContext} -> {n : Nat} -> (theta, phi, lambda : AngleExpr ctx) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (CU3 theta phi lambda c t) = CU3 (negateAngleExpr theta) (negateAngleExpr lambda) (negateAngleExpr phi) c t
adjointOfCU3NegatesAnglesAndSwapsPhiWithLambda theta phi lambda c t = Refl

-- CU negates all four angles and swaps φ with λ, keeping both wires.
adjointOfCUNegatesAnglesAndSwapsPhiWithLambda :
  {0 ctx : ClassicalContext} -> {n : Nat} -> (theta, phi, lambda, gamma : AngleExpr ctx) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (CU theta phi lambda gamma c t)
    = CU (negateAngleExpr theta) (negateAngleExpr lambda) (negateAngleExpr phi) (negateAngleExpr gamma) c t
adjointOfCUNegatesAnglesAndSwapsPhiWithLambda theta phi lambda gamma c t = Refl

-- A controlled phase gate negates its angle and keeps both wires.
adjointOfControlledPhaseGateNegatesAngle : {0 ctx : ClassicalContext} -> {n : Nat} -> (lambda : AngleExpr ctx) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (CP lambda c t) = CP (negateAngleExpr lambda) c t
adjointOfControlledPhaseGateNegatesAngle lambda c t = Refl

-- Self-adjoint two-wire gates keep their operands in order.
adjointOfSelfAdjointTwoWireGates : {0 ctx : ClassicalContext} -> {n : Nat} -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  ( adjointUnitary (CX {ctx} c t) = CX c t
  , adjointUnitary (CZ {ctx} c t) = CZ c t
  , adjointUnitary (SWAP {ctx} c t) = SWAP c t
  )
adjointOfSelfAdjointTwoWireGates c t = (Refl, Refl, Refl)

-- Controlled phase gates map to their daggered versions on the same wires.
adjointOfControlledPhaseGatesSwapsDaggeredVersions : {0 ctx : ClassicalContext} -> {n : Nat} -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  ( adjointUnitary (CS {ctx} c t) = CSDG c t
  , adjointUnitary (CT {ctx} c t) = CTDG c t
  , adjointUnitary (CSX {ctx} c t) = CSXDG c t
  )
adjointOfControlledPhaseGatesSwapsDaggeredVersions c t = (Refl, Refl, Refl)

-- Two-wire rotations negate their angle and keep their operands.
adjointOfTwoWireRotationsNegateAngle : {0 ctx : ClassicalContext} -> {n : Nat} -> (theta : AngleExpr ctx) ->
  (c, t : Fin n) -> {auto 0 neq : Not (c = t)} ->
  ( adjointUnitary (CRZ theta c t) = CRZ (negateAngleExpr theta) c t
  , adjointUnitary (RZZ theta c t) = RZZ (negateAngleExpr theta) c t
  )
adjointOfTwoWireRotationsNegateAngle theta c t = (Refl, Refl)

-- Three-wire primitives are self-adjoint.
adjointOfThreeWirePrimitives :
  ( adjointUnitary (CCX {ctx = []} {n = 3} 0 1 2) = CCX 0 1 2
  , adjointUnitary (CSWAP {ctx = []} {n = 3} 0 1 2) = CSWAP 0 1 2
  )
adjointOfThreeWirePrimitives = (Refl, Refl)

-- The adjoint of a Controlled gate keeps its controls and takes the adjoint of
-- the inner gate.
adjointOfControlledGateKeepsControls :
  adjointUnitary (the (UnitaryGate [] 2) (Controlled [0] [One] (S 1)))
    = Controlled [0] [One] (SDG 1)
adjointOfControlledGateKeepsControls = Refl

-- The adjoint reaches through nested controls to the innermost gate.
adjointOfNestedControlledGateReachesInnermostGate :
  adjointUnitary (the (UnitaryGate [] 3) (Controlled [0] [Zero] (Controlled [1] [One] (S 2))))
    = Controlled [0] [Zero] (Controlled [1] [One] (SDG 2))
adjointOfNestedControlledGateReachesInnermostGate = Refl

-- Rejects an equation in which the adjoint drops an outer control.
failing "Mismatch between"
  adjointOfControlledGateDropsControls :
    adjointUnitary (the (UnitaryGate [] 2) (Controlled [0] [One] (S 1))) = SDG 1
  adjointOfControlledGateDropsControls = Refl
