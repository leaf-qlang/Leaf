module DSL.Transformations.AdjointCompileTimeTest

-- Check that DSL.Transformations.Adjoint maps every gate to its inverse.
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
import DSL.AngleExpression
import DSL.Core
import DSL.Gates
import DSL.Transformations.Adjoint

%default total

-- Self-adjoint single-wire gates are unchanged, for any wire.
adjointOfSelfAdjointSingleWireGates : {0 ctx : ClassicalContext} -> {n : Nat} -> (q : Fin n) ->
  ( adjointUnitary (ApplyGate {ctx} Id [q]) = ApplyGate Id [q]
  , adjointUnitary (ApplyGate {ctx} X [q]) = ApplyGate X [q]
  , adjointUnitary (ApplyGate {ctx} Y [q]) = ApplyGate Y [q]
  , adjointUnitary (ApplyGate {ctx} Z [q]) = ApplyGate Z [q]
  , adjointUnitary (ApplyGate {ctx} H [q]) = ApplyGate H [q]
  )
adjointOfSelfAdjointSingleWireGates q = (Refl, Refl, Refl, Refl, Refl)

-- Phase-type gates map to their daggered versions and back, for any wire.
adjointOfPhaseGatesSwapsDaggeredVersions : {0 ctx : ClassicalContext} -> {n : Nat} -> (q : Fin n) ->
  ( adjointUnitary (ApplyGate {ctx} S [q]) = ApplyGate SDG [q]
  , adjointUnitary (ApplyGate {ctx} SDG [q]) = ApplyGate S [q]
  , adjointUnitary (ApplyGate {ctx} T [q]) = ApplyGate TDG [q]
  , adjointUnitary (ApplyGate {ctx} TDG [q]) = ApplyGate T [q]
  , adjointUnitary (ApplyGate {ctx} SX [q]) = ApplyGate SXDG [q]
  , adjointUnitary (ApplyGate {ctx} SXDG [q]) = ApplyGate SX [q]
  )
adjointOfPhaseGatesSwapsDaggeredVersions q = (Refl, Refl, Refl, Refl, Refl, Refl)

-- Rejects an equation claiming that S is self-adjoint.
failing "Mismatch between"
  adjointOfSIsS : adjointUnitary (ApplyGate {ctx = []} {n = 1} S [0]) = ApplyGate S [0]
  adjointOfSIsS = Refl

-- Taking the adjoint twice returns the original phase gate.
adjointOfAdjointOfSIsS : {0 ctx : ClassicalContext} -> {n : Nat} -> (q : Fin n) ->
  adjointUnitary (adjointUnitary (ApplyGate {ctx} S [q])) = ApplyGate S [q]
adjointOfAdjointOfSIsS q = Refl

-- Single-wire rotations negate their angle, for any angle and wire. The angle
-- stays symbolic.
adjointOfRotationsNegateAngle : {0 ctx : ClassicalContext} -> {n : Nat} -> {0 thetaBitWidth : Nat} -> (theta : AngleExpr ctx thetaBitWidth) -> (q : Fin n) ->
  ( adjointUnitary (ApplyGate (RX theta) [q]) = ApplyGate (RX (negateAngleExpr theta)) [q]
  , adjointUnitary (ApplyGate (RY theta) [q]) = ApplyGate (RY (negateAngleExpr theta)) [q]
  , adjointUnitary (ApplyGate (RZ theta) [q]) = ApplyGate (RZ (negateAngleExpr theta)) [q]
  )
adjointOfRotationsNegateAngle theta q = (Refl, Refl, Refl)

-- Concrete rotation adjoints evaluate the arithmetic of the angle during type
-- checking, and keep its bit width.
adjointOfLiteralRotationsReduces :
  ( adjointUnitary (ApplyGate {ctx = []} {n = 1} (RX (Const (angleFromFractionOfPi 32 1 7))) [0]) = ApplyGate (RX (Const (MkAngle {bitWidth = 32} (-1) 7 Oh Oh Oh Oh Oh))) [0]
  , adjointUnitary (ApplyGate {ctx = []} {n = 1} (RY (Const (angleFromFractionOfPi 32 1 7))) [0]) = ApplyGate (RY (Const (MkAngle {bitWidth = 32} (-1) 7 Oh Oh Oh Oh Oh))) [0]
  , adjointUnitary (ApplyGate {ctx = []} {n = 1} (RZ (Const (angleFromFractionOfPi 32 1 7))) [0]) = ApplyGate (RZ (Const (MkAngle {bitWidth = 32} (-1) 7 Oh Oh Oh Oh Oh))) [0]
  , adjointUnitary (ApplyGate {ctx = []} {n = 1} (RX (Const (angleFromFractionOfPi 64 1 7))) [0]) = ApplyGate (RX (Const (MkAngle {bitWidth = 64} (-1) 7 Oh Oh Oh Oh Oh))) [0]
  )
adjointOfLiteralRotationsReduces = (Refl, Refl, Refl, Refl)

-- -2π, the lowest angle, is 2π modulo 4π, so negating it wraps around to -2π.
adjointOfRotationByMinusTwoPiWrapsAround :
  adjointUnitary (ApplyGate {ctx = []} {n = 1} (RX (Const (angleFromFractionOfPi 32 (-2) 1))) [0]) = ApplyGate (RX (Const (MkAngle {bitWidth = 32} (-2) 1 Oh Oh Oh Oh Oh))) [0]
adjointOfRotationByMinusTwoPiWrapsAround = Refl

-- A global phase negates its angle, for any angle and register width.
adjointOfGlobalPhaseNegatesAngle : {0 ctx : ClassicalContext} -> {n : Nat} -> {0 thetaBitWidth : Nat} -> (theta : AngleExpr ctx thetaBitWidth) ->
  adjointUnitary (ApplyGate {n} (GPHASE theta) []) = ApplyGate (GPHASE (negateAngleExpr theta)) []
adjointOfGlobalPhaseNegatesAngle theta = Refl

-- A phase gate negates its angle and keeps its wire.
adjointOfPhaseGateNegatesAngle : {0 ctx : ClassicalContext} -> {n : Nat} -> {0 lambdaBitWidth : Nat} -> (lambda : AngleExpr ctx lambdaBitWidth) -> (q : Fin n) ->
  adjointUnitary (ApplyGate (P lambda) [q]) = ApplyGate (P (negateAngleExpr lambda)) [q]
adjointOfPhaseGateNegatesAngle lambda q = Refl

-- A controlled global phase keeps its controls and negates the angle.
adjointOfControlledGlobalPhaseKeepsControls :
  adjointUnitary (the (UnitaryGate [] 1) (ApplyGate (Controlled [One] (GPHASE (Const (angleFromFractionOfPi 32 1 7)))) [0]))
    = ApplyGate (Controlled [One] (GPHASE (Const (angleFromFractionOfPi 32 (-1) 7)))) [0]
adjointOfControlledGlobalPhaseKeepsControls = Refl

-- U and U3 negate their angles and swap φ with λ, for any angles.
adjointOfUAndU3NegateAnglesAndSwapPhiWithLambda :
  {0 ctx : ClassicalContext} -> {n : Nat} -> {0 thetaBitWidth, phiBitWidth, lambdaBitWidth : Nat} -> (theta : AngleExpr ctx thetaBitWidth) -> (phi : AngleExpr ctx phiBitWidth) -> (lambda : AngleExpr ctx lambdaBitWidth) -> (q : Fin n) ->
  ( adjointUnitary (ApplyGate (U theta phi lambda) [q]) = ApplyGate (U (negateAngleExpr theta) (negateAngleExpr lambda) (negateAngleExpr phi)) [q]
  , adjointUnitary (ApplyGate (U3 theta phi lambda) [q]) = ApplyGate (U3 (negateAngleExpr theta) (negateAngleExpr lambda) (negateAngleExpr phi)) [q]
  )
adjointOfUAndU3NegateAnglesAndSwapPhiWithLambda theta phi lambda q = (Refl, Refl)

-- OpenQASM's U2 is U3 with first angle π/2, so both have the same adjoint. The
-- adjoint of U2 takes π/2 with the bit width of φ, here 64 bits. The
-- controlled form also keeps both wires.
adjointOfU2AndCU2MatchU3AndCU3 :
  ( adjointUnitary (ApplyGate {ctx = []} {n = 1} (U2 (Const (angleFromFractionOfPi 64 1 7)) (Const (angleFromFractionOfPi 64 2 7))) [0])
      = adjointUnitary (ApplyGate (U3 (Const (angleFromFractionOfPi 64 1 2)) (Const (angleFromFractionOfPi 64 1 7)) (Const (angleFromFractionOfPi 64 2 7))) [0])
  , adjointUnitary (ApplyGate {ctx = []} {n = 2} (CU2 (Const (angleFromFractionOfPi 64 1 7)) (Const (angleFromFractionOfPi 64 2 7))) [0, 1])
      = adjointUnitary (ApplyGate (CU3 (Const (angleFromFractionOfPi 64 1 2)) (Const (angleFromFractionOfPi 64 1 7)) (Const (angleFromFractionOfPi 64 2 7))) [0, 1])
  )
adjointOfU2AndCU2MatchU3AndCU3 = (Refl, Refl)

-- CU3 negates its angles and swaps φ with λ, keeping both wires.
adjointOfCU3NegatesAnglesAndSwapsPhiWithLambda :
  {0 ctx : ClassicalContext} -> {n : Nat} -> {0 thetaBitWidth, phiBitWidth, lambdaBitWidth : Nat} -> (theta : AngleExpr ctx thetaBitWidth) -> (phi : AngleExpr ctx phiBitWidth) -> (lambda : AngleExpr ctx lambdaBitWidth) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (ApplyGate (CU3 theta phi lambda) [c, t]) = ApplyGate (CU3 (negateAngleExpr theta) (negateAngleExpr lambda) (negateAngleExpr phi)) [c, t]
adjointOfCU3NegatesAnglesAndSwapsPhiWithLambda theta phi lambda c t = Refl

-- CU negates all four angles and swaps φ with λ, keeping both wires.
adjointOfCUNegatesAnglesAndSwapsPhiWithLambda :
  {0 ctx : ClassicalContext} -> {n : Nat} -> {0 thetaBitWidth, phiBitWidth, lambdaBitWidth, gammaBitWidth : Nat} -> (theta : AngleExpr ctx thetaBitWidth) -> (phi : AngleExpr ctx phiBitWidth) -> (lambda : AngleExpr ctx lambdaBitWidth) -> (gamma : AngleExpr ctx gammaBitWidth) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (ApplyGate (CU theta phi lambda gamma) [c, t])
    = ApplyGate (CU (negateAngleExpr theta) (negateAngleExpr lambda) (negateAngleExpr phi) (negateAngleExpr gamma)) [c, t]
adjointOfCUNegatesAnglesAndSwapsPhiWithLambda theta phi lambda gamma c t = Refl

-- A controlled phase gate negates its angle and keeps both wires.
adjointOfControlledPhaseGateNegatesAngle : {0 ctx : ClassicalContext} -> {n : Nat} -> {0 lambdaBitWidth : Nat} -> (lambda : AngleExpr ctx lambdaBitWidth) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (ApplyGate (CP lambda) [c, t]) = ApplyGate (CP (negateAngleExpr lambda)) [c, t]
adjointOfControlledPhaseGateNegatesAngle lambda c t = Refl

-- Self-adjoint two-wire gates keep their operands in order.
adjointOfSelfAdjointTwoWireGates : {0 ctx : ClassicalContext} -> {n : Nat} -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  ( adjointUnitary (ApplyGate {ctx} CX [c, t]) = ApplyGate CX [c, t]
  , adjointUnitary (ApplyGate {ctx} CZ [c, t]) = ApplyGate CZ [c, t]
  , adjointUnitary (ApplyGate {ctx} SWAP [c, t]) = ApplyGate SWAP [c, t]
  )
adjointOfSelfAdjointTwoWireGates c t = (Refl, Refl, Refl)

-- Controlled phase gates map to their daggered versions on the same wires.
adjointOfControlledPhaseGatesSwapsDaggeredVersions : {0 ctx : ClassicalContext} -> {n : Nat} -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  ( adjointUnitary (ApplyGate {ctx} CS [c, t]) = ApplyGate CSDG [c, t]
  , adjointUnitary (ApplyGate {ctx} CT [c, t]) = ApplyGate CTDG [c, t]
  , adjointUnitary (ApplyGate {ctx} CSX [c, t]) = ApplyGate CSXDG [c, t]
  )
adjointOfControlledPhaseGatesSwapsDaggeredVersions c t = (Refl, Refl, Refl)

-- Two-wire rotations negate their angle and keep their operands.
adjointOfTwoWireRotationsNegateAngle : {0 ctx : ClassicalContext} -> {n : Nat} -> {0 thetaBitWidth : Nat} -> (theta : AngleExpr ctx thetaBitWidth) ->
  (c, t : Fin n) -> {auto 0 neq : Not (c = t)} ->
  ( adjointUnitary (ApplyGate (CRZ theta) [c, t]) = ApplyGate (CRZ (negateAngleExpr theta)) [c, t]
  , adjointUnitary (ApplyGate (RZZ theta) [c, t]) = ApplyGate (RZZ (negateAngleExpr theta)) [c, t]
  )
adjointOfTwoWireRotationsNegateAngle theta c t = (Refl, Refl)

-- Three-wire primitives are self-adjoint.
adjointOfThreeWirePrimitives :
  ( adjointUnitary (ApplyGate {ctx = []} {n = 3} CCX [0, 1, 2]) = ApplyGate CCX [0, 1, 2]
  , adjointUnitary (ApplyGate {ctx = []} {n = 3} CSWAP [0, 1, 2]) = ApplyGate CSWAP [0, 1, 2]
  )
adjointOfThreeWirePrimitives = (Refl, Refl)

-- The adjoint of a Controlled gate keeps its controls and takes the adjoint of
-- the inner gate.
adjointOfControlledGateKeepsControls :
  adjointUnitary (the (UnitaryGate [] 2) (ApplyGate (Controlled [One] S) [0, 1]))
    = ApplyGate (Controlled [One] SDG) [0, 1]
adjointOfControlledGateKeepsControls = Refl

-- The adjoint reaches through nested controls to the innermost gate.
adjointOfNestedControlledGateReachesInnermostGate :
  adjointUnitary (the (UnitaryGate [] 3) (ApplyGate (Controlled [Zero] (Controlled [One] S)) [0, 1, 2]))
    = ApplyGate (Controlled [Zero] (Controlled [One] SDG)) [0, 1, 2]
adjointOfNestedControlledGateReachesInnermostGate = Refl

-- Rejects an equation in which the adjoint drops an outer control.
failing "Mismatch between"
  adjointOfControlledGateDropsControls :
    adjointUnitary (the (UnitaryGate [] 2) (ApplyGate (Controlled [One] S) [0, 1])) = ApplyGate SDG [1]
  adjointOfControlledGateDropsControls = Refl
