module DSL.Transformations.AdjointCompileTimeTest

-- Check examples of how DSL.Transformations.Adjoint maps gates to their inverses.
--
-- Each equation is proved by Refl, so it must hold by evaluation alone; a test
-- also fails if a function it evaluates stops being public export. Expected
-- values are written out in full: Idris may stop reducing when one side of an
-- equation is the name of a top-level definition.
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

-- Single-wire rotations negate their angle, for any angle and wire. The angle
-- stays symbolic.
adjointOfRotationsNegateAngle : {0 ctx : ClassicalContext} -> {n : Nat} -> {0 thetaBitWidth : Nat} -> (theta : AngleExpr ctx thetaBitWidth) -> (q : Fin n) ->
  ( adjointUnitary (ApplyGate (RX theta) [q]) = ApplyGate (RX (negateAngleExpr theta)) [q]
  , adjointUnitary (ApplyGate (RY theta) [q]) = ApplyGate (RY (negateAngleExpr theta)) [q]
  , adjointUnitary (ApplyGate (RZ theta) [q]) = ApplyGate (RZ (negateAngleExpr theta)) [q]
  )
adjointOfRotationsNegateAngle theta q = (Refl, Refl, Refl)

-- A global phase negates its angle, for any angle and register width.
adjointOfGlobalPhaseNegatesAngle : {0 ctx : ClassicalContext} -> {n : Nat} -> {0 thetaBitWidth : Nat} -> (theta : AngleExpr ctx thetaBitWidth) ->
  adjointUnitary (ApplyGate {n} (GPHASE theta) []) = ApplyGate (GPHASE (negateAngleExpr theta)) []
adjointOfGlobalPhaseNegatesAngle theta = Refl

-- A phase gate negates its angle.
adjointOfPhaseGateNegatesAngle : {0 ctx : ClassicalContext} -> {n : Nat} -> {0 lambdaBitWidth : Nat} -> (lambda : AngleExpr ctx lambdaBitWidth) -> (q : Fin n) ->
  adjointUnitary (ApplyGate (P lambda) [q]) = ApplyGate (P (negateAngleExpr lambda)) [q]
adjointOfPhaseGateNegatesAngle lambda q = Refl

-- U and U3 negate their angles and swap φ with λ, for any angles.
adjointOfUAndU3NegateAnglesAndSwapPhiWithLambda :
  {0 ctx : ClassicalContext} -> {n : Nat} -> {0 thetaBitWidth, phiBitWidth, lambdaBitWidth : Nat} -> (theta : AngleExpr ctx thetaBitWidth) -> (phi : AngleExpr ctx phiBitWidth) -> (lambda : AngleExpr ctx lambdaBitWidth) -> (q : Fin n) ->
  ( adjointUnitary (ApplyGate (U theta phi lambda) [q]) = ApplyGate (U (negateAngleExpr theta) (negateAngleExpr lambda) (negateAngleExpr phi)) [q]
  , adjointUnitary (ApplyGate (U3 theta phi lambda) [q]) = ApplyGate (U3 (negateAngleExpr theta) (negateAngleExpr lambda) (negateAngleExpr phi)) [q]
  )
adjointOfUAndU3NegateAnglesAndSwapPhiWithLambda theta phi lambda q = (Refl, Refl)

-- OpenQASM's U2 is U3 with first angle π/2, so both have the same adjoint, and
-- so do CU2 and CU3.
adjointOfU2AndCU2MatchU3AndCU3 :
  ( adjointUnitary (ApplyGate {ctx = []} {n = 1} (U2 (Const (angleFromFractionOfPi 64 1 7)) (Const (angleFromFractionOfPi 64 2 7))) [0])
      = adjointUnitary (ApplyGate (U3 (Const (angleFromFractionOfPi 64 1 2)) (Const (angleFromFractionOfPi 64 1 7)) (Const (angleFromFractionOfPi 64 2 7))) [0])
  , adjointUnitary (ApplyGate {ctx = []} {n = 2} (CU2 (Const (angleFromFractionOfPi 64 1 7)) (Const (angleFromFractionOfPi 64 2 7))) [0, 1])
      = adjointUnitary (ApplyGate (CU3 (Const (angleFromFractionOfPi 64 1 2)) (Const (angleFromFractionOfPi 64 1 7)) (Const (angleFromFractionOfPi 64 2 7))) [0, 1])
  )
adjointOfU2AndCU2MatchU3AndCU3 = (Refl, Refl)

-- CU3 negates its angles and swaps φ with λ.
adjointOfCU3NegatesAnglesAndSwapsPhiWithLambda :
  {0 ctx : ClassicalContext} -> {n : Nat} -> {0 thetaBitWidth, phiBitWidth, lambdaBitWidth : Nat} -> (theta : AngleExpr ctx thetaBitWidth) -> (phi : AngleExpr ctx phiBitWidth) -> (lambda : AngleExpr ctx lambdaBitWidth) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (ApplyGate (CU3 theta phi lambda) [c, t]) = ApplyGate (CU3 (negateAngleExpr theta) (negateAngleExpr lambda) (negateAngleExpr phi)) [c, t]
adjointOfCU3NegatesAnglesAndSwapsPhiWithLambda theta phi lambda c t = Refl

-- CU negates all four angles and swaps φ with λ.
adjointOfCUNegatesAnglesAndSwapsPhiWithLambda :
  {0 ctx : ClassicalContext} -> {n : Nat} -> {0 thetaBitWidth, phiBitWidth, lambdaBitWidth, gammaBitWidth : Nat} -> (theta : AngleExpr ctx thetaBitWidth) -> (phi : AngleExpr ctx phiBitWidth) -> (lambda : AngleExpr ctx lambdaBitWidth) -> (gamma : AngleExpr ctx gammaBitWidth) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (ApplyGate (CU theta phi lambda gamma) [c, t])
    = ApplyGate (CU (negateAngleExpr theta) (negateAngleExpr lambda) (negateAngleExpr phi) (negateAngleExpr gamma)) [c, t]
adjointOfCUNegatesAnglesAndSwapsPhiWithLambda theta phi lambda gamma c t = Refl

-- A controlled phase gate negates its angle.
adjointOfControlledPhaseGateNegatesAngle : {0 ctx : ClassicalContext} -> {n : Nat} -> {0 lambdaBitWidth : Nat} -> (lambda : AngleExpr ctx lambdaBitWidth) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (ApplyGate (CP lambda) [c, t]) = ApplyGate (CP (negateAngleExpr lambda)) [c, t]
adjointOfControlledPhaseGateNegatesAngle lambda c t = Refl

-- Self-adjoint two-wire gates are unchanged.
adjointOfSelfAdjointTwoWireGates : {0 ctx : ClassicalContext} -> {n : Nat} -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  ( adjointUnitary (ApplyGate {ctx} CX [c, t]) = ApplyGate CX [c, t]
  , adjointUnitary (ApplyGate {ctx} CZ [c, t]) = ApplyGate CZ [c, t]
  , adjointUnitary (ApplyGate {ctx} SWAP [c, t]) = ApplyGate SWAP [c, t]
  )
adjointOfSelfAdjointTwoWireGates c t = (Refl, Refl, Refl)

-- Controlled phase gates map to their daggered versions.
adjointOfControlledPhaseGatesSwapsDaggeredVersions : {0 ctx : ClassicalContext} -> {n : Nat} -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  ( adjointUnitary (ApplyGate {ctx} CS [c, t]) = ApplyGate CSDG [c, t]
  , adjointUnitary (ApplyGate {ctx} CT [c, t]) = ApplyGate CTDG [c, t]
  , adjointUnitary (ApplyGate {ctx} CSX [c, t]) = ApplyGate CSXDG [c, t]
  )
adjointOfControlledPhaseGatesSwapsDaggeredVersions c t = (Refl, Refl, Refl)

-- Two-wire rotations negate their angle.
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

-- The adjoint of a Controlled gate keeps its controls and reaches through
-- nested controls to the adjoint of the innermost gate.
adjointOfNestedControlledGateReachesInnermostGate :
  adjointUnitary (the (UnitaryGate [] 3) (ApplyGate (Controlled [Zero] (Controlled [One] S)) [0, 1, 2]))
    = ApplyGate (Controlled [Zero] (Controlled [One] SDG)) [0, 1, 2]
adjointOfNestedControlledGateReachesInnermostGate = Refl
