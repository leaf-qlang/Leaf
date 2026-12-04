module DSL.CircuitFunctionalStyleCompileTimeTest

-- Compile-time checks for the circuit helpers in DSL.CircuitFunctionalStyle:
-- each helper appends its operation after the circuit built so far, keeps the
-- proof obligations of the constructor it calls, and keeps no register width
-- at run time.
--
-- Each rejection sits in a failing block, which the compiler accepts only if
-- the code inside fails to type check with the expected error. Each rejection
-- is followed by an accepted construction that differs only in the invalid
-- part; the accepted constructions guard against unrelated proof-search
-- failures in the rejection tests.
--
-- Each equation is proved by Refl, so it must hold by evaluation alone; a test
-- also fails if a function it evaluates stops being public export. Selected
-- wrong equations sit in failing blocks to show that Refl does not accept
-- every equation. Expected values are written out in full: Idris may stop
-- reducing when one side of an equation is the name of a top-level definition.
--
-- Shared fixtures live in DSL.Helper.
--
-- A broken check stops the test package from compiling; nothing runs at test time.

import Data.Fin
import Data.Vect
import DSL.Circuit
import DSL.CircuitFunctionalStyle
import DSL.Core
import DSL.Gates
import DSL.Helper

%default total

-- Circuit helpers append operations in call order.

-- The circuit helpers append each gate after the circuit built so far.
circuitHelpersAppendGatesInOrder : {n : Nat} -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  cx c t (h c EmptyCircuit)
    = Sequence (Sequence EmptyCircuit (SingleGate (H c))) (SingleGate (CX c t))
circuitHelpersAppendGatesInOrder c t = Refl

-- The identity helper appends an Id gate like any other single-wire helper.
identityHelperAppendsIdGate : {n : Nat} -> (q : Fin n) ->
  identity q EmptyCircuit = Sequence EmptyCircuit (SingleGate (Id q))
identityHelperAppendsIdGate q = Refl

-- A circuit helper acts on the output wires of the circuit it extends, so it
-- accepts a circuit that allocates wires.
hHelperAppendsToAllocation :
  h 0 (AllocateQubits {n = 0} [Zero])
    = Sequence (AllocateQubits [Zero]) (SingleGate (H 0))
hHelperAppendsToAllocation = Refl

cxHelperAppendsToAllocation :
  cx 0 1 (AllocateQubits {n = 0} [Zero, One])
    = Sequence (AllocateQubits [Zero, One]) (SingleGate (CX 0 1))
cxHelperAppendsToAllocation = Refl

-- The reset helper appends a reset of its wire.
resetHelperAppendsReset : {n : Nat} -> (q : Fin n) ->
  reset q (EmptyCircuit {ctx = []}) = Sequence EmptyCircuit (Reset q)
resetHelperAppendsReset q = Refl

-- The discard helper appends a discard of its wire, and the output width shrinks by one.
discardHelperAppendsDiscard : {n : Nat} -> (q : Fin (S n)) ->
  discard q (EmptyCircuit {ctx = []}) = Sequence EmptyCircuit (DiscardQubit q)
discardHelperAppendsDiscard q = Refl

-- The allocate helper appends an allocation, and the output width grows by the number of states.
allocateHelperAppendsAllocation :
  allocate [Zero, One] (EmptyCircuit {ctx = []} {n = 1})
    = Sequence EmptyCircuit (AllocateQubits [Zero, One])
allocateHelperAppendsAllocation = Refl

-- The parallel helper appends both circuits side by side.
parallelHelperAppendsParallelCircuits :
  parallel (SingleGate (X {n = 1} 0)) (SingleGate (H {n = 2} 1)) (EmptyCircuit {ctx = []} {n = 3})
    = Sequence EmptyCircuit (Parallel (SingleGate (X {n = 1} 0)) (SingleGate (H {n = 2} 1)))
parallelHelperAppendsParallelCircuits = Refl

-- A chain can measure a wire after discarding another one.
discardThenMeasure :
  measure 0 (discard 1 (EmptyCircuit {ctx = []} {n = 2}))
    = Sequence (Sequence EmptyCircuit (DiscardQubit 1)) (Bind (Measure 0) (Return Here))
discardThenMeasure = Refl

-- The measure helper ends the chain by binding the outcome and returning it.
measureHelperEndsWithMeasurement :
  measure 0 (h {ctx = []} {inputWidth = 1} 0 EmptyCircuit)
    = Sequence (Sequence EmptyCircuit (SingleGate (H 0))) (Bind (Measure 0) (Return Here))
measureHelperEndsWithMeasurement = Refl

-- The measureRegister helper ends the chain by binding one measurement of all its
-- wires and returning the array of outcomes.
measureRegisterHelperEndsWithMeasurement :
  measureRegister [1, 0] (h {ctx = []} {inputWidth = 2} 0 EmptyCircuit)
    = Sequence (Sequence EmptyCircuit (SingleGate (H 0))) (Bind (MeasureArray [1, 0]) (Return Here))
measureRegisterHelperEndsWithMeasurement = Refl

-- Circuit helpers preserve the constructors' proof obligations.

-- Accepts the circuit helper ccx with its inequalities inferred.
automaticToffoliCircuitHelper : Circuit [] 3 3 UnitType
automaticToffoliCircuitHelper = ccx 0 1 2 EmptyCircuit

-- Accepts the circuit helper cswap with its inequalities inferred.
automaticFredkinCircuitHelper : Circuit [] 3 3 UnitType
automaticFredkinCircuitHelper = cswap 2 1 0 EmptyCircuit

-- Rejects the circuit helper ctrl with a repeated control wire.
failing "Can't find an implementation for AllDistinct"
  circuitHelperDuplicateControls : Circuit [] 2 2 UnitType
  circuitHelperDuplicateControls = ctrl [0, 0] [One, Zero] (X 1) EmptyCircuit

-- Accepts the circuit helper ctrl with two different control wires.
circuitHelperDistinctControls : Circuit [] 3 3 UnitType
circuitHelperDistinctControls = ctrl [0, 1] [One, Zero] (X 2) EmptyCircuit

-- Rejects the circuit helper ctrl with a control on the target wire.
failing "Can't find an implementation for All ("
  circuitHelperControlOverlapsTarget : Circuit [] 1 1 UnitType
  circuitHelperControlOverlapsTarget = ctrl [0] [One] singleWireGate EmptyCircuit

-- Accepts the circuit helper ctrl with a control separate from the target.
circuitHelperControlDisjointFromTarget : Circuit [] 2 2 UnitType
circuitHelperControlDisjointFromTarget = ctrl [0] [One] (X 1) EmptyCircuit

-- Rejects the circuit helper measureRegister with a repeated wire.
failing "Can't find an implementation for AllDistinct"
  arrayHelperWithRepeatedWire : Circuit [] 2 2 (BitArrayType 2)
  arrayHelperWithRepeatedWire = measureRegister [1, 1] EmptyCircuit

-- Circuit helpers keep no register width at run time, so functions that
-- erase the width can call them.

-- Accepts the circuit helper h in a function whose output width is erased.
hHelperWithErasedWidth : {0 width : Nat} -> Fin width -> Circuit [] 0 width UnitType -> Circuit [] 0 width UnitType
hHelperWithErasedWidth wire circuit = h wire circuit

-- Accepts the circuit helper cx with an erased width, given that its wires differ.
cxHelperWithErasedWidth : {0 width : Nat} -> (control, target : Fin width) ->
  {auto 0 controlDiffersFromTarget : Not (control = target)} ->
  Circuit [] 0 width UnitType -> Circuit [] 0 width UnitType
cxHelperWithErasedWidth control target circuit = cx control target circuit

-- Rejects the circuit helper ctrl with no control wire; its counterpart with one
-- control is circuitHelperControlDisjointFromTarget.
failing "Can't find an implementation for IsSucc"
  circuitHelperEmptyControls : Circuit [] 2 2 UnitType
  circuitHelperEmptyControls = DSL.CircuitFunctionalStyle.ctrl [] [] (X 1) EmptyCircuit

-- Single-wire helpers, including the rotations, the U family and the phase gate, append the gate
-- their name gives, on the wire and with the angles they are passed.
singleWireHelpersAppendTheirGate : (circuit : Circuit [] 2 2 UnitType) ->
  the (List (Circuit [] 2 2 UnitType)) [ DSL.CircuitFunctionalStyle.y 0 circuit
  , DSL.CircuitFunctionalStyle.z 0 circuit
  , DSL.CircuitFunctionalStyle.sdg 0 circuit
  , DSL.CircuitFunctionalStyle.tdg 0 circuit
  , DSL.CircuitFunctionalStyle.sx 0 circuit
  , DSL.CircuitFunctionalStyle.sxdg 0 circuit
  , DSL.CircuitFunctionalStyle.rx (MkRadians 0.25) 0 circuit
  , DSL.CircuitFunctionalStyle.ry (MkRadians 0.25) 0 circuit
  , DSL.CircuitFunctionalStyle.rz (MkRadians 0.25) 0 circuit
  , DSL.CircuitFunctionalStyle.u (MkRadians 0.25) (MkRadians 0.5) (MkRadians 0.75) 0 circuit
  , DSL.CircuitFunctionalStyle.u1 (MkRadians 0.25) 0 circuit
  , DSL.CircuitFunctionalStyle.u2 (MkRadians 0.25) (MkRadians 0.5) 0 circuit
  , DSL.CircuitFunctionalStyle.u3 (MkRadians 0.25) (MkRadians 0.5) (MkRadians 0.75) 0 circuit
  , DSL.CircuitFunctionalStyle.p (MkRadians 0.25) 0 circuit
  ]
  = [ Sequence circuit (SingleGate (Y 0))
  , Sequence circuit (SingleGate (Z 0))
  , Sequence circuit (SingleGate (SDG 0))
  , Sequence circuit (SingleGate (TDG 0))
  , Sequence circuit (SingleGate (SX 0))
  , Sequence circuit (SingleGate (SXDG 0))
  , Sequence circuit (SingleGate (RX (MkRadians 0.25) 0))
  , Sequence circuit (SingleGate (RY (MkRadians 0.25) 0))
  , Sequence circuit (SingleGate (RZ (MkRadians 0.25) 0))
  , Sequence circuit (SingleGate (U (MkRadians 0.25) (MkRadians 0.5) (MkRadians 0.75) 0))
  , Sequence circuit (SingleGate (U1 (MkRadians 0.25) 0))
  , Sequence circuit (SingleGate (U2 (MkRadians 0.25) (MkRadians 0.5) 0))
  , Sequence circuit (SingleGate (U3 (MkRadians 0.25) (MkRadians 0.5) (MkRadians 0.75) 0))
  , Sequence circuit (SingleGate (P (MkRadians 0.25) 0))
  ]
singleWireHelpersAppendTheirGate circuit = Refl

-- The global phase helper appends a global phase, which takes no wire.
gphaseHelperAppendsGlobalPhase : (circuit : Circuit [] 2 2 UnitType) ->
  DSL.CircuitFunctionalStyle.gphase (MkRadians 0.25) circuit = Sequence circuit (SingleGate (GPHASE (MkRadians 0.25)))
gphaseHelperAppendsGlobalPhase circuit = Refl

-- Controlled helpers with a fixed gate append the controlled gate of their name.
fixedControlledHelpersAppendTheirGate : (circuit : Circuit [] 2 2 UnitType) ->
  the (List (Circuit [] 2 2 UnitType)) [ DSL.CircuitFunctionalStyle.cy 0 1 circuit
  , DSL.CircuitFunctionalStyle.cz 0 1 circuit
  , DSL.CircuitFunctionalStyle.ch 0 1 circuit
  , DSL.CircuitFunctionalStyle.cs 0 1 circuit
  , DSL.CircuitFunctionalStyle.csdg 0 1 circuit
  , DSL.CircuitFunctionalStyle.ct 0 1 circuit
  , DSL.CircuitFunctionalStyle.ctdg 0 1 circuit
  , DSL.CircuitFunctionalStyle.csx 0 1 circuit
  , DSL.CircuitFunctionalStyle.csxdg 0 1 circuit
  ]
  = [ Sequence circuit (SingleGate (CY 0 1))
  , Sequence circuit (SingleGate (CZ 0 1))
  , Sequence circuit (SingleGate (CH 0 1))
  , Sequence circuit (SingleGate (CS 0 1))
  , Sequence circuit (SingleGate (CSDG 0 1))
  , Sequence circuit (SingleGate (CT 0 1))
  , Sequence circuit (SingleGate (CTDG 0 1))
  , Sequence circuit (SingleGate (CSX 0 1))
  , Sequence circuit (SingleGate (CSXDG 0 1))
  ]
fixedControlledHelpersAppendTheirGate circuit = Refl

-- Parametric controlled helpers and two-wire rotations append the gate their name gives.
parametricTwoWireHelpersAppendTheirGate : (circuit : Circuit [] 2 2 UnitType) ->
  the (List (Circuit [] 2 2 UnitType)) [ DSL.CircuitFunctionalStyle.crx (MkRadians 0.25) 0 1 circuit
  , DSL.CircuitFunctionalStyle.cry (MkRadians 0.25) 0 1 circuit
  , DSL.CircuitFunctionalStyle.crz (MkRadians 0.25) 0 1 circuit
  , DSL.CircuitFunctionalStyle.cu1 (MkRadians 0.25) 0 1 circuit
  , DSL.CircuitFunctionalStyle.cu2 (MkRadians 0.25) (MkRadians 0.5) 0 1 circuit
  , DSL.CircuitFunctionalStyle.cu3 (MkRadians 0.25) (MkRadians 0.5) (MkRadians 0.75) 0 1 circuit
  , DSL.CircuitFunctionalStyle.cu (MkRadians 0.25) (MkRadians 0.5) (MkRadians 0.75) (MkRadians 1.0) 0 1 circuit
  , DSL.CircuitFunctionalStyle.cp (MkRadians 0.25) 0 1 circuit
  , DSL.CircuitFunctionalStyle.rxx (MkRadians 0.25) 0 1 circuit
  , DSL.CircuitFunctionalStyle.ryy (MkRadians 0.25) 0 1 circuit
  , DSL.CircuitFunctionalStyle.rzz (MkRadians 0.25) 0 1 circuit
  , DSL.CircuitFunctionalStyle.rzx (MkRadians 0.25) 0 1 circuit
  ]
  = [ Sequence circuit (SingleGate (CRX (MkRadians 0.25) 0 1))
  , Sequence circuit (SingleGate (CRY (MkRadians 0.25) 0 1))
  , Sequence circuit (SingleGate (CRZ (MkRadians 0.25) 0 1))
  , Sequence circuit (SingleGate (CU1 (MkRadians 0.25) 0 1))
  , Sequence circuit (SingleGate (CU2 (MkRadians 0.25) (MkRadians 0.5) 0 1))
  , Sequence circuit (SingleGate (CU3 (MkRadians 0.25) (MkRadians 0.5) (MkRadians 0.75) 0 1))
  , Sequence circuit (SingleGate (CU (MkRadians 0.25) (MkRadians 0.5) (MkRadians 0.75) (MkRadians 1.0) 0 1))
  , Sequence circuit (SingleGate (CP (MkRadians 0.25) 0 1))
  , Sequence circuit (SingleGate (RXX (MkRadians 0.25) 0 1))
  , Sequence circuit (SingleGate (RYY (MkRadians 0.25) 0 1))
  , Sequence circuit (SingleGate (RZZ (MkRadians 0.25) 0 1))
  , Sequence circuit (SingleGate (RZX (MkRadians 0.25) 0 1))
  ]
parametricTwoWireHelpersAppendTheirGate circuit = Refl
