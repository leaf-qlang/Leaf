module DSL.GatesCompileTimeTest

-- Compile-time checks for DSL.Gates. The types of the gate constructors reject
-- wires outside the register, repeated wires, controls that overlap the
-- controlled gate, control states that do not match the controls, and
-- nonunitary operations under quantum control. The function wiresUnitary
-- evaluates while this module type checks.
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
-- Shared proofs and fixtures live in DSL.Helper.
--
-- A broken check stops the test package from compiling; nothing runs at test time.

import Data.Fin
import Data.Vect
import DSL.Circuit
import DSL.Core
import DSL.Gates
import DSL.Helper

%default total

-- Wire bounds apply to gate operands and control wires.

-- Rejects a gate on wire 0 of a register with no wires.
failing "Can't find an implementation for So"
  unitaryGateInEmptyRegister : UnitaryGate Angle32 0
  unitaryGateInEmptyRegister = X 0

-- Accepts a gate on wire 0 once the register has one wire.
unitaryGateInSingleWireRegister : UnitaryGate Angle32 1
unitaryGateInSingleWireRegister = X 0

-- Rejects a wire index equal to the register width (off-by-one bound).
failing "Can't find an implementation for So"
  wireAtRegisterBound : UnitaryGate Angle32 2
  wireAtRegisterBound = X 2

-- Rejects a wire index strictly greater than the register width.
failing "Can't find an implementation for So"
  wireBeyondRegisterBound : UnitaryGate Angle32 2
  wireBeyondRegisterBound = X 3

-- Accepts the same wire index once it is the last wire of a wider register.
lastWireInRegister : UnitaryGate Angle32 3
lastWireInRegister = X 2

-- Rejects a control wire outside the register even when the target is valid.
failing "Can't find an implementation for So"
  controlWireOutOfBounds : UnitaryGate Angle32 2
  controlWireOutOfBounds = Controlled [2] [One] (X 1)

-- Accepts a control on the last wire inside the register.
controlOnLastWire : UnitaryGate Angle32 2
controlOnLastWire = Controlled [1] [One] (X 0)

-- Every two-wire primitive requires distinct operands.

-- Rejects CX with the same wire as control and target.
failing "Can't find an implementation for Void"
  cxWithRepeatedWire : UnitaryGate Angle32 1
  cxWithRepeatedWire = CX 0 0

-- Accepts CX on two distinct wires.
cxWithDistinctWires : UnitaryGate Angle32 2
cxWithDistinctWires = CX 0 1

-- Rejects CY with the same wire as control and target.
failing "Can't find an implementation for Void"
  cyWithRepeatedWire : UnitaryGate Angle32 1
  cyWithRepeatedWire = CY 0 0

-- Accepts CY on two distinct wires.
cyWithDistinctWires : UnitaryGate Angle32 2
cyWithDistinctWires = CY 0 1

-- Rejects CZ with the same wire as control and target.
failing "Can't find an implementation for Void"
  czWithRepeatedWire : UnitaryGate Angle32 1
  czWithRepeatedWire = CZ 0 0

-- Accepts CZ on two distinct wires.
czWithDistinctWires : UnitaryGate Angle32 2
czWithDistinctWires = CZ 0 1

-- Rejects CH with the same wire as control and target.
failing "Can't find an implementation for Void"
  chWithRepeatedWire : UnitaryGate Angle32 1
  chWithRepeatedWire = CH 0 0

-- Accepts CH on two distinct wires.
chWithDistinctWires : UnitaryGate Angle32 2
chWithDistinctWires = CH 0 1

-- Rejects CS with the same wire as control and target.
failing "Can't find an implementation for Void"
  csWithRepeatedWire : UnitaryGate Angle32 1
  csWithRepeatedWire = CS 0 0

-- Accepts CS on two distinct wires.
csWithDistinctWires : UnitaryGate Angle32 2
csWithDistinctWires = CS 0 1

-- Rejects CSDG with the same wire as control and target.
failing "Can't find an implementation for Void"
  csdgWithRepeatedWire : UnitaryGate Angle32 1
  csdgWithRepeatedWire = CSDG 0 0

-- Accepts CSDG on two distinct wires.
csdgWithDistinctWires : UnitaryGate Angle32 2
csdgWithDistinctWires = CSDG 0 1

-- Rejects CT with the same wire as control and target.
failing "Can't find an implementation for Void"
  ctWithRepeatedWire : UnitaryGate Angle32 1
  ctWithRepeatedWire = CT 0 0

-- Accepts CT on two distinct wires.
ctWithDistinctWires : UnitaryGate Angle32 2
ctWithDistinctWires = CT 0 1

-- Rejects CTDG with the same wire as control and target.
failing "Can't find an implementation for Void"
  ctdgWithRepeatedWire : UnitaryGate Angle32 1
  ctdgWithRepeatedWire = CTDG 0 0

-- Accepts CTDG on two distinct wires.
ctdgWithDistinctWires : UnitaryGate Angle32 2
ctdgWithDistinctWires = CTDG 0 1

-- Rejects CSX with the same wire as control and target.
failing "Can't find an implementation for Void"
  csxWithRepeatedWire : UnitaryGate Angle32 1
  csxWithRepeatedWire = CSX 0 0

-- Accepts CSX on two distinct wires.
csxWithDistinctWires : UnitaryGate Angle32 2
csxWithDistinctWires = CSX 0 1

-- Rejects CSXDG with the same wire as control and target.
failing "Can't find an implementation for Void"
  csxdgWithRepeatedWire : UnitaryGate Angle32 1
  csxdgWithRepeatedWire = CSXDG 0 0

-- Accepts CSXDG on two distinct wires.
csxdgWithDistinctWires : UnitaryGate Angle32 2
csxdgWithDistinctWires = CSXDG 0 1

-- Rejects CRX with the same wire as control and target.
failing "Can't find an implementation for Void"
  crxWithRepeatedWire : UnitaryGate Angle32 1
  crxWithRepeatedWire = CRX testAngle 0 0

-- Accepts CRX on two distinct wires.
crxWithDistinctWires : UnitaryGate Angle32 2
crxWithDistinctWires = CRX testAngle 0 1

-- Rejects CRY with the same wire as control and target.
failing "Can't find an implementation for Void"
  cryWithRepeatedWire : UnitaryGate Angle32 1
  cryWithRepeatedWire = CRY testAngle 0 0

-- Accepts CRY on two distinct wires.
cryWithDistinctWires : UnitaryGate Angle32 2
cryWithDistinctWires = CRY testAngle 0 1

-- Rejects CRZ with the same wire as control and target.
failing "Can't find an implementation for Void"
  crzWithRepeatedWire : UnitaryGate Angle32 1
  crzWithRepeatedWire = CRZ testAngle 0 0

-- Accepts CRZ on two distinct wires.
crzWithDistinctWires : UnitaryGate Angle32 2
crzWithDistinctWires = CRZ testAngle 0 1

-- Rejects CU1 with the same wire as control and target.
failing "Can't find an implementation for Void"
  cu1WithRepeatedWire : UnitaryGate Angle32 1
  cu1WithRepeatedWire = CU1 testAngle 0 0

-- Accepts CU1 on two distinct wires.
cu1WithDistinctWires : UnitaryGate Angle32 2
cu1WithDistinctWires = CU1 testAngle 0 1

-- Rejects CP with the same wire as control and target.
failing "Can't find an implementation for Void"
  cpWithRepeatedWire : UnitaryGate Angle32 1
  cpWithRepeatedWire = CP testAngle 0 0

-- Accepts CP on two distinct wires.
cpWithDistinctWires : UnitaryGate Angle32 2
cpWithDistinctWires = CP testAngle 0 1

-- Rejects CU2 with the same wire as control and target.
failing "Can't find an implementation for Void"
  cu2WithRepeatedWire : UnitaryGate Angle32 1
  cu2WithRepeatedWire = CU2 testAngle testAngle 0 0

-- Accepts CU2 on two distinct wires.
cu2WithDistinctWires : UnitaryGate Angle32 2
cu2WithDistinctWires = CU2 testAngle testAngle 0 1

-- Rejects CU3 with the same wire as control and target.
failing "Can't find an implementation for Void"
  cu3WithRepeatedWire : UnitaryGate Angle32 1
  cu3WithRepeatedWire = CU3 testAngle testAngle testAngle 0 0

-- Accepts CU3 on two distinct wires.
cu3WithDistinctWires : UnitaryGate Angle32 2
cu3WithDistinctWires = CU3 testAngle testAngle testAngle 0 1

-- Rejects CU with the same wire as control and target.
failing "Can't find an implementation for Void"
  cuWithRepeatedWire : UnitaryGate Angle32 1
  cuWithRepeatedWire = CU testAngle testAngle testAngle testAngle 0 0

-- Accepts CU on two distinct wires.
cuWithDistinctWires : UnitaryGate Angle32 2
cuWithDistinctWires = CU testAngle testAngle testAngle testAngle 0 1

-- Rejects SWAP of a wire with itself.
failing "Can't find an implementation for Void"
  swapWithRepeatedWire : UnitaryGate Angle32 1
  swapWithRepeatedWire = SWAP 0 0

-- Accepts SWAP of two distinct wires.
swapWithDistinctWires : UnitaryGate Angle32 2
swapWithDistinctWires = SWAP 0 1

-- Rejects RXX acting twice on the same wire.
failing "Can't find an implementation for Void"
  rxxWithRepeatedWire : UnitaryGate Angle32 1
  rxxWithRepeatedWire = RXX testAngle 0 0

-- Accepts RXX on two distinct wires.
rxxWithDistinctWires : UnitaryGate Angle32 2
rxxWithDistinctWires = RXX testAngle 0 1

-- Rejects RYY acting twice on the same wire.
failing "Can't find an implementation for Void"
  ryyWithRepeatedWire : UnitaryGate Angle32 1
  ryyWithRepeatedWire = RYY testAngle 0 0

-- Accepts RYY on two distinct wires.
ryyWithDistinctWires : UnitaryGate Angle32 2
ryyWithDistinctWires = RYY testAngle 0 1

-- Rejects RZZ acting twice on the same wire.
failing "Can't find an implementation for Void"
  rzzWithRepeatedWire : UnitaryGate Angle32 1
  rzzWithRepeatedWire = RZZ testAngle 0 0

-- Accepts RZZ on two distinct wires.
rzzWithDistinctWires : UnitaryGate Angle32 2
rzzWithDistinctWires = RZZ testAngle 0 1

-- Rejects RZX acting twice on the same wire.
failing "Can't find an implementation for Void"
  rzxWithRepeatedWire : UnitaryGate Angle32 1
  rzxWithRepeatedWire = RZX testAngle 0 0

-- Accepts RZX on two distinct wires.
rzxWithDistinctWires : UnitaryGate Angle32 2
rzxWithDistinctWires = RZX testAngle 0 1

-- Isolate each pairwise inequality of the three-wire primitives. The remaining
-- pairs have explicit proofs, leaving only one obligation for search.

-- Rejects a Toffoli gate whose two controls are the same wire.
failing "Can't find an implementation for Void"
  toffoliWithRepeatedControls : UnitaryGate Angle32 2
  toffoliWithRepeatedControls = CCX 0 0 1
    {d1t = zeroNotSuccessor} {d2t = zeroNotSuccessor}

-- Accepts a Toffoli gate whose controls differ, with only that inequality
-- left to proof search.
toffoliWithDistinctControls : UnitaryGate Angle32 3
toffoliWithDistinctControls = CCX 1 2 0
  {d1t = successorNotZero} {d2t = successorNotZero}

-- Rejects a Toffoli gate whose first control is also the target.
failing "Can't find an implementation for Void"
  toffoliFirstControlIsTarget : UnitaryGate Angle32 2
  toffoliFirstControlIsTarget = CCX 0 1 0
    {d12 = zeroNotSuccessor} {d2t = successorNotZero}

-- Accepts a Toffoli gate whose first control differs from the target, with
-- only that inequality left to proof search.
toffoliFirstControlDiffersFromTarget : UnitaryGate Angle32 3
toffoliFirstControlDiffersFromTarget = CCX 1 0 2
  {d12 = successorNotZero} {d2t = zeroNotSuccessor}

-- Rejects a Toffoli gate whose second control is also the target.
failing "Can't find an implementation for Void"
  toffoliSecondControlIsTarget : UnitaryGate Angle32 2
  toffoliSecondControlIsTarget = CCX 0 1 1
    {d12 = zeroNotSuccessor} {d1t = zeroNotSuccessor}

-- Accepts a Toffoli gate whose second control differs from the target, with
-- only that inequality left to proof search.
toffoliSecondControlDiffersFromTarget : UnitaryGate Angle32 3
toffoliSecondControlDiffersFromTarget = CCX 0 1 2
  {d12 = zeroNotSuccessor} {d1t = zeroNotSuccessor}

-- Rejects a Fredkin gate that swaps a wire with itself.
failing "Can't find an implementation for Void"
  fredkinWithRepeatedTargets : UnitaryGate Angle32 2
  fredkinWithRepeatedTargets = CSWAP 0 1 1
    {ca = zeroNotSuccessor} {cb = zeroNotSuccessor}

-- Accepts a Fredkin gate with distinct swap targets, with only that
-- inequality left to proof search.
fredkinWithDistinctTargets : UnitaryGate Angle32 3
fredkinWithDistinctTargets = CSWAP 0 1 2
  {ca = zeroNotSuccessor} {cb = zeroNotSuccessor}

-- Rejects a Fredkin gate whose control is also its first swap target.
failing "Can't find an implementation for Void"
  fredkinControlIsFirstTarget : UnitaryGate Angle32 2
  fredkinControlIsFirstTarget = CSWAP 0 0 1
    {ab = zeroNotSuccessor} {cb = zeroNotSuccessor}

-- Accepts a Fredkin gate whose control differs from its first swap target,
-- with only that inequality left to proof search.
fredkinControlDiffersFromFirstTarget : UnitaryGate Angle32 3
fredkinControlDiffersFromFirstTarget = CSWAP 1 2 0
  {ab = successorNotZero} {cb = successorNotZero}

-- Rejects a Fredkin gate whose control is also its second swap target.
failing "Can't find an implementation for Void"
  fredkinControlIsSecondTarget : UnitaryGate Angle32 2
  fredkinControlIsSecondTarget = CSWAP 0 1 0
    {ab = successorNotZero} {ca = zeroNotSuccessor}

-- Accepts a Fredkin gate whose control differs from its second swap target,
-- with only that inequality left to proof search.
fredkinControlDiffersFromSecondTarget : UnitaryGate Angle32 3
fredkinControlDiffersFromSecondTarget = CSWAP 1 0 2
  {ab = zeroNotSuccessor} {ca = successorNotZero}

-- Generic controls must be unique and disjoint from every inner wire.

-- Rejects a control placed on the wire of the gate it controls.
failing "Can't find an implementation for All ("
  controlOverlapsTarget : UnitaryGate Angle32 1
  controlOverlapsTarget = Controlled [0] [One] (X 0)

-- Accepts a control on a wire separate from the controlled gate.
controlDisjointFromTarget : UnitaryGate Angle32 2
controlDisjointFromTarget = Controlled [0] [One] (X 1)

-- Rejects the same control wire listed twice in a row.
failing "Can't find an implementation for AllDistinct"
  duplicateControls : UnitaryGate Angle32 2
  duplicateControls = Controlled [0, 0] [One, Zero] (X 1)

-- Accepts two different control wires.
distinctControls : UnitaryGate Angle32 3
distinctControls = Controlled [0, 1] [One, Zero] (X 2)

-- Rejects a control wire repeated with another control in between.
failing "Can't find an implementation for AllDistinct"
  nonAdjacentDuplicateControls : UnitaryGate Angle32 3
  nonAdjacentDuplicateControls = Controlled [0, 1, 0] [One, Zero, Plus] (X 2)

-- Accepts three different control wires.
nonAdjacentDistinctControls : UnitaryGate Angle32 4
nonAdjacentDistinctControls = Controlled [0, 1, 2] [One, Zero, Plus] (X 3)

-- Rejects a later control, not just the first, that overlaps the target.
failing "Can't find an implementation for All ("
  secondControlOverlapsTarget : UnitaryGate Angle32 3
  secondControlOverlapsTarget = Controlled [0, 2] [One, Zero] (X 2)

-- Accepts the same controls once the target uses a different wire.
secondControlDisjointFromTarget : UnitaryGate Angle32 3
secondControlDisjointFromTarget = Controlled [0, 2] [One, Zero] (X 1)

-- Rejects an outer control on the control wire of an inner CX.
failing "Can't find an implementation for All ("
  controlOverlapsPrimitiveControl : UnitaryGate Angle32 2
  controlOverlapsPrimitiveControl = Controlled [0] [One] innerCnot

-- Rejects an outer control on the target wire of an inner CX.
failing "Can't find an implementation for All ("
  controlOverlapsPrimitiveTarget : UnitaryGate Angle32 2
  controlOverlapsPrimitiveTarget = Controlled [1] [One] innerCnot

-- Accepts an outer control on a wire unused by the inner CX.
controlAfterPrimitiveWires : UnitaryGate Angle32 3
controlAfterPrimitiveWires = Controlled [2] [One] (CX 0 1)

-- Rejects a control on the first wire of an inner SWAP.
failing "Can't find an implementation for All ("
  controlOverlapsFirstSwapWire : UnitaryGate Angle32 2
  controlOverlapsFirstSwapWire = Controlled [0] [One] innerSwap

-- Rejects a control on the second wire of an inner SWAP.
failing "Can't find an implementation for All ("
  controlOverlapsSecondSwapWire : UnitaryGate Angle32 2
  controlOverlapsSecondSwapWire = Controlled [1] [One] innerSwap

-- Accepts a control on a wire unused by the inner SWAP.
controlAfterSwapWires : UnitaryGate Angle32 3
controlAfterSwapWires = Controlled [2] [One] (SWAP 0 1)

-- Rejects a control on the first control wire of an inner Toffoli.
failing "Can't find an implementation for All ("
  controlOverlapsFirstToffoliControl : UnitaryGate Angle32 3
  controlOverlapsFirstToffoliControl = Controlled [0] [One] innerToffoli

-- Rejects a control on the second control wire of an inner Toffoli.
failing "Can't find an implementation for All ("
  controlOverlapsSecondToffoliControl : UnitaryGate Angle32 3
  controlOverlapsSecondToffoliControl = Controlled [1] [One] innerToffoli

-- Rejects a control on the target wire of an inner Toffoli.
failing "Can't find an implementation for All ("
  controlOverlapsToffoliTarget : UnitaryGate Angle32 3
  controlOverlapsToffoliTarget = Controlled [2] [One] innerToffoli

-- Accepts a control on a wire unused by the inner Toffoli.
controlAfterToffoliWires : UnitaryGate Angle32 4
controlAfterToffoliWires = Controlled [3] [One] (CCX 0 1 2)

-- Rejects a control on the control wire of an inner Fredkin.
failing "Can't find an implementation for All ("
  controlOverlapsFredkinControl : UnitaryGate Angle32 3
  controlOverlapsFredkinControl = Controlled [0] [One] innerFredkin

-- Rejects a control on the first swap target of an inner Fredkin.
failing "Can't find an implementation for All ("
  controlOverlapsFirstFredkinTarget : UnitaryGate Angle32 3
  controlOverlapsFirstFredkinTarget = Controlled [1] [One] innerFredkin

-- Rejects a control on the second swap target of an inner Fredkin.
failing "Can't find an implementation for All ("
  controlOverlapsSecondFredkinTarget : UnitaryGate Angle32 3
  controlOverlapsSecondFredkinTarget = Controlled [2] [One] innerFredkin

-- Accepts a control on a wire unused by the inner Fredkin.
controlAfterFredkinWires : UnitaryGate Angle32 4
controlAfterFredkinWires = Controlled [3] [One] (CSWAP 0 1 2)

-- Rejects an outer control on the control wire of a nested Controlled gate.
failing "Can't find an implementation for All ("
  controlOverlapsNestedControl : UnitaryGate Angle32 3
  controlOverlapsNestedControl = Controlled [1] [Zero] innerControlledRotation

-- Rejects an outer control on the target wire of a nested Controlled gate.
failing "Can't find an implementation for All ("
  controlOverlapsNestedTarget : UnitaryGate Angle32 3
  controlOverlapsNestedTarget = Controlled [2] [One] innerControlledRotation

-- Accepts an outer control on a wire unused by the nested Controlled gate.
nestedControlledRotation : UnitaryGate Angle32 3
nestedControlledRotation = Controlled [0] [Zero] innerControlledRotation

-- Control states and controls have the same length; all gates use the same
-- register width, and only unitary gates can be placed under quantum control.
-- Nonunitary gates have no accepted counterpart under quantum control.

-- Rejects fewer control states than control wires.
failing "Mismatch between"
  controlsWithTooFewStates : UnitaryGate Angle32 3
  controlsWithTooFewStates = Controlled {k = 2} [0, 1] [One] (X 2)

-- Rejects more control states than control wires.
failing "Mismatch between"
  controlsWithTooManyStates : UnitaryGate Angle32 3
  controlsWithTooManyStates = Controlled {k = 2} [0, 1] [One, Zero, Plus] (X 2)

-- Accepts one control state per control wire, using non-computational bases.
mixedBasisControls : UnitaryGate Angle32 3
mixedBasisControls = Controlled [0, 1] [Plus, MinusI] (X 2)

-- Rejects a control state given without any control wire.
failing "Mismatch between"
  emptyControlsWithState : UnitaryGate Angle32 1
  emptyControlsWithState = Controlled {k = 0} [] [One] singleWireGate

-- Rejects an empty control list, even with an empty state list: a gate
-- without controls is written as the gate itself. Its counterpart with one
-- control on two wires is controlOnLastWire.
failing "Can't find an implementation for IsSucc"
  emptyControls : UnitaryGate Angle32 1
  emptyControls = Controlled [] [] singleWireGate

-- Rejects an inner gate whose register width differs from the outer gate's.
failing "Mismatch between"
  controlledGateWithDifferentRegisterWidth : UnitaryGate Angle32 2
  controlledGateWithDifferentRegisterWidth = Controlled [0] [One] (the (UnitaryGate Angle32 3) (X 1))

-- Accepts the same inner gate when both register widths agree.
controlledGateWithSameRegisterWidth : UnitaryGate Angle32 3
controlledGateWithSameRegisterWidth = Controlled [0] [One] (the (UnitaryGate Angle32 3) (X 1))

-- Rejects a measurement under quantum control.
failing "Mismatch between"
  controlledMeasurement : UnitaryGate Angle32 2
  controlledMeasurement = Controlled [0] [One] (Measure 1)

-- Rejects a reset under quantum control.
failing "Mismatch between"
  controlledReset : UnitaryGate Angle32 2
  controlledReset = Controlled [0] [One] (Reset 1)

-- Rejects a discard under quantum control.
failing "Mismatch between"
  controlledDiscard : UnitaryGate Angle32 2
  controlledDiscard = Controlled [0] [One] (DiscardQubit 1)

-- wiresUnitary computes the wire list checked by the Controlled constructor.

-- A single-wire gate uses exactly its operand, for any wire.
wiresOfSingleWireGate : {n : Nat} -> (q : Fin n) -> wiresUnitary (H q) = (1 ** [q])
wiresOfSingleWireGate q = Refl

-- A two-wire gate lists its control before its target, for any wires.
wiresOfTwoWireGateListControlFirst : {n : Nat} -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} -> wiresUnitary (CX c t) = (2 ** [c, t])
wiresOfTwoWireGateListControlFirst c t = Refl

-- Rejects an equation listing the target of a two-wire gate before its control.
failing "Mismatch between"
  wiresOfTwoWireGateListTargetFirst :
    wiresUnitary (CX {n = 2} 0 1) = (2 ** [1, 0])
  wiresOfTwoWireGateListTargetFirst = Refl

-- SWAP keeps its operands in the order they were given.
wiresOfSwapKeepOperandOrder : {n : Nat} -> (a, b : Fin n) ->
  {auto 0 neq : Not (a = b)} -> wiresUnitary (SWAP a b) = (2 ** [a, b])
wiresOfSwapKeepOperandOrder a b = Refl

-- A Toffoli gate lists both controls and then its target.
wiresOfToffoliListControlsThenTarget : {n : Nat} -> (c1, c2, t : Fin n) ->
  {auto 0 d12 : Not (c1 = c2)} -> {auto 0 d1t : Not (c1 = t)} ->
  {auto 0 d2t : Not (c2 = t)} -> wiresUnitary (CCX c1 c2 t) = (3 ** [c1, c2, t])
wiresOfToffoliListControlsThenTarget c1 c2 t = Refl

-- A Fredkin gate lists its control and then both swap targets.
wiresOfFredkinListControlThenTargets : {n : Nat} -> (c, a, b : Fin n) ->
  {auto 0 ab : Not (a = b)} -> {auto 0 ca : Not (c = a)} ->
  {auto 0 cb : Not (c = b)} -> wiresUnitary (CSWAP c a b) = (3 ** [c, a, b])
wiresOfFredkinListControlThenTargets c a b = Refl

-- A global phase uses no wire, for any angle and register width.
wiresOfGlobalPhaseIsEmpty : {n : Nat} -> (theta : Angle32) -> wiresUnitary (GPHASE {n} theta) = (0 ** [])
wiresOfGlobalPhaseIsEmpty theta = Refl

-- A phase gate uses only its target wire, although it is a controlled global phase.
wiresOfPhaseGateIsItsWire : {n : Nat} -> (lambda : Angle32) -> (q : Fin n) -> wiresUnitary (P lambda q) = (1 ** [q])
wiresOfPhaseGateIsItsWire lambda q = Refl

-- Accepts a global phase in a register with no wires.
globalPhaseInEmptyRegister : UnitaryGate Angle32 0
globalPhaseInEmptyRegister = GPHASE testAngle

-- A controlled global phase uses exactly its control wires, since the inner
-- gate has none, so any distinct controls are accepted.
wiresOfControlledGlobalPhaseAreItsControls :
  wiresUnitary (the (UnitaryGate Angle32 2) (Controlled [1, 0] [One, Zero] (GPHASE testAngle)))
    = (2 ** [1, 0])
wiresOfControlledGlobalPhaseAreItsControls = Refl

-- Rejects a repeated control wire on a global phase: the controls must still be distinct.
failing "Can't find an implementation for AllDistinct"
  globalPhaseWithRepeatedControl : UnitaryGate Angle32 2
  globalPhaseWithRepeatedControl = Controlled [0, 0] [One, One] (GPHASE testAngle)

-- Generic controls come first, in order, followed by the inner gate's wires.
wiresOfControlledGateListControlsFirst :
  wiresUnitary (the (UnitaryGate Angle32 3) (Controlled [0, 1] [One, Zero] (X 2)))
    = (3 ** [0, 1, 2])
wiresOfControlledGateListControlsFirst = Refl

-- Nested controls are flattened, outer controls first.
wiresOfNestedControlledGateListOuterControlsFirst :
  wiresUnitary (the (UnitaryGate Angle32 4) (Controlled [0] [Zero] (Controlled [1] [One] (CX 2 3))))
    = (4 ** [0, 1, 2, 3])
wiresOfNestedControlledGateListOuterControlsFirst = Refl

-- Rejects an equation that omits the wires of a nested Controlled gate.
failing "Mismatch between"
  wiresOfNestedControlledGateOmitInnerControls :
    wiresUnitary (the (UnitaryGate Angle32 4) (Controlled [0] [Zero] (Controlled [1] [One] (CX 2 3))))
      = (3 ** [0, 2, 3])
  wiresOfNestedControlledGateOmitInnerControls = Refl

-- Rejects an outer control on the primitive CRX control or its target. The accepted
-- counterpart is separateRotationControl below.
failing "Can't find an implementation for All"
  overlappingRotationControl : UnitaryGate Angle32 2
  overlappingRotationControl = Controlled [0] [One] (CRX (MkAngle32 1) 0 1)

-- Accepts the same rotation controlled from a third wire.
separateRotationControl : UnitaryGate Angle32 3
separateRotationControl = Controlled [2] [One] (CRX (MkAngle32 1) 0 1)
