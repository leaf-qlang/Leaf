module DSL.GatesCompileTimeTest

-- Compile-time checks for DSL.Gates. ApplyGate rejects wires outside the
-- register and repeated wires, which include controls that overlap the wires
-- of the controlled gate. Controlled rejects control states that do not match
-- the controls, and nonunitary operations under quantum control. The angles of
-- a gate may have different bit widths, but the operands of a sum, and a gate
-- definition and the arguments of its call, share one. The function
-- wiresUnitary evaluates while this module type checks.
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
-- Fixtures shared with other test modules live in DSL.Helper.
--
-- A broken check stops the test package from compiling; nothing runs at test time.

import Data.Fin
import Data.Vect
import DSL.Circuit
import DSL.Core
import DSL.Gates
import DSL.Helper

%default total

-- The angle fixture is public export so that type checking can reduce it. It
-- stays outside failing blocks so that an invalid fixture cannot satisfy a
-- rejection test intended to check an outer construction.
public export
testAngle : AngleExpr [] 32
testAngle = Const (angleFromFractionOfPi 32 1 7)

-- Wire bounds apply to gate operands and control wires.

-- Rejects a gate on wire 0 of a register with no wires.
failing "Can't find an implementation for So"
  unitaryGateInEmptyRegister : UnitaryGate [] 0
  unitaryGateInEmptyRegister = ApplyGate X [0]

-- Accepts a gate on wire 0 once the register has one wire.
unitaryGateInSingleWireRegister : UnitaryGate [] 1
unitaryGateInSingleWireRegister = ApplyGate X [0]

-- Rejects a wire index equal to the register width (off-by-one bound).
failing "Can't find an implementation for So"
  wireAtRegisterBound : UnitaryGate [] 2
  wireAtRegisterBound = ApplyGate X [2]

-- Rejects a wire index strictly greater than the register width.
failing "Can't find an implementation for So"
  wireBeyondRegisterBound : UnitaryGate [] 2
  wireBeyondRegisterBound = ApplyGate X [3]

-- Accepts the same wire index once it is the last wire of a wider register.
lastWireInRegister : UnitaryGate [] 3
lastWireInRegister = ApplyGate X [2]

-- Rejects a control wire outside the register even when the target is valid.
failing "Can't find an implementation for So"
  controlWireOutOfBounds : UnitaryGate [] 2
  controlWireOutOfBounds = ApplyGate (Controlled [One] X) [2, 1]

-- Accepts a control on the last wire inside the register.
controlOnLastWire : UnitaryGate [] 2
controlOnLastWire = ApplyGate (Controlled [One] X) [1, 0]

-- Every two-wire primitive requires distinct operands.

-- Rejects CX with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  cxWithRepeatedWire : UnitaryGate [] 1
  cxWithRepeatedWire = ApplyGate CX [0, 0]

-- Accepts CX on two distinct wires.
cxWithDistinctWires : UnitaryGate [] 2
cxWithDistinctWires = ApplyGate CX [0, 1]

-- Rejects CY with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  cyWithRepeatedWire : UnitaryGate [] 1
  cyWithRepeatedWire = ApplyGate CY [0, 0]

-- Accepts CY on two distinct wires.
cyWithDistinctWires : UnitaryGate [] 2
cyWithDistinctWires = ApplyGate CY [0, 1]

-- Rejects CZ with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  czWithRepeatedWire : UnitaryGate [] 1
  czWithRepeatedWire = ApplyGate CZ [0, 0]

-- Accepts CZ on two distinct wires.
czWithDistinctWires : UnitaryGate [] 2
czWithDistinctWires = ApplyGate CZ [0, 1]

-- Rejects CH with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  chWithRepeatedWire : UnitaryGate [] 1
  chWithRepeatedWire = ApplyGate CH [0, 0]

-- Accepts CH on two distinct wires.
chWithDistinctWires : UnitaryGate [] 2
chWithDistinctWires = ApplyGate CH [0, 1]

-- Rejects CS with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  csWithRepeatedWire : UnitaryGate [] 1
  csWithRepeatedWire = ApplyGate CS [0, 0]

-- Accepts CS on two distinct wires.
csWithDistinctWires : UnitaryGate [] 2
csWithDistinctWires = ApplyGate CS [0, 1]

-- Rejects CSDG with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  csdgWithRepeatedWire : UnitaryGate [] 1
  csdgWithRepeatedWire = ApplyGate CSDG [0, 0]

-- Accepts CSDG on two distinct wires.
csdgWithDistinctWires : UnitaryGate [] 2
csdgWithDistinctWires = ApplyGate CSDG [0, 1]

-- Rejects CT with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  ctWithRepeatedWire : UnitaryGate [] 1
  ctWithRepeatedWire = ApplyGate CT [0, 0]

-- Accepts CT on two distinct wires.
ctWithDistinctWires : UnitaryGate [] 2
ctWithDistinctWires = ApplyGate CT [0, 1]

-- Rejects CTDG with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  ctdgWithRepeatedWire : UnitaryGate [] 1
  ctdgWithRepeatedWire = ApplyGate CTDG [0, 0]

-- Accepts CTDG on two distinct wires.
ctdgWithDistinctWires : UnitaryGate [] 2
ctdgWithDistinctWires = ApplyGate CTDG [0, 1]

-- Rejects CSX with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  csxWithRepeatedWire : UnitaryGate [] 1
  csxWithRepeatedWire = ApplyGate CSX [0, 0]

-- Accepts CSX on two distinct wires.
csxWithDistinctWires : UnitaryGate [] 2
csxWithDistinctWires = ApplyGate CSX [0, 1]

-- Rejects CSXDG with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  csxdgWithRepeatedWire : UnitaryGate [] 1
  csxdgWithRepeatedWire = ApplyGate CSXDG [0, 0]

-- Accepts CSXDG on two distinct wires.
csxdgWithDistinctWires : UnitaryGate [] 2
csxdgWithDistinctWires = ApplyGate CSXDG [0, 1]

-- Rejects CRX with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  crxWithRepeatedWire : UnitaryGate [] 1
  crxWithRepeatedWire = ApplyGate (CRX testAngle) [0, 0]

-- Accepts CRX on two distinct wires.
crxWithDistinctWires : UnitaryGate [] 2
crxWithDistinctWires = ApplyGate (CRX testAngle) [0, 1]

-- Rejects CRY with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  cryWithRepeatedWire : UnitaryGate [] 1
  cryWithRepeatedWire = ApplyGate (CRY testAngle) [0, 0]

-- Accepts CRY on two distinct wires.
cryWithDistinctWires : UnitaryGate [] 2
cryWithDistinctWires = ApplyGate (CRY testAngle) [0, 1]

-- Rejects CRZ with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  crzWithRepeatedWire : UnitaryGate [] 1
  crzWithRepeatedWire = ApplyGate (CRZ testAngle) [0, 0]

-- Accepts CRZ on two distinct wires.
crzWithDistinctWires : UnitaryGate [] 2
crzWithDistinctWires = ApplyGate (CRZ testAngle) [0, 1]

-- Rejects CU1 with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  cu1WithRepeatedWire : UnitaryGate [] 1
  cu1WithRepeatedWire = ApplyGate (CU1 testAngle) [0, 0]

-- Accepts CU1 on two distinct wires.
cu1WithDistinctWires : UnitaryGate [] 2
cu1WithDistinctWires = ApplyGate (CU1 testAngle) [0, 1]

-- Rejects CP with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  cpWithRepeatedWire : UnitaryGate [] 1
  cpWithRepeatedWire = ApplyGate (CP testAngle) [0, 0]

-- Accepts CP on two distinct wires.
cpWithDistinctWires : UnitaryGate [] 2
cpWithDistinctWires = ApplyGate (CP testAngle) [0, 1]

-- Rejects CU2 with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  cu2WithRepeatedWire : UnitaryGate [] 1
  cu2WithRepeatedWire = ApplyGate (CU2 testAngle testAngle) [0, 0]

-- Accepts CU2 on two distinct wires.
cu2WithDistinctWires : UnitaryGate [] 2
cu2WithDistinctWires = ApplyGate (CU2 testAngle testAngle) [0, 1]

-- Rejects CU3 with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  cu3WithRepeatedWire : UnitaryGate [] 1
  cu3WithRepeatedWire = ApplyGate (CU3 testAngle testAngle testAngle) [0, 0]

-- Accepts CU3 on two distinct wires.
cu3WithDistinctWires : UnitaryGate [] 2
cu3WithDistinctWires = ApplyGate (CU3 testAngle testAngle testAngle) [0, 1]

-- Rejects CU with the same wire as control and target.
failing "Can't find an implementation for AllDistinct"
  cuWithRepeatedWire : UnitaryGate [] 1
  cuWithRepeatedWire = ApplyGate (CU testAngle testAngle testAngle testAngle) [0, 0]

-- Accepts CU on two distinct wires.
cuWithDistinctWires : UnitaryGate [] 2
cuWithDistinctWires = ApplyGate (CU testAngle testAngle testAngle testAngle) [0, 1]

-- Rejects SWAP of a wire with itself.
failing "Can't find an implementation for AllDistinct"
  swapWithRepeatedWire : UnitaryGate [] 1
  swapWithRepeatedWire = ApplyGate SWAP [0, 0]

-- Accepts SWAP of two distinct wires.
swapWithDistinctWires : UnitaryGate [] 2
swapWithDistinctWires = ApplyGate SWAP [0, 1]

-- Rejects RXX acting twice on the same wire.
failing "Can't find an implementation for AllDistinct"
  rxxWithRepeatedWire : UnitaryGate [] 1
  rxxWithRepeatedWire = ApplyGate (RXX testAngle) [0, 0]

-- Accepts RXX on two distinct wires.
rxxWithDistinctWires : UnitaryGate [] 2
rxxWithDistinctWires = ApplyGate (RXX testAngle) [0, 1]

-- Rejects RYY acting twice on the same wire.
failing "Can't find an implementation for AllDistinct"
  ryyWithRepeatedWire : UnitaryGate [] 1
  ryyWithRepeatedWire = ApplyGate (RYY testAngle) [0, 0]

-- Accepts RYY on two distinct wires.
ryyWithDistinctWires : UnitaryGate [] 2
ryyWithDistinctWires = ApplyGate (RYY testAngle) [0, 1]

-- Rejects RZZ acting twice on the same wire.
failing "Can't find an implementation for AllDistinct"
  rzzWithRepeatedWire : UnitaryGate [] 1
  rzzWithRepeatedWire = ApplyGate (RZZ testAngle) [0, 0]

-- Accepts RZZ on two distinct wires.
rzzWithDistinctWires : UnitaryGate [] 2
rzzWithDistinctWires = ApplyGate (RZZ testAngle) [0, 1]

-- Rejects RZX acting twice on the same wire.
failing "Can't find an implementation for AllDistinct"
  rzxWithRepeatedWire : UnitaryGate [] 1
  rzxWithRepeatedWire = ApplyGate (RZX testAngle) [0, 0]

-- Accepts RZX on two distinct wires.
rzxWithDistinctWires : UnitaryGate [] 2
rzxWithDistinctWires = ApplyGate (RZX testAngle) [0, 1]

-- Every pair of operands of a three-wire primitive must differ.

-- Rejects a Toffoli gate whose two controls are the same wire.
failing "Can't find an implementation for AllDistinct"
  toffoliWithRepeatedControls : UnitaryGate [] 2
  toffoliWithRepeatedControls = ApplyGate CCX [0, 0, 1]

-- Accepts a Toffoli gate whose controls differ.
toffoliWithDistinctControls : UnitaryGate [] 3
toffoliWithDistinctControls = ApplyGate CCX [1, 2, 0]

-- Rejects a Toffoli gate whose first control is also the target.
failing "Can't find an implementation for AllDistinct"
  toffoliFirstControlIsTarget : UnitaryGate [] 2
  toffoliFirstControlIsTarget = ApplyGate CCX [0, 1, 0]

-- Accepts a Toffoli gate whose first control differs from the target.
toffoliFirstControlDiffersFromTarget : UnitaryGate [] 3
toffoliFirstControlDiffersFromTarget = ApplyGate CCX [1, 0, 2]

-- Rejects a Toffoli gate whose second control is also the target.
failing "Can't find an implementation for AllDistinct"
  toffoliSecondControlIsTarget : UnitaryGate [] 2
  toffoliSecondControlIsTarget = ApplyGate CCX [0, 1, 1]

-- Accepts a Toffoli gate whose second control differs from the target.
toffoliSecondControlDiffersFromTarget : UnitaryGate [] 3
toffoliSecondControlDiffersFromTarget = ApplyGate CCX [0, 1, 2]

-- Rejects a Fredkin gate that swaps a wire with itself.
failing "Can't find an implementation for AllDistinct"
  fredkinWithRepeatedTargets : UnitaryGate [] 2
  fredkinWithRepeatedTargets = ApplyGate CSWAP [0, 1, 1]

-- Accepts a Fredkin gate with distinct swap targets.
fredkinWithDistinctTargets : UnitaryGate [] 3
fredkinWithDistinctTargets = ApplyGate CSWAP [0, 1, 2]

-- Rejects a Fredkin gate whose control is also its first swap target.
failing "Can't find an implementation for AllDistinct"
  fredkinControlIsFirstTarget : UnitaryGate [] 2
  fredkinControlIsFirstTarget = ApplyGate CSWAP [0, 0, 1]

-- Accepts a Fredkin gate whose control differs from its first swap target.
fredkinControlDiffersFromFirstTarget : UnitaryGate [] 3
fredkinControlDiffersFromFirstTarget = ApplyGate CSWAP [1, 2, 0]

-- Rejects a Fredkin gate whose control is also its second swap target.
failing "Can't find an implementation for AllDistinct"
  fredkinControlIsSecondTarget : UnitaryGate [] 2
  fredkinControlIsSecondTarget = ApplyGate CSWAP [0, 1, 0]

-- Accepts a Fredkin gate whose control differs from its second swap target.
fredkinControlDiffersFromSecondTarget : UnitaryGate [] 3
fredkinControlDiffersFromSecondTarget = ApplyGate CSWAP [1, 0, 2]

-- Generic controls must be unique and disjoint from every inner wire.

-- Rejects a control placed on the wire of the gate it controls.
failing "Can't find an implementation for AllDistinct"
  controlOverlapsTarget : UnitaryGate [] 1
  controlOverlapsTarget = ApplyGate (Controlled [One] X) [0, 0]

-- Accepts a control on a wire separate from the controlled gate.
controlDisjointFromTarget : UnitaryGate [] 2
controlDisjointFromTarget = ApplyGate (Controlled [One] X) [0, 1]

-- Rejects the same control wire listed twice in a row.
failing "Can't find an implementation for AllDistinct"
  duplicateControls : UnitaryGate [] 2
  duplicateControls = ApplyGate (Controlled [One, Zero] X) [0, 0, 1]

-- Accepts two different control wires.
distinctControls : UnitaryGate [] 3
distinctControls = ApplyGate (Controlled [One, Zero] X) [0, 1, 2]

-- Rejects a control wire repeated with another control in between.
failing "Can't find an implementation for AllDistinct"
  nonAdjacentDuplicateControls : UnitaryGate [] 3
  nonAdjacentDuplicateControls = ApplyGate (Controlled [One, Zero, Plus] X) [0, 1, 0, 2]

-- Accepts three different control wires.
nonAdjacentDistinctControls : UnitaryGate [] 4
nonAdjacentDistinctControls = ApplyGate (Controlled [One, Zero, Plus] X) [0, 1, 2, 3]

-- Rejects a later control, not just the first, that overlaps the target.
failing "Can't find an implementation for AllDistinct"
  secondControlOverlapsTarget : UnitaryGate [] 3
  secondControlOverlapsTarget = ApplyGate (Controlled [One, Zero] X) [0, 2, 2]

-- Accepts the same controls once the target uses a different wire.
secondControlDisjointFromTarget : UnitaryGate [] 3
secondControlDisjointFromTarget = ApplyGate (Controlled [One, Zero] X) [0, 2, 1]

-- Rejects an outer control on the control wire of an inner CX.
failing "Can't find an implementation for AllDistinct"
  controlOverlapsPrimitiveControl : UnitaryGate [] 2
  controlOverlapsPrimitiveControl = ApplyGate (Controlled [One] CX) [0, 0, 1]

-- Rejects an outer control on the target wire of an inner CX.
failing "Can't find an implementation for AllDistinct"
  controlOverlapsPrimitiveTarget : UnitaryGate [] 2
  controlOverlapsPrimitiveTarget = ApplyGate (Controlled [One] CX) [1, 0, 1]

-- Accepts an outer control on a wire unused by the inner CX.
controlAfterPrimitiveWires : UnitaryGate [] 3
controlAfterPrimitiveWires = ApplyGate (Controlled [One] CX) [2, 0, 1]

-- Rejects a control on the first wire of an inner SWAP.
failing "Can't find an implementation for AllDistinct"
  controlOverlapsFirstSwapWire : UnitaryGate [] 2
  controlOverlapsFirstSwapWire = ApplyGate (Controlled [One] SWAP) [0, 0, 1]

-- Rejects a control on the second wire of an inner SWAP.
failing "Can't find an implementation for AllDistinct"
  controlOverlapsSecondSwapWire : UnitaryGate [] 2
  controlOverlapsSecondSwapWire = ApplyGate (Controlled [One] SWAP) [1, 0, 1]

-- Accepts a control on a wire unused by the inner SWAP.
controlAfterSwapWires : UnitaryGate [] 3
controlAfterSwapWires = ApplyGate (Controlled [One] SWAP) [2, 0, 1]

-- Rejects a control on the first control wire of an inner Toffoli.
failing "Can't find an implementation for AllDistinct"
  controlOverlapsFirstToffoliControl : UnitaryGate [] 3
  controlOverlapsFirstToffoliControl = ApplyGate (Controlled [One] CCX) [0, 0, 1, 2]

-- Rejects a control on the second control wire of an inner Toffoli.
failing "Can't find an implementation for AllDistinct"
  controlOverlapsSecondToffoliControl : UnitaryGate [] 3
  controlOverlapsSecondToffoliControl = ApplyGate (Controlled [One] CCX) [1, 0, 1, 2]

-- Rejects a control on the target wire of an inner Toffoli.
failing "Can't find an implementation for AllDistinct"
  controlOverlapsToffoliTarget : UnitaryGate [] 3
  controlOverlapsToffoliTarget = ApplyGate (Controlled [One] CCX) [2, 0, 1, 2]

-- Accepts a control on a wire unused by the inner Toffoli.
controlAfterToffoliWires : UnitaryGate [] 4
controlAfterToffoliWires = ApplyGate (Controlled [One] CCX) [3, 0, 1, 2]

-- Rejects a control on the control wire of an inner Fredkin.
failing "Can't find an implementation for AllDistinct"
  controlOverlapsFredkinControl : UnitaryGate [] 3
  controlOverlapsFredkinControl = ApplyGate (Controlled [One] CSWAP) [0, 0, 1, 2]

-- Rejects a control on the first swap target of an inner Fredkin.
failing "Can't find an implementation for AllDistinct"
  controlOverlapsFirstFredkinTarget : UnitaryGate [] 3
  controlOverlapsFirstFredkinTarget = ApplyGate (Controlled [One] CSWAP) [1, 0, 1, 2]

-- Rejects a control on the second swap target of an inner Fredkin.
failing "Can't find an implementation for AllDistinct"
  controlOverlapsSecondFredkinTarget : UnitaryGate [] 3
  controlOverlapsSecondFredkinTarget = ApplyGate (Controlled [One] CSWAP) [2, 0, 1, 2]

-- Accepts a control on a wire unused by the inner Fredkin.
controlAfterFredkinWires : UnitaryGate [] 4
controlAfterFredkinWires = ApplyGate (Controlled [One] CSWAP) [3, 0, 1, 2]

-- Rejects an outer control on the control wire of a nested Controlled gate.
failing "Can't find an implementation for AllDistinct"
  controlOverlapsNestedControl : UnitaryGate [] 3
  controlOverlapsNestedControl = ApplyGate (Controlled [Zero] (Controlled [One] (RZ testAngle))) [1, 1, 2]

-- Rejects an outer control on the target wire of a nested Controlled gate.
failing "Can't find an implementation for AllDistinct"
  controlOverlapsNestedTarget : UnitaryGate [] 3
  controlOverlapsNestedTarget = ApplyGate (Controlled [One] (Controlled [One] (RZ testAngle))) [2, 1, 2]

-- Accepts an outer control on a wire unused by the nested Controlled gate.
nestedControlledRotation : UnitaryGate [] 3
nestedControlledRotation = ApplyGate (Controlled [Zero] (Controlled [One] (RZ testAngle))) [0, 1, 2]

-- Control states and controls have the same length, and only unitary gates
-- can be placed under quantum control.
-- Nonunitary gates have no accepted counterpart under quantum control.

-- Rejects fewer control states than control wires.
failing "Mismatch between"
  controlsWithTooFewStates : UnitaryGate [] 3
  controlsWithTooFewStates = ApplyGate (Controlled {k = 2} [One] X) [0, 1, 2]

-- Rejects more control states than control wires.
failing "Mismatch between"
  controlsWithTooManyStates : UnitaryGate [] 3
  controlsWithTooManyStates = ApplyGate (Controlled {k = 2} [One, Zero, Plus] X) [0, 1, 2]

-- Accepts one control state per control wire, using non-computational bases.
mixedBasisControls : UnitaryGate [] 3
mixedBasisControls = ApplyGate (Controlled [Plus, MinusI] X) [0, 1, 2]

-- Rejects a control state given without any control wire.
failing "Mismatch between"
  emptyControlsWithState : UnitaryGate [] 1
  emptyControlsWithState = ApplyGate (Controlled {k = 0} [One] X) [0]

-- Rejects an empty control list, even with an empty state list: a gate
-- without controls is written as the gate itself. Its counterpart with one
-- control on two wires is controlOnLastWire.
failing "Can't find an implementation for IsSucc"
  emptyControls : UnitaryGate [] 1
  emptyControls = ApplyGate (Controlled [] X) [0]

-- Rejects a measurement under quantum control.
failing "Mismatch between"
  controlledMeasurement : UnitaryGate [] 2
  controlledMeasurement = ApplyGate (Controlled [One] (Measure 1)) [0]

-- Rejects a reset under quantum control.
failing "Mismatch between"
  controlledReset : UnitaryGate [] 2
  controlledReset = ApplyGate (Controlled [One] (Reset [1])) [0]

-- Rejects a discard under quantum control.
failing "Mismatch between"
  controlledDiscard : UnitaryGate [] 2
  controlledDiscard = ApplyGate (Controlled [One] (Discard [1])) [0]

-- wiresUnitary gives the wires a gate acts on, the wires ApplyGate checks.

-- A single-wire gate uses exactly its operand, for any wire.
wiresOfSingleWireGate : {0 ctx : ClassicalContext} -> {n : Nat} -> (q : Fin n) -> wiresUnitary (ApplyGate {ctx} H [q]) = (1 ** [q])
wiresOfSingleWireGate q = Refl

-- A two-wire gate lists its control before its target, for any wires.
wiresOfTwoWireGateListControlFirst : {0 ctx : ClassicalContext} -> {n : Nat} -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} -> wiresUnitary (ApplyGate {ctx} CX [c, t]) = (2 ** [c, t])
wiresOfTwoWireGateListControlFirst c t = Refl

-- Rejects an equation listing the target of a two-wire gate before its control.
failing "Mismatch between"
  wiresOfTwoWireGateListTargetFirst :
    wiresUnitary (ApplyGate {ctx = []} {n = 2} CX [0, 1]) = (2 ** [1, 0])
  wiresOfTwoWireGateListTargetFirst = Refl

-- SWAP keeps its operands in the order they were given.
wiresOfSwapKeepOperandOrder : {0 ctx : ClassicalContext} -> {n : Nat} -> (a, b : Fin n) ->
  {auto 0 neq : Not (a = b)} -> wiresUnitary (ApplyGate {ctx} SWAP [a, b]) = (2 ** [a, b])
wiresOfSwapKeepOperandOrder a b = Refl

-- A Toffoli gate lists both controls and then its target.
wiresOfToffoliListControlsThenTarget : {0 ctx : ClassicalContext} -> {n : Nat} -> (c1, c2, t : Fin n) ->
  {auto 0 d12 : Not (c1 = c2)} -> {auto 0 d1t : Not (c1 = t)} ->
  {auto 0 d2t : Not (c2 = t)} -> wiresUnitary (ApplyGate {ctx} CCX [c1, c2, t]) = (3 ** [c1, c2, t])
wiresOfToffoliListControlsThenTarget c1 c2 t = Refl

-- A Fredkin gate lists its control and then both swap targets.
wiresOfFredkinListControlThenTargets : {0 ctx : ClassicalContext} -> {n : Nat} -> (c, a, b : Fin n) ->
  {auto 0 ab : Not (a = b)} -> {auto 0 ca : Not (c = a)} ->
  {auto 0 cb : Not (c = b)} -> wiresUnitary (ApplyGate {ctx} CSWAP [c, a, b]) = (3 ** [c, a, b])
wiresOfFredkinListControlThenTargets c a b = Refl

-- A global phase uses no wire, for any angle and register width.
wiresOfGlobalPhaseIsEmpty : {0 ctx : ClassicalContext} -> {n : Nat} -> {0 thetaBitWidth : Nat} -> (theta : AngleExpr ctx thetaBitWidth) -> wiresUnitary (ApplyGate {n} (GPHASE theta) []) = (0 ** [])
wiresOfGlobalPhaseIsEmpty theta = Refl

-- A phase gate uses only its target wire, although it is a controlled global phase.
wiresOfPhaseGateIsItsWire : {0 ctx : ClassicalContext} -> {n : Nat} -> {0 lambdaBitWidth : Nat} -> (lambda : AngleExpr ctx lambdaBitWidth) -> (q : Fin n) -> wiresUnitary (ApplyGate (P lambda) [q]) = (1 ** [q])
wiresOfPhaseGateIsItsWire lambda q = Refl

-- Accepts a global phase in a register with no wires.
globalPhaseInEmptyRegister : UnitaryGate [] 0
globalPhaseInEmptyRegister = ApplyGate (GPHASE testAngle) []

-- A controlled global phase uses exactly its control wires, since the inner
-- gate has none, so any distinct controls are accepted.
wiresOfControlledGlobalPhaseAreItsControls :
  wiresUnitary (the (UnitaryGate [] 2) (ApplyGate (Controlled [One, Zero] (GPHASE DSL.GatesCompileTimeTest.testAngle)) [1, 0]))
    = (2 ** [1, 0])
wiresOfControlledGlobalPhaseAreItsControls = Refl

-- Rejects a repeated control wire on a global phase: the controls must still be distinct.
failing "Can't find an implementation for AllDistinct"
  globalPhaseWithRepeatedControl : UnitaryGate [] 2
  globalPhaseWithRepeatedControl = ApplyGate (Controlled [One, One] (GPHASE testAngle)) [0, 0]

-- Generic controls come first, in order, followed by the inner gate's wires.
wiresOfControlledGateListControlsFirst :
  wiresUnitary (the (UnitaryGate [] 3) (ApplyGate (Controlled [One, Zero] X) [0, 1, 2]))
    = (3 ** [0, 1, 2])
wiresOfControlledGateListControlsFirst = Refl

-- Nested controls are flattened, outer controls first.
wiresOfNestedControlledGateListOuterControlsFirst :
  wiresUnitary (the (UnitaryGate [] 4) (ApplyGate (Controlled [Zero] (Controlled [One] CX)) [0, 1, 2, 3]))
    = (4 ** [0, 1, 2, 3])
wiresOfNestedControlledGateListOuterControlsFirst = Refl

-- Rejects an equation that omits the wires of a nested Controlled gate.
failing "Mismatch between"
  wiresOfNestedControlledGateOmitInnerControls :
    wiresUnitary (the (UnitaryGate [] 4) (ApplyGate (Controlled [Zero] (Controlled [One] CX)) [0, 1, 2, 3]))
      = (3 ** [0, 2, 3])
  wiresOfNestedControlledGateOmitInnerControls = Refl

-- Rejects an outer control on the primitive CRX control or its target. The accepted
-- counterpart is separateRotationControl below.
failing "Can't find an implementation for AllDistinct"
  overlappingRotationControl : UnitaryGate [] 2
  overlappingRotationControl = ApplyGate (Controlled [One] (CRX (Const (angleFromFractionOfPi 32 1 7)))) [0, 0, 1]

-- Accepts the same rotation controlled from a third wire.
separateRotationControl : UnitaryGate [] 3
separateRotationControl = ApplyGate (Controlled [One] (CRX (Const (angleFromFractionOfPi 32 1 7)))) [2, 0, 1]

-- Bit widths of angles. Each angle of a gate has its own width, but the
-- operands of a sum, and a gate definition and the arguments of its call,
-- share one.

-- Accepts a U3 whose angles have different bit widths.
u3WithAnglesOfDifferentBitWidths : UnitaryGate [] 1
u3WithAnglesOfDifferentBitWidths =
  ApplyGate (U3 (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 64 1 7)) (Const (angleFromFractionOfPi 32 2 7))) [0]

-- Rejects a sum of a 32-bit and a 64-bit angle. The accepted counterpart is
-- sumOfAnglesOfOneBitWidth below.
failing "Mismatch between"
  sumOfAnglesOfDifferentBitWidths : UnitaryGate [] 1
  sumOfAnglesOfDifferentBitWidths =
    ApplyGate (RX (Add (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 64 1 7)))) [0]

-- Accepts the same sum with both angles of 32 bits.
sumOfAnglesOfOneBitWidth : UnitaryGate [] 1
sumOfAnglesOfOneBitWidth =
  ApplyGate (RX (Add (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 32 1 7)))) [0]

-- Rejects a sum of a 32-bit angle variable and a 64-bit angle: a variable has
-- the width of its context entry. The accepted counterpart is
-- sumOfVariableAndAngleOfOneBitWidth below.
failing "Mismatch between"
  sumOfVariableAndAngleOfDifferentBitWidths : UnitaryGate [AngleTy 32] 1
  sumOfVariableAndAngleOfDifferentBitWidths =
    ApplyGate (RX (Add (Var Here) (Const (angleFromFractionOfPi 64 1 7)))) [0]

-- Accepts the same sum with a 32-bit angle.
sumOfVariableAndAngleOfOneBitWidth : UnitaryGate [AngleTy 32] 1
sumOfVariableAndAngleOfOneBitWidth =
  ApplyGate (RX (Add (Var Here) (Const (angleFromFractionOfPi 32 1 7)))) [0]

-- A gate definition with one 32-bit angle parameter: an RX by that angle.
rotationByParameterDefinition : GateDefinition 1 32 1
rotationByParameterDefinition = MkGateDefinition "rotation_by_parameter" [ApplyGate (RX (Var Here)) [0]]

-- Rejects a call that passes a 64-bit angle for the 32-bit parameter. The
-- accepted counterpart is callWithArgumentOfParameterBitWidth below.
failing "Mismatch between"
  callWithArgumentOfOtherBitWidth : UnitaryGate [] 1
  callWithArgumentOfOtherBitWidth =
    ApplyGate (CallGate rotationByParameterDefinition False [Const (angleFromFractionOfPi 64 1 7)]) [0]

-- Accepts the same call with a 32-bit angle.
callWithArgumentOfParameterBitWidth : UnitaryGate [] 1
callWithArgumentOfParameterBitWidth =
  ApplyGate (CallGate rotationByParameterDefinition False [Const (angleFromFractionOfPi 32 1 7)]) [0]
