module DSL.WireProofsTest

-- Compile-time checks of wire facts that the types in DSL.Gates, DSL.Circuit,
-- DSL.WireMapping and DSL.GateRenaming already enforce, so no proof in src/DSL
-- states them. A broken check stops the test package from compiling; nothing
-- runs at test time.

import Control.Function
import Data.Fin
import Data.Vect
import DSL.Circuit
import DSL.Core
import DSL.GateRenaming
import DSL.Gates
import DSL.WireMapping

%default total

-- Nested controls and a two-wire primitive can together use every slot of a
-- register. The gate constructors check that the four operands are distinct,
-- and proof search finds the same for a measurement of all of them.
measureOperandsOfFullRegisterGate : Circuit [] 4 4 (BitArrayType 4)
measureOperandsOfFullRegisterGate =
  MeasureArray (snd (wiresUnitary (the (UnitaryGate 4) (Controlled [3] [One] (Controlled [1] [Zero] (CX 2 0))))))

-- Rejects a gate with more operands than its register has wires. Four operands
-- in three wires repeat one: here the outer control is the primitive's target.
failing "Can't find an implementation for All"
  moreGateOperandsThanWires : UnitaryGate 3
  moreGateOperandsThanWires = Controlled [2] [One] (Controlled [1] [Zero] (CX 0 2))

-- Rejects measuring more wires than the register has, since a wire must repeat.
failing "Can't find an implementation for AllDistinct"
  measureMoreWiresThanRegister : Circuit [] 2 2 (BitArrayType 3)
  measureMoreWiresThanRegister = MeasureArray [0, 1, 0]

-- Translating a survivor of a discard in both directions recovers it. The
-- result type of wireAfterDiscard carries the equation back to the input, and
-- wireBeforeDiscard is injective.
0 discardRoundTrip : (removed : Fin (S width)) -> (output : Fin width) ->
  (wireAfterDiscard removed (wireBeforeDiscard removed output) (survivingWireAvoidsDiscard removed output)).fst = output
discardRoundTrip removed output =
  injective @{wireBeforeDiscardIsInjective removed}
    (wireAfterDiscard removed (wireBeforeDiscard removed output) (survivingWireAvoidsDiscard removed output)).snd

-- A generic gate moved to the right branch keeps its exact ordered operand
-- vector. The result type of renameGateWithOperands carries that equation.
0 embedGateOnRight : (offset : Nat) -> (gate : UnitaryGate n) ->
  wiresUnitary (renameUnitaryWires (shift offset) @{rightWireEmbeddingIsInjective {leftWidth = offset, rightWidth = n}} gate) =
    mapGateOperands (shift offset) (wiresUnitary gate)
embedGateOnRight offset gate =
  (renameGateWithOperands (shift offset) @{rightWireEmbeddingIsInjective {leftWidth = offset, rightWidth = n}} gate).snd

-- The constructor types fix every width change. Through Sequence and Bind,
-- allocating two wires and then discarding one adds one wire.
twoAllocationsAndOneDiscardAddOneWire : Circuit [] 0 1 UnitType
twoAllocationsAndOneDiscardAddOneWire = Sequence (AllocateQubits [Zero, One]) (Bind (Measure 0) (DiscardQubit 1))

-- Rejects an output width that ignores the discard.
failing "Mismatch between"
  widthThatIgnoresTheDiscard : Circuit [] 0 2 UnitType
  widthThatIgnoresTheDiscard = Sequence (AllocateQubits [Zero, One]) (Bind (Measure 0) (DiscardQubit 1))

-- Side by side, a discard on the left and an allocation on the right keep the total width.
discardBesideAllocationKeepsTotalWidth : Circuit [] 3 3 UnitType
discardBesideAllocationKeepsTotalWidth = Parallel (DiscardQubit {n = 1} 0) (AllocateQubits {n = 1} [Plus])

-- Rejects a total output width that ignores the allocation on the right.
failing "Mismatch between"
  totalWidthThatIgnoresTheAllocation : Circuit [] 3 2 UnitType
  totalWidthThatIgnoresTheAllocation = Parallel (DiscardQubit {n = 1} 0) (AllocateQubits {n = 1} [Plus])

-- Rejects a width change in a circuit that neither allocates nor discards.
failing "Mismatch between"
  widthChangeWithoutAllocationOrDiscard : Circuit [] 2 3 UnitType
  widthChangeWithoutAllocationOrDiscard = Sequence (SingleGate (H 0)) (Bind (Measure 1) (SingleGate (X 0)))
