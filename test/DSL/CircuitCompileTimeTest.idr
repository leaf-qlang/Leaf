module DSL.CircuitCompileTimeTest

-- Compile-time checks for DSL.Circuit. The indices of the Circuit constructors
-- reject wires outside the register, widths that do not fit together, and
-- measurement results of the wrong type or out of scope. The functions inv
-- and pow evaluate while this module type checks.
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
-- The module does not import DSL.Adjoint, so it also checks that importing
-- DSL.Circuit is enough: inv calls adjointUnitary, which Idris unfolds only when
-- DSL.Adjoint is visible, so DSL.Circuit must re-export it.
--
-- A broken check stops the test package from compiling; nothing runs at test time.

import Data.Fin
import Data.Vect
import DSL.Circuit
import DSL.Core
import DSL.Gates
import DSL.Helper

%default total

-- Wire bounds apply to measurement, reset and discard.

-- Rejects a measurement on a wire outside the register.
failing "Can't find an implementation for So"
  measurementWireOutOfBounds : Circuit Angle32 [] 2 2 BitType
  measurementWireOutOfBounds = Measure 2

-- Accepts a measurement on the last wire inside the register.
measurementOnLastWire : Circuit Angle32 [] 2 2 BitType
measurementOnLastWire = Measure 1

-- Rejects a reset on a wire outside the register.
failing "Can't find an implementation for So"
  resetWireOutOfBounds : Circuit Angle32 [] 2 2 UnitType
  resetWireOutOfBounds = Reset 2

-- Accepts a reset on the last wire inside the register.
resetOnLastWire : Circuit Angle32 [] 2 2 UnitType
resetOnLastWire = Reset 1

-- Rejects a discard on a wire outside the register.
failing "Can't find an implementation for So"
  discardWireOutOfBounds : Circuit Angle32 [] 2 1 UnitType
  discardWireOutOfBounds = DiscardQubit 2

-- Accepts a discard on the last wire inside the register.
discardOnLastWire : Circuit Angle32 [] 2 1 UnitType
discardOnLastWire = DiscardQubit 1

-- Circuit indices enforce gate widths, sequential connections, parallel sums
-- and the number of wires introduced by initialization or removed by discard.

-- Rejects a single-gate circuit whose gate has a different register width.
failing "Mismatch between"
  singleGateWithDifferentRegisterWidth : Circuit Angle32 [] 1 1 UnitType
  singleGateWithDifferentRegisterWidth = SingleGate innerCnot

-- Accepts a single-gate circuit whose gate has the same register width.
singleGateWithSameRegisterWidth : Circuit Angle32 [] 2 2 UnitType
singleGateWithSameRegisterWidth = SingleGate innerCnot

-- Rejects an empty circuit whose output width differs from its input width.
failing "Mismatch between"
  identityChangesWidth : Circuit Angle32 [] 1 2 UnitType
  identityChangesWidth = EmptyCircuit

-- Accepts an empty circuit with equal input and output widths.
identityPreservesWidth : Circuit Angle32 [] 1 1 UnitType
identityPreservesWidth = EmptyCircuit

-- Accepts an empty circuit on an empty register.
zeroWireCircuit : Circuit Angle32 [] 0 0 UnitType
zeroWireCircuit = EmptyCircuit

-- Rejects a gate application that claims to change the circuit width.
failing "Mismatch between"
  gateApplicationChangesWidth : Circuit Angle32 [] 1 2 UnitType
  gateApplicationChangesWidth = SingleGate singleWireGate

-- Accepts a gate application that keeps the circuit width.
gateApplicationPreservesWidth : Circuit Angle32 [] 1 1 UnitType
gateApplicationPreservesWidth = SingleGate singleWireGate

-- Rejects sequencing circuits whose intermediate widths do not connect.
failing "Mismatch between"
  sequentialWidthsDoNotMatch : Circuit Angle32 [] 1 2 UnitType
  sequentialWidthsDoNotMatch = Sequence oneWireCircuit twoWireCircuit

-- Rejects a sequence whose second circuit ignores a wire added by the first.
failing "Mismatch between"
  sequenceIgnoresInitializedWire : Circuit Angle32 [] 1 1 UnitType
  sequenceIgnoresInitializedWire = Sequence initializeOneWire oneWireCircuit

-- Accepts a sequence whose second circuit uses the wire added by the first.
sequentialAllocation : Circuit Angle32 [] 1 2 UnitType
sequentialAllocation = Sequence initializeOneWire twoWireCircuit

-- Rejects a parallel composition whose input width is not the sum of its parts.
failing "Mismatch between"
  parallelInputWidthIsNotSum : Circuit Angle32 [] 1 2 UnitType
  parallelInputWidthIsNotSum = Parallel oneWireCircuit oneWireCircuit

-- Rejects a parallel composition whose output width is not the sum of its parts.
failing "Mismatch between"
  parallelOutputWidthIsNotSum : Circuit Angle32 [] 2 3 UnitType
  parallelOutputWidthIsNotSum = Parallel oneWireCircuit oneWireCircuit

-- Accepts a parallel composition whose widths are the sums of its parts.
localWiresInParallel : Circuit Angle32 [] 2 2 UnitType
localWiresInParallel = Parallel oneWireCircuit oneWireCircuit

-- Rejects a parallel composition that drops a wire allocated by one side.
failing "Mismatch between"
  parallelAllocationOmitsOutput : Circuit Angle32 [] 2 3 UnitType
  parallelAllocationOmitsOutput = Parallel initializeOneWire initializeOneWire

-- Accepts a parallel composition that keeps the wires allocated by both sides.
parallelAllocation : Circuit Angle32 [] 2 4 UnitType
parallelAllocation = Parallel initializeOneWire initializeOneWire

-- Rejects an initialization whose output omits the newly allocated wire.
failing "Mismatch between"
  initializationOmitsOutput : Circuit Angle32 [] 1 1 UnitType
  initializationOmitsOutput = AllocateQubits [Zero]

-- Rejects an initialization that claims more new wires than it allocates.
failing "Mismatch between"
  initializationAddsExtraOutput : Circuit Angle32 [] 1 3 UnitType
  initializationAddsExtraOutput = AllocateQubits [Zero]

-- Accepts an initialization that adds exactly one wire per initial state.
initializationAddsOneOutput : Circuit Angle32 [] 1 2 UnitType
initializationAddsOneOutput = AllocateQubits [Zero]

-- Rejects an empty initialization that claims to remove a wire.
failing "Mismatch between"
  initializationRemovesWire : Circuit Angle32 [] 2 1 UnitType
  initializationRemovesWire = AllocateQubits []

-- Accepts an empty initialization that keeps the width unchanged.
emptyInitialization : Circuit Angle32 [] 1 1 UnitType
emptyInitialization = AllocateQubits []

-- Rejects a discard that claims to keep the circuit width.
failing "Mismatch between"
  discardKeepsWidth : Circuit Angle32 [] 2 2 UnitType
  discardKeepsWidth = DiscardQubit 0

-- Accepts a discard that removes exactly one wire.
discardRemovesOneWire : Circuit Angle32 [] 2 1 UnitType
discardRemovesOneWire = DiscardQubit 0

-- Rejects a gate after a discard on a wire index that no longer exists.
failing "Can't find an implementation for So"
  gateAfterDiscardUsesRemovedWire : Circuit Angle32 [] 2 1 UnitType
  gateAfterDiscardUsesRemovedWire = Sequence (DiscardQubit 1) (SingleGate (X 1))

-- Accepts a gate after a discard on a wire that remains.
gateAfterDiscardUsesRemainingWire : Circuit Angle32 [] 2 1 UnitType
gateAfterDiscardUsesRemainingWire = Sequence (DiscardQubit 1) (SingleGate (X 0))

-- Accepts discarding a freshly allocated wire, which restores the original width.
discardAfterAllocation : Circuit Angle32 [] 1 1 UnitType
discardAfterAllocation = Sequence initializeOneWire (DiscardQubit 1)

-- Rejects repeating a circuit that changes the register width.
failing "Mismatch between"
  repeatCircuitThatChangesWidth : Circuit Angle32 [] 1 1 UnitType
  repeatCircuitThatChangesWidth = pow 2 initializeOneWire

-- Accepts repeating a circuit that keeps the register width.
repeatedCircuit : Circuit Angle32 [] 1 1 UnitType
repeatedCircuit = pow 2 oneWireCircuit

-- Measurement results are typed and well scoped.

-- Rejects returning a variable when none is in scope.
failing "Mismatch between"
  returnWithNoVariableInScope : Circuit Angle32 [] 1 1 BitType
  returnWithNoVariableInScope = Return Here

-- Accepts returning the innermost variable of a context that holds a bit.
returnOfBitInScope : Circuit Angle32 [BitType] 1 1 BitType
returnOfBitInScope = Return Here

-- Rejects returning a bit from a circuit whose result is unit.
failing "Mismatch between: BitType and UnitType"
  returnOfBitAsUnit : Circuit Angle32 [BitType] 1 1 UnitType
  returnOfBitAsUnit = Return Here

-- Rejects a measurement where no result is expected.
failing "Mismatch between: BitType and UnitType"
  measurementWithoutResultType : Circuit Angle32 [] 1 1 UnitType
  measurementWithoutResultType = Measure 0

-- Rejects a measurement as the first circuit of a Sequence, which would drop its outcome.
failing "Mismatch between: BitType and UnitType"
  sequenceDropsOutcome : Circuit Angle32 [] 1 1 UnitType
  sequenceDropsOutcome = Sequence (Measure 0) EmptyCircuit

-- Accepts binding the outcome and continuing, which is how an outcome is dropped.
bindDropsOutcome : Circuit Angle32 [] 1 1 UnitType
bindDropsOutcome = Bind (Measure 0) EmptyCircuit

-- Accepts measuring, flipping another wire, and returning the outcome.
measureThenFlipOther : Circuit Angle32 [] 2 2 BitType
measureThenFlipOther = Bind (Measure 0) (Sequence (SingleGate (X 1)) (Return Here))

-- Accepts measuring two wires and returning the first outcome.
measureTwiceReturnFirst : Circuit Angle32 [] 2 2 BitType
measureTwiceReturnFirst = Bind (Measure 0) (Bind (Measure 1) (Return (There Here)))

-- Arrays of measurement results, and tuples of bits in scope.

-- Rejects an array measurement that names the same wire twice.
failing "Can't find an implementation for AllDistinct"
  arrayMeasurementWithRepeatedWire : Circuit Angle32 [] 3 3 (BitArrayType 3)
  arrayMeasurementWithRepeatedWire = MeasureArray [0, 1, 1]

-- Accepts an array measurement of distinct wires, in any order.
arrayMeasurementWithDistinctWires : Circuit Angle32 [] 3 3 (BitArrayType 3)
arrayMeasurementWithDistinctWires = MeasureArray [2, 0, 1]

-- Rejects an array measurement on a wire outside the register.
failing "Can't find an implementation for So"
  arrayMeasurementWireOutOfBounds : Circuit Angle32 [] 2 2 (BitArrayType 2)
  arrayMeasurementWireOutOfBounds = MeasureArray [0, 2]

-- Rejects returning a tuple of bits when no variable is in scope.
failing "Mismatch between"
  tupleReturnWithNoVariableInScope : Circuit Angle32 [] 1 1 (BitTupleType 1)
  tupleReturnWithNoVariableInScope = ReturnBitTuple [Here]

-- Accepts returning bits in scope as a tuple, the same bit more than once.
tupleReturnOfBitsInScope : Circuit Angle32 [BitType, BitType] 1 1 (BitTupleType 3)
tupleReturnOfBitsInScope = ReturnBitTuple [There Here, Here, Here]

-- inv decides which circuits have an inverse.

-- The inverse of a gate is its adjoint.
inverseOfSGateIsSDaggerGate : inv (SingleGate (S {n = 1} 0)) = Just (SingleGate (SDG 0))
inverseOfSGateIsSDaggerGate = Refl

-- Inverting a concrete rotation evaluates its negated angle as well.
inverseOfLiteralRotationReduces :
  inv (SingleGate (RZ {n = 1} (MkAngle32 1) 0))
    = Just (SingleGate (RZ (MkAngle32 (-1)) 0))
inverseOfLiteralRotationReduces = Refl

-- Resetting a wire cannot be inverted.
inverseOfResetIsNothing : {n : Nat} -> (q : Fin n) -> inv (Reset {ctx = []} q) = Nothing
inverseOfResetIsNothing q = Refl

-- Rejects inverting a measurement: inv takes only circuits without a result.
failing "Mismatch between: BitType and UnitType"
  measurementHasNoInverse : Maybe (Circuit Angle32 [] 1 1 UnitType)
  measurementHasNoInverse = inv (Measure {ctx = []} {n = 1} 0)

-- The empty circuit is its own inverse.
inverseOfIdentityIsIdentity : inv (EmptyCircuit {n = 1}) = Just EmptyCircuit
inverseOfIdentityIsIdentity = Refl

-- Inverting a sequence reverses its order and takes each gate's adjoint.
inverseReversesSequence : {n : Nat} -> (q : Fin n) ->
  inv (Sequence (SingleGate (S q)) (SingleGate (T q)))
    = Just (Sequence (SingleGate (TDG q)) (SingleGate (SDG q)))
inverseReversesSequence q = Refl

-- Rejects an equation in which inverting a sequence keeps its original order.
failing "Mismatch between"
  inverseKeepsSequenceOrder :
    inv (Sequence (SingleGate (S {n = 1} 0)) (SingleGate (T 0)))
      = Just (Sequence (SingleGate (SDG 0)) (SingleGate (TDG 0)))
  inverseKeepsSequenceOrder = Refl

-- Inverting a parallel composition inverts each side in place.
inverseOfParallelInvertsEachSide :
  inv (Parallel (SingleGate (S {n = 1} 0)) (SingleGate (T {n = 1} 0)))
    = Just (Parallel (SingleGate (SDG {n = 1} 0)) (SingleGate (TDG {n = 1} 0)))
inverseOfParallelInvertsEachSide = Refl

-- A circuit that measures has no inverse, even when its other gates do.
inverseOfSequenceWithMeasurementIsNothing : {n : Nat} -> (q : Fin n) ->
  inv (Sequence {ctx = []} (SingleGate (H q)) (Bind (Measure q) EmptyCircuit)) = Nothing
inverseOfSequenceWithMeasurementIsNothing q = Refl

-- Binding a measurement outcome cannot be inverted.
inverseOfBoundMeasurementIsNothing : inv (Bind {ctx = []} (Measure {n = 1} 0) EmptyCircuit) = Nothing
inverseOfBoundMeasurementIsNothing = Refl

-- Returning a variable has no quantum effect, so its inverse is the empty circuit.
inverseOfReturnIsIdentity : inv (Return {ctx = [UnitType]} {n = 1} Here) = Just EmptyCircuit
inverseOfReturnIsIdentity = Refl

-- Rejects inverting an array measurement, which has an array result.
failing "Mismatch between: BitArrayType ?k and UnitType"
  arrayMeasurementHasNoInverse : Maybe (Circuit Angle32 [] 2 2 UnitType)
  arrayMeasurementHasNoInverse = inv (MeasureArray {ctx = []} [0, 1])

-- Allocating at least one wire cannot be inverted.
inverseOfInitializationIsNothing : inv (AllocateQubits {n = 1} [Zero]) = Nothing
inverseOfInitializationIsNothing = Refl

-- An empty allocation adds no wire, so its inverse is the empty circuit.
inverseOfEmptyAllocationIsIdentity : inv (AllocateQubits {n = 1} []) = Just EmptyCircuit
inverseOfEmptyAllocationIsIdentity = Refl

-- An empty allocation inside a sequence does not prevent inverting the sequence:
-- the inverse of "allocate nothing, then H" is "H, then the empty circuit".
inverseOfEmptyAllocationBeforeHadamard :
  inv (Sequence (AllocateQubits {n = 1} []) (SingleGate (H 0)))
    = Just (Sequence (SingleGate (H 0)) EmptyCircuit)
inverseOfEmptyAllocationBeforeHadamard = Refl

-- Discarding a wire cannot be inverted.
inverseOfDiscardIsNothing : inv (DiscardQubit {n = 1} 0) = Nothing
inverseOfDiscardIsNothing = Refl

-- pow unfolds by recursion on its literal count, for any circuit.

-- Repeating a circuit zero times gives the empty circuit.
powerZeroIsIdentity : {n : Nat} -> (circuit : Circuit Angle32 [] n n UnitType) -> pow 0 circuit = EmptyCircuit
powerZeroIsIdentity circuit = Refl

-- Repeating a circuit twice gives two copies in sequence.
powerTwoUnfoldsToTwoCopies : {n : Nat} -> (circuit : Circuit Angle32 [] n n UnitType) ->
  pow 2 circuit = Sequence circuit (Sequence circuit EmptyCircuit)
powerTwoUnfoldsToTwoCopies circuit = Refl

-- Rejects an equation in which repeating a circuit twice gives one copy.
failing "Mismatch between"
  powerTwoUnfoldsToOneCopy : (circuit : Circuit Angle32 [] 1 1 UnitType) -> pow 2 circuit = Sequence circuit EmptyCircuit
  powerTwoUnfoldsToOneCopy circuit = Refl

-- The constructor types fix every width change. Through Sequence and Bind,
-- allocating two wires and then discarding one adds one wire.
twoAllocationsAndOneDiscardAddOneWire : Circuit Angle32 [] 0 1 UnitType
twoAllocationsAndOneDiscardAddOneWire = Sequence (AllocateQubits [Zero, One]) (Bind (Measure 0) (DiscardQubit 1))

-- Rejects an output width that ignores the discard. Its counterpart is
-- twoAllocationsAndOneDiscardAddOneWire.
failing "Mismatch between"
  widthThatIgnoresTheDiscard : Circuit Angle32 [] 0 2 UnitType
  widthThatIgnoresTheDiscard = Sequence (AllocateQubits [Zero, One]) (Bind (Measure 0) (DiscardQubit 1))

-- Side by side, a discard on the left and an allocation on the right keep the total width.
discardBesideAllocationKeepsTotalWidth : Circuit Angle32 [] 3 3 UnitType
discardBesideAllocationKeepsTotalWidth = Parallel (DiscardQubit {n = 1} 0) (AllocateQubits {n = 1} [Plus])

-- Rejects a total output width that ignores the allocation on the right. Its counterpart
-- is discardBesideAllocationKeepsTotalWidth.
failing "Mismatch between"
  totalWidthThatIgnoresTheAllocation : Circuit Angle32 [] 3 2 UnitType
  totalWidthThatIgnoresTheAllocation = Parallel (DiscardQubit {n = 1} 0) (AllocateQubits {n = 1} [Plus])

-- Rejects a width change in a circuit that neither allocates nor discards.
failing "Mismatch between"
  widthChangeWithoutAllocationOrDiscard : Circuit Angle32 [] 2 3 UnitType
  widthChangeWithoutAllocationOrDiscard = Sequence (SingleGate (H 0)) (Bind (Measure 1) (SingleGate (X 0)))

-- Rejects a measurement as a branch of a Parallel composition.
failing "Mismatch between: BitType and UnitType"
  measurementBesideBranchWithoutBind : Circuit Angle32 [] 2 2 UnitType
  measurementBesideBranchWithoutBind = Parallel (SingleGate (X {n = 1} 0)) (Measure {n = 1} 0)

-- Rejects an array measurement as a branch of a Parallel composition.
failing "Mismatch between: BitArrayType"
  arrayMeasurementBesideBranchWithoutBind : Circuit Angle32 [] 2 2 UnitType
  arrayMeasurementBesideBranchWithoutBind = Parallel (MeasureArray {n = 1} [0]) (SingleGate (X {n = 1} 0))
