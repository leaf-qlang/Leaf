module DSL.CircuitCompileTimeTest

-- Compile-time checks for DSL.Circuit. The indices of the Circuit constructors
-- reject wires outside the register, widths that do not fit together, and
-- measurement results of the wrong type or out of scope, and subroutine
-- arguments of the wrong bit width. The functions inv and pow evaluate while
-- this module type checks.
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
  measurementWireOutOfBounds : Circuit [] 2 2 BitTy
  measurementWireOutOfBounds = Measure 2

-- Accepts a measurement on the last wire inside the register.
measurementOnLastWire : Circuit [] 2 2 BitTy
measurementOnLastWire = Measure 1

-- Rejects a reset on a wire outside the register.
failing "Can't find an implementation for So"
  resetWireOutOfBounds : Circuit [] 2 2 UnitTy
  resetWireOutOfBounds = Reset [2]

-- Accepts a reset on the last wire inside the register.
resetOnLastWire : Circuit [] 2 2 UnitTy
resetOnLastWire = Reset [1]

-- Rejects a reset that names the same wire twice.
failing "Can't find an implementation for AllDistinct"
  resetOfRepeatedWire : Circuit [] 3 3 UnitTy
  resetOfRepeatedWire = Reset [1, 1]

-- Accepts a reset of distinct wires listed in any order.
resetOfDistinctWiresInAnyOrder : Circuit [] 3 3 UnitTy
resetOfDistinctWiresInAnyOrder = Reset [2, 0]

-- Rejects a discard on a wire outside the register.
failing "Can't find an implementation for So"
  discardWireOutOfBounds : Circuit [] 2 1 UnitTy
  discardWireOutOfBounds = Discard [2]

-- Accepts a discard on the last wire inside the register.
discardOnLastWire : Circuit [] 2 1 UnitTy
discardOnLastWire = Discard [1]

-- Circuit indices enforce gate widths, sequential connections, parallel sums
-- and the number of wires introduced by initialization or removed by discard.

-- Rejects a single-gate circuit whose gate has a different register width.
failing "Mismatch between"
  singleGateWithDifferentRegisterWidth : Circuit [] 1 1 UnitTy
  singleGateWithDifferentRegisterWidth = SingleGate innerCnot

-- Accepts a single-gate circuit whose gate has the same register width.
singleGateWithSameRegisterWidth : Circuit [] 2 2 UnitTy
singleGateWithSameRegisterWidth = SingleGate innerCnot

-- Rejects an empty circuit whose output width differs from its input width.
failing "Mismatch between"
  identityChangesWidth : Circuit [] 1 2 UnitTy
  identityChangesWidth = EmptyCircuit

-- Accepts an empty circuit with equal input and output widths.
identityPreservesWidth : Circuit [] 1 1 UnitTy
identityPreservesWidth = EmptyCircuit

-- Accepts an empty circuit on an empty register.
zeroWireCircuit : Circuit [] 0 0 UnitTy
zeroWireCircuit = EmptyCircuit

-- Rejects a gate application that claims to change the circuit width.
failing "Mismatch between"
  gateApplicationChangesWidth : Circuit [] 1 2 UnitTy
  gateApplicationChangesWidth = SingleGate singleWireGate

-- Accepts a gate application that keeps the circuit width.
gateApplicationPreservesWidth : Circuit [] 1 1 UnitTy
gateApplicationPreservesWidth = SingleGate singleWireGate

-- Rejects sequencing circuits whose intermediate widths do not connect.
failing "Mismatch between"
  sequentialWidthsDoNotMatch : Circuit [] 1 2 UnitTy
  sequentialWidthsDoNotMatch = Sequence oneWireCircuit twoWireCircuit

-- Rejects a sequence whose second circuit ignores a wire added by the first.
failing "Mismatch between"
  sequenceIgnoresInitializedWire : Circuit [] 1 1 UnitTy
  sequenceIgnoresInitializedWire = Sequence initializeOneWire oneWireCircuit

-- Accepts a sequence whose second circuit uses the wire added by the first.
sequentialAllocation : Circuit [] 1 2 UnitTy
sequentialAllocation = Sequence initializeOneWire twoWireCircuit

-- Rejects a parallel composition whose input width is not the sum of its parts.
failing "Mismatch between"
  parallelInputWidthIsNotSum : Circuit [] 1 2 UnitTy
  parallelInputWidthIsNotSum = Parallel oneWireCircuit oneWireCircuit

-- Rejects a parallel composition whose output width is not the sum of its parts.
failing "Mismatch between"
  parallelOutputWidthIsNotSum : Circuit [] 2 3 UnitTy
  parallelOutputWidthIsNotSum = Parallel oneWireCircuit oneWireCircuit

-- Accepts a parallel composition whose widths are the sums of its parts.
localWiresInParallel : Circuit [] 2 2 UnitTy
localWiresInParallel = Parallel oneWireCircuit oneWireCircuit

-- Rejects a parallel composition that drops a wire allocated by one side.
failing "Mismatch between"
  parallelAllocationOmitsOutput : Circuit [] 2 3 UnitTy
  parallelAllocationOmitsOutput = Parallel initializeOneWire initializeOneWire

-- Accepts a parallel composition that keeps the wires allocated by both sides.
parallelAllocation : Circuit [] 2 4 UnitTy
parallelAllocation = Parallel initializeOneWire initializeOneWire

-- Rejects an initialization whose output omits the newly allocated wire.
failing "Mismatch between"
  initializationOmitsOutput : Circuit [] 1 1 UnitTy
  initializationOmitsOutput = Allocate [Zero]

-- Rejects an initialization that claims more new wires than it allocates.
failing "Mismatch between"
  initializationAddsExtraOutput : Circuit [] 1 3 UnitTy
  initializationAddsExtraOutput = Allocate [Zero]

-- Accepts an initialization that adds exactly one wire per initial state.
initializationAddsOneOutput : Circuit [] 1 2 UnitTy
initializationAddsOneOutput = Allocate [Zero]

-- Rejects an empty initialization that claims to remove a wire.
failing "Mismatch between"
  initializationRemovesWire : Circuit [] 2 1 UnitTy
  initializationRemovesWire = Allocate []

-- Accepts an empty initialization that keeps the width unchanged.
emptyInitialization : Circuit [] 1 1 UnitTy
emptyInitialization = Allocate []

-- Rejects a discard that claims to keep the circuit width.
failing "Mismatch between"
  discardKeepsWidth : Circuit [] 2 2 UnitTy
  discardKeepsWidth = Discard [0]

-- Accepts a discard that removes exactly one wire.
discardRemovesOneWire : Circuit [] 2 1 UnitTy
discardRemovesOneWire = Discard [0]

-- Rejects a gate after a discard on a wire index that no longer exists.
failing "Can't find an implementation for So"
  gateAfterDiscardUsesRemovedWire : Circuit [] 2 1 UnitTy
  gateAfterDiscardUsesRemovedWire = Sequence (Discard [1]) (SingleGate (ApplyGate X [1]))

-- Accepts a gate after a discard on a wire that remains.
gateAfterDiscardUsesRemainingWire : Circuit [] 2 1 UnitTy
gateAfterDiscardUsesRemainingWire = Sequence (Discard [1]) (SingleGate (ApplyGate X [0]))

-- Accepts discarding a freshly allocated wire, which restores the original width.
discardAfterAllocation : Circuit [] 1 1 UnitTy
discardAfterAllocation = Sequence initializeOneWire (Discard [1])

-- Rejects a discard that names the same wire twice.
failing "Can't find an implementation for AllDistinct"
  discardOfRepeatedWire : Circuit [] 3 1 UnitTy
  discardOfRepeatedWire = Discard [0, 0]

-- Accepts a discard of distinct wires listed in any order.
discardOfDistinctWiresInAnyOrder : Circuit [] 3 1 UnitTy
discardOfDistinctWiresInAnyOrder = Discard [2, 0]

-- Rejects a discard of two wires that claims to remove only one.
failing "Mismatch between"
  discardOfTwoWiresRemovingOne : Circuit [] 3 2 UnitTy
  discardOfTwoWiresRemovingOne = Discard [2, 0]

-- Accepts a discard of no wire, which keeps the width unchanged.
emptyDiscardKeepsWidth : Circuit [] 2 2 UnitTy
emptyDiscardKeepsWidth = Discard []

-- Rejects repeating a circuit that changes the register width.
failing "Mismatch between"
  repeatCircuitThatChangesWidth : Circuit [] 1 1 UnitTy
  repeatCircuitThatChangesWidth = pow 2 initializeOneWire

-- Accepts repeating a circuit that keeps the register width.
repeatedCircuit : Circuit [] 1 1 UnitTy
repeatedCircuit = pow 2 oneWireCircuit

-- Measurement results are typed and well scoped.

-- Rejects returning a variable when none is in scope.
failing "Mismatch between"
  returnWithNoVariableInScope : Circuit [] 1 1 BitTy
  returnWithNoVariableInScope = Return Here

-- Accepts returning the innermost variable of a context that holds a bit.
returnOfBitInScope : Circuit [BitTy] 1 1 BitTy
returnOfBitInScope = Return Here

-- Rejects returning a bit from a circuit whose result is unit.
failing "Mismatch between: BitTy and UnitTy"
  returnOfBitAsUnit : Circuit [BitTy] 1 1 UnitTy
  returnOfBitAsUnit = Return Here

-- Rejects a measurement where no result is expected.
failing "Mismatch between: BitTy and UnitTy"
  measurementWithoutResultType : Circuit [] 1 1 UnitTy
  measurementWithoutResultType = Measure 0

-- Rejects a measurement as the first circuit of a Sequence, which would drop its outcome.
failing "Mismatch between: BitTy and UnitTy"
  sequenceDropsOutcome : Circuit [] 1 1 UnitTy
  sequenceDropsOutcome = Sequence (Measure 0) EmptyCircuit

-- Accepts binding the outcome and continuing, which is how an outcome is dropped.
bindDropsOutcome : Circuit [] 1 1 UnitTy
bindDropsOutcome = Bind (Measure 0) EmptyCircuit

-- Accepts measuring, flipping another wire, and returning the outcome.
measureThenFlipOther : Circuit [] 2 2 BitTy
measureThenFlipOther = Bind (Measure 0) (Sequence (SingleGate (ApplyGate X [1])) (Return Here))

-- Accepts measuring two wires and returning the first outcome.
measureTwiceReturnFirst : Circuit [] 2 2 BitTy
measureTwiceReturnFirst = Bind (Measure 0) (Bind (Measure 1) (Return (There Here)))

-- Arrays of measurement results.

-- Rejects an array measurement that names the same wire twice.
failing "Can't find an implementation for AllDistinct"
  arrayMeasurementWithRepeatedWire : Circuit [] 3 3 (BitsTy 3)
  arrayMeasurementWithRepeatedWire = MeasureMany [0, 1, 1]

-- Accepts an array measurement of distinct wires, in any order.
arrayMeasurementWithDistinctWires : Circuit [] 3 3 (BitsTy 3)
arrayMeasurementWithDistinctWires = MeasureMany [2, 0, 1]

-- Rejects an array measurement on a wire outside the register.
failing "Can't find an implementation for So"
  arrayMeasurementWireOutOfBounds : Circuit [] 2 2 (BitsTy 2)
  arrayMeasurementWireOutOfBounds = MeasureMany [0, 2]

-- inv decides which circuits have an inverse.

-- The inverse of a gate is its adjoint.
inverseOfSGateIsSDaggerGate : inv (SingleGate (ApplyGate {n = 1} S [0])) = Just (SingleGate (ApplyGate SDG [0]))
inverseOfSGateIsSDaggerGate = Refl

-- Inverting a concrete rotation evaluates its negated angle as well.
inverseOfLiteralRotationReduces :
  inv (SingleGate (ApplyGate {ctx = []} {n = 1} (RZ (Const (angleFromFractionOfPi 32 1 7))) [0]))
    = Just (SingleGate (ApplyGate (RZ (Const (angleFromFractionOfPi 32 (-1) 7))) [0]))
inverseOfLiteralRotationReduces = Refl

-- Resetting a wire cannot be inverted.
inverseOfResetIsNothing : {n : Nat} -> (q : Fin n) -> inv (Reset {ctx = []} [q]) = Nothing
inverseOfResetIsNothing q = Refl

-- An empty reset acts on no wire, so its inverse is the empty circuit.
inverseOfEmptyResetIsEmpty : inv (Reset {ctx = []} {n = 1} []) = Just EmptyCircuit
inverseOfEmptyResetIsEmpty = Refl

-- Rejects inverting a measurement: inv takes only circuits without a result.
failing "Mismatch between: BitTy and UnitTy"
  measurementHasNoInverse : Maybe (Circuit [] 1 1 UnitTy)
  measurementHasNoInverse = inv (Measure {ctx = []} {n = 1} 0)

-- The empty circuit is its own inverse.
inverseOfIdentityIsIdentity : inv (EmptyCircuit {n = 1}) = Just EmptyCircuit
inverseOfIdentityIsIdentity = Refl

-- Inverting a sequence reverses its order and takes each gate's adjoint.
inverseReversesSequence : {n : Nat} -> (q : Fin n) ->
  inv (Sequence (SingleGate (ApplyGate S [q])) (SingleGate (ApplyGate T [q])))
    = Just (Sequence (SingleGate (ApplyGate TDG [q])) (SingleGate (ApplyGate SDG [q])))
inverseReversesSequence q = Refl

-- Rejects an equation in which inverting a sequence keeps its original order.
failing "Mismatch between"
  inverseKeepsSequenceOrder :
    inv (Sequence (SingleGate (ApplyGate {n = 1} S [0])) (SingleGate (ApplyGate T [0])))
      = Just (Sequence (SingleGate (ApplyGate SDG [0])) (SingleGate (ApplyGate TDG [0])))
  inverseKeepsSequenceOrder = Refl

-- Inverting a parallel composition inverts each side in place.
inverseOfParallelInvertsEachSide :
  inv (Parallel (SingleGate (ApplyGate {n = 1} S [0])) (SingleGate (ApplyGate {n = 1} T [0])))
    = Just (Parallel (SingleGate (ApplyGate {n = 1} SDG [0])) (SingleGate (ApplyGate {n = 1} TDG [0])))
inverseOfParallelInvertsEachSide = Refl

-- A circuit that measures has no inverse, even when its other gates do.
inverseOfSequenceWithMeasurementIsNothing : {n : Nat} -> (q : Fin n) ->
  inv (Sequence {ctx = []} (SingleGate (ApplyGate H [q])) (Bind (Measure q) EmptyCircuit)) = Nothing
inverseOfSequenceWithMeasurementIsNothing q = Refl

-- Binding a measurement outcome cannot be inverted.
inverseOfBoundMeasurementIsNothing : inv (Bind {ctx = []} (Measure {n = 1} 0) EmptyCircuit) = Nothing
inverseOfBoundMeasurementIsNothing = Refl

-- Returning a variable has no quantum effect, so its inverse is the empty circuit.
inverseOfReturnIsIdentity : inv (Return {ctx = [UnitTy]} {n = 1} Here) = Just EmptyCircuit
inverseOfReturnIsIdentity = Refl

-- Rejects inverting an array measurement, which has an array result.
failing "Mismatch between: BitsTy ?k and UnitTy"
  arrayMeasurementHasNoInverse : Maybe (Circuit [] 2 2 UnitTy)
  arrayMeasurementHasNoInverse = inv (MeasureMany {ctx = []} [0, 1])

-- Allocating at least one wire cannot be inverted.
inverseOfInitializationIsNothing : inv (Allocate {n = 1} [Zero]) = Nothing
inverseOfInitializationIsNothing = Refl

-- An empty allocation adds no wire, so its inverse is the empty circuit.
inverseOfEmptyAllocationIsIdentity : inv (Allocate {n = 1} []) = Just EmptyCircuit
inverseOfEmptyAllocationIsIdentity = Refl

-- An empty allocation inside a sequence does not prevent inverting the sequence:
-- the inverse of "allocate nothing, then H" is "H, then the empty circuit".
inverseOfEmptyAllocationBeforeHadamard :
  inv (Sequence (Allocate {n = 1} []) (SingleGate (ApplyGate H [0])))
    = Just (Sequence (SingleGate (ApplyGate H [0])) EmptyCircuit)
inverseOfEmptyAllocationBeforeHadamard = Refl

-- Discarding a wire cannot be inverted.
inverseOfDiscardIsNothing : inv (Discard {n = 1} [0]) = Nothing
inverseOfDiscardIsNothing = Refl

-- An empty discard removes no wire, so its inverse is the empty circuit.
inverseOfEmptyDiscardIsEmpty : inv (Discard {ctx = []} {n = 1} []) = Just EmptyCircuit
inverseOfEmptyDiscardIsEmpty = Refl

-- pow unfolds by recursion on its literal count, for any circuit.

-- Repeating a circuit zero times gives the empty circuit.
powerZeroIsIdentity : {n : Nat} -> (circuit : Circuit [] n n UnitTy) -> pow 0 circuit = EmptyCircuit
powerZeroIsIdentity circuit = Refl

-- Repeating a circuit twice gives two copies in sequence.
powerTwoUnfoldsToTwoCopies : {n : Nat} -> (circuit : Circuit [] n n UnitTy) ->
  pow 2 circuit = Sequence circuit (Sequence circuit EmptyCircuit)
powerTwoUnfoldsToTwoCopies circuit = Refl

-- Rejects an equation in which repeating a circuit twice gives one copy.
failing "Mismatch between"
  powerTwoUnfoldsToOneCopy : (circuit : Circuit [] 1 1 UnitTy) -> pow 2 circuit = Sequence circuit EmptyCircuit
  powerTwoUnfoldsToOneCopy circuit = Refl

-- The constructor types fix every width change. Through Sequence and Bind,
-- allocating two wires and then discarding one adds one wire.
twoAllocationsAndOneDiscardAddOneWire : Circuit [] 0 1 UnitTy
twoAllocationsAndOneDiscardAddOneWire = Sequence (Allocate [Zero, One]) (Bind (Measure 0) (Discard [1]))

-- Rejects an output width that ignores the discard. Its counterpart is
-- twoAllocationsAndOneDiscardAddOneWire.
failing "Mismatch between"
  widthThatIgnoresTheDiscard : Circuit [] 0 2 UnitTy
  widthThatIgnoresTheDiscard = Sequence (Allocate [Zero, One]) (Bind (Measure 0) (Discard [1]))

-- Side by side, a discard on the left and an allocation on the right keep the total width.
discardBesideAllocationKeepsTotalWidth : Circuit [] 3 3 UnitTy
discardBesideAllocationKeepsTotalWidth = Parallel (Discard {n = 1} [0]) (Allocate {n = 1} [Plus])

-- Rejects a total output width that ignores the allocation on the right. Its counterpart
-- is discardBesideAllocationKeepsTotalWidth.
failing "Mismatch between"
  totalWidthThatIgnoresTheAllocation : Circuit [] 3 2 UnitTy
  totalWidthThatIgnoresTheAllocation = Parallel (Discard {n = 1} [0]) (Allocate {n = 1} [Plus])

-- Rejects a width change in a circuit that neither allocates nor discards.
failing "Mismatch between"
  widthChangeWithoutAllocationOrDiscard : Circuit [] 2 3 UnitTy
  widthChangeWithoutAllocationOrDiscard = Sequence (SingleGate (ApplyGate H [0])) (Bind (Measure 1) (SingleGate (ApplyGate X [0])))

-- Rejects a measurement as a branch of a Parallel composition.
failing "Mismatch between: BitTy and UnitTy"
  measurementBesideBranchWithoutBind : Circuit [] 2 2 UnitTy
  measurementBesideBranchWithoutBind = Parallel (SingleGate (ApplyGate {n = 1} X [0])) (Measure {n = 1} 0)

-- Rejects an array measurement as a branch of a Parallel composition.
failing "Mismatch between: BitsTy"
  arrayMeasurementBesideBranchWithoutBind : Circuit [] 2 2 UnitTy
  arrayMeasurementBesideBranchWithoutBind = Parallel (MeasureMany {n = 1} [0]) (SingleGate (ApplyGate {n = 1} X [0]))

-- An angle argument of a subroutine call has the bit width of its parameter.

-- A subroutine with one 32-bit angle parameter: an RX by that angle on its wire.
rotationByParameterSubroutine : SubroutineDefinition [AngleTy 32] 1 UnitTy
rotationByParameterSubroutine =
  MkSubroutineDefinition "rotation_by_parameter" (SingleGate (ApplyGate (RX (Var Here)) [0]))

-- Rejects a call that passes a 64-bit angle for the 32-bit parameter. The
-- accepted counterpart is subroutineCallWithArgumentOfParameterBitWidth below.
failing "Mismatch between"
  subroutineCallWithArgumentOfOtherBitWidth : Circuit [] 1 1 UnitTy
  subroutineCallWithArgumentOfOtherBitWidth =
    CallSubroutine rotationByParameterSubroutine [Const (angleFromFractionOfPi 64 1 7)] [0]

-- Accepts the same call with a 32-bit angle.
subroutineCallWithArgumentOfParameterBitWidth : Circuit [] 1 1 UnitTy
subroutineCallWithArgumentOfParameterBitWidth =
  CallSubroutine rotationByParameterSubroutine [Const (angleFromFractionOfPi 32 1 7)] [0]
