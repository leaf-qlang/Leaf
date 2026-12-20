module DSL.CircuitCompileTimeTest

-- Compile-time checks for DSL.Circuit. The indices of the Circuit constructors
-- reject wires outside the register, widths that do not fit together,
-- measurement results of the wrong type or out of scope, and subroutine
-- arguments of the wrong bit width. Subroutine bodies neither allocate nor
-- discard wires. A Unitary circuit, and a circuit whose effect is left open,
-- cannot allocate, discard, reset or measure wires, bind results or call
-- General subroutines, and the body of a Unitary subroutine is a Unitary
-- circuit. The function pow evaluates while this module type checks.
--
-- Each rejection sits in a failing block, which the compiler accepts only if
-- the code inside fails to type check with the expected error. Each rejection
-- is followed by an accepted construction that differs only in the invalid
-- part; the accepted constructions guard against unrelated proof-search
-- failures in the rejection tests.
--
-- Each equation is proved by Refl, so it must hold by evaluation alone; a test
-- also fails if a function it evaluates stops being public export. Expected
-- values are written out in full: Idris may stop reducing when one side of an
-- equation is the name of a top-level definition.
--
-- Shared fixtures live in DSL.Helper.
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
  measurementWireOutOfBounds : Circuit General [] 2 2 BitTy
  measurementWireOutOfBounds = Measure 2

-- Accepts a measurement on the last wire inside the register.
measurementOnLastWire : Circuit General [] 2 2 BitTy
measurementOnLastWire = Measure 1

-- Rejects a reset on a wire outside the register.
failing "Can't find an implementation for So"
  resetWireOutOfBounds : Circuit General [] 2 2 UnitTy
  resetWireOutOfBounds = Reset [2]

-- Accepts a reset on the last wire inside the register.
resetOnLastWire : Circuit General [] 2 2 UnitTy
resetOnLastWire = Reset [1]

-- Rejects a reset that names the same wire twice.
failing "Can't find an implementation for AllDistinct"
  resetOfRepeatedWire : Circuit General [] 3 3 UnitTy
  resetOfRepeatedWire = Reset [1, 1]

-- Accepts a reset of distinct wires listed in any order.
resetOfDistinctWiresInAnyOrder : Circuit General [] 3 3 UnitTy
resetOfDistinctWiresInAnyOrder = Reset [2, 0]

-- Rejects a discard on a wire outside the register.
failing "Can't find an implementation for So"
  discardWireOutOfBounds : Circuit General [] 2 1 UnitTy
  discardWireOutOfBounds = Discard [2]

-- Accepts a discard on the last wire inside the register.
discardOnLastWire : Circuit General [] 2 1 UnitTy
discardOnLastWire = Discard [1]

-- Circuit indices enforce gate widths, sequential connections, parallel sums
-- and the number of wires added by allocation or removed by discard.

-- Rejects a single-gate circuit whose gate has a different register width. Its
-- counterpart is twoWireCircuit in DSL.Helper.
failing "Mismatch between"
  singleGateWithDifferentRegisterWidth : Circuit General [] 1 1 UnitTy
  singleGateWithDifferentRegisterWidth = SingleGate innerCnot

-- Rejects an empty circuit whose output width differs from its input width.
failing "Mismatch between"
  emptyCircuitChangesWidth : Circuit General [] 1 2 UnitTy
  emptyCircuitChangesWidth = EmptyCircuit

-- Accepts an empty circuit with equal input and output widths.
emptyCircuitPreservesWidth : Circuit General [] 1 1 UnitTy
emptyCircuitPreservesWidth = EmptyCircuit

-- Rejects a gate application that claims to change the circuit width. Its
-- counterpart is oneWireCircuit in DSL.Helper.
failing "Mismatch between"
  gateApplicationChangesWidth : Circuit General [] 1 2 UnitTy
  gateApplicationChangesWidth = SingleGate singleWireGate

-- Rejects sequencing circuits whose intermediate widths do not connect.
failing "Mismatch between"
  sequentialWidthsDoNotMatch : Circuit General [] 1 2 UnitTy
  sequentialWidthsDoNotMatch = Sequence oneWireCircuit twoWireCircuit

-- Accepts a sequence whose second circuit uses the wire added by the first.
sequentialAllocation : Circuit General [] 1 2 UnitTy
sequentialAllocation = Sequence allocateOneWire twoWireCircuit

-- Rejects a parallel composition whose input width is not the sum of its parts.
failing "Mismatch between"
  parallelInputWidthIsNotSum : Circuit General [] 1 2 UnitTy
  parallelInputWidthIsNotSum = Parallel oneWireCircuit oneWireCircuit

-- Rejects a parallel composition whose output width is not the sum of its parts.
failing "Mismatch between"
  parallelOutputWidthIsNotSum : Circuit General [] 2 3 UnitTy
  parallelOutputWidthIsNotSum = Parallel oneWireCircuit oneWireCircuit

-- Accepts a parallel composition whose widths are the sums of its parts.
localWiresInParallel : Circuit General [] 2 2 UnitTy
localWiresInParallel = Parallel oneWireCircuit oneWireCircuit

-- Rejects an allocation whose output omits the new wire. Its counterpart is
-- allocateOneWire in DSL.Helper.
failing "Mismatch between"
  allocationOmitsOutput : Circuit General [] 1 1 UnitTy
  allocationOmitsOutput = Allocate [Zero]

-- Accepts an empty allocation that keeps the width unchanged.
emptyAllocation : Circuit General [] 1 1 UnitTy
emptyAllocation = Allocate []

-- Rejects a discard that claims to keep the circuit width.
failing "Mismatch between"
  discardKeepsWidth : Circuit General [] 2 2 UnitTy
  discardKeepsWidth = Discard [0]

-- Accepts a discard that removes exactly one wire.
discardRemovesOneWire : Circuit General [] 2 1 UnitTy
discardRemovesOneWire = Discard [0]

-- Accepts discarding a freshly allocated wire, which restores the original width.
discardAfterAllocation : Circuit General [] 1 1 UnitTy
discardAfterAllocation = Sequence allocateOneWire (Discard [1])

-- Rejects a discard that names the same wire twice.
failing "Can't find an implementation for AllDistinct"
  discardOfRepeatedWire : Circuit General [] 3 1 UnitTy
  discardOfRepeatedWire = Discard [0, 0]

-- Accepts a discard of distinct wires listed in any order.
discardOfDistinctWiresInAnyOrder : Circuit General [] 3 1 UnitTy
discardOfDistinctWiresInAnyOrder = Discard [2, 0]

-- Accepts a discard of no wire, which keeps the width unchanged.
emptyDiscardKeepsWidth : Circuit General [] 2 2 UnitTy
emptyDiscardKeepsWidth = Discard []

-- Rejects repeating a circuit that changes the register width. Its counterpart
-- is powerTwoUnfoldsToTwoCopies below, which repeats any circuit that keeps the
-- register width.
failing "Mismatch between"
  repeatCircuitThatChangesWidth : Circuit General [] 1 1 UnitTy
  repeatCircuitThatChangesWidth = pow 2 allocateOneWire

-- Measurement results are typed and well scoped.

-- Rejects returning a variable when none is in scope.
failing "Mismatch between"
  returnWithNoVariableInScope : Circuit General [] 1 1 BitTy
  returnWithNoVariableInScope = Return Here

-- Accepts returning the innermost variable of a context that holds a bit.
returnOfBitInScope : Circuit General [BitTy] 1 1 BitTy
returnOfBitInScope = Return Here

-- Rejects returning a bit from a circuit whose result is unit.
failing "Mismatch between: BitTy and UnitTy"
  returnOfBitAsUnit : Circuit General [BitTy] 1 1 UnitTy
  returnOfBitAsUnit = Return Here

-- Rejects a measurement where no result is expected.
failing "Mismatch between: BitTy and UnitTy"
  measurementWithoutResultType : Circuit General [] 1 1 UnitTy
  measurementWithoutResultType = Measure 0

-- Rejects a measurement as the first circuit of a Sequence, which would drop its outcome.
failing "Mismatch between: BitTy and UnitTy"
  sequenceDropsOutcome : Circuit General [] 1 1 UnitTy
  sequenceDropsOutcome = Sequence (Measure 0) EmptyCircuit

-- Accepts binding the outcome and continuing, which is how an outcome is dropped.
bindDropsOutcome : Circuit General [] 1 1 UnitTy
bindDropsOutcome = Bind (Measure 0) EmptyCircuit

-- Accepts measuring, flipping another wire, and returning the outcome.
measureThenFlipOther : Circuit General [] 2 2 BitTy
measureThenFlipOther = Bind (Measure 0) (Sequence (SingleGate (ApplyGate X [1])) (Return Here))

-- Accepts measuring two wires and returning the first outcome.
measureTwiceReturnFirst : Circuit General [] 2 2 BitTy
measureTwiceReturnFirst = Bind (Measure 0) (Bind (Measure 1) (Return (There Here)))

-- Arrays of measurement results.

-- Rejects an array measurement that names the same wire twice.
failing "Can't find an implementation for AllDistinct"
  arrayMeasurementWithRepeatedWire : Circuit General [] 3 3 (BitsTy 3)
  arrayMeasurementWithRepeatedWire = MeasureMany [0, 1, 1]

-- Accepts an array measurement of distinct wires, in any order.
arrayMeasurementWithDistinctWires : Circuit General [] 3 3 (BitsTy 3)
arrayMeasurementWithDistinctWires = MeasureMany [2, 0, 1]

-- Rejects an array measurement on a wire outside the register.
failing "Can't find an implementation for So"
  arrayMeasurementWireOutOfBounds : Circuit General [] 2 2 (BitsTy 2)
  arrayMeasurementWireOutOfBounds = MeasureMany [0, 2]

-- pow unfolds by recursion on its literal count, for any circuit.

-- Repeating a circuit twice gives two copies in sequence.
powerTwoUnfoldsToTwoCopies : {n : Nat} -> (circuit : Circuit General [] n n UnitTy) ->
  pow 2 circuit = Sequence circuit (Sequence circuit EmptyCircuit)
powerTwoUnfoldsToTwoCopies circuit = Refl

-- The constructor types fix every width change. Through Sequence and Bind,
-- allocating two wires and then discarding one adds one wire.
twoAllocationsAndOneDiscardAddOneWire : Circuit General [] 0 1 UnitTy
twoAllocationsAndOneDiscardAddOneWire = Sequence (Allocate [Zero, One]) (Bind (Measure 0) (Discard [1]))

-- Rejects an output width that ignores the discard. Its counterpart is
-- twoAllocationsAndOneDiscardAddOneWire.
failing "Mismatch between"
  widthThatIgnoresTheDiscard : Circuit General [] 0 2 UnitTy
  widthThatIgnoresTheDiscard = Sequence (Allocate [Zero, One]) (Bind (Measure 0) (Discard [1]))

-- Rejects a measurement as a branch of a Parallel composition.
failing "Mismatch between: BitTy and UnitTy"
  measurementBesideBranchWithoutBind : Circuit General [] 2 2 UnitTy
  measurementBesideBranchWithoutBind = Parallel (SingleGate (ApplyGate {n = 1} X [0])) (Measure {n = 1} 0)

-- Rejects an array measurement as a branch of a Parallel composition.
failing "Mismatch between: BitsTy"
  arrayMeasurementBesideBranchWithoutBind : Circuit General [] 2 2 UnitTy
  arrayMeasurementBesideBranchWithoutBind = Parallel (MeasureMany {n = 1} [0]) (SingleGate (ApplyGate {n = 1} X [0]))

-- A subroutine body neither allocates nor discards wires. Other circuits may
-- do both.

-- Accepts a circuit outside a subroutine that discards a wire and allocates
-- another in its place.
replaceFirstWire : Circuit General [] 2 2 UnitTy
replaceFirstWire = Sequence (Discard [0]) (Allocate [Zero])

-- Rejects the same circuit as a subroutine body.
failing "Can't find an implementation for NoAllocateOrDiscard"
  subroutineReplacingInput : SubroutineDefinition General [] 2 UnitTy
  subroutineReplacingInput = MkSubroutineDefinition "replace_input" replaceFirstWire

-- Accepts gates and resets in a subroutine body.
subroutineSwappingAndResetting : SubroutineDefinition General [] 2 UnitTy
subroutineSwappingAndResetting =
  MkSubroutineDefinition "swap_and_reset" (Sequence (SingleGate (ApplyGate SWAP [1, 0])) (Reset [0]))

-- Rejects a subroutine body that allocates and discards a temporary wire
-- inside Parallel: an allocation inside Parallel is found too.
failing "Can't find an implementation for NoAllocateOrDiscard"
  subroutineDiscardingTemporaryWire : SubroutineDefinition General [] 2 UnitTy
  subroutineDiscardingTemporaryWire =
    MkSubroutineDefinition "discard_temporary" (Parallel discardAfterAllocation (EmptyCircuit {n = 1}))

-- Accepts a subroutine body that resets a wire inside Parallel.
subroutineResettingInParallel : SubroutineDefinition General [] 2 UnitTy
subroutineResettingInParallel =
  MkSubroutineDefinition "reset_in_parallel" (Parallel (Reset {n = 1} [0]) (EmptyCircuit {n = 1}))

-- Rejects a subroutine body that allocates and discards a temporary wire in
-- the first circuit of a Bind: an allocation there is found too.
failing "Can't find an implementation for NoAllocateOrDiscard"
  subroutineMeasuringAfterTemporaryWire : SubroutineDefinition General [] 1 BitTy
  subroutineMeasuringAfterTemporaryWire =
    MkSubroutineDefinition "measure_after_temporary" (Bind (Sequence discardAfterAllocation (Measure 0)) (Return Here))

-- Accepts a subroutine body that binds the measurement of its own wire.
subroutineReturningMeasurement : SubroutineDefinition General [] 1 BitTy
subroutineReturningMeasurement =
  MkSubroutineDefinition "return_measurement" (Bind (Measure 0) (Return Here))

-- A call is not looked into: the body of the called subroutine was checked
-- when its definition was made, so a call of an unknown subroutine is accepted.
subroutineCallingAnother : SubroutineDefinition General [] 2 BitTy -> SubroutineDefinition General [] 2 BitTy
subroutineCallingAnother inner =
  MkSubroutineDefinition "outer" (CallSubroutine inner [] [0, 1])

-- Rejects a subroutine whose body is a parameter: proof search cannot find the
-- evidence for an unknown body.
failing "Can't find an implementation for NoAllocateOrDiscard"
  subroutineWithUnknownBody : Circuit General ctx n n t -> SubroutineDefinition General ctx n t
  subroutineWithUnknownBody circuit = MkSubroutineDefinition "unknown" circuit

-- Accepts the same body when the evidence comes with it.
subroutineWithVerifiedBody : (circuit : Circuit General ctx n n t) ->
  (0 noAllocateOrDiscard : NoAllocateOrDiscard circuit) -> SubroutineDefinition General ctx n t
subroutineWithVerifiedBody circuit noAllocateOrDiscard = MkSubroutineDefinition "verified" circuit

-- An angle argument of a subroutine call has the bit width of its parameter.

-- A subroutine with one 32-bit angle parameter: an RX by that angle on its wire.
rotationByParameterSubroutine : SubroutineDefinition General [AngleTy 32] 1 UnitTy
rotationByParameterSubroutine =
  MkSubroutineDefinition "rotation_by_parameter" (SingleGate (ApplyGate (RX (Var Here)) [0]))

-- Rejects a call that passes a 64-bit angle for the 32-bit parameter. The
-- accepted counterpart is subroutineCallWithArgumentOfParameterBitWidth below.
failing "Mismatch between"
  subroutineCallWithArgumentOfOtherBitWidth : Circuit General [] 1 1 UnitTy
  subroutineCallWithArgumentOfOtherBitWidth =
    CallSubroutine rotationByParameterSubroutine [Const (angleFromFractionOfPi 64 1 7)] [0]

-- Accepts the same call with a 32-bit angle.
subroutineCallWithArgumentOfParameterBitWidth : Circuit General [] 1 1 UnitTy
subroutineCallWithArgumentOfParameterBitWidth =
  CallSubroutine rotationByParameterSubroutine [Const (angleFromFractionOfPi 32 1 7)] [0]

-- The effect of a circuit says whether it may allocate, discard, reset or
-- measure wires, bind results and call General subroutines.

-- Rejects a measurement in a Unitary circuit. Its counterpart is
-- measurementOnLastWire.
failing "Mismatch between: General and Unitary"
  measurementInUnitaryCircuit : Circuit Unitary [] 1 1 BitTy
  measurementInUnitaryCircuit = Measure 0

-- Rejects an allocation in a Unitary circuit. Its counterpart is
-- allocateOneWire in DSL.Helper.
failing "Mismatch between: General and Unitary"
  allocationInUnitaryCircuit : Circuit Unitary [] 1 2 UnitTy
  allocationInUnitaryCircuit = Allocate [Zero]

-- Rejects a gate followed by a reset in a Unitary circuit. Its counterpart is
-- gatesWithOpenEffect below, which accepts gates at any effect.
failing "Mismatch between: General and Unitary"
  resetAfterGateInUnitaryCircuit : Circuit Unitary [] 1 1 UnitTy
  resetAfterGateInUnitaryCircuit = Sequence (SingleGate (ApplyGate H [0])) (Reset [0])

-- Rejects a reset in a circuit whose effect is left open.
failing "Mismatch between: General and effect"
  resetWithOpenEffect : Circuit effect [] 1 1 UnitTy
  resetWithOpenEffect = Sequence (SingleGate (ApplyGate H [0])) (Reset [0])

-- Accepts gates in a circuit whose effect is left open.
gatesWithOpenEffect : Circuit effect [] 1 1 UnitTy
gatesWithOpenEffect = Sequence (SingleGate (ApplyGate H [0])) (SingleGate (ApplyGate X [0]))

-- Rejects a circuit fixed as Unitary as a part of a General circuit.
failing "Mismatch between: General and Unitary"
  unitaryPartOfGeneralCircuit : Circuit Unitary [] 1 1 UnitTy -> Circuit General [] 1 1 UnitTy
  unitaryPartOfGeneralCircuit circuit = Sequence circuit (Reset [0])

-- Accepts the same part when its effect is left open.
openEffectPartOfGeneralCircuit : ({0 effect : CircuitEffect} -> Circuit effect [] 1 1 UnitTy) ->
                                 Circuit General [] 1 1 UnitTy
openEffectPartOfGeneralCircuit circuit = Sequence circuit (Reset [0])

-- The body of a Unitary subroutine is a Unitary circuit. A call of a Unitary
-- subroutine builds circuits of either effect.

-- A Unitary subroutine with the body of rotationByParameterSubroutine.
unitaryRotationByParameterSubroutine : SubroutineDefinition Unitary [AngleTy 32] 1 UnitTy
unitaryRotationByParameterSubroutine =
  MkSubroutineDefinition "unitary_rotation_by_parameter" (SingleGate (ApplyGate (RX (Var Here)) [0]))

-- Rejects a reset in the body of a Unitary subroutine.
failing "Mismatch between: General and Unitary"
  resettingUnitarySubroutine : SubroutineDefinition Unitary [] 1 UnitTy
  resettingUnitarySubroutine = MkSubroutineDefinition "resetting" (Reset [0])

-- Accepts the same body in a General subroutine.
resettingGeneralSubroutine : SubroutineDefinition General [] 1 UnitTy
resettingGeneralSubroutine = MkSubroutineDefinition "resetting" (Reset [0])

-- Rejects a General subroutine in a call of a Unitary subroutine.
failing "Mismatch between: General and Unitary"
  unitaryCallOfGeneralSubroutine : Circuit General [] 1 1 UnitTy
  unitaryCallOfGeneralSubroutine = CallUnitarySubroutine resettingGeneralSubroutine False [] [0]

-- Accepts the same subroutine in a General call.
generalCallOfGeneralSubroutine : Circuit General [] 1 1 UnitTy
generalCallOfGeneralSubroutine = CallSubroutine resettingGeneralSubroutine [] [0]

-- Rejects a call of a General subroutine in a Unitary circuit.
failing "Mismatch between: General and Unitary"
  generalCallInUnitaryCircuit : Circuit Unitary [] 1 1 UnitTy
  generalCallInUnitaryCircuit =
    CallSubroutine rotationByParameterSubroutine [Const (angleFromFractionOfPi 32 1 7)] [0]

-- Accepts a call of the Unitary subroutine with the same body in a Unitary circuit.
unitaryCallInUnitaryCircuit : Circuit Unitary [] 1 1 UnitTy
unitaryCallInUnitaryCircuit =
  CallUnitarySubroutine unitaryRotationByParameterSubroutine False [Const (angleFromFractionOfPi 32 1 7)] [0]

-- Accepts the same call as a part of a General circuit.
unitaryCallInGeneralCircuit : Circuit General [] 1 1 UnitTy
unitaryCallInGeneralCircuit =
  Sequence (CallUnitarySubroutine unitaryRotationByParameterSubroutine False [Const (angleFromFractionOfPi 32 1 7)] [0])
           (Reset [0])
