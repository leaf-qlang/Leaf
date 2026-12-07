module DSL.MonadicCircuitBuilderCompileTimeTest

-- Compile-time checks for do-notation in DSL.MonadicCircuitBuilder: a do block
-- runs its lines in order, resolves the position of every variable it returns,
-- keeps the proof obligations of the constructors it calls and the register
-- widths of its lines, and keeps no register width at run time.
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
--
-- Apart from Data.Fin, Data.Vect, DSL.Core, DSL.Gates and the fixtures in
-- DSL.Helper, the module imports only DSL.MonadicCircuitBuilder, so it also
-- checks that DSL.MonadicCircuitBuilder is enough to write and evaluate do blocks.

import Data.Fin
import Data.Vect
import DSL.Core
import DSL.Gates
import DSL.Helper
import DSL.MonadicCircuitBuilder

%default total

-- A gate operation is the single-gate circuit.
singleGateOperationIsSingleGateCircuit : x {ctx = []} {n = 1} 0 = SingleGate (X 0)
singleGateOperationIsSingleGateCircuit = Refl

identityOperationIsSingleGateCircuit : identity {ctx = []} {n = 1} 0 = SingleGate (Id 0)
identityOperationIsSingleGateCircuit = Refl

-- The reset operation is the reset circuit.
resetOperationIsResetCircuit : reset {ctx = []} {n = 1} 0 = Reset 0
resetOperationIsResetCircuit = Refl

-- The discard operation is the discard circuit.
discardOperationIsDiscardCircuit : discard {ctx = []} {n = 1} 1 = DiscardQubit 1
discardOperationIsDiscardCircuit = Refl

-- The allocate operation is the allocation circuit.
allocateOperationIsAllocationCircuit : allocate {ctx = []} {n = 1} [Zero, One] = AllocateQubits [Zero, One]
allocateOperationIsAllocationCircuit = Refl

-- The parallel operation is the parallel circuit.
parallelOperationIsParallelCircuit :
  parallel {ctx = []} (x {n = 1} 0) (h {n = 2} 1)
    = Parallel (SingleGate (X {n = 1} 0)) (SingleGate (H {n = 2} 1))
parallelOperationIsParallelCircuit = Refl

-- An allocation grows the register, and a parallel line splits it into two parts.
allocateThenRunInParallel : {0 ctx : ClassicalContext} -> Circuit ctx 1 3 UnitType
allocateThenRunInParallel = do
  allocate [Zero, One]
  parallel (h {n = 1} 0) (cx {n = 2} 0 1)

allocatingThenRunningInParallelSequencesBoth :
  allocateThenRunInParallel {ctx = []}
    = Sequence (AllocateQubits {ctx = []} {n = 1} [Zero, One])
        (Parallel (SingleGate (H {n = 1} 0)) (SingleGate (CX {n = 2} 0 1)))
allocatingThenRunningInParallelSequencesBoth = Refl

-- A do block runs its lines in order.
doBlockSequencesGatesInOrder :
  the (Circuit [] 2 2 UnitType) (do h 0; cx 0 1)
    = Sequence (SingleGate (H 0)) (SingleGate (CX 0 1))
doBlockSequencesGatesInOrder = Refl

-- Measurements anywhere in a block, with gates after them, each outcome named.
measureThreeTimesReturnFirst : {0 ctx : ClassicalContext} -> Circuit ctx 0 3 BitType
measureThreeTimesReturnFirst = do
  AllocateQubits [Zero, Zero, Zero]
  h 0
  first <- measure 0
  cx 0 1
  second <- measure 1
  x 2
  third <- measure 2
  h 0
  Return first

measureThreeTimesReturnLast : {0 ctx : ClassicalContext} -> Circuit ctx 0 3 BitType
measureThreeTimesReturnLast = do
  AllocateQubits [Zero, Zero, Zero]
  first <- measure 0
  second <- measure 1
  third <- measure 2
  Return third

-- Three bindings deep, the first outcome is two steps out from the innermost variable.
returnedFirstOutcomeIsTwoStepsOut :
  measureThreeTimesReturnFirst {ctx = []}
    = Sequence (AllocateQubits {ctx = []} {n = 0} [Zero, Zero, Zero])
        (Sequence (SingleGate (H 0))
          (Bind (Measure 0)
            (Sequence (SingleGate (CX 0 1))
              (Bind (Measure 1)
                (Sequence (SingleGate (X 2))
                  (Bind (Measure 2)
                    (Sequence (SingleGate (H 0))
                      (Return (There (There Here))))))))))
returnedFirstOutcomeIsTwoStepsOut = Refl

-- The last outcome is the innermost variable.
returnedLastOutcomeIsInnermost :
  measureThreeTimesReturnLast {ctx = []}
    = Sequence (AllocateQubits {ctx = []} {n = 0} [Zero, Zero, Zero])
        (Bind (Measure 0) (Bind (Measure 1) (Bind (Measure 2) (Return Here))))
returnedLastOutcomeIsInnermost = Refl

-- A circuit without a result can measure in the middle and continue.
measureInTheMiddle : {0 ctx : ClassicalContext} -> Circuit ctx 1 1 UnitType
measureInTheMiddle = do
  h 0
  outcome <- measure 0
  x 0

measuringInTheMiddleBindsTheOutcome :
  measureInTheMiddle {ctx = []}
    = Sequence (SingleGate (H 0)) (Bind (Measure 0) (SingleGate (X 0)))
measuringInTheMiddleBindsTheOutcome = Refl

-- An array of qubits measured together; the array of outcomes is the block's result.
measureRegisterDirectly : {0 ctx : ClassicalContext} -> Circuit ctx 0 4 (BitArrayType 4)
measureRegisterDirectly = do
  AllocateQubits [Zero, Zero, Zero, Zero]
  h 0
  measureRegister [0, 1, 2, 3]

arrayMeasurementIsOneNode :
  measureRegisterDirectly {ctx = []}
    = Sequence (AllocateQubits {ctx = []} {n = 0} [Zero, Zero, Zero, Zero])
        (Sequence (SingleGate (H 0)) (MeasureArray [0, 1, 2, 3]))
arrayMeasurementIsOneNode = Refl

-- An array of qubits measured together, bound, followed by a gate, and returned.
measureRegisterBindReturn : {0 ctx : ClassicalContext} -> Circuit ctx 0 3 (BitArrayType 3)
measureRegisterBindReturn = do
  AllocateQubits [Zero, Zero, Zero]
  outcomes <- measureRegister [0, 1, 2]
  h 0
  Return outcomes

boundArrayIsInnermost :
  measureRegisterBindReturn {ctx = []}
    = Sequence (AllocateQubits {ctx = []} {n = 0} [Zero, Zero, Zero])
        (Bind (MeasureArray [0, 1, 2]) (Sequence (SingleGate (H 0)) (Return Here)))
boundArrayIsInnermost = Refl

-- Separately measured bits returned as a tuple.
separateBitsAsTuple : {0 ctx : ClassicalContext} -> Circuit ctx 0 3 (BitTupleType 3)
separateBitsAsTuple = do
  AllocateQubits [Zero, Zero, Zero]
  b0 <- measure 0
  h 1
  b1 <- measure 1
  b2 <- measure 2
  ReturnBitTuple [b0, b1, b2]

separateBitsResolveInTupleOrder :
  separateBitsAsTuple {ctx = []}
    = Sequence (AllocateQubits {ctx = []} {n = 0} [Zero, Zero, Zero])
        (Bind (Measure 0) (Sequence (SingleGate (H 1))
          (Bind (Measure 1) (Bind (Measure 2)
            (ReturnBitTuple [There (There Here), There Here, Here])))))
separateBitsResolveInTupleOrder = Refl

-- Separately measured bits returned as an array, in any order.
separateBitsAsArrayInAnyOrder : {0 ctx : ClassicalContext} -> Circuit ctx 0 3 (BitArrayType 3)
separateBitsAsArrayInAnyOrder = do
  AllocateQubits [Zero, Zero, Zero]
  b0 <- measure 0
  b1 <- measure 1
  b2 <- measure 2
  ReturnBitArray [b2, b0, b1]

separateBitsResolveInArrayOrder :
  separateBitsAsArrayInAnyOrder {ctx = []}
    = Sequence (AllocateQubits {ctx = []} {n = 0} [Zero, Zero, Zero])
        (Bind (Measure 0) (Bind (Measure 1) (Bind (Measure 2)
          (ReturnBitArray [Here, There (There Here), There Here]))))
separateBitsResolveInArrayOrder = Refl

-- Tuples and arrays of length 0 and 1.
emptyArrayMeasurement : {0 ctx : ClassicalContext} -> Circuit ctx 1 1 (BitArrayType 0)
emptyArrayMeasurement = measureRegister []

emptyArrayMeasurementMeasuresNothing : emptyArrayMeasurement {ctx = []} = MeasureArray []
emptyArrayMeasurementMeasuresNothing = Refl

singletonArrayMeasurement : {0 ctx : ClassicalContext} -> Circuit ctx 1 1 (BitArrayType 1)
singletonArrayMeasurement = measureRegister [0]

emptyTupleReturn : {0 ctx : ClassicalContext} -> Circuit ctx 1 1 (BitTupleType 0)
emptyTupleReturn = ReturnBitTuple []

emptyArrayReturn : {0 ctx : ClassicalContext} -> Circuit ctx 1 1 (BitArrayType 0)
emptyArrayReturn = ReturnBitArray []

singletonTupleReturn : {0 ctx : ClassicalContext} -> Circuit ctx 1 1 (BitTupleType 1)
singletonTupleReturn = do
  b <- measure 0
  ReturnBitTuple [b]

singletonTupleResolves : singletonTupleReturn {ctx = []} = Bind (Measure 0) (ReturnBitTuple [Here])
singletonTupleResolves = Refl

singletonArrayReturn : {0 ctx : ClassicalContext} -> Circuit ctx 1 1 (BitArrayType 1)
singletonArrayReturn = do
  b <- measure 0
  ReturnBitArray [b]

-- A tuple built from bound bits can itself be bound, and returned whole later.
boundTupleReturnedWhole : {0 ctx : ClassicalContext} -> Circuit ctx 2 2 (BitTupleType 2)
boundTupleReturnedWhole = do
  b0 <- measure 0
  b1 <- measure 1
  pair <- ReturnBitTuple [b0, b1]
  h 0
  Return pair

boundTupleResolves :
  boundTupleReturnedWhole {ctx = []}
    = Bind (Measure 0) (Bind (Measure 1)
        (Bind (ReturnBitTuple [There Here, Here]) (Sequence (SingleGate (H 0)) (Return Here))))
boundTupleResolves = Refl

-- An array or a tuple bound earlier is returned after further bindings.
arrayReturnedAfterFurtherBindings : {0 ctx : ClassicalContext} -> Circuit ctx 3 3 (BitArrayType 2)
arrayReturnedAfterFurtherBindings = do
  outcomes <- measureRegister [0, 1]
  later <- measure 2
  x 2
  Return outcomes

arrayAfterFurtherBindingsResolves :
  arrayReturnedAfterFurtherBindings {ctx = []}
    = Bind (MeasureArray [0, 1]) (Bind (Measure 2) (Sequence (SingleGate (X 2)) (Return (There Here))))
arrayAfterFurtherBindingsResolves = Refl

tupleReturnedAfterFurtherBindings : {0 ctx : ClassicalContext} -> Circuit ctx 3 3 (BitTupleType 2)
tupleReturnedAfterFurtherBindings = do
  b0 <- measure 0
  b1 <- measure 1
  pair <- ReturnBitTuple [b0, b1]
  later <- measure 2
  Return pair

tupleAfterFurtherBindingsResolves :
  tupleReturnedAfterFurtherBindings {ctx = []}
    = Bind (Measure 0) (Bind (Measure 1)
        (Bind (ReturnBitTuple [There Here, Here]) (Bind (Measure 2) (Return (There Here)))))
tupleAfterFurtherBindingsResolves = Refl

-- A bound outcome survives discarding a wire, and the register shrinks by one.
measureThenDiscard : {0 ctx : ClassicalContext} -> Circuit ctx 2 1 BitType
measureThenDiscard = do
  outcome <- measure 0
  discard 1
  Return outcome

measuringThenDiscardingKeepsTheOutcome :
  measureThenDiscard {ctx = []} = Bind (Measure 0) (Sequence (DiscardQubit 1) (Return Here))
measuringThenDiscardingKeepsTheOutcome = Refl

-- A circuit can be a line of a do block, and its wires are those of the block.
doBlockRunsCircuitLine : {n : Nat} -> (circuit : Circuit [] n n UnitType) -> (q : Fin n) ->
  the (Circuit [] n n UnitType) (do circuit; h q)
    = Sequence circuit (SingleGate (H q))
doBlockRunsCircuitLine circuit q = Refl

-- Do blocks preserve the constructors' proof obligations.

-- Accepts the builder versions of cx and swap on nonzero and reversed wires.
nonzeroTwoWireBuilderCalls : Circuit [] 4 4 UnitType
nonzeroTwoWireBuilderCalls = do
  cx 1 2
  cx 3 1
  swap 2 3

-- Accepts the builder ccx with its inequalities inferred.
automaticToffoliBuilder : Circuit [] 3 3 UnitType
automaticToffoliBuilder = ccx 0 1 2

-- Accepts the builder cswap with its inequalities inferred.
automaticFredkinBuilder : Circuit [] 3 3 UnitType
automaticFredkinBuilder = cswap 2 1 0

-- Rejects the builder ctrl with a repeated control wire.
failing "Can't find an implementation for AllDistinct"
  builderDuplicateControls : Circuit [] 2 2 UnitType
  builderDuplicateControls = ctrl [0, 0] [One, Zero] (X 1)

-- Accepts the builder ctrl with two different control wires.
builderDistinctControls : Circuit [] 3 3 UnitType
builderDistinctControls = ctrl [0, 1] [One, Zero] (X 2)

-- Rejects the builder ctrl with a control on the target wire.
failing "Can't find an implementation for All ("
  builderControlOverlapsTarget : Circuit [] 1 1 UnitType
  builderControlOverlapsTarget = ctrl [0] [One] singleWireGate

-- Accepts the builder ctrl with a control separate from the target.
builderControlDisjointFromTarget : Circuit [] 2 2 UnitType
builderControlDisjointFromTarget = ctrl [0] [One] (X 1)

-- Do blocks keep the register widths and classical contexts of their lines.

-- Rejects a do block whose last line changes the width its type keeps.
failing "Mismatch between"
  doBlockChangesDeclaredWidth : Circuit [] 1 1 UnitType
  doBlockChangesDeclaredWidth = do
    h 0
    initializeOneWire

-- Rejects a do block line built for a different register width.
failing "Mismatch between"
  doBlockLineWithDifferentRegisterWidth : Circuit [] 1 1 UnitType
  doBlockLineWithDifferentRegisterWidth = do
    twoWireCircuit
    h 0

-- Accepts a do block that allocates a wire and declares the wider output.
doBlockAllocatesWire : Circuit [] 1 2 UnitType
doBlockAllocatesWire = do
  h 0
  initializeOneWire
  cx 0 1

-- Rejects a closed circuit as a line after a binding: after `outcome <-`, the
-- following lines run in a context extended by the fresh binding.
failing "Mismatch between: [] and [entry]"
  closedCircuitAfterMeasurement : Circuit [] 1 1 BitType
  closedCircuitAfterMeasurement = do
    outcome <- measure 0
    oneWireCircuit
    Return outcome

-- Accepts the same closed circuit as a line before any binding.
closedCircuitBeforeMeasurement : Circuit [] 1 1 BitType
closedCircuitBeforeMeasurement = do
  oneWireCircuit
  measure 0

-- A reusable circuit written for any classical context.
oneWireCircuitInAnyContext : {0 ctx : ClassicalContext} -> Circuit ctx 1 1 UnitType
oneWireCircuitInAnyContext = SingleGate singleWireGate

-- Accepts a context-polymorphic circuit as a line after a binding.
contextPolymorphicCircuitAfterMeasurement : Circuit [] 1 1 BitType
contextPolymorphicCircuitAfterMeasurement = do
  outcome <- measure 0
  oneWireCircuitInAnyContext
  Return outcome

-- Rejects a local closed block that uses the enclosing measurement's handle, even
-- when its own measurement has the same result type and context depth. The accepted
-- counterpart is outerMeasurementKeepsItsBinding below.
failing "ContextExtension"
  capturedByIndependentMeasurement : (outerWire, innerWire : Fin n) -> Circuit [] n n BitType
  capturedByIndependentMeasurement outerWire innerWire = do
    outer <- measure outerWire
    let closed : Circuit [] n n BitType
        closed = do
          inner <- measure innerWire
          Return outer
    Return outer

-- In an actual lexical descendant, the same outer name reaches across a
-- second bit binding and refers to the first measurement.
0 outerMeasurementKeepsItsBinding : (outerWire, innerWire : Fin n) ->
  the (Circuit [] n n BitType) (do outer <- measure outerWire; inner <- measure innerWire; Return outer) =
    Bind (Measure outerWire) (Bind (Measure innerWire) (Return (There Here)))
outerMeasurementKeepsItsBinding outerWire innerWire = Refl

-- Outcomes bound in a do block are typed and well scoped.

-- Rejects a measurement line without `<-` before another line of a do block.
failing "Mismatch between: BitType and UnitType"
  doBlockUnboundMeasurement : Circuit [] 1 1 UnitType
  doBlockUnboundMeasurement = do
    measure 0
    h 0

-- Accepts the same do block with the outcome bound.
doBlockBoundMeasurement : Circuit [] 1 1 UnitType
doBlockBoundMeasurement = do
  outcome <- measure 0
  h 0

-- Rejects returning a bound outcome from a do block whose result is unit.
failing "Mismatch between: BitType and UnitType"
  doBlockReturnsBitAsUnit : Circuit [] 1 1 UnitType
  doBlockReturnsBitAsUnit = do
    outcome <- measure 0
    Return outcome

-- Rejects returning the unit result of a gate as a bit.
failing "Mismatch between: UnitType and BitType"
  doBlockReturnsUnitAsBit : Circuit [] 1 1 BitType
  doBlockReturnsUnitAsBit = do
    gateResult <- h 0
    Return gateResult

-- Accepts returning an earlier outcome after later measurements and gates.
doBlockReturnsEarlierOutcome : Circuit [] 2 2 BitType
doBlockReturnsEarlierOutcome = do
  first <- measure 0
  h 1
  second <- measure 1
  Return first

-- Arrays of outcomes, and tuples and arrays of bits, in do blocks.

-- Rejects an array measurement of three wires where two outcomes are expected.
failing "Mismatch between"
  arrayMeasurementWithWrongLength : Circuit [] 3 3 (BitArrayType 2)
  arrayMeasurementWithWrongLength = measureRegister [0, 1, 2]

-- Rejects an array of outcomes where a tuple of bits is expected.
failing "Mismatch between: BitArrayType ?k and BitTupleType 2"
  arrayWhereTupleExpected : Circuit [] 2 2 (BitTupleType 2)
  arrayWhereTupleExpected = measureRegister [0, 1]

-- Rejects putting an array variable where a bit is expected.
failing "Mismatch between: BitArrayType 2 and BitType"
  arrayVariableInsideTuple : Circuit [] 2 2 (BitTupleType 1)
  arrayVariableInsideTuple = do
    outcomes <- measureRegister [0, 1]
    ReturnBitTuple [outcomes]

-- Rejects an unbound array measurement before another line of a do block.
failing "Mismatch between: BitArrayType ?k and UnitType"
  doBlockUnboundArrayMeasurement : Circuit [] 2 2 UnitType
  doBlockUnboundArrayMeasurement = do
    measureRegister [0, 1]
    h 0

-- Accepts measuring single wires and returning their bits as a tuple.
doBlockReturnsBitsAsTuple : Circuit [] 2 2 (BitTupleType 2)
doBlockReturnsBitsAsTuple = do
  b0 <- measure 0
  h 1
  b1 <- measure 1
  ReturnBitTuple [b0, b1]

-- Accepts measuring single wires and returning their bits as an array.
doBlockReturnsBitsAsArray : Circuit [] 2 2 (BitArrayType 2)
doBlockReturnsBitsAsArray = do
  b0 <- measure 0
  b1 <- measure 1
  ReturnBitArray [b0, b1]

-- Do blocks keep no register width at run time, so functions that erase
-- the width can use them.

-- Accepts the builder h in a function whose register width is erased.
hBuilderWithErasedWidth : {0 width : Nat} -> Fin width -> Circuit [] width width UnitType
hBuilderWithErasedWidth wire = h wire

-- Accepts a do block of gates in a function whose register width is erased.
doBlockWithErasedWidth : {0 width : Nat} -> (control, target : Fin width) ->
  {auto 0 controlDiffersFromTarget : Not (control = target)} ->
  Circuit [] width width UnitType
doBlockWithErasedWidth control target = do
  h control
  cx control target

-- Accepts measuring and returning an outcome when both the register width and
-- the classical context are erased.
measurementWithErasedWidthAndContext : {0 ctx : ClassicalContext} -> {0 width : Nat} -> Fin width ->
  Circuit ctx width width BitType
measurementWithErasedWidthAndContext wire = do
  outcome <- measure wire
  h wire
  Return outcome

-- Rejects the builder ctrl with no control wire; its counterpart with one control
-- is builderControlDisjointFromTarget.
failing "Can't find an implementation for IsSucc"
  builderEmptyControls : Circuit [] 2 2 UnitType
  builderEmptyControls = DSL.MonadicCircuitBuilder.ctrl [] [] (X 1)

-- Single-wire helpers, including the rotations, the U family and the phase gate, append the gate
-- their name gives, on the wire and with the angles they are passed.
singleWireHelpersBuildTheirGate :
  the (List (Circuit [] 2 2 UnitType)) [ the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.y 0)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.z 0)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.sdg 0)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.tdg 0)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.sx 0)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.sxdg 0)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.rx (angleFromFractionOfPi 32 1 7) 0)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.ry (angleFromFractionOfPi 32 1 7) 0)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.rz (angleFromFractionOfPi 32 1 7) 0)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.u (angleFromFractionOfPi 32 1 7) (angleFromFractionOfPi 32 2 7) (angleFromFractionOfPi 32 3 7) 0)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.u1 (angleFromFractionOfPi 32 1 7) 0)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.u2 (angleFromFractionOfPi 32 1 7) (angleFromFractionOfPi 32 2 7) 0)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.u3 (angleFromFractionOfPi 32 1 7) (angleFromFractionOfPi 32 2 7) (angleFromFractionOfPi 32 3 7) 0)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.p (angleFromFractionOfPi 32 1 7) 0)
  ]
  = [ SingleGate (Y 0)
  , SingleGate (Z 0)
  , SingleGate (SDG 0)
  , SingleGate (TDG 0)
  , SingleGate (SX 0)
  , SingleGate (SXDG 0)
  , SingleGate (RX (angleFromFractionOfPi 32 1 7) 0)
  , SingleGate (RY (angleFromFractionOfPi 32 1 7) 0)
  , SingleGate (RZ (angleFromFractionOfPi 32 1 7) 0)
  , SingleGate (U (angleFromFractionOfPi 32 1 7) (angleFromFractionOfPi 32 2 7) (angleFromFractionOfPi 32 3 7) 0)
  , SingleGate (U1 (angleFromFractionOfPi 32 1 7) 0)
  , SingleGate (U2 (angleFromFractionOfPi 32 1 7) (angleFromFractionOfPi 32 2 7) 0)
  , SingleGate (U3 (angleFromFractionOfPi 32 1 7) (angleFromFractionOfPi 32 2 7) (angleFromFractionOfPi 32 3 7) 0)
  , SingleGate (P (angleFromFractionOfPi 32 1 7) 0)
  ]
singleWireHelpersBuildTheirGate = Refl

-- The global phase operation is the single-gate circuit of a global phase. It
-- takes no wire, so it also fits a register with no wires.
gphaseOperationIsSingleGateCircuit :
  the (Circuit [] 0 0 UnitType) (DSL.MonadicCircuitBuilder.gphase (angleFromFractionOfPi 32 1 7)) = SingleGate (GPHASE (angleFromFractionOfPi 32 1 7))
gphaseOperationIsSingleGateCircuit = Refl

-- Controlled helpers with a fixed gate append the controlled gate of their name.
fixedControlledHelpersBuildTheirGate :
  the (List (Circuit [] 2 2 UnitType)) [ the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.cy 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.cz 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.ch 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.cs 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.csdg 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.ct 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.ctdg 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.csx 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.csxdg 0 1)
  ]
  = [ SingleGate (CY 0 1)
  , SingleGate (CZ 0 1)
  , SingleGate (CH 0 1)
  , SingleGate (CS 0 1)
  , SingleGate (CSDG 0 1)
  , SingleGate (CT 0 1)
  , SingleGate (CTDG 0 1)
  , SingleGate (CSX 0 1)
  , SingleGate (CSXDG 0 1)
  ]
fixedControlledHelpersBuildTheirGate = Refl

-- Parametric controlled helpers and two-wire rotations append the gate their name gives.
parametricTwoWireHelpersBuildTheirGate :
  the (List (Circuit [] 2 2 UnitType)) [ the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.crx (angleFromFractionOfPi 32 1 7) 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.cry (angleFromFractionOfPi 32 1 7) 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.crz (angleFromFractionOfPi 32 1 7) 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.cu1 (angleFromFractionOfPi 32 1 7) 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.cu2 (angleFromFractionOfPi 32 1 7) (angleFromFractionOfPi 32 2 7) 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.cu3 (angleFromFractionOfPi 32 1 7) (angleFromFractionOfPi 32 2 7) (angleFromFractionOfPi 32 3 7) 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.cu (angleFromFractionOfPi 32 1 7) (angleFromFractionOfPi 32 2 7) (angleFromFractionOfPi 32 3 7) (angleFromFractionOfPi 32 4 7) 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.cp (angleFromFractionOfPi 32 1 7) 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.rxx (angleFromFractionOfPi 32 1 7) 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.ryy (angleFromFractionOfPi 32 1 7) 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.rzz (angleFromFractionOfPi 32 1 7) 0 1)
  , the (Circuit [] 2 2 UnitType) (DSL.MonadicCircuitBuilder.rzx (angleFromFractionOfPi 32 1 7) 0 1)
  ]
  = [ SingleGate (CRX (angleFromFractionOfPi 32 1 7) 0 1)
  , SingleGate (CRY (angleFromFractionOfPi 32 1 7) 0 1)
  , SingleGate (CRZ (angleFromFractionOfPi 32 1 7) 0 1)
  , SingleGate (CU1 (angleFromFractionOfPi 32 1 7) 0 1)
  , SingleGate (CU2 (angleFromFractionOfPi 32 1 7) (angleFromFractionOfPi 32 2 7) 0 1)
  , SingleGate (CU3 (angleFromFractionOfPi 32 1 7) (angleFromFractionOfPi 32 2 7) (angleFromFractionOfPi 32 3 7) 0 1)
  , SingleGate (CU (angleFromFractionOfPi 32 1 7) (angleFromFractionOfPi 32 2 7) (angleFromFractionOfPi 32 3 7) (angleFromFractionOfPi 32 4 7) 0 1)
  , SingleGate (CP (angleFromFractionOfPi 32 1 7) 0 1)
  , SingleGate (RXX (angleFromFractionOfPi 32 1 7) 0 1)
  , SingleGate (RYY (angleFromFractionOfPi 32 1 7) 0 1)
  , SingleGate (RZZ (angleFromFractionOfPi 32 1 7) 0 1)
  , SingleGate (RZX (angleFromFractionOfPi 32 1 7) 0 1)
  ]
parametricTwoWireHelpersBuildTheirGate = Refl
