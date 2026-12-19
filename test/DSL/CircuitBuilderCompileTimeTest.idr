module DSL.CircuitBuilderCompileTimeTest

-- Compile-time checks for do-notation in DSL.CircuitBuilder: a do block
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
-- DSL.Helper, the module imports only DSL.CircuitBuilder, so it also
-- checks that DSL.CircuitBuilder is enough to write and evaluate do blocks.

import Data.Fin
import Data.Vect
import DSL.Core
import DSL.Gates
import DSL.Helper
import DSL.CircuitBuilder

%default total

-- The emptyCircuit operation is the empty circuit.
emptyCircuitOperationIsEmptyCircuit : emptyCircuit {ctx = []} {n = 1} = EmptyCircuit
emptyCircuitOperationIsEmptyCircuit = Refl

-- A gate operation is the single-gate circuit.
singleGateOperationIsSingleGateCircuit : x {ctx = []} {n = 1} 0 = SingleGate (ApplyGate X [0])
singleGateOperationIsSingleGateCircuit = Refl

identityOperationIsSingleGateCircuit : identity {ctx = []} {n = 1} 0 = SingleGate (ApplyGate Id [0])
identityOperationIsSingleGateCircuit = Refl

-- The reset operation is the reset circuit of its wires.
resetQubitsOperationIsResetCircuit : reset {ctx = []} {n = 3} [2, 0] = Reset [2, 0]
resetQubitsOperationIsResetCircuit = Refl

-- The discard operation is the discard circuit of its wires.
discardQubitsOperationIsDiscardCircuit : discard {ctx = []} {n = 1} [2, 0] = Discard [2, 0]
discardQubitsOperationIsDiscardCircuit = Refl

-- The returnBits operation is the circuit that returns those bits.
returnBitsOperationIsReturnBitsCircuit : returnBits {ctx = [BitTy, BitTy]} {n = 1} [Here, There Here] = ReturnBits [Here, There Here]
returnBitsOperationIsReturnBitsCircuit = Refl

-- The return operation is the circuit that returns that variable.
returnOperationIsReturnCircuit : return {ctx = [BitTy]} {n = 1} Here = Return Here
returnOperationIsReturnCircuit = Refl

-- The allocate operation is the allocation circuit.
allocateQubitsOperationIsAllocationCircuit : allocate {ctx = []} {n = 1} [Zero, One] = Allocate [Zero, One]
allocateQubitsOperationIsAllocationCircuit = Refl

-- The parallel operation is the parallel circuit.
parallelOperationIsParallelCircuit :
  parallel {ctx = []} (x {n = 1} 0) (h {n = 2} 1)
    = Parallel (SingleGate (ApplyGate {n = 1} X [0])) (SingleGate (ApplyGate {n = 2} H [1]))
parallelOperationIsParallelCircuit = Refl

-- An allocation grows the register, and a parallel line splits it into two parts.
allocateThenRunInParallel : {0 ctx : ClassicalContext} -> Circuit ctx 1 3 UnitTy
allocateThenRunInParallel = do
  allocate [Zero, One]
  parallel (h {n = 1} 0) (cx {n = 2} 0 1)

allocatingThenRunningInParallelSequencesBoth :
  allocateThenRunInParallel {ctx = []}
    = Sequence (Allocate {ctx = []} {n = 1} [Zero, One])
        (Parallel (SingleGate (ApplyGate {n = 1} H [0])) (SingleGate (ApplyGate {n = 2} CX [0, 1])))
allocatingThenRunningInParallelSequencesBoth = Refl

-- A do block runs its lines in order.
doBlockSequencesGatesInOrder :
  the (Circuit [] 2 2 UnitTy) (do h 0; cx 0 1)
    = Sequence (SingleGate (ApplyGate H [0])) (SingleGate (ApplyGate CX [0, 1]))
doBlockSequencesGatesInOrder = Refl

-- Measurements anywhere in a block, with gates after them, each outcome named.
measureThreeTimesReturnFirst : {0 ctx : ClassicalContext} -> Circuit ctx 0 3 BitTy
measureThreeTimesReturnFirst = do
  allocate [Zero, Zero, Zero]
  h 0
  first <- measure 0
  cx 0 1
  second <- measure 1
  x 2
  third <- measure 2
  h 0
  return first

measureThreeTimesReturnLast : {0 ctx : ClassicalContext} -> Circuit ctx 0 3 BitTy
measureThreeTimesReturnLast = do
  allocate [Zero, Zero, Zero]
  first <- measure 0
  second <- measure 1
  third <- measure 2
  return third

-- Three bindings deep, the first outcome is two steps out from the innermost variable.
returnedFirstOutcomeIsTwoStepsOut :
  measureThreeTimesReturnFirst {ctx = []}
    = Sequence (Allocate {ctx = []} {n = 0} [Zero, Zero, Zero])
        (Sequence (SingleGate (ApplyGate H [0]))
          (Bind (Measure 0)
            (Sequence (SingleGate (ApplyGate CX [0, 1]))
              (Bind (Measure 1)
                (Sequence (SingleGate (ApplyGate X [2]))
                  (Bind (Measure 2)
                    (Sequence (SingleGate (ApplyGate H [0]))
                      (Return (There (There Here))))))))))
returnedFirstOutcomeIsTwoStepsOut = Refl

-- The last outcome is the innermost variable.
returnedLastOutcomeIsInnermost :
  measureThreeTimesReturnLast {ctx = []}
    = Sequence (Allocate {ctx = []} {n = 0} [Zero, Zero, Zero])
        (Bind (Measure 0) (Bind (Measure 1) (Bind (Measure 2) (Return Here))))
returnedLastOutcomeIsInnermost = Refl

-- A circuit without a result can measure in the middle and continue.
measureInTheMiddle : {0 ctx : ClassicalContext} -> Circuit ctx 1 1 UnitTy
measureInTheMiddle = do
  h 0
  outcome <- measure 0
  x 0

measuringInTheMiddleBindsTheOutcome :
  measureInTheMiddle {ctx = []}
    = Sequence (SingleGate (ApplyGate H [0])) (Bind (Measure 0) (SingleGate (ApplyGate X [0])))
measuringInTheMiddleBindsTheOutcome = Refl

-- An array of qubits measured together; the array of outcomes is the block's result.
measureManyDirectly : {0 ctx : ClassicalContext} -> Circuit ctx 0 4 (BitsTy 4)
measureManyDirectly = do
  allocate [Zero, Zero, Zero, Zero]
  h 0
  measureMany [0, 1, 2, 3]

arrayMeasurementIsOneNode :
  measureManyDirectly {ctx = []}
    = Sequence (Allocate {ctx = []} {n = 0} [Zero, Zero, Zero, Zero])
        (Sequence (SingleGate (ApplyGate H [0])) (MeasureMany [0, 1, 2, 3]))
arrayMeasurementIsOneNode = Refl

-- An array of qubits measured together, bound, followed by a gate, and returned.
measureManyBindReturn : {0 ctx : ClassicalContext} -> Circuit ctx 0 3 (BitsTy 3)
measureManyBindReturn = do
  allocate [Zero, Zero, Zero]
  outcomes <- measureMany [0, 1, 2]
  h 0
  return outcomes

boundArrayIsInnermost :
  measureManyBindReturn {ctx = []}
    = Sequence (Allocate {ctx = []} {n = 0} [Zero, Zero, Zero])
        (Bind (MeasureMany [0, 1, 2]) (Sequence (SingleGate (ApplyGate H [0])) (Return Here)))
boundArrayIsInnermost = Refl

-- Separately measured bits returned together, in any order.
separateBitsReturnedTogetherInAnyOrder : {0 ctx : ClassicalContext} -> Circuit ctx 0 3 (BitsTy 3)
separateBitsReturnedTogetherInAnyOrder = do
  allocate [Zero, Zero, Zero]
  b0 <- measure 0
  b1 <- measure 1
  b2 <- measure 2
  returnBits [b2, b0, b1]

separateBitsResolveInReturnedOrder :
  separateBitsReturnedTogetherInAnyOrder {ctx = []}
    = Sequence (Allocate {ctx = []} {n = 0} [Zero, Zero, Zero])
        (Bind (Measure 0) (Bind (Measure 1) (Bind (Measure 2)
          (ReturnBits [Here, There (There Here), There Here]))))
separateBitsResolveInReturnedOrder = Refl

-- Arrays of length 0 and 1.
emptyArrayMeasurement : {0 ctx : ClassicalContext} -> Circuit ctx 1 1 (BitsTy 0)
emptyArrayMeasurement = measureMany []

emptyArrayMeasurementMeasuresNothing : emptyArrayMeasurement {ctx = []} = MeasureMany []
emptyArrayMeasurementMeasuresNothing = Refl

singletonArrayMeasurement : {0 ctx : ClassicalContext} -> Circuit ctx 1 1 (BitsTy 1)
singletonArrayMeasurement = measureMany [0]

emptyReturnBits : {0 ctx : ClassicalContext} -> Circuit ctx 1 1 (BitsTy 0)
emptyReturnBits = returnBits []

singletonReturnBits : {0 ctx : ClassicalContext} -> Circuit ctx 1 1 (BitsTy 1)
singletonReturnBits = do
  b <- measure 0
  returnBits [b]

-- An array bound earlier is returned after further bindings.
arrayReturnedAfterFurtherBindings : {0 ctx : ClassicalContext} -> Circuit ctx 3 3 (BitsTy 2)
arrayReturnedAfterFurtherBindings = do
  outcomes <- measureMany [0, 1]
  later <- measure 2
  x 2
  return outcomes

arrayAfterFurtherBindingsResolves :
  arrayReturnedAfterFurtherBindings {ctx = []}
    = Bind (MeasureMany [0, 1]) (Bind (Measure 2) (Sequence (SingleGate (ApplyGate X [2])) (Return (There Here))))
arrayAfterFurtherBindingsResolves = Refl

-- A bound outcome survives discarding a wire, and the register shrinks by one.
measureThenDiscard : {0 ctx : ClassicalContext} -> Circuit ctx 2 1 BitTy
measureThenDiscard = do
  outcome <- measure 0
  discard [1]
  return outcome

measuringThenDiscardingKeepsTheOutcome :
  measureThenDiscard {ctx = []} = Bind (Measure 0) (Sequence (Discard [1]) (Return Here))
measuringThenDiscardingKeepsTheOutcome = Refl

-- A bound outcome survives discarding several wires, and the register shrinks by their number.
measureThenDiscardQubits : {0 ctx : ClassicalContext} -> Circuit ctx 3 1 BitTy
measureThenDiscardQubits = do
  outcome <- measure 1
  discard [2, 0]
  return outcome

measuringThenDiscardingQubitsKeepsTheOutcome :
  measureThenDiscardQubits {ctx = []} = Bind (Measure 1) (Sequence (Discard [2, 0]) (Return Here))
measuringThenDiscardingQubitsKeepsTheOutcome = Refl

-- A circuit can be a line of a do block, and its wires are those of the block.
doBlockRunsCircuitLine : {n : Nat} -> (circuit : Circuit [] n n UnitTy) -> (q : Fin n) ->
  the (Circuit [] n n UnitTy) (do circuit; h q)
    = Sequence circuit (SingleGate (ApplyGate H [q]))
doBlockRunsCircuitLine circuit q = Refl

-- Do blocks preserve the constructors' proof obligations.

-- Accepts the builder versions of cx and swap on nonzero and reversed wires.
nonzeroTwoWireBuilderCalls : Circuit [] 4 4 UnitTy
nonzeroTwoWireBuilderCalls = do
  cx 1 2
  cx 3 1
  swap 2 3

-- Accepts the builder ccx with its inequalities inferred.
automaticToffoliBuilder : Circuit [] 3 3 UnitTy
automaticToffoliBuilder = ccx 0 1 2

-- Accepts the builder cswap with its inequalities inferred.
automaticFredkinBuilder : Circuit [] 3 3 UnitTy
automaticFredkinBuilder = cswap 2 1 0

-- Rejects the builder ctrl with a repeated control wire.
failing "Can't find an implementation for AllDistinct"
  builderDuplicateControls : Circuit [] 2 2 UnitTy
  builderDuplicateControls = ctrl [0, 0] [One, Zero] X [1]

-- Accepts the builder ctrl with two different control wires.
builderDistinctControls : Circuit [] 3 3 UnitTy
builderDistinctControls = ctrl [0, 1] [One, Zero] X [2]

-- Rejects the builder ctrl with a control on the target wire.
failing "Can't find an implementation for AllDistinct"
  builderControlOverlapsTarget : Circuit [] 1 1 UnitTy
  builderControlOverlapsTarget = ctrl [0] [One] X [0]

-- Accepts the builder ctrl with a control separate from the target.
builderControlDisjointFromTarget : Circuit [] 2 2 UnitTy
builderControlDisjointFromTarget = ctrl [0] [One] X [1]

-- Do blocks keep the register widths and classical contexts of their lines.

-- Rejects a do block whose last line changes the width its type keeps.
failing "Mismatch between"
  doBlockChangesDeclaredWidth : Circuit [] 1 1 UnitTy
  doBlockChangesDeclaredWidth = do
    h 0
    initializeOneWire

-- Rejects a do block line built for a different register width.
failing "Mismatch between"
  doBlockLineWithDifferentRegisterWidth : Circuit [] 1 1 UnitTy
  doBlockLineWithDifferentRegisterWidth = do
    twoWireCircuit
    h 0

-- Accepts a do block that allocates a wire and declares the wider output.
doBlockAllocatesWire : Circuit [] 1 2 UnitTy
doBlockAllocatesWire = do
  h 0
  initializeOneWire
  cx 0 1

-- Rejects a closed circuit as a line after a binding: after `outcome <-`, the
-- following lines run in a context extended by the fresh binding.
failing "Mismatch between: [] and [entry]"
  closedCircuitAfterMeasurement : Circuit [] 1 1 BitTy
  closedCircuitAfterMeasurement = do
    outcome <- measure 0
    oneWireCircuit
    return outcome

-- Accepts the same closed circuit as a line before any binding.
closedCircuitBeforeMeasurement : Circuit [] 1 1 BitTy
closedCircuitBeforeMeasurement = do
  oneWireCircuit
  measure 0

-- A reusable circuit written for any classical context.
oneWireCircuitInAnyContext : {0 ctx : ClassicalContext} -> Circuit ctx 1 1 UnitTy
oneWireCircuitInAnyContext = SingleGate singleWireGate

-- Accepts a context-polymorphic circuit as a line after a binding.
contextPolymorphicCircuitAfterMeasurement : Circuit [] 1 1 BitTy
contextPolymorphicCircuitAfterMeasurement = do
  outcome <- measure 0
  oneWireCircuitInAnyContext
  return outcome

-- Rejects a local closed block that uses the enclosing measurement's handle, even
-- when its own measurement has the same result type and context depth. The accepted
-- counterpart is outerMeasurementKeepsItsBinding below.
failing "Can't find an implementation for Elem entry"
  capturedByIndependentMeasurement : (outerWire, innerWire : Fin n) -> Circuit [] n n BitTy
  capturedByIndependentMeasurement outerWire innerWire = do
    outer <- measure outerWire
    let closed : Circuit [] n n BitTy
        closed = do
          inner <- measure innerWire
          return outer
    return outer

-- In an actual lexical descendant, the same outer name reaches across a
-- second bit binding and refers to the first measurement.
0 outerMeasurementKeepsItsBinding : (outerWire, innerWire : Fin n) ->
  the (Circuit [] n n BitTy) (do outer <- measure outerWire; inner <- measure innerWire; return outer) =
    Bind (Measure outerWire) (Bind (Measure innerWire) (Return (There Here)))
outerMeasurementKeepsItsBinding outerWire innerWire = Refl

-- Outcomes bound in a do block are typed and well scoped.

-- Rejects a measurement line without `<-` before another line of a do block.
failing "Mismatch between: BitTy and UnitTy"
  doBlockUnboundMeasurement : Circuit [] 1 1 UnitTy
  doBlockUnboundMeasurement = do
    measure 0
    h 0

-- Accepts the same do block with the outcome bound.
doBlockBoundMeasurement : Circuit [] 1 1 UnitTy
doBlockBoundMeasurement = do
  outcome <- measure 0
  h 0

-- Rejects returning a bound outcome from a do block whose result is unit.
failing "Mismatch between: BitTy and UnitTy"
  doBlockReturnsBitAsUnit : Circuit [] 1 1 UnitTy
  doBlockReturnsBitAsUnit = do
    outcome <- measure 0
    return outcome

-- Rejects returning the unit result of a gate as a bit.
failing "Mismatch between: UnitTy and BitTy"
  doBlockReturnsUnitAsBit : Circuit [] 1 1 BitTy
  doBlockReturnsUnitAsBit = do
    gateResult <- h 0
    return gateResult

-- Accepts returning an earlier outcome after later measurements and gates.
doBlockReturnsEarlierOutcome : Circuit [] 2 2 BitTy
doBlockReturnsEarlierOutcome = do
  first <- measure 0
  h 1
  second <- measure 1
  return first

-- Arrays of outcomes, and bits returned together, in do blocks.

-- Rejects an array measurement of three wires where two outcomes are expected.
failing "Mismatch between"
  arrayMeasurementWithWrongLength : Circuit [] 3 3 (BitsTy 2)
  arrayMeasurementWithWrongLength = measureMany [0, 1, 2]

-- Rejects an unbound array measurement before another line of a do block.
failing "Mismatch between: BitsTy ?k and UnitTy"
  doBlockUnboundArrayMeasurement : Circuit [] 2 2 UnitTy
  doBlockUnboundArrayMeasurement = do
    measureMany [0, 1]
    h 0

-- Accepts measuring single wires and returning their bits together.
doBlockReturnsBitsTogether : Circuit [] 2 2 (BitsTy 2)
doBlockReturnsBitsTogether = do
  b0 <- measure 0
  b1 <- measure 1
  returnBits [b0, b1]

-- Do blocks keep no register width at run time, so functions that erase
-- the width can use them.

-- Accepts the builder h in a function whose register width is erased.
hBuilderWithErasedWidth : {0 width : Nat} -> Fin width -> Circuit [] width width UnitTy
hBuilderWithErasedWidth wire = h wire

-- Accepts a do block of gates in a function whose register width is erased.
doBlockWithErasedWidth : {0 width : Nat} -> (control, target : Fin width) ->
  {auto 0 controlDiffersFromTarget : Not (control = target)} ->
  Circuit [] width width UnitTy
doBlockWithErasedWidth control target = do
  h control
  cx control target

-- Accepts measuring and returning an outcome when both the register width and
-- the classical context are erased.
measurementWithErasedWidthAndContext : {0 ctx : ClassicalContext} -> {0 width : Nat} -> Fin width ->
  Circuit ctx width width BitTy
measurementWithErasedWidthAndContext wire = do
  outcome <- measure wire
  h wire
  return outcome

-- Rejects the builder ctrl with no control wire; its counterpart with one control
-- is builderControlDisjointFromTarget.
failing "Can't find an implementation for IsSucc"
  builderEmptyControls : Circuit [] 2 2 UnitTy
  builderEmptyControls = DSL.CircuitBuilder.ctrl [] [] X [1]

-- Single-wire helpers, including the rotations, the U family and the phase gate, append the gate
-- their name gives, on the wire and with the angles they are passed.
singleWireHelpersBuildTheirGate :
  the (List (Circuit [] 2 2 UnitTy)) [ the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.y 0)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.z 0)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.s 0)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.t 0)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.sdg 0)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.tdg 0)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.sx 0)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.sxdg 0)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.rx (Const (angleFromFractionOfPi 32 1 7)) 0)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.ry (Const (angleFromFractionOfPi 32 1 7)) 0)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.rz (Const (angleFromFractionOfPi 32 1 7)) 0)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.u (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 32 2 7)) (Const (angleFromFractionOfPi 32 3 7)) 0)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.u1 (Const (angleFromFractionOfPi 32 1 7)) 0)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.u2 (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 32 2 7)) 0)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.u3 (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 32 2 7)) (Const (angleFromFractionOfPi 32 3 7)) 0)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.p (Const (angleFromFractionOfPi 32 1 7)) 0)
  ]
  = [ SingleGate (ApplyGate Y [0])
  , SingleGate (ApplyGate Z [0])
  , SingleGate (ApplyGate S [0])
  , SingleGate (ApplyGate T [0])
  , SingleGate (ApplyGate SDG [0])
  , SingleGate (ApplyGate TDG [0])
  , SingleGate (ApplyGate SX [0])
  , SingleGate (ApplyGate SXDG [0])
  , SingleGate (ApplyGate (RX (Const (angleFromFractionOfPi 32 1 7))) [0])
  , SingleGate (ApplyGate (RY (Const (angleFromFractionOfPi 32 1 7))) [0])
  , SingleGate (ApplyGate (RZ (Const (angleFromFractionOfPi 32 1 7))) [0])
  , SingleGate (ApplyGate (U (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 32 2 7)) (Const (angleFromFractionOfPi 32 3 7))) [0])
  , SingleGate (ApplyGate (U1 (Const (angleFromFractionOfPi 32 1 7))) [0])
  , SingleGate (ApplyGate (U2 (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 32 2 7))) [0])
  , SingleGate (ApplyGate (U3 (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 32 2 7)) (Const (angleFromFractionOfPi 32 3 7))) [0])
  , SingleGate (ApplyGate (P (Const (angleFromFractionOfPi 32 1 7))) [0])
  ]
singleWireHelpersBuildTheirGate = Refl

-- The global phase operation is the single-gate circuit of a global phase. It
-- takes no wire, so it also fits a register with no wires.
gphaseOperationIsSingleGateCircuit :
  the (Circuit [] 0 0 UnitTy) (DSL.CircuitBuilder.gphase (Const (angleFromFractionOfPi 32 1 7))) = SingleGate (ApplyGate (GPHASE (Const (angleFromFractionOfPi 32 1 7))) [])
gphaseOperationIsSingleGateCircuit = Refl

-- Controlled helpers with a fixed gate append the controlled gate of their name.
fixedControlledHelpersBuildTheirGate :
  the (List (Circuit [] 2 2 UnitTy)) [ the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.cy 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.cz 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.ch 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.cs 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.csdg 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.ct 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.ctdg 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.csx 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.csxdg 0 1)
  ]
  = [ SingleGate (ApplyGate CY [0, 1])
  , SingleGate (ApplyGate CZ [0, 1])
  , SingleGate (ApplyGate CH [0, 1])
  , SingleGate (ApplyGate CS [0, 1])
  , SingleGate (ApplyGate CSDG [0, 1])
  , SingleGate (ApplyGate CT [0, 1])
  , SingleGate (ApplyGate CTDG [0, 1])
  , SingleGate (ApplyGate CSX [0, 1])
  , SingleGate (ApplyGate CSXDG [0, 1])
  ]
fixedControlledHelpersBuildTheirGate = Refl

-- Each helper preserves operand order. The general controlled gate places
-- all control wires before its targets and keeps the control states in order.
multiWireHelpersPreserveOperandOrder :
  the (List (Circuit [] 3 3 UnitTy))
    [ swap 2 0
    , ccx 2 0 1
    , cswap 2 0 1
    , ctrl [2, 0] [One, Zero] X [1]
    ]
  = [ SingleGate (ApplyGate SWAP [2, 0])
    , SingleGate (ApplyGate CCX [2, 0, 1])
    , SingleGate (ApplyGate CSWAP [2, 0, 1])
    , SingleGate (ApplyGate (Controlled [One, Zero] X) [2, 0, 1])
    ]
multiWireHelpersPreserveOperandOrder = Refl

-- Parametric controlled helpers and two-wire rotations append the gate their name gives.
parametricTwoWireHelpersBuildTheirGate :
  the (List (Circuit [] 2 2 UnitTy)) [ the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.crx (Const (angleFromFractionOfPi 32 1 7)) 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.cry (Const (angleFromFractionOfPi 32 1 7)) 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.crz (Const (angleFromFractionOfPi 32 1 7)) 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.cu1 (Const (angleFromFractionOfPi 32 1 7)) 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.cu2 (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 32 2 7)) 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.cu3 (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 32 2 7)) (Const (angleFromFractionOfPi 32 3 7)) 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.cu (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 32 2 7)) (Const (angleFromFractionOfPi 32 3 7)) (Const (angleFromFractionOfPi 32 4 7)) 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.cp (Const (angleFromFractionOfPi 32 1 7)) 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.rxx (Const (angleFromFractionOfPi 32 1 7)) 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.ryy (Const (angleFromFractionOfPi 32 1 7)) 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.rzz (Const (angleFromFractionOfPi 32 1 7)) 0 1)
  , the (Circuit [] 2 2 UnitTy) (DSL.CircuitBuilder.rzx (Const (angleFromFractionOfPi 32 1 7)) 0 1)
  ]
  = [ SingleGate (ApplyGate (CRX (Const (angleFromFractionOfPi 32 1 7))) [0, 1])
  , SingleGate (ApplyGate (CRY (Const (angleFromFractionOfPi 32 1 7))) [0, 1])
  , SingleGate (ApplyGate (CRZ (Const (angleFromFractionOfPi 32 1 7))) [0, 1])
  , SingleGate (ApplyGate (CU1 (Const (angleFromFractionOfPi 32 1 7))) [0, 1])
  , SingleGate (ApplyGate (CU2 (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 32 2 7))) [0, 1])
  , SingleGate (ApplyGate (CU3 (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 32 2 7)) (Const (angleFromFractionOfPi 32 3 7))) [0, 1])
  , SingleGate (ApplyGate (CU (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 32 2 7)) (Const (angleFromFractionOfPi 32 3 7)) (Const (angleFromFractionOfPi 32 4 7))) [0, 1])
  , SingleGate (ApplyGate (CP (Const (angleFromFractionOfPi 32 1 7))) [0, 1])
  , SingleGate (ApplyGate (RXX (Const (angleFromFractionOfPi 32 1 7))) [0, 1])
  , SingleGate (ApplyGate (RYY (Const (angleFromFractionOfPi 32 1 7))) [0, 1])
  , SingleGate (ApplyGate (RZZ (Const (angleFromFractionOfPi 32 1 7))) [0, 1])
  , SingleGate (ApplyGate (RZX (Const (angleFromFractionOfPi 32 1 7))) [0, 1])
  ]
parametricTwoWireHelpersBuildTheirGate = Refl
