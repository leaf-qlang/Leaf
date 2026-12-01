module DSL.CircuitMonadicStyleCompileTimeTest

-- Compile-time checks for do-notation in DSL.CircuitMonadicStyle. Each
-- equation below is proved by Refl, so the compiler must evaluate a do block,
-- and the position of every variable it returns, while this module type
-- checks. A broken check stops the test package from compiling; nothing runs
-- at test time.
--
-- Apart from Data.Fin, Data.Vect, DSL.Core and DSL.Gates, the module imports
-- only DSL.CircuitMonadicStyle, so it also checks that DSL.CircuitMonadicStyle
-- is enough to write and evaluate do blocks.
-- Equations are stated about function applications: Idris may stop reducing
-- when one side of an equation is the name of a top-level constant.

import Data.Fin
import Data.Vect
import DSL.CircuitMonadicStyle
import DSL.Core
import DSL.Gates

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
  parallel {ctx = []} (x {n = 1} 0) (hadamard {n = 2} 1)
    = Parallel (SingleGate (X {n = 1} 0)) (SingleGate (H {n = 2} 1))
parallelOperationIsParallelCircuit = Refl

-- An allocation grows the register, and a parallel line splits it into two parts.
allocateThenRunInParallel : {0 ctx : ClassicalContext} -> Circuit ctx 1 3 UnitType
allocateThenRunInParallel = do
  allocate [Zero, One]
  parallel (hadamard {n = 1} 0) (cnot {n = 2} 0 1)

allocatingThenRunningInParallelSequencesBoth :
  allocateThenRunInParallel {ctx = []}
    = Sequence (AllocateQubits {ctx = []} {n = 1} [Zero, One])
        (Parallel (SingleGate (H {n = 1} 0)) (SingleGate (CX {n = 2} 0 1)))
allocatingThenRunningInParallelSequencesBoth = Refl

-- A do block runs its lines in order.
doBlockSequencesGatesInOrder :
  the (Circuit [] 2 2 UnitType) (do hadamard 0; cnot 0 1)
    = Sequence (SingleGate (H 0)) (SingleGate (CX 0 1))
doBlockSequencesGatesInOrder = Refl

-- Measurements anywhere in a block, with gates after them, each outcome named.
measureThreeTimesReturnFirst : {0 ctx : ClassicalContext} -> Circuit ctx 0 3 BitType
measureThreeTimesReturnFirst = do
  AllocateQubits [Zero, Zero, Zero]
  hadamard 0
  first <- measure 0
  cnot 0 1
  second <- measure 1
  x 2
  third <- measure 2
  hadamard 0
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
  hadamard 0
  outcome <- measure 0
  x 0

measuringInTheMiddleBindsTheOutcome :
  measureInTheMiddle {ctx = []}
    = Sequence (SingleGate (H 0)) (Bind (Measure 0) (SingleGate (X 0)))
measuringInTheMiddleBindsTheOutcome = Refl

-- An array of qubits measured together; the array of outcomes is the block's result.
measureArrayDirectly : {0 ctx : ClassicalContext} -> Circuit ctx 0 4 (BitArrayType 4)
measureArrayDirectly = do
  AllocateQubits [Zero, Zero, Zero, Zero]
  hadamard 0
  measureArray [0, 1, 2, 3]

arrayMeasurementIsOneNode :
  measureArrayDirectly {ctx = []}
    = Sequence (AllocateQubits {ctx = []} {n = 0} [Zero, Zero, Zero, Zero])
        (Sequence (SingleGate (H 0)) (MeasureArray [0, 1, 2, 3]))
arrayMeasurementIsOneNode = Refl

-- An array of qubits measured together, bound, followed by a gate, and returned.
measureArrayBindReturn : {0 ctx : ClassicalContext} -> Circuit ctx 0 3 (BitArrayType 3)
measureArrayBindReturn = do
  AllocateQubits [Zero, Zero, Zero]
  outcomes <- measureArray [0, 1, 2]
  hadamard 0
  Return outcomes

boundArrayIsInnermost :
  measureArrayBindReturn {ctx = []}
    = Sequence (AllocateQubits {ctx = []} {n = 0} [Zero, Zero, Zero])
        (Bind (MeasureArray [0, 1, 2]) (Sequence (SingleGate (H 0)) (Return Here)))
boundArrayIsInnermost = Refl

-- Separately measured bits returned as a tuple.
separateBitsAsTuple : {0 ctx : ClassicalContext} -> Circuit ctx 0 3 (BitTupleType 3)
separateBitsAsTuple = do
  AllocateQubits [Zero, Zero, Zero]
  b0 <- measure 0
  hadamard 1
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
emptyArrayMeasurement = measureArray []

emptyArrayMeasurementMeasuresNothing : emptyArrayMeasurement {ctx = []} = MeasureArray []
emptyArrayMeasurementMeasuresNothing = Refl

singletonArrayMeasurement : {0 ctx : ClassicalContext} -> Circuit ctx 1 1 (BitArrayType 1)
singletonArrayMeasurement = measureArray [0]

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
  hadamard 0
  Return pair

boundTupleResolves :
  boundTupleReturnedWhole {ctx = []}
    = Bind (Measure 0) (Bind (Measure 1)
        (Bind (ReturnBitTuple [There Here, Here]) (Sequence (SingleGate (H 0)) (Return Here))))
boundTupleResolves = Refl

-- An array or a tuple bound earlier is returned after further bindings.
arrayReturnedAfterFurtherBindings : {0 ctx : ClassicalContext} -> Circuit ctx 3 3 (BitArrayType 2)
arrayReturnedAfterFurtherBindings = do
  outcomes <- measureArray [0, 1]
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
