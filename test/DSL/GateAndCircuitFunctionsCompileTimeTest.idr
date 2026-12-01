module DSL.GateAndCircuitFunctionsCompileTimeTest

-- Compile-time checks that DSL functions evaluate while a module type checks.
-- The proofs in DSL.Gates and DSL.Control rely on functions such as
-- wiresUnitary and adjointUnitary doing so. A broken check stops the test
-- package from compiling; nothing runs at test time.

import Data.Fin
import Data.Vect
import DSL.Adjoint
import DSL.Circuit
import DSL.CircuitFunctionalStyle
import DSL.CircuitMonadicStyle
import DSL.Core
import DSL.Gates

%default total

-- Each test states an equation that must hold by evaluation alone, so Refl
-- proves it while the module is type checked. The proofs in DSL.Gates and
-- DSL.Control rely on these functions reducing during type checking; a test
-- also fails if a function stops being public export. Selected wrong equations
-- sit in failing blocks to show that Refl does not accept every equation.
-- Expected values are written out in full: Idris may stop reducing when one
-- side of the equation is the name of a top-level definition.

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

-- An empty control list adds no wires to the inner gate.
wiresOfEmptyControlsAreInnerWires :
  wiresUnitary (the (UnitaryGate 1) (Controlled [] [] (X 0))) = (1 ** [0])
wiresOfEmptyControlsAreInnerWires = Refl

-- Generic controls come first, in order, followed by the inner gate's wires.
wiresOfControlledGateListControlsFirst :
  wiresUnitary (the (UnitaryGate 3) (Controlled [0, 1] [One, Zero] (X 2)))
    = (3 ** [0, 1, 2])
wiresOfControlledGateListControlsFirst = Refl

-- Nested controls are flattened, outer controls first.
wiresOfNestedControlledGateListOuterControlsFirst :
  wiresUnitary (the (UnitaryGate 4) (Controlled [0] [Zero] (Controlled [1] [One] (CX 2 3))))
    = (4 ** [0, 1, 2, 3])
wiresOfNestedControlledGateListOuterControlsFirst = Refl

-- Rejects an equation that omits the wires of a nested Controlled gate.
failing "Mismatch between"
  wiresOfNestedControlledGateOmitInnerControls :
    wiresUnitary (the (UnitaryGate 4) (Controlled [0] [Zero] (Controlled [1] [One] (CX 2 3))))
      = (3 ** [0, 2, 3])
  wiresOfNestedControlledGateOmitInnerControls = Refl

-- adjointUnitary maps every gate to its inverse.

-- Self-adjoint single-wire gates are unchanged, for any wire.
adjointOfSelfAdjointSingleWireGates : {n : Nat} -> (q : Fin n) ->
  ( adjointUnitary (Id q) = Id q
  , adjointUnitary (X q) = X q
  , adjointUnitary (Y q) = Y q
  , adjointUnitary (Z q) = Z q
  , adjointUnitary (H q) = H q
  )
adjointOfSelfAdjointSingleWireGates q = (Refl, Refl, Refl, Refl, Refl)

-- Phase-type gates map to their daggered versions and back, for any wire.
adjointOfPhaseGatesSwapsDaggeredVersions : {n : Nat} -> (q : Fin n) ->
  ( adjointUnitary (S q) = SDG q
  , adjointUnitary (SDG q) = S q
  , adjointUnitary (T q) = TDG q
  , adjointUnitary (TDG q) = T q
  , adjointUnitary (SX q) = SXDG q
  , adjointUnitary (SXDG q) = SX q
  )
adjointOfPhaseGatesSwapsDaggeredVersions q = (Refl, Refl, Refl, Refl, Refl, Refl)

-- Rejects an equation claiming that S is self-adjoint.
failing "Mismatch between"
  adjointOfSIsS : adjointUnitary (S {n = 1} 0) = S 0
  adjointOfSIsS = Refl

-- Taking the adjoint twice returns the original phase gate.
adjointOfAdjointOfSIsS : {n : Nat} -> (q : Fin n) ->
  adjointUnitary (adjointUnitary (S q)) = S q
adjointOfAdjointOfSIsS q = Refl

-- Single-wire rotations negate their angle, for any angle and wire. The angle
-- stays symbolic, so no floating-point arithmetic runs during type checking.
adjointOfRotationsNegateAngle : {n : Nat} -> (theta : Radians) -> (q : Fin n) ->
  ( adjointUnitary (RX theta q) = RX (-theta) q
  , adjointUnitary (RY theta q) = RY (-theta) q
  , adjointUnitary (RZ theta q) = RZ (-theta) q
  )
adjointOfRotationsNegateAngle theta q = (Refl, Refl, Refl)

-- Concrete rotation adjoints evaluate the angle arithmetic and its bounds
-- check during type checking.
adjointOfLiteralRotationsReduces :
  ( adjointUnitary (RX {n = 1} (MkRadians 0.25) 0) = RX (MkRadians (-0.25)) 0
  , adjointUnitary (RY {n = 1} (MkRadians 0.25) 0) = RY (MkRadians (-0.25)) 0
  , adjointUnitary (RZ {n = 1} (MkRadians 0.25) 0) = RZ (MkRadians (-0.25)) 0
  )
adjointOfLiteralRotationsReduces = (Refl, Refl, Refl)

-- OpenQASM's U2 is U3 with first angle π/2. Both representations have the same adjoint.
adjointOfU2MatchesU3 : {n : Nat} -> (phi, lambda : Radians) -> (q : Fin n) ->
  adjointUnitary (U2 phi lambda q) = adjointUnitary (U3 (MkRadians (DSL.AngleConstants.onePi / 2)) phi lambda q)
adjointOfU2MatchesU3 phi lambda q = Refl

-- The controlled form retains both wires and the U3 phase convention.
adjointOfCU2MatchesCU3 : {n : Nat} -> (phi, lambda : Radians) -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  adjointUnitary (CU2 phi lambda c t) = adjointUnitary (CU3 (MkRadians (DSL.AngleConstants.onePi / 2)) phi lambda c t)
adjointOfCU2MatchesCU3 phi lambda c t = Refl

-- The input phase 1e-16 survives the first adjoint for both gate forms.
smallU2PhaseIsPreserved :
  ( adjointUnitary (U2 {n = 1} (MkRadians 1.0e-16) (MkRadians 0.0) 0) =
    U3 (MkRadians (Prelude.negate (DSL.AngleConstants.onePi / 2))) (MkRadians 0.0) (MkRadians (-1.0e-16)) 0
  , adjointUnitary (CU2 {n = 2} (MkRadians 1.0e-16) (MkRadians 0.0) 0 1) =
    CU3 (MkRadians (Prelude.negate (DSL.AngleConstants.onePi / 2))) (MkRadians 0.0) (MkRadians (-1.0e-16)) 0 1 )
smallU2PhaseIsPreserved = (Refl, Refl)

-- Self-adjoint two-wire gates keep their operands in order.
adjointOfSelfAdjointTwoWireGates : {n : Nat} -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  ( adjointUnitary (CX c t) = CX c t
  , adjointUnitary (CZ c t) = CZ c t
  , adjointUnitary (SWAP c t) = SWAP c t
  )
adjointOfSelfAdjointTwoWireGates c t = (Refl, Refl, Refl)

-- Controlled phase gates map to their daggered versions on the same wires.
adjointOfControlledPhaseGatesSwapsDaggeredVersions : {n : Nat} -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  ( adjointUnitary (CS c t) = CSDG c t
  , adjointUnitary (CT c t) = CTDG c t
  , adjointUnitary (CSX c t) = CSXDG c t
  )
adjointOfControlledPhaseGatesSwapsDaggeredVersions c t = (Refl, Refl, Refl)

-- Two-wire rotations negate their angle and keep their operands.
adjointOfTwoWireRotationsNegateAngle : {n : Nat} -> (theta : Radians) ->
  (c, t : Fin n) -> {auto 0 neq : Not (c = t)} ->
  ( adjointUnitary (CRZ theta c t) = CRZ (-theta) c t
  , adjointUnitary (RZZ theta c t) = RZZ (-theta) c t
  )
adjointOfTwoWireRotationsNegateAngle theta c t = (Refl, Refl)

-- Three-wire primitives are self-adjoint.
adjointOfThreeWirePrimitives :
  ( adjointUnitary (CCX {n = 3} 0 1 2) = CCX 0 1 2
  , adjointUnitary (CSWAP {n = 3} 0 1 2) = CSWAP 0 1 2
  )
adjointOfThreeWirePrimitives = (Refl, Refl)

-- The adjoint of a Controlled gate keeps its controls and takes the adjoint of
-- the inner gate.
adjointOfControlledGateKeepsControls :
  adjointUnitary (the (UnitaryGate 2) (Controlled [0] [One] (S 1)))
    = Controlled [0] [One] (SDG 1)
adjointOfControlledGateKeepsControls = Refl

-- The adjoint reaches through nested controls to the innermost gate.
adjointOfNestedControlledGateReachesInnermostGate :
  adjointUnitary (the (UnitaryGate 3) (Controlled [0] [Zero] (Controlled [1] [One] (S 2))))
    = Controlled [0] [Zero] (Controlled [1] [One] (SDG 2))
adjointOfNestedControlledGateReachesInnermostGate = Refl

-- Rejects an equation in which the adjoint drops an outer control.
failing "Mismatch between"
  adjointOfControlledGateDropsControls :
    adjointUnitary (the (UnitaryGate 2) (Controlled [0] [One] (S 1))) = SDG 1
  adjointOfControlledGateDropsControls = Refl

-- inv decides which circuits have an inverse.

-- Resetting a wire cannot be inverted.
inverseOfResetIsNothing : {n : Nat} -> (q : Fin n) -> inv (Reset {ctx = []} q) = Nothing
inverseOfResetIsNothing q = Refl

-- Rejects inverting a measurement: inv takes only circuits without a result.
failing "Mismatch between: BitType and UnitType"
  measurementHasNoInverse : Maybe (Circuit [] 1 1 UnitType)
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
  arrayMeasurementHasNoInverse : Maybe (Circuit [] 2 2 UnitType)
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
powerZeroIsIdentity : {n : Nat} -> (circuit : Circuit [] n n UnitType) -> pow 0 circuit = EmptyCircuit
powerZeroIsIdentity circuit = Refl

-- Repeating a circuit twice gives two copies in sequence.
powerTwoUnfoldsToTwoCopies : {n : Nat} -> (circuit : Circuit [] n n UnitType) ->
  pow 2 circuit = Sequence circuit (Sequence circuit EmptyCircuit)
powerTwoUnfoldsToTwoCopies circuit = Refl

-- Rejects an equation in which repeating a circuit twice gives one copy.
failing "Mismatch between"
  powerTwoUnfoldsToOneCopy : (circuit : Circuit [] 1 1 UnitType) -> pow 2 circuit = Sequence circuit EmptyCircuit
  powerTwoUnfoldsToOneCopy circuit = Refl

-- Circuit helpers and do blocks run gates in call order.

-- The circuit helpers append each gate after the circuit built so far.
circuitHelpersAppendGatesInOrder : {n : Nat} -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} ->
  DSL.CircuitFunctionalStyle.cnot c t (DSL.CircuitFunctionalStyle.hadamard c EmptyCircuit)
    = Sequence (Sequence EmptyCircuit (SingleGate (H c))) (SingleGate (CX c t))
circuitHelpersAppendGatesInOrder c t = Refl

-- The identity helper appends an Id gate like any other single-wire helper.
identityHelperAppendsIdGate : {n : Nat} -> (q : Fin n) ->
  DSL.CircuitFunctionalStyle.identity q EmptyCircuit = Sequence EmptyCircuit (SingleGate (Id q))
identityHelperAppendsIdGate q = Refl

-- A circuit helper acts on the output wires of the circuit it extends, so it
-- accepts a circuit that allocates wires.
hadamardHelperAppendsToAllocation :
  DSL.CircuitFunctionalStyle.hadamard 0 (AllocateQubits {n = 0} [Zero])
    = Sequence (AllocateQubits [Zero]) (SingleGate (H 0))
hadamardHelperAppendsToAllocation = Refl

cnotHelperAppendsToAllocation :
  DSL.CircuitFunctionalStyle.cnot 0 1 (AllocateQubits {n = 0} [Zero, One])
    = Sequence (AllocateQubits [Zero, One]) (SingleGate (CX 0 1))
cnotHelperAppendsToAllocation = Refl

-- The reset helper appends a reset of its wire.
resetHelperAppendsReset : {n : Nat} -> (q : Fin n) ->
  DSL.CircuitFunctionalStyle.reset q (EmptyCircuit {ctx = []}) = Sequence EmptyCircuit (Reset q)
resetHelperAppendsReset q = Refl

-- The discard helper appends a discard of its wire, and the output width shrinks by one.
discardHelperAppendsDiscard : {n : Nat} -> (q : Fin (S n)) ->
  DSL.CircuitFunctionalStyle.discard q (EmptyCircuit {ctx = []}) = Sequence EmptyCircuit (DiscardQubit q)
discardHelperAppendsDiscard q = Refl

-- The allocate helper appends an allocation, and the output width grows by the number of states.
allocateHelperAppendsAllocation :
  DSL.CircuitFunctionalStyle.allocate [Zero, One] (EmptyCircuit {ctx = []} {n = 1})
    = Sequence EmptyCircuit (AllocateQubits [Zero, One])
allocateHelperAppendsAllocation = Refl

-- The parallel helper appends both circuits side by side.
parallelHelperAppendsParallelCircuits :
  DSL.CircuitFunctionalStyle.parallel (SingleGate (X {n = 1} 0)) (SingleGate (H {n = 2} 1)) (EmptyCircuit {ctx = []} {n = 3})
    = Sequence EmptyCircuit (Parallel (SingleGate (X {n = 1} 0)) (SingleGate (H {n = 2} 1)))
parallelHelperAppendsParallelCircuits = Refl

-- A chain can measure a wire after discarding another one.
discardThenMeasure :
  DSL.CircuitFunctionalStyle.measure 0 (DSL.CircuitFunctionalStyle.discard 1 (EmptyCircuit {ctx = []} {n = 2}))
    = Sequence (Sequence EmptyCircuit (DiscardQubit 1)) (Bind (Measure 0) (Return Here))
discardThenMeasure = Refl

-- The measure helper ends the chain by binding the outcome and returning it.
measureHelperEndsWithMeasurement :
  DSL.CircuitFunctionalStyle.measure 0 (DSL.CircuitFunctionalStyle.hadamard {ctx = []} {inputWidth = 1} 0 EmptyCircuit)
    = Sequence (Sequence EmptyCircuit (SingleGate (H 0))) (Bind (Measure 0) (Return Here))
measureHelperEndsWithMeasurement = Refl

-- The measureArray helper ends the chain by binding one measurement of all its
-- wires and returning the array of outcomes.
measureArrayHelperEndsWithMeasurement :
  DSL.CircuitFunctionalStyle.measureArray [1, 0] (DSL.CircuitFunctionalStyle.hadamard {ctx = []} {inputWidth = 2} 0 EmptyCircuit)
    = Sequence (Sequence EmptyCircuit (SingleGate (H 0))) (Bind (MeasureArray [1, 0]) (Return Here))
measureArrayHelperEndsWithMeasurement = Refl

-- A do block runs its lines in order.
doBlockRunsGatesInOrder :
  the (Circuit [] 2 2 UnitType) (do DSL.CircuitMonadicStyle.hadamard 0; DSL.CircuitMonadicStyle.cnot 0 1)
    = Sequence (SingleGate (H 0)) (SingleGate (CX 0 1))
doBlockRunsGatesInOrder = Refl

-- A circuit can be a line of a do block, and its wires are those of the block.
doBlockRunsCircuitLine : {n : Nat} -> (circuit : Circuit [] n n UnitType) -> (q : Fin n) ->
  the (Circuit [] n n UnitType) (do circuit; DSL.CircuitMonadicStyle.hadamard q)
    = Sequence circuit (SingleGate (H q))
doBlockRunsCircuitLine circuit q = Refl

-- Wire literals and inequality decisions reduce to concrete values.

-- A literal reduces to the matching Fin constructors.
literalReducesToFinConstructors : natToFinLT {n = 3} 2 = FS (FS FZ)
literalReducesToFinConstructors = Refl

-- Rejects an equation in which a literal reduces to a smaller index.
failing "Mismatch between"
  literalReducesToSmallerIndex : natToFinLT {n = 3} 2 = FS FZ
  literalReducesToSmallerIndex = Refl

-- decEq decides wire inequality; the proof hint in DSL.Control relies on it
-- reducing in client modules.

-- Deciding equality of different wires returns the inequality proof (No case).
inequalityOfDifferentWiresIsDecided : isNo (decEq (the (Fin 2) 0) 1) = True
inequalityOfDifferentWiresIsDecided = Refl

-- Deciding equality of a repeated wire returns an equality proof (Yes case).
inequalityOfRepeatedWireIsRefuted : isYes (decEq (the (Fin 2) 1) 1) = True
inequalityOfRepeatedWireIsRefuted = Refl
