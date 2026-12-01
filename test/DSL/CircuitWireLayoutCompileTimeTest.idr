module DSL.CircuitWireLayoutCompileTimeTest

-- Compile-time checks for DSL.CircuitWireLayout: which input qubit occupies each
-- wire slot after a Parallel register, a discard or a bound circuit. A broken
-- check stops the test package from compiling; nothing runs at test time.

import Data.Fin
import Data.Vect
import DSL.Circuit
import DSL.CircuitWireLayout
import DSL.Core
import DSL.Gates
import DSL.WireMapping

%default total

-- The actual parallel node moves its right input to output 2 when the left branch grows.
0 parallelAllocationMovesRightWire :
  index 2 (wireLayoutAfter (Parallel {ctx = []} (AllocateQubits {n = 1} [Zero]) (SingleGate (H {n = 1} 0)))
    [Just 10, Just (the Nat 20)]) = Just 20
parallelAllocationMovesRightWire =
  parallelOutputWireOrigin {ctx = []} (AllocateQubits [Zero]) (SingleGate (H 0)) [Just 10] [Just 20] (Right 0)

-- Discard in a Bind body shrinks the left branch. The right branch appends a fresh slot.
parallelDiscardAndAllocation :
  wireLayoutAfter (Parallel {ctx = []} (Bind (Measure {n = 2} 1) (DiscardQubit 0)) (AllocateQubits {n = 1} [One]))
    [Just 10, Just 20, Just (the Nat 30)] = [Just 20, Just 30, Nothing]
parallelDiscardAndAllocation = Refl

-- A discard removes the qubit at its position. A second discard counts positions in the smaller register.
discardedLayouts :
  ( wireLayoutAfter (DiscardQubit {ctx = []} 1) [Just 10, Just (the Nat 20)] = [Just 10]
  , wireLayoutAfter (DiscardQubit {ctx = []} 0) [Just 10, Just (the Nat 20)] = [Just 20]
  , wireLayoutAfter (Sequence {ctx = []} (DiscardQubit 0) (DiscardQubit 0)) [Just 10, Just 20, Just (the Nat 30)] = [Just 30] )
discardedLayouts = (Refl, Refl, Refl)

-- After any circuit, a discard removes the qubit on its wire, given unique input labels.
0 discardAfterCircuitRemovesItsQubit : (circuit : Circuit ctx n (S m) UnitType) -> (layout : Vect n (Maybe label)) ->
  UniqueLabels layout -> (wire : Fin (S m)) -> index wire (wireLayoutAfter circuit layout) = Just value ->
  (slot : Fin m) -> Not (index slot (wireLayoutAfter (Sequence circuit (DiscardQubit wire)) layout) = Just value)
discardAfterCircuitRemovesItsQubit circuit layout unique wire discardedSame =
  discardRemovesTheDiscardedLabel wire (wireLayoutAfter circuit layout) (circuitKeepsLabelsUnique circuit layout unique) discardedSame

-- Discarding wire 1 of two keeps the qubit of wire 0, whatever the labels are.
0 discardingWireOneKeepsWireZero : (layout : Vect 2 (Maybe label)) -> index 0 layout = Just value ->
  (slot : Fin 1 ** index slot (wireLayoutAfter (DiscardQubit {ctx = []} 1) layout) = Just value)
discardingWireOneKeepsWireZero layout keptSame = discardKeepsEveryOtherLabel 1 layout 0 absurd keptSame
