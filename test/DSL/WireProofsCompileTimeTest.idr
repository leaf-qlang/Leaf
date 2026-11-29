module DSL.WireProofsCompileTimeTest

import Data.Fin
import Data.Vect
import DSL.Circuit
import DSL.CircuitWireLayout
import DSL.Core
import DSL.GateRenaming
import DSL.Gates
import DSL.WireMapping

%default total

-- Absence is decidable at the head, deeper in the vector, and in the empty vector.
absenceDecisions : ( isNo (decNotElem (the (Fin 3) 1) [1, 2]) = True
                   , isNo (decNotElem (the (Fin 3) 1) [0, 2, 1]) = True
                   , isYes (decNotElem (the (Fin 3) 1) []) = True )
absenceDecisions = (Refl, Refl, Refl)

-- The decision supplies the erased constructor argument for an unknown measurement vector.
checkedMeasurement : {k : Nat} -> (wires : Vect k (Fin n)) -> Maybe (Circuit [] n n (BitArrayType k))
checkedMeasurement wires = case decAllDistinct wires of
  Yes distinct => Just (MeasureArray wires {distinct})
  No _ => Nothing

-- An unsorted measurement succeeds, a nonadjacent duplicate fails, and zero wires are valid.
measurementDecisions :
  ( isJust (checkedMeasurement (the (Vect 3 (Fin 3)) [2, 0, 1])) = True
  , isNothing (checkedMeasurement (the (Vect 3 (Fin 3)) [2, 0, 2])) = True
  , isJust (checkedMeasurement (the (Vect 0 (Fin 0)) [])) = True )
measurementDecisions = (Refl, Refl, Refl)

-- The separate positive decisions can be passed directly to a generic Controlled gate.
checkedControl : {k : Nat} -> (controls : Vect k (Fin n)) -> Vect k QState -> UnitaryGate n -> Maybe (UnitaryGate n)
checkedControl controls states gate = case decAllDistinct controls of
  No _ => Nothing
  Yes distinct => case decDisjoint controls (snd (wiresUnitary gate)) of
    No _ => Nothing
    Yes disjoint => Just (Controlled controls states gate {distinct} {disjoint})

-- A later outer control colliding with an inner control is rejected. The empty control list succeeds.
nestedControlDecisions :
  ( isNothing (checkedControl [0, 2] [One, Zero] (Controlled {n = 4} [2] [One] (X 3))) = True
  , isJust (checkedControl [0, 1] [One, Zero] (Controlled {n = 4} [2] [One] (X 3))) = True
  , isJust (checkedControl [] [] (X {n = 1} 0)) = True )
nestedControlDecisions = (Refl, Refl, Refl)

-- Moving a valid wire vector to the left branch still permits an array measurement in the combined register.
measureLeftBranchWires : {0 rightWidth : Nat} -> {k : Nat} -> (wires : Vect k (Fin leftWidth)) ->
  {auto 0 distinct : AllDistinct wires} -> Circuit [] (leftWidth + rightWidth) (leftWidth + rightWidth) (BitArrayType k)
measureLeftBranchWires wires = MeasureArray (map (weakenN rightWidth) wires)
  {distinct = mapPreservesAllDistinct (weakenN rightWidth) @{leftWireEmbeddingIsInjective} distinct}

-- Offsetting both operand lists into a right branch preserves disjointness for a computed left width.
0 shiftedOperandsRemainDisjoint : (offset : Nat) -> (controls : Vect k (Fin n)) -> (targets : Vect j (Fin n)) ->
  Disjoint controls targets -> Disjoint (map (shift offset) controls) (map (shift offset) targets)
shiftedOperandsRemainDisjoint offset controls targets =
  mapPreservesDisjoint (shift offset) @{rightWireEmbeddingIsInjective}

-- Even the last wire on the left and the first on the right have separate positions.
0 parallelBoundaryWiresDiffer : (left : Fin leftWidth) -> (right : Fin rightWidth) ->
  Not (weakenN rightWidth left = shift leftWidth right)
parallelBoundaryWiresDiffer left right = parallelWireEmbeddingsAreDisjoint left right

-- Appending an allocation on the left changes the offset of a right wire but preserves its identity.
0 rightWireSurvivesLeftAllocation :
  ( index (shift 1 (the (Fin 1) 0)) (the (Vect 2 Nat) [10, 20]) = 20
  , index (shift 2 (the (Fin 1) 0)) (the (Vect 3 Nat) [10, 30, 20]) = 20 )
rightWireSurvivesLeftAllocation =
  (lookupInAppendedRegister [10] [20] (Right 0), lookupInAppendedRegister [10, 30] [20] (Right 0))

-- Lookup in the compacted layout agrees with lookup before deleting the first, middle, or last slot.
0 survivorsKeepTheirWire :
  ( index 0 (deleteAt 0 (the (Vect 3 Nat) [10, 20, 30])) = 20
  , index 1 (deleteAt 1 (the (Vect 3 Nat) [10, 20, 30])) = 30
  , index 0 (deleteAt 2 (the (Vect 3 Nat) [10, 20, 30])) = 10 )
survivorsKeepTheirWire =
  (lookupAfterDiscard [10, 20, 30] 0 0, lookupAfterDiscard [10, 20, 30] 1 1, lookupAfterDiscard [10, 20, 30] 2 0)

-- Translate an input position using only wire values, just as a DiscardQubit with erased width must.
survivingOutputWithErasedWidth : {0 width : Nat} -> (removed, input : Fin (S width)) ->
  {auto 0 different : Not (removed = input)} -> Fin width
survivingOutputWithErasedWidth removed input = (wireAfterDiscard removed input different).fst

-- Only positions after the discarded slot shift down. Removing the last slot leaves earlier positions alone.
compactedWirePositions :
  ( survivingOutputWithErasedWidth (the (Fin 4) 1) 3 = 2
  , survivingOutputWithErasedWidth (the (Fin 4) 1) 0 = 0
  , survivingOutputWithErasedWidth (the (Fin 4) 3) 1 = 1 )
compactedWirePositions = (Refl, Refl, Refl)

-- No output slot refers to the discarded input.
0 noOutputSlotRefersToDiscardedInput : (removed : Fin (S width)) -> (output : Fin width) ->
  Not (removed = wireBeforeDiscard removed output)
noOutputSlotRefersToDiscardedInput removed output = survivingWireAvoidsDiscard removed output

-- Relocating a controlled three-wire gate shifts its outer and primitive operands.
renamedControlledToffoli :
  wiresUnitary (renameUnitaryWires (shift 2) @{rightWireEmbeddingIsInjective {leftWidth = 2, rightWidth = 4}}
    (Controlled {n = 4} [3] [MinusI] (CCX 2 0 1))) = (4 ** [5, 4, 2, 3])
renamedControlledToffoli = Refl

-- Match exactly one wrapper around X so another control layer would fail the test.
singleControlLayerOnX : UnitaryGate n -> Maybe (List (Fin n), List QState, Fin n)
singleControlLayerOnX (Controlled controls states (X target)) = Just (toList controls, toList states, target)
singleControlLayerOnX _ = Nothing

-- Three differently polarized layers become one wrapper with the same ordered controls.
flattenThreeControlLayers :
  singleControlLayerOnX (flattenUnitaryControls
    (Controlled {n = 4} [2] [MinusI] (Controlled [0] [Plus] (Controlled [3] [Zero] (X 1))))) =
    Just ([2, 0, 3], [MinusI, Plus, Zero], 1)
flattenThreeControlLayers = Refl

-- An outer control must avoid the primitive CRX control as well as its target.
failing "Can't find an implementation for All"
  overlappingRotationControl : UnitaryGate 2
  overlappingRotationControl = Controlled [0] [One] (CRX (MkRadians 0.25) 0 1)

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
