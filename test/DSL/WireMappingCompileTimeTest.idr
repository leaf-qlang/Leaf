module DSL.WireMappingCompileTimeTest

-- Compile-time checks for DSL.WireMapping: the wire index of each branch of a
-- Parallel register, the wires that survive a discard, and the positions a
-- discard maps back to. A broken check stops the test package from compiling;
-- nothing runs at test time.

import Data.Fin
import Data.Vect
import DSL.Circuit
import DSL.Control
import DSL.WireMapping

%default total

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

-- Translating a survivor of a discard in both directions recovers it. The
-- result type of wireAfterDiscard carries the equation back to the input, and
-- wireBeforeDiscard is injective.
0 discardRoundTrip : (removed : Fin (S width)) -> (output : Fin width) ->
  (wireAfterDiscard removed (wireBeforeDiscard removed output) (survivingWireAvoidsDiscard removed output)).fst = output
discardRoundTrip removed output =
  injective @{wireBeforeDiscardIsInjective removed}
    (wireAfterDiscard removed (wireBeforeDiscard removed output) (survivingWireAvoidsDiscard removed output)).snd
