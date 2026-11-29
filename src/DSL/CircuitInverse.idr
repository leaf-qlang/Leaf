module DSL.CircuitInverse

import Data.Fin
import Data.Maybe
import Data.Nat
import Data.Vect
import public DSL.Circuit
import DSL.CircuitRenaming
import DSL.Core
import DSL.Gates

%default total

||| The circuit forms accepted by inv. In particular, Bind is outside this
||| fragment even if its first circuit only binds a unit value.
public export
data SupportsInverse : Circuit ctx n m UnitType -> Type where
  InvertEmptyCircuit : SupportsInverse EmptyCircuit
  InvertSingleGate : SupportsInverse (SingleGate gate)
  InvertSequence : SupportsInverse first -> SupportsInverse second -> SupportsInverse (Sequence first second)
  InvertParallel : SupportsInverse left -> SupportsInverse right -> SupportsInverse (Parallel left right)
  InvertEmptyAllocation : SupportsInverse (AllocateQubits [])
  InvertUnitReturn : SupportsInverse (Return variable)

-- Sequence and Parallel both combine two successful recursive inversions.
0 combinedInversesExist : (combine : a -> b -> c) -> (first : Maybe a) -> (second : Maybe b) ->
  IsJust first -> IsJust second -> IsJust (do x <- first; y <- second; pure (combine x y))
combinedInversesExist combine (Just _) (Just _) ItIsJust ItIsJust = ItIsJust

0 componentInversesExist : (combine : a -> b -> c) -> (first : Maybe a) -> (second : Maybe b) ->
  IsJust (do x <- first; y <- second; pure (combine x y)) -> (IsJust first, IsJust second)
componentInversesExist combine Nothing _ ItIsJust impossible
componentInversesExist combine (Just _) Nothing ItIsJust impossible
componentInversesExist combine (Just _) (Just _) _ = (ItIsJust, ItIsJust)

export
0 supportedCircuitHasInverse : {circuit : Circuit ctx n m UnitType} ->
  SupportsInverse circuit -> IsJust (inv circuit)
supportedCircuitHasInverse InvertEmptyCircuit = ItIsJust
supportedCircuitHasInverse InvertSingleGate = ItIsJust
supportedCircuitHasInverse (InvertSequence {first, second} firstSupported secondSupported) =
  combinedInversesExist (flip Sequence) (inv first) (inv second)
    (supportedCircuitHasInverse firstSupported) (supportedCircuitHasInverse secondSupported)
supportedCircuitHasInverse (InvertParallel {left, right} leftSupported rightSupported) =
  combinedInversesExist Parallel (inv left) (inv right)
    (supportedCircuitHasInverse leftSupported) (supportedCircuitHasInverse rightSupported)
supportedCircuitHasInverse InvertEmptyAllocation = ItIsJust
supportedCircuitHasInverse InvertUnitReturn = ItIsJust

||| Inverts a circuit whose support for inversion is checked while the caller
||| type checks, so a measurement, reset, discard or allocation is rejected at
||| compile time. Proof search finds the evidence for a circuit written out in
||| full; a caller supplies the evidence for a circuit passed in as a parameter.
public export
invertWithSupport : (circuit : Circuit ctx n m UnitType) -> {auto 0 supported : SupportsInverse circuit} ->
                    Circuit ctx m n UnitType
invertWithSupport circuit = fromJust (inv circuit) @{supportedCircuitHasInverse supported}

export
0 inverseSuccessImpliesSupport : (circuit : Circuit ctx n m UnitType) ->
  IsJust (inv circuit) -> SupportsInverse circuit
inverseSuccessImpliesSupport EmptyCircuit _ = InvertEmptyCircuit
inverseSuccessImpliesSupport (SingleGate _) _ = InvertSingleGate
inverseSuccessImpliesSupport (Sequence first second) succeeds =
  let (firstSucceeds, secondSucceeds) = componentInversesExist (flip Sequence) (inv first) (inv second) succeeds
  in InvertSequence (inverseSuccessImpliesSupport first firstSucceeds) (inverseSuccessImpliesSupport second secondSucceeds)
inverseSuccessImpliesSupport (Parallel left right) succeeds =
  let (leftSucceeds, rightSucceeds) = componentInversesExist Parallel (inv left) (inv right) succeeds
  in InvertParallel (inverseSuccessImpliesSupport left leftSucceeds) (inverseSuccessImpliesSupport right rightSucceeds)
inverseSuccessImpliesSupport (AllocateQubits []) _ = InvertEmptyAllocation
inverseSuccessImpliesSupport (AllocateQubits (_ :: _)) ItIsJust impossible
inverseSuccessImpliesSupport (DiscardQubit _) ItIsJust impossible
inverseSuccessImpliesSupport (Reset _) ItIsJust impossible
inverseSuccessImpliesSupport (Bind _ _) ItIsJust impossible
inverseSuccessImpliesSupport (Return _) _ = InvertUnitReturn

0 supportedCircuitPreservesWidth : {circuit : Circuit ctx n m UnitType} -> SupportsInverse circuit -> n = m
supportedCircuitPreservesWidth InvertEmptyCircuit = Refl
supportedCircuitPreservesWidth InvertSingleGate = Refl
supportedCircuitPreservesWidth (InvertSequence first second) =
  trans (supportedCircuitPreservesWidth first) (supportedCircuitPreservesWidth second)
supportedCircuitPreservesWidth (InvertParallel left right) =
  cong2 (+) (supportedCircuitPreservesWidth left) (supportedCircuitPreservesWidth right)
supportedCircuitPreservesWidth InvertEmptyAllocation = sym (plusZeroRightNeutral _)
supportedCircuitPreservesWidth InvertUnitReturn = Refl

export
0 successfulInversePreservesWidth : (circuit : Circuit ctx n m UnitType) ->
  inv circuit = Just inverse -> n = m
successfulInversePreservesWidth circuit success =
  supportedCircuitPreservesWidth (inverseSuccessImpliesSupport circuit (replace {p = IsJust} (sym success) ItIsJust))

||| The structural result of inversion, including the two forms that normalize to the empty circuit.
public export
data StructuralInverse : Circuit ctx n m UnitType -> Circuit ctx m n UnitType -> Type where
  EmptyIsItsInverse : StructuralInverse EmptyCircuit EmptyCircuit
  GateInverseIsAdjoint : StructuralInverse (SingleGate gate) (SingleGate (adjointUnitary gate))
  InverseReversesSequence : StructuralInverse first firstInverse -> StructuralInverse second secondInverse ->
    StructuralInverse (Sequence first second) (Sequence secondInverse firstInverse)
  InverseKeepsParallelOrder : StructuralInverse left leftInverse -> StructuralInverse right rightInverse ->
    StructuralInverse (Parallel left right) (Parallel leftInverse rightInverse)
  EmptyAllocationInvertsToEmpty : StructuralInverse (AllocateQubits {n} [])
    (emptyCircuitAtEqualWidths (plusZeroRightNeutral n))
  UnitReturnInvertsToEmpty : StructuralInverse (Return variable) EmptyCircuit

export
0 successfulInverseHasStructure : (circuit : Circuit ctx n m UnitType) ->
  inv circuit = Just result -> StructuralInverse circuit result
successfulInverseHasStructure EmptyCircuit Refl = EmptyIsItsInverse
successfulInverseHasStructure (SingleGate gate) Refl = GateInverseIsAdjoint
successfulInverseHasStructure (Sequence first second) success with (inv first) proof firstResult
  successfulInverseHasStructure (Sequence first second) Refl | Nothing impossible
  successfulInverseHasStructure (Sequence first second) success | Just firstInverse with (inv second) proof secondResult
    successfulInverseHasStructure (Sequence first second) Refl | Just firstInverse | Nothing impossible
    successfulInverseHasStructure (Sequence first second) Refl | Just firstInverse | Just secondInverse =
      InverseReversesSequence (successfulInverseHasStructure first firstResult)
                              (successfulInverseHasStructure second secondResult)
successfulInverseHasStructure (Parallel left right) success with (inv left) proof leftResult
  successfulInverseHasStructure (Parallel left right) Refl | Nothing impossible
  successfulInverseHasStructure (Parallel left right) success | Just leftInverse with (inv right) proof rightResult
    successfulInverseHasStructure (Parallel left right) Refl | Just leftInverse | Nothing impossible
    successfulInverseHasStructure (Parallel left right) Refl | Just leftInverse | Just rightInverse =
      InverseKeepsParallelOrder (successfulInverseHasStructure left leftResult)
                                (successfulInverseHasStructure right rightResult)
successfulInverseHasStructure (AllocateQubits []) Refl = EmptyAllocationInvertsToEmpty
successfulInverseHasStructure (AllocateQubits (_ :: _)) Refl impossible
successfulInverseHasStructure (Reset _) Refl impossible
successfulInverseHasStructure (DiscardQubit _) Refl impossible
successfulInverseHasStructure (Bind _ _) Refl impossible
successfulInverseHasStructure (Return _) Refl = UnitReturnInvertsToEmpty

0 emptyAtEqualWidthsSupportsInverse : (equalWidths : n = m) ->
  SupportsInverse (emptyCircuitAtEqualWidths {ctx} equalWidths)
emptyAtEqualWidthsSupportsInverse Refl = InvertEmptyCircuit

export
0 inverseResultIsSupported : StructuralInverse circuit result -> SupportsInverse result
inverseResultIsSupported EmptyIsItsInverse = InvertEmptyCircuit
inverseResultIsSupported GateInverseIsAdjoint = InvertSingleGate
inverseResultIsSupported (InverseReversesSequence first second) =
  InvertSequence (inverseResultIsSupported second) (inverseResultIsSupported first)
inverseResultIsSupported (InverseKeepsParallelOrder left right) =
  InvertParallel (inverseResultIsSupported left) (inverseResultIsSupported right)
inverseResultIsSupported (EmptyAllocationInvertsToEmpty {n}) = emptyAtEqualWidthsSupportsInverse (plusZeroRightNeutral n)
inverseResultIsSupported UnitReturnInvertsToEmpty = InvertEmptyCircuit

export
0 successfulInverseIsSupported : (circuit : Circuit ctx n m UnitType) -> inv circuit = Just result -> SupportsInverse result
successfulInverseIsSupported circuit success = inverseResultIsSupported (successfulInverseHasStructure circuit success)

export
0 powerSupportsInverse : (count : Nat) -> SupportsInverse circuit -> SupportsInverse (pow count circuit)
powerSupportsInverse Z supported = InvertEmptyCircuit
powerSupportsInverse (S count) supported = InvertSequence supported (powerSupportsInverse count supported)

0 renameEmptyAtEqualWidths : (rename : VariableRenaming source target) -> (equalWidths : n = m) ->
  renameCircuitVariables rename (emptyCircuitAtEqualWidths equalWidths) = emptyCircuitAtEqualWidths equalWidths
renameEmptyAtEqualWidths rename Refl = Refl

-- Sequence and Parallel each combine two Maybe results. Mapping a successful
-- result distributes over that combination when it distributes over the constructor.
0 mapCombinedResults : (first : Maybe a) -> (second : Maybe b) ->
  (combine : a -> b -> c) -> (combineAfter : d -> e -> f) ->
  (mapFirst : a -> d) -> (mapSecond : b -> e) -> (mapResult : c -> f) ->
  ((x : a) -> (y : b) -> combineAfter (mapFirst x) (mapSecond y) = mapResult (combine x y)) ->
  (do x <- map mapFirst first; y <- map mapSecond second; pure (combineAfter x y)) =
    map mapResult (do x <- first; y <- second; pure (combine x y))
mapCombinedResults Nothing _ _ _ _ _ _ _ = Refl
mapCombinedResults (Just _) Nothing _ _ _ _ _ _ = Refl
mapCombinedResults (Just x) (Just y) _ _ _ _ _ distributes = cong Just (distributes x y)

export
0 renamingCommutesWithInverse : (rename : VariableRenaming source target) -> (circuit : Circuit source n m UnitType) ->
  inv (renameCircuitVariables rename circuit) = map (renameCircuitVariables rename) (inv circuit)
renamingCommutesWithInverse rename EmptyCircuit = Refl
renamingCommutesWithInverse rename (SingleGate _) = Refl
renamingCommutesWithInverse rename (Sequence first second) =
  rewrite renamingCommutesWithInverse rename first in
  rewrite renamingCommutesWithInverse rename second in
  mapCombinedResults (inv first) (inv second) (flip Sequence) (flip Sequence)
    (renameCircuitVariables rename) (renameCircuitVariables rename) (renameCircuitVariables rename) (\x, y => Refl)
renamingCommutesWithInverse rename (Parallel left right) =
  rewrite renamingCommutesWithInverse rename left in
  rewrite renamingCommutesWithInverse rename right in
  mapCombinedResults (inv left) (inv right) Parallel Parallel
    (renameCircuitVariables rename) (renameCircuitVariables rename) (renameCircuitVariables rename) (\x, y => Refl)
renamingCommutesWithInverse rename (AllocateQubits {n} []) =
  cong Just (sym (renameEmptyAtEqualWidths rename (plusZeroRightNeutral n)))
renamingCommutesWithInverse rename (AllocateQubits (_ :: _)) = Refl
renamingCommutesWithInverse rename (DiscardQubit _) = Refl
renamingCommutesWithInverse rename (Reset _) = Refl
renamingCommutesWithInverse rename (Bind _ _) = Refl
renamingCommutesWithInverse rename (Return _) = Refl

||| The circuit discards a wire or binds a result somewhere, at any depth. A
||| measurement has a result, so the type of a circuit without a result admits
||| a measurement only inside a Bind.
public export
data DiscardsOrBinds : Circuit ctx n m t -> Type where
  DiscardsWire : DiscardsOrBinds (DiscardQubit q)
  BindsResult : DiscardsOrBinds (Bind value body)
  InFirstOfSequence : DiscardsOrBinds first -> DiscardsOrBinds (Sequence first second)
  InSecondOfSequence : DiscardsOrBinds second -> DiscardsOrBinds (Sequence first second)
  InLeftBranch : DiscardsOrBinds left -> DiscardsOrBinds (Parallel left right)
  InRightBranch : DiscardsOrBinds right -> DiscardsOrBinds (Parallel left right)

-- A failure of the second recursive inversion makes the combination fail too.
0 failedSecondInverseFails : (combine : a -> b -> c) -> (first : Maybe a) ->
  (do x <- first; y <- the (Maybe b) Nothing; pure (combine x y)) = Nothing
failedSecondInverseFails combine Nothing = Refl
failedSecondInverseFails combine (Just _) = Refl

||| A circuit that discards a wire or binds a result anywhere has no inverse.
||| This covers every measurement, since a measurement occurs only inside a Bind.
export
0 discardingOrBindingPreventsInverse : (circuit : Circuit ctx n m UnitType) ->
  DiscardsOrBinds circuit -> inv circuit = Nothing
discardingOrBindingPreventsInverse _ DiscardsWire = Refl
discardingOrBindingPreventsInverse _ BindsResult = Refl
discardingOrBindingPreventsInverse _ (InFirstOfSequence {first} found) =
  rewrite discardingOrBindingPreventsInverse first found in Refl
discardingOrBindingPreventsInverse _ (InSecondOfSequence {first, second} found) =
  rewrite discardingOrBindingPreventsInverse second found in failedSecondInverseFails (flip Sequence) (inv first)
discardingOrBindingPreventsInverse _ (InLeftBranch {left} found) =
  rewrite discardingOrBindingPreventsInverse left found in Refl
discardingOrBindingPreventsInverse _ (InRightBranch {left, right} found) =
  rewrite discardingOrBindingPreventsInverse right found in failedSecondInverseFails Parallel (inv left)
