module DSL.CircuitInverse

import Data.Fin
import Data.Maybe
import Data.Nat
import Data.Vect
import public DSL.Circuit
import DSL.Core
import DSL.Gates

%default total

||| The circuit forms accepted by inv. In particular, Bind is outside this
||| fragment even if its first circuit only binds a unit value.
public export
data SupportsInverse : Circuit ctx n m UnitTy -> Type where
  InvertEmptyCircuit : SupportsInverse EmptyCircuit
  InvertSingleGate : SupportsInverse (SingleGate gate)
  InvertSequence : SupportsInverse first -> SupportsInverse second -> SupportsInverse (Sequence first second)
  InvertParallel : SupportsInverse left -> SupportsInverse right -> SupportsInverse (Parallel left right)
  InvertEmptyAllocation : SupportsInverse (AllocateQubits [])
  InvertEmptyDiscard : {0 distinct : AllDistinct []} -> SupportsInverse (DiscardQubits [] {distinct})
  InvertEmptyReset : {0 distinct : AllDistinct []} -> SupportsInverse (ResetQubits [] {distinct})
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
0 supportedCircuitHasInverse : {circuit : Circuit ctx n m UnitTy} ->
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
supportedCircuitHasInverse InvertEmptyDiscard = ItIsJust
supportedCircuitHasInverse InvertEmptyReset = ItIsJust
supportedCircuitHasInverse InvertUnitReturn = ItIsJust

||| Inverts a circuit whose support for inversion is checked while the caller
||| type checks, so a measurement, or a reset, discard or allocation of at
||| least one qubit is rejected at compile time. Proof search finds the
||| evidence for a circuit written out in full; a caller supplies the evidence
||| for a circuit passed in as a parameter.
public export
invertWithSupport : (circuit : Circuit ctx n m UnitTy) ->
                    {auto 0 supported : SupportsInverse circuit} ->
                    Circuit ctx m n UnitTy
invertWithSupport circuit = fromJust (inv circuit) @{supportedCircuitHasInverse supported}

export
0 inverseSuccessImpliesSupport : (circuit : Circuit ctx n m UnitTy) ->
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
inverseSuccessImpliesSupport (DiscardQubits []) _ = InvertEmptyDiscard
inverseSuccessImpliesSupport (DiscardQubits (_ :: _)) ItIsJust impossible
inverseSuccessImpliesSupport (ResetQubits []) _ = InvertEmptyReset
inverseSuccessImpliesSupport (ResetQubits (_ :: _)) ItIsJust impossible
inverseSuccessImpliesSupport (Bind _ _) ItIsJust impossible
inverseSuccessImpliesSupport (Return _) _ = InvertUnitReturn

||| The structural result of inversion, including the two forms that normalize to the empty circuit.
public export
data StructuralInverse : Circuit ctx n m UnitTy -> Circuit ctx m n UnitTy -> Type where
  EmptyIsItsInverse : StructuralInverse EmptyCircuit EmptyCircuit
  GateInverseIsAdjoint : {0 gate : UnitaryGate n} ->
    StructuralInverse (SingleGate gate) (SingleGate (adjointUnitary gate))
  InverseReversesSequence : StructuralInverse first firstInverse -> StructuralInverse second secondInverse ->
    StructuralInverse (Sequence first second) (Sequence secondInverse firstInverse)
  InverseKeepsParallelOrder : StructuralInverse left leftInverse -> StructuralInverse right rightInverse ->
    StructuralInverse (Parallel left right) (Parallel leftInverse rightInverse)
  EmptyAllocationInvertsToEmpty : StructuralInverse (AllocateQubits {n} [])
    (emptyCircuitAtEqualWidths (plusZeroRightNeutral n))
  EmptyDiscardInvertsToEmpty : {0 distinct : AllDistinct []} ->
    StructuralInverse (DiscardQubits [] {distinct}) EmptyCircuit
  EmptyResetInvertsToEmpty : {0 distinct : AllDistinct []} ->
    StructuralInverse (ResetQubits [] {distinct}) EmptyCircuit
  UnitReturnInvertsToEmpty : StructuralInverse (Return variable) EmptyCircuit

export
0 successfulInverseHasStructure : (circuit : Circuit ctx n m UnitTy) ->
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
successfulInverseHasStructure (ResetQubits []) Refl = EmptyResetInvertsToEmpty
successfulInverseHasStructure (ResetQubits (_ :: _)) Refl impossible
successfulInverseHasStructure (DiscardQubits []) Refl = EmptyDiscardInvertsToEmpty
successfulInverseHasStructure (DiscardQubits (_ :: _)) Refl impossible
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
inverseResultIsSupported EmptyDiscardInvertsToEmpty = InvertEmptyCircuit
inverseResultIsSupported EmptyResetInvertsToEmpty = InvertEmptyCircuit
inverseResultIsSupported UnitReturnInvertsToEmpty = InvertEmptyCircuit

export
0 powerSupportsInverse : (count : Nat) -> SupportsInverse circuit -> SupportsInverse (pow count circuit)
powerSupportsInverse Z supported = InvertEmptyCircuit
powerSupportsInverse (S count) supported = InvertSequence supported (powerSupportsInverse count supported)
