module DSL.Properties.CircuitInverse

import Data.Nat
import Data.Vect
import public DSL.Circuit
import DSL.Core
import DSL.Gates
import public DSL.Transformations.Adjoint

%default total

||| The circuit forms accepted by inv. In particular, Bind is outside this
||| fragment even if its first circuit only binds a unit value.
public export
data SupportsInverse : Circuit ctx n m UnitTy -> Type where
  InvertEmptyCircuit : SupportsInverse EmptyCircuit
  InvertSingleGate : SupportsInverse (SingleGate gate)
  InvertSequence : SupportsInverse first -> SupportsInverse second -> SupportsInverse (Sequence first second)
  InvertParallel : SupportsInverse left -> SupportsInverse right -> SupportsInverse (Parallel left right)
  InvertEmptyAllocation : SupportsInverse (Allocate [])
  InvertEmptyDiscard : {0 distinct : AllDistinct []} -> SupportsInverse (Discard [] {distinct})
  InvertEmptyReset : {0 distinct : AllDistinct []} -> SupportsInverse (Reset [] {distinct})
  InvertUnitReturn : SupportsInverse (Return variable)

||| Relates a circuit to its inverse, including the cases that reduce to EmptyCircuit.
public export
data StructuralInverse : Circuit ctx n m UnitTy -> Circuit ctx m n UnitTy -> Type where
  EmptyIsItsInverse : StructuralInverse EmptyCircuit EmptyCircuit
  GateInverseIsAdjoint : {0 gate : UnitaryGate ctx n} ->
    StructuralInverse (SingleGate gate) (SingleGate (adjointUnitary gate))
  InverseReversesSequence : StructuralInverse first firstInverse -> StructuralInverse second secondInverse ->
    StructuralInverse (Sequence first second) (Sequence secondInverse firstInverse)
  InverseKeepsParallelOrder : StructuralInverse left leftInverse -> StructuralInverse right rightInverse ->
    StructuralInverse (Parallel left right) (Parallel leftInverse rightInverse)
  EmptyAllocationInvertsToEmpty : StructuralInverse (Allocate {n} [])
    (emptyCircuitAtEqualWidths (plusZeroRightNeutral n))
  EmptyDiscardInvertsToEmpty : {0 distinct : AllDistinct []} ->
    StructuralInverse (Discard [] {distinct}) EmptyCircuit
  EmptyResetInvertsToEmpty : {0 distinct : AllDistinct []} ->
    StructuralInverse (Reset [] {distinct}) EmptyCircuit
  UnitReturnInvertsToEmpty : StructuralInverse (Return variable) EmptyCircuit
