module DSL.CircuitInversionCompileTimeTest

-- Check that both inversion operations reduce in a client of DSL.CircuitInversion.
-- Import neither DSL.Adjoint nor the proof modules here. The public API must
-- expose what Idris needs for reduction and automatic proof search.

import Data.Fin
import Data.Vect
import DSL.CircuitInversion
import DSL.Core
import DSL.Gates

%default total

-- inv decides which circuits have an inverse.

-- The inverse of a gate is its adjoint.
inverseOfSGateIsSDaggerGate : inv (SingleGate (ApplyGate {n = 1} S [0])) = Just (SingleGate (ApplyGate SDG [0]))
inverseOfSGateIsSDaggerGate = Refl

-- Inverting a concrete rotation evaluates its negated angle as well.
inverseOfLiteralRotationReduces :
  inv (SingleGate (ApplyGate {ctx = []} {n = 1} (RZ (Const (angleFromFractionOfPi 32 1 7))) [0]))
    = Just (SingleGate (ApplyGate (RZ (Const (angleFromFractionOfPi 32 (-1) 7))) [0]))
inverseOfLiteralRotationReduces = Refl

-- Resetting a wire cannot be inverted.
inverseOfResetIsNothing : {n : Nat} -> (q : Fin n) -> inv (Reset {ctx = []} [q]) = Nothing
inverseOfResetIsNothing q = Refl

-- An empty reset acts on no wire, so its inverse is the empty circuit.
inverseOfEmptyResetIsEmpty : inv (Reset {ctx = []} {n = 1} []) = Just EmptyCircuit
inverseOfEmptyResetIsEmpty = Refl

-- Rejects inverting a measurement: inv takes only circuits without a result.
failing "Mismatch between: BitTy and UnitTy"
  measurementHasNoInverse : Maybe (Circuit [] 1 1 UnitTy)
  measurementHasNoInverse = inv (Measure {ctx = []} {n = 1} 0)

-- The empty circuit is its own inverse.
inverseOfIdentityIsIdentity : inv (EmptyCircuit {n = 1}) = Just EmptyCircuit
inverseOfIdentityIsIdentity = Refl

-- Inverting a sequence reverses its order and takes each gate's adjoint.
inverseReversesSequence : {n : Nat} -> (q : Fin n) ->
  inv (Sequence (SingleGate (ApplyGate S [q])) (SingleGate (ApplyGate T [q])))
    = Just (Sequence (SingleGate (ApplyGate TDG [q])) (SingleGate (ApplyGate SDG [q])))
inverseReversesSequence q = Refl

-- Rejects an equation in which inverting a sequence keeps its original order.
failing "Mismatch between"
  inverseKeepsSequenceOrder :
    inv (Sequence (SingleGate (ApplyGate {n = 1} S [0])) (SingleGate (ApplyGate T [0])))
      = Just (Sequence (SingleGate (ApplyGate SDG [0])) (SingleGate (ApplyGate TDG [0])))
  inverseKeepsSequenceOrder = Refl

-- Inverting a parallel composition inverts each side in place.
inverseOfParallelInvertsEachSide :
  inv (Parallel (SingleGate (ApplyGate {n = 1} S [0])) (SingleGate (ApplyGate {n = 1} T [0])))
    = Just (Parallel (SingleGate (ApplyGate {n = 1} SDG [0])) (SingleGate (ApplyGate {n = 1} TDG [0])))
inverseOfParallelInvertsEachSide = Refl

-- A circuit that measures has no inverse, even when its other gates do.
inverseOfSequenceWithMeasurementIsNothing : {n : Nat} -> (q : Fin n) ->
  inv (Sequence {ctx = []} (SingleGate (ApplyGate H [q])) (Bind (Measure q) EmptyCircuit)) = Nothing
inverseOfSequenceWithMeasurementIsNothing q = Refl

-- Binding a measurement outcome cannot be inverted.
inverseOfBoundMeasurementIsNothing : inv (Bind {ctx = []} (Measure {n = 1} 0) EmptyCircuit) = Nothing
inverseOfBoundMeasurementIsNothing = Refl

-- Returning a variable has no quantum effect, so its inverse is the empty circuit.
inverseOfReturnIsIdentity : inv (Return {ctx = [UnitTy]} {n = 1} Here) = Just EmptyCircuit
inverseOfReturnIsIdentity = Refl

-- Rejects inverting an array measurement, which has an array result.
failing "Mismatch between: BitsTy ?k and UnitTy"
  arrayMeasurementHasNoInverse : Maybe (Circuit [] 2 2 UnitTy)
  arrayMeasurementHasNoInverse = inv (MeasureMany {ctx = []} [0, 1])

-- Allocating at least one wire cannot be inverted.
inverseOfInitializationIsNothing : inv (Allocate {n = 1} [Zero]) = Nothing
inverseOfInitializationIsNothing = Refl

-- An empty allocation adds no wire, so its inverse is the empty circuit.
inverseOfEmptyAllocationIsIdentity : inv (Allocate {n = 1} []) = Just EmptyCircuit
inverseOfEmptyAllocationIsIdentity = Refl

-- An empty allocation inside a sequence does not prevent inverting the sequence:
-- the inverse of "allocate nothing, then H" is "H, then the empty circuit".
inverseOfEmptyAllocationBeforeHadamard :
  inv (Sequence (Allocate {n = 1} []) (SingleGate (ApplyGate H [0])))
    = Just (Sequence (SingleGate (ApplyGate H [0])) EmptyCircuit)
inverseOfEmptyAllocationBeforeHadamard = Refl

-- Discarding a wire cannot be inverted.
inverseOfDiscardIsNothing : inv (Discard {n = 1} [0]) = Nothing
inverseOfDiscardIsNothing = Refl

-- An empty discard removes no wire, so its inverse is the empty circuit.
inverseOfEmptyDiscardIsEmpty : inv (Discard {ctx = []} {n = 1} []) = Just EmptyCircuit
inverseOfEmptyDiscardIsEmpty = Refl

-- A gate call inverts by toggling its direction and keeping its arguments.
inverseOfGateCall : (definition : GateDefinition 1 32 1) -> (angle : AngleExpr [] 32) ->
  inv (SingleGate (ApplyGate {n = 1} (CallGate definition False [angle]) [0]))
    = Just (SingleGate (ApplyGate (CallGate definition True [angle]) [0]))
inverseOfGateCall definition angle = Refl

-- Even a unit-result subroutine is outside the supported fragment.
inverseOfSubroutineCall : (definition : SubroutineDefinition [] 1 UnitTy) ->
  inv (CallSubroutine {ctx = []} {n = 1} definition [] [0]) = Nothing
inverseOfSubroutineCall definition = Refl

-- invertWithSupport checks support for inversion while this module type checks.

-- Accepts a gate sequence. Its inverse reverses the order and takes each gate's adjoint.
invertedGateSequence :
  invertWithSupport (Sequence {ctx = []} (SingleGate (ApplyGate {n = 1} S [0])) (SingleGate (ApplyGate T [0])))
    = Sequence (SingleGate (ApplyGate TDG [0])) (SingleGate (ApplyGate SDG [0]))
invertedGateSequence = Refl

-- Accepts an empty allocation beside a return of an in-scope unit. Both invert to the empty circuit.
invertedEmptyAllocationBesideUnitReturn :
  invertWithSupport (Parallel {ctx = [UnitTy]} (Allocate {n = 1} []) (Return {n = 1} Here))
    = Parallel {n1 = 1} {m1 = 1} EmptyCircuit EmptyCircuit
invertedEmptyAllocationBesideUnitReturn = Refl

-- Accepts inverting an empty discard, which inverts to the empty circuit.
invertedEmptyDiscard : invertWithSupport (Discard {ctx = []} {n = 2} []) = EmptyCircuit
invertedEmptyDiscard = Refl

-- Accepts inverting an empty reset, which inverts to the empty circuit.
invertedEmptyReset : invertWithSupport (Reset {ctx = []} {n = 2} []) = EmptyCircuit
invertedEmptyReset = Refl

-- Rejects inverting a circuit that resets a wire.
failing "Can't find an implementation for SupportsInverse"
  invertedReset : Circuit [] 1 1 UnitTy
  invertedReset = invertWithSupport (Sequence (SingleGate (ApplyGate H [0])) (Reset [0]))

-- Rejects inverting a circuit that measures a wire and binds the outcome.
failing "Can't find an implementation for SupportsInverse"
  invertedMeasurement : Circuit [] 1 1 UnitTy
  invertedMeasurement = invertWithSupport (Bind (Measure 0) (SingleGate (ApplyGate X [0])))

-- Rejects inverting a circuit that allocates a wire, even when it discards a wire again.
failing "Can't find an implementation for SupportsInverse"
  invertedAllocationAndDiscard : Circuit [] 0 0 UnitTy
  invertedAllocationAndDiscard = invertWithSupport (Sequence (Allocate [Zero]) (Discard [0]))

-- Accepts gates around a circuit passed in as a parameter, given evidence that
-- the parameter can be inverted. Proof search combines it with the gates.
invertedAroundSupportedOracle : (oracle : Circuit [] 2 2 UnitTy) -> (0 oracleSupported : SupportsInverse oracle) ->
  Circuit [] 2 2 UnitTy
invertedAroundSupportedOracle oracle oracleSupported =
  invertWithSupport (Sequence (SingleGate (ApplyGate H [0])) (Sequence oracle (SingleGate (ApplyGate H [0]))))

-- Rejects the same circuit without evidence that the parameter can be inverted.
failing "Can't find an implementation for SupportsInverse"
  invertedAroundUnknownOracle : (oracle : Circuit [] 2 2 UnitTy) -> Circuit [] 2 2 UnitTy
  invertedAroundUnknownOracle oracle =
    invertWithSupport (Sequence (SingleGate (ApplyGate H [0])) (Sequence oracle (SingleGate (ApplyGate H [0]))))
