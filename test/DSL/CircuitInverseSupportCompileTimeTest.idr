module DSL.CircuitInverseSupportCompileTimeTest

-- Compile-time checks for DSL.CircuitInverse and DSL.CircuitInversion:
-- SupportsInverse lists the circuit forms that inv accepts, invertWithSupport
-- needs evidence for them while the module type checks, and repetition inherits
-- the support of its body. A broken check stops the test package from
-- compiling; nothing runs at test time.

import Data.Fin
import Data.Maybe
import Data.Vect
import DSL.CircuitInverse
import DSL.CircuitInversion
import DSL.Core
import DSL.Gates
import DSL.Proofs.CircuitInverse

%default total

-- A sequence of two unknown supported circuits succeeds, in the same domain as inv itself.
0 supportedSequenceSucceeds : (first : Circuit ctx a b UnitTy) -> (second : Circuit ctx b c UnitTy) ->
  SupportsInverse first -> SupportsInverse second -> IsJust (inv (Sequence first second))
supportedSequenceSucceeds first second leftSupported rightSupported =
  supportedCircuitHasInverse (InvertSequence leftSupported rightSupported)

-- Empty allocation and a return of an in-scope unit are both accepted inside a parallel composition.
0 parallelWithUnitReturnIsSupported :
  SupportsInverse (Parallel {ctx = [UnitTy]} (Allocate {n = 1} []) (Return {n = 1} Here))
parallelWithUnitReturnIsSupported = InvertParallel InvertEmptyAllocation InvertUnitReturn

-- The inverse of a concrete gate sequence supplies support evidence in the reverse direction.
0 gateSequenceIsSupported :
  SupportsInverse (Sequence {ctx = []} (SingleGate (ApplyGate {n = 1} S [0])) (SingleGate (ApplyGate H [0])))
gateSequenceIsSupported = inverseSuccessImpliesSupport _ ItIsJust

-- A rejected branch makes the whole parallel circuit unsupported, even when the other branch is unitary.
0 parallelResetIsUnsupported :
  Not (SupportsInverse (Parallel {ctx = []} (SingleGate (ApplyGate {n = 1} H [0])) (Reset {n = 1} [0])))
parallelResetIsUnsupported supported = absurd (supportedCircuitHasInverse supported)

-- Binding a gate's unit result is outside the implemented fragment, even with an empty continuation.
0 unitBindingIsUnsupported : Not (SupportsInverse (Bind {ctx = []} (SingleGate (ApplyGate {n = 1} H [0])) EmptyCircuit))
unitBindingIsUnsupported supported = absurd (supportedCircuitHasInverse supported)

-- Restoring the original width by discarding an allocated wire is insufficient for inversion.
0 balancedAllocationAndDiscardAreUnsupported :
  Not (SupportsInverse (Sequence {ctx = []} (Allocate {n = 0} [Zero]) (Discard [0])))
balancedAllocationAndDiscardAreUnsupported supported = absurd (supportedCircuitHasInverse supported)

-- The result relation fixes sequence order, parallel sides and each gate's adjoint.
0 nestedInverseShape :
  StructuralInverse (Sequence {ctx = []} (Parallel (SingleGate (ApplyGate {n = 1} S [0])) (SingleGate (ApplyGate {n = 1} T [0])))
                                         (SingleGate (ApplyGate {n = 2} CX [1, 0])))
                    (Sequence (SingleGate (ApplyGate {n = 2} CX [1, 0])) (Parallel (SingleGate (ApplyGate {n = 1} SDG [0])) (SingleGate (ApplyGate {n = 1} TDG [0]))))
nestedInverseShape = successfulInverseHasStructure _ Refl

-- Positive repetition is supported whenever its body is supported.
0 supportedBodySupportsPositivePower : (count : Nat) -> (body : Circuit ctx n n UnitTy) ->
  SupportsInverse body -> SupportsInverse (pow (S count) body)
supportedBodySupportsPositivePower count body = powerSupportsInverse (S count)

-- Zero repetitions of an unsupported reset invert successfully. One repetition fails.
zeroAndOneReset :
  (inv (pow 0 (Reset {ctx = []} {n = 1} [0])) = Just EmptyCircuit, inv (pow 1 (Reset {ctx = []} {n = 1} [0])) = Nothing)
zeroAndOneReset = (Refl, Refl)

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

-- Positive repetition requires a supported body. A positive power unfolds to a
-- Sequence, whose only evidence of support carries the evidence for the body.
0 supportedPositivePowerHasSupportedBody : (count : Nat) -> (body : Circuit ctx n n UnitTy) ->
  SupportsInverse (pow (S count) body) -> SupportsInverse body
supportedPositivePowerHasSupportedBody count body (InvertSequence bodySupported _) = bodySupported
