module DSL.Proofs.CircuitInverseSupportCompileTimeTest

-- Compile-time checks for the inversion predicates and proofs. These cover
-- the domain of inv, the structure of its result and support for repetition.

import Data.Fin
import Data.Maybe
import Data.Vect
import DSL.CircuitBuilder
import DSL.Core
import DSL.Examples.Deutsch
import DSL.Gates
import DSL.Proofs.CircuitInverse

%default total

-- Proof search unfolds both the named oracles and their builder operations.
0 deutschOraclesSupportInversion :
  (SupportsInverse Deutsch.constantOracle, SupportsInverse Deutsch.balancedOracle)
deutschOraclesSupportInversion = (%search, %search)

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

-- Positive repetition requires a supported body. A positive power unfolds to a
-- Sequence, whose only evidence of support carries the evidence for the body.
0 supportedPositivePowerHasSupportedBody : (count : Nat) -> (body : Circuit ctx n n UnitTy) ->
  SupportsInverse (pow (S count) body) -> SupportsInverse body
supportedPositivePowerHasSupportedBody count body (InvertSequence bodySupported _) = bodySupported
