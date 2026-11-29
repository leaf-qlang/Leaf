module DSL.CircuitInverseSupportCompileTimeTest

import Data.Fin
import Data.Maybe
import DSL.CircuitInverse
import DSL.CircuitRenaming
import DSL.Core
import DSL.Gates

%default total

-- A sequence of two unknown supported circuits succeeds, in the same domain as inv itself.
0 supportedSequenceSucceeds : (first : Circuit ctx a b UnitType) -> (second : Circuit ctx b c UnitType) ->
  SupportsInverse first -> SupportsInverse second -> IsJust (inv (Sequence first second))
supportedSequenceSucceeds first second leftSupported rightSupported =
  supportedCircuitHasInverse (InvertSequence leftSupported rightSupported)

-- Empty allocation and a return of an in-scope unit are both accepted inside a parallel composition.
0 parallelWithUnitReturnIsSupported :
  SupportsInverse (Parallel {ctx = [UnitType]} (AllocateQubits {n = 1} []) (Return {n = 1} Here))
parallelWithUnitReturnIsSupported = InvertParallel InvertEmptyAllocation InvertUnitReturn

-- The inverse of a concrete gate sequence supplies support evidence in the reverse direction.
0 gateSequenceIsSupported :
  SupportsInverse (Sequence {ctx = []} (SingleGate (S {n = 1} 0)) (SingleGate (H 0)))
gateSequenceIsSupported = inverseSuccessImpliesSupport _ ItIsJust

-- A rejected branch makes the whole parallel circuit unsupported, even when the other branch is unitary.
0 parallelResetIsUnsupported :
  Not (SupportsInverse (Parallel {ctx = []} (SingleGate (H {n = 1} 0)) (Reset {n = 1} 0)))
parallelResetIsUnsupported supported = absurd (supportedCircuitHasInverse supported)

-- Binding a gate's unit result is outside the implemented fragment, even with an empty continuation.
0 unitBindingIsUnsupported : Not (SupportsInverse (Bind {ctx = []} (SingleGate (H {n = 1} 0)) EmptyCircuit))
unitBindingIsUnsupported supported = absurd (supportedCircuitHasInverse supported)

-- Restoring the original width by discarding an allocated wire is insufficient for inversion.
0 balancedAllocationAndDiscardAreUnsupported :
  Not (SupportsInverse (Sequence {ctx = []} (AllocateQubits {n = 0} [Zero]) (DiscardQubit 0)))
balancedAllocationAndDiscardAreUnsupported supported = absurd (supportedCircuitHasInverse supported)

-- For arbitrary indices, an observed successful inversion rules out different input and output widths.
0 differentWidthsRuleOutInverse : (circuit : Circuit ctx n m UnitType) -> Not (n = m) ->
  (candidate : Circuit ctx m n UnitType) -> Not (inv circuit = Just candidate)
differentWidthsRuleOutInverse circuit different candidate success = different (successfulInversePreservesWidth circuit success)

-- The returned inverse can itself be inverted, even when the original normalizes a unit return.
0 inverseCanBeInvertedAgain : (circuit : Circuit ctx n m UnitType) -> inv circuit = Just result -> IsJust (inv result)
inverseCanBeInvertedAgain circuit success =
  supportedCircuitHasInverse (successfulInverseIsSupported circuit success)

-- The result relation fixes sequence order, parallel sides and each gate's adjoint.
0 nestedInverseShape :
  StructuralInverse (Sequence {ctx = []} (Parallel (SingleGate (S {n = 1} 0)) (SingleGate (T {n = 1} 0)))
                                         (SingleGate (CX {n = 2} 1 0)))
                    (Sequence (SingleGate (CX {n = 2} 1 0)) (Parallel (SingleGate (SDG {n = 1} 0)) (SingleGate (TDG {n = 1} 0))))
nestedInverseShape = successfulInverseHasStructure _ Refl

-- Weakening an open circuit before inversion gives exactly the weakened result, including failure.
0 weakenBeforeInverse : (extension : ContextExtension ctx extended) -> (circuit : Circuit ctx n m UnitType) ->
  inv (weakenCircuit extension circuit) = map (weakenCircuit extension) (inv circuit)
weakenBeforeInverse extension = renamingCommutesWithInverse (variableInExtendedContext extension)

-- Positive repetition is supported whenever its body is supported.
0 supportedBodySupportsPositivePower : (count : Nat) -> (body : Circuit ctx n n UnitType) ->
  SupportsInverse body -> SupportsInverse (pow (S count) body)
supportedBodySupportsPositivePower count body = powerSupportsInverse (S count)

-- Zero repetitions of an unsupported reset invert successfully. One repetition fails.
zeroAndOneReset :
  (inv (pow 0 (Reset {ctx = []} {n = 1} 0)) = Just EmptyCircuit, inv (pow 1 (Reset {ctx = []} {n = 1} 0)) = Nothing)
zeroAndOneReset = (Refl, Refl)

-- A discard after an unknown circuit blocks inversion, although inv of that circuit does not evaluate.
0 discardAfterUnknownCircuitHasNoInverse : (circuit : Circuit ctx n (S m) UnitType) ->
  inv (Sequence circuit (DiscardQubit 0)) = Nothing
discardAfterUnknownCircuitHasNoInverse circuit =
  discardingOrBindingPreventsInverse (Sequence circuit (DiscardQubit 0)) (InSecondOfSequence DiscardsWire)

-- A measurement bound in the right branch, beside an unknown left branch, blocks inversion.
0 measurementBesideUnknownBranchHasNoInverse : {leftInput, leftOutput : Nat} ->
  (left : Circuit ctx leftInput leftOutput UnitType) ->
  inv (Parallel left (Bind (Measure {n = 1} 0) (SingleGate (X 0)))) = Nothing
measurementBesideUnknownBranchHasNoInverse left =
  discardingOrBindingPreventsInverse (Parallel left (Bind (Measure 0) (SingleGate (X 0)))) (InRightBranch BindsResult)

-- invertWithSupport checks support for inversion while this module type checks.

-- Accepts a gate sequence. Its inverse reverses the order and takes each gate's adjoint.
invertedGateSequence :
  invertWithSupport (Sequence {ctx = []} (SingleGate (S {n = 1} 0)) (SingleGate (T 0)))
    = Sequence (SingleGate (TDG 0)) (SingleGate (SDG 0))
invertedGateSequence = Refl

-- Accepts an empty allocation beside a return of an in-scope unit. Both invert to the empty circuit.
invertedEmptyAllocationBesideUnitReturn :
  invertWithSupport (Parallel {ctx = [UnitType]} (AllocateQubits {n = 1} []) (Return {n = 1} Here))
    = Parallel {n1 = 1} {m1 = 1} EmptyCircuit EmptyCircuit
invertedEmptyAllocationBesideUnitReturn = Refl

-- Rejects inverting a circuit that resets a wire.
failing "Can't find an implementation for SupportsInverse"
  invertedReset : Circuit [] 1 1 UnitType
  invertedReset = invertWithSupport (Sequence (SingleGate (H 0)) (Reset 0))

-- Rejects inverting a circuit that measures a wire and binds the outcome.
failing "Can't find an implementation for SupportsInverse"
  invertedMeasurement : Circuit [] 1 1 UnitType
  invertedMeasurement = invertWithSupport (Bind (Measure 0) (SingleGate (X 0)))

-- Rejects inverting a circuit that allocates a wire, even when it discards a wire again.
failing "Can't find an implementation for SupportsInverse"
  invertedAllocationAndDiscard : Circuit [] 0 0 UnitType
  invertedAllocationAndDiscard = invertWithSupport (Sequence (AllocateQubits [Zero]) (DiscardQubit 0))

-- Accepts gates around a circuit passed in as a parameter, given evidence that
-- the parameter can be inverted. Proof search combines it with the gates.
invertedAroundSupportedOracle : (oracle : Circuit [] 2 2 UnitType) -> (0 oracleSupported : SupportsInverse oracle) ->
  Circuit [] 2 2 UnitType
invertedAroundSupportedOracle oracle oracleSupported =
  invertWithSupport (Sequence (SingleGate (H 0)) (Sequence oracle (SingleGate (H 0))))

-- Rejects the same circuit without evidence that the parameter can be inverted.
failing "Can't find an implementation for SupportsInverse"
  invertedAroundUnknownOracle : (oracle : Circuit [] 2 2 UnitType) -> Circuit [] 2 2 UnitType
  invertedAroundUnknownOracle oracle =
    invertWithSupport (Sequence (SingleGate (H 0)) (Sequence oracle (SingleGate (H 0))))
