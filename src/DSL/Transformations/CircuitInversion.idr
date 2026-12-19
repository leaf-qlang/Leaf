module DSL.Transformations.CircuitInversion

import Data.Maybe
import Data.Nat
import Data.Vect
import DSL.Core
-- Proof search needs the constructors of SupportsInverse, and reducing a
-- gate inverse in a client module needs the definition of adjointUnitary.
import public DSL.Properties.CircuitInverse

%default total

||| Invert a unit-result circuit if it has one of the forms in SupportsInverse.
||| Use invertWithSupport when the caller can establish support at compile time.
public export
inv : Circuit ctx n m UnitTy -> Maybe (Circuit ctx m n UnitTy)
inv EmptyCircuit = Just EmptyCircuit
inv (SingleGate gate) = Just (SingleGate (adjointUnitary gate))
inv (Sequence first second) = do
  firstInverse <- inv first
  secondInverse <- inv second
  pure (Sequence secondInverse firstInverse)
inv (Parallel left right) = do
  leftInverse <- inv left
  rightInverse <- inv right
  pure (Parallel leftInverse rightInverse)

-- Empty allocations, discards and resets leave every wire unchanged.
inv {n} (Allocate []) = Just (emptyCircuitAtEqualWidths (plusZeroRightNeutral n))
inv (Allocate (_ :: _)) = Nothing
inv (Discard []) = Just EmptyCircuit
inv (Discard (_ :: _)) = Nothing
inv (Reset []) = Just EmptyCircuit
inv (Reset (_ :: _)) = Nothing

-- Even binding a gate's unit result is outside the supported fragment.
inv (Bind _ _) = Nothing
inv (Return _) = Just EmptyCircuit

-- A subroutine may measure or reset wires. Only gate calls support inversion.
inv (CallSubroutine _ _ _) = Nothing

-- Sequence and Parallel both combine two successful recursive inversions.
0 combinedInversesExist : (combine : a -> b -> c) -> (first : Maybe a) -> (second : Maybe b) ->
  IsJust first -> IsJust second -> IsJust (do x <- first; y <- second; pure (combine x y))
combinedInversesExist combine (Just _) (Just _) ItIsJust ItIsJust = ItIsJust

||| The evidence that lets invertWithSupport extract the result of inv.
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

||| Invert a circuit with compile-time evidence of support. Proof search
||| finds the evidence for concrete circuits. A caller can supply evidence
||| for a circuit passed as a parameter.
public export
invertWithSupport : (circuit : Circuit ctx n m UnitTy) ->
                    {auto 0 supported : SupportsInverse circuit} ->
                    Circuit ctx m n UnitTy
invertWithSupport circuit = fromJust (inv circuit) @{supportedCircuitHasInverse supported}
