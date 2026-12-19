module DSL.Examples.Deutsch

import Data.Fin

import DSL.Core
import DSL.CircuitBuilder

%default total

-- Proof search for SupportsInverse unfolds each oracle to its circuit.
public export
constantOracle : Circuit [] 2 2 UnitTy
constantOracle = emptyCircuit

public export
balancedOracle : Circuit [] 2 2 UnitTy
balancedOracle = do
  cx 0 1

export
deutsch : Circuit [] 2 2 UnitTy -> Circuit [] 0 2 BitTy
deutsch oracle = do
  allocate [Zero, One]
  h 0
  h 1
  oracle
  h 0
  outcome <- measure 0
  return outcome

||| The measurement of wire 0 is deterministically 0.
export
constantExample : Circuit [] 0 2 BitTy
constantExample = deutsch constantOracle

||| The measurement of wire 0 is deterministically 1.
export
balancedExample : Circuit [] 0 2 BitTy
balancedExample = deutsch balancedOracle
