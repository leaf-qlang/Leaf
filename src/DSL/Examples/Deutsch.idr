module DSL.Examples.Deutsch

import Data.Fin

import DSL.Core
import DSL.CircuitBuilder

%default total

public export
constantOracle : Circuit effect [] 2 2 UnitTy
constantOracle = emptyCircuit

public export
balancedOracle : Circuit effect [] 2 2 UnitTy
balancedOracle = do
  cx 0 1

||| The oracle only applies gates: its effect is left open, so it is a part of
||| this General circuit as it is.
export
deutsch : ({0 effect : CircuitEffect} -> Circuit effect [] 2 2 UnitTy) -> Circuit General [] 0 2 BitTy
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
constantExample : Circuit General [] 0 2 BitTy
constantExample = deutsch constantOracle

||| The measurement of wire 0 is deterministically 1.
export
balancedExample : Circuit General [] 0 2 BitTy
balancedExample = deutsch balancedOracle
