module DSL.Examples.Deutsch

import Data.Fin

import DSL.Core
import DSL.MonadicCircuitBuilder

%default total

public export
constantOracle : Circuit angle [] 2 2 UnitType
constantOracle = EmptyCircuit

public export
balancedOracle : Circuit angle [] 2 2 UnitType
balancedOracle = do
  cx 0 1

public export
deutsch : Circuit angle [] 2 2 UnitType -> Circuit angle [] 0 2 BitType
deutsch oracle = do
  allocate [Zero, One]
  h 0
  h 1
  oracle
  h 0
  outcome <- measure 0
  Return outcome

||| The measurement of wire 0 is deterministically 0.
public export
constantExample : Circuit angle [] 0 2 BitType
constantExample = deutsch constantOracle

||| The measurement of wire 0 is deterministically 1.
public export
balancedExample : Circuit angle [] 0 2 BitType
balancedExample = deutsch balancedOracle
