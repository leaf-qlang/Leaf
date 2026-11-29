module DSL.Examples.Deutsch2

import Data.Fin

import DSL.CircuitMonadicStyle
import DSL.Core

%default total

public export
constantOracle : Circuit [] 2 2 UnitType
constantOracle = EmptyCircuit

public export
balancedOracle : Circuit [] 2 2 UnitType
balancedOracle = do
  cnot 0 1

public export
deutsch : Circuit [] 2 2 UnitType -> Circuit [] 0 2 BitType
deutsch oracle = do
  AllocateQubits [Zero, One]
  hadamard 0
  hadamard 1
  oracle
  hadamard 0
  outcome <- measure 0
  Return outcome

||| The measurement of wire 0 is deterministically 0.
public export
constantExample : Circuit [] 0 2 BitType
constantExample = deutsch constantOracle

||| The measurement of wire 0 is deterministically 1.
public export
balancedExample : Circuit [] 0 2 BitType
balancedExample = deutsch balancedOracle
