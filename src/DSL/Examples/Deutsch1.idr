module DSL.Examples.Deutsch1

import Data.Fin

import DSL.Circuit
import DSL.Core
import DSL.CircuitFunctionalStyle

%default total

public export
constantOracle : Circuit [] 2 2 UnitType
constantOracle = EmptyCircuit

public export
balancedOracle : Circuit [] 2 2 UnitType
balancedOracle = cnot 0 1 EmptyCircuit

||| Wire 0 is the query qubit and wire 1 is the target qubit of the oracle.
public export
deutsch : Circuit [] 2 2 UnitType -> Circuit [] 0 2 BitType
deutsch oracle =
  let allocated = allocate [Zero, One] EmptyCircuit
      queryInPlusState = hadamard 0 allocated
      targetInMinusState = hadamard 1 queryInPlusState
      oracleApplied = Sequence targetInMinusState oracle
      queryInterfered = hadamard 0 oracleApplied
      queryMeasured = measure 0 queryInterfered
  in queryMeasured

||| The measurement of wire 0 is deterministically 0.
public export
constantExample : Circuit [] 0 2 BitType
constantExample = deutsch constantOracle

||| The measurement of wire 0 is deterministically 1.
public export
balancedExample : Circuit [] 0 2 BitType
balancedExample = deutsch balancedOracle
