module DSL.Helper

-- Shared fixtures for the compile-time tests in test/DSL. Nothing here
-- is run; a broken fixture stops the test package from compiling.

import Data.Fin
import DSL.Circuit
import DSL.Core
import DSL.Gates

%default total

-- Export fixture definitions so proof search can reduce their wire lists.
-- Keep them outside failing blocks so an invalid fixture cannot satisfy a
-- rejection test intended to check an outer construction.
public export
singleWireGate : {0 ctx : ClassicalContext} -> UnitaryGate ctx 1
singleWireGate = X 0

public export
innerCnot : {0 ctx : ClassicalContext} -> UnitaryGate ctx 2
innerCnot = CX 0 1

public export
oneWireCircuit : Circuit [] 1 1 UnitTy
oneWireCircuit = SingleGate singleWireGate

public export
twoWireCircuit : Circuit [] 2 2 UnitTy
twoWireCircuit = SingleGate innerCnot

public export
initializeOneWire : Circuit [] 1 2 UnitTy
initializeOneWire = Allocate [Zero]
