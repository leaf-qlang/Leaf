module DSL.Helper

-- Shared fixtures for the compile-time tests in test/DSL. Nothing here
-- is run; a broken fixture stops the test package from compiling.

import Data.Fin
import Data.Vect
import DSL.Circuit
import DSL.Core
import DSL.Gates

%default total

-- Export fixture definitions so that the test modules can use them.
-- Keep them outside failing blocks so an invalid fixture cannot satisfy a
-- rejection test intended to check an outer construction.
export
singleWireGate : {0 ctx : ClassicalContext} -> UnitaryGate ctx 1
singleWireGate = ApplyGate X [0]

export
innerCnot : {0 ctx : ClassicalContext} -> UnitaryGate ctx 2
innerCnot = ApplyGate CX [0, 1]

export
oneWireCircuit : Circuit General [] 1 1 UnitTy
oneWireCircuit = SingleGate singleWireGate

export
twoWireCircuit : Circuit General [] 2 2 UnitTy
twoWireCircuit = SingleGate innerCnot

export
allocateOneWire : Circuit General [] 1 2 UnitTy
allocateOneWire = Allocate [Zero]
