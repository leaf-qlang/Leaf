module DSL.Helper

-- Shared proofs and fixtures for the compile-time tests in test/DSL. Nothing here
-- is run; a broken fixture stops the test package from compiling.

import Data.Fin
import Data.Vect
import DSL.Circuit
import DSL.Core
import DSL.Gates

%default total

-- Explicit proofs isolate the invalid obligation in pairwise rejection tests.
-- Automatic construction uses the production hint in DSL.Control.
public export
zeroNotSuccessor : {n : Nat} -> {q : Fin n} -> Not (FZ = FS q)
zeroNotSuccessor Refl impossible

public export
successorNotZero : {n : Nat} -> {q : Fin n} -> Not (FS q = FZ)
successorNotZero Refl impossible

-- Export fixture definitions so proof search can reduce their wire lists.
-- Keep them outside failing blocks so an invalid fixture cannot satisfy a
-- rejection test intended to check an outer construction.
public export
testAngle : Angle32
testAngle = MkAngle32 1

public export
singleWireGate : UnitaryGate Angle32 1
singleWireGate = X 0

public export
innerControlledRotation : UnitaryGate Angle32 3
innerControlledRotation = Controlled [1] [One] (RZ testAngle 2)

public export
innerCnot : UnitaryGate Angle32 2
innerCnot = CX 0 1

public export
innerSwap : UnitaryGate Angle32 2
innerSwap = SWAP 0 1

public export
innerToffoli : UnitaryGate Angle32 3
innerToffoli = CCX 0 1 2

public export
innerFredkin : UnitaryGate Angle32 3
innerFredkin = CSWAP 0 1 2

public export
oneWireCircuit : Circuit Angle32 [] 1 1 UnitType
oneWireCircuit = SingleGate singleWireGate

public export
twoWireCircuit : Circuit Angle32 [] 2 2 UnitType
twoWireCircuit = SingleGate innerCnot

public export
initializeOneWire : Circuit Angle32 [] 1 2 UnitType
initializeOneWire = AllocateQubits [Zero]
