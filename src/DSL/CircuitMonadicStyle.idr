module DSL.CircuitMonadicStyle

import Data.Fin
import Data.Vect
import public DSL.Circuit
import public DSL.Control
import DSL.Core
import DSL.Gates

%default total

--------------------------------------------------------------------------------
-- do-notation on Circuit
--------------------------------------------------------------------------------
-- A line without `<-` runs a circuit without a result and continues:
-- `(>>)` is Sequence. `outcome <- measure q` binds the outcome for the rest of
-- the block: `(>>=)` is Bind. `Return outcome` makes a bound outcome the
-- result of the block.

public export
(>>) : {0 ctx : ClassicalContext} -> {0 l, m, n : Nat} -> {0 resultType : ClassicalType} -> Circuit ctx l m UnitType -> Circuit ctx m n resultType -> Circuit ctx l n resultType
(>>) = Sequence

-- A bound variable resolves to its position wherever it is used: there it
-- takes the context at the point of use and a proof, found automatically, that
-- this context extends the one in which the variable was bound.
public export
innermostVariableInExtendedContext : {0 boundType : ClassicalType} -> {0 ctx : ClassicalContext} -> {0 contextAtUse : ClassicalContext} -> {auto extension : ContextExtension (boundType :: ctx) contextAtUse} -> Elem boundType contextAtUse
innermostVariableInExtendedContext = variableInExtendedContext extension Here

-- The continuation works for a fresh, abstract context entry. Its handle is
-- the only link between this entry and the result type. Independent bindings
-- therefore have different entries even when both measurements produce bits.
public export
(>>=) : {0 ctx : ClassicalContext} -> {0 n, m, k : Nat} ->
        {boundType : ClassicalType} -> {0 resultType : ClassicalType} ->
        Circuit ctx n m boundType ->
        ({0 entry : ClassicalType} ->
          ({0 contextAtUse : ClassicalContext} ->
           {auto extension : ContextExtension (entry :: ctx) contextAtUse} ->
           Elem boundType contextAtUse) ->
          Circuit (entry :: ctx) m k resultType) ->
        Circuit ctx n k resultType
(>>=) circuit continuation =
  Bind circuit (continuation {entry = boundType} (innermostVariableInExtendedContext {ctx = ctx}))

--------------------------------------------------------------------------------
-- Gates and measurement as circuits
--------------------------------------------------------------------------------

public export
identity : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit ctx n n UnitType
identity q = SingleGate (Id q)

public export
x : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit ctx n n UnitType
x q = SingleGate (X q)

public export
y : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit ctx n n UnitType
y q = SingleGate (Y q)

public export
z : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit ctx n n UnitType
z q = SingleGate (Z q)

public export
hadamard : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit ctx n n UnitType
hadamard q = SingleGate (H q)

public export
s : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit ctx n n UnitType
s q = SingleGate (S q)

public export
t : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit ctx n n UnitType
t q = SingleGate (T q)

public export
sDag : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit ctx n n UnitType
sDag q = SingleGate (SDG q)

public export
tDag : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit ctx n n UnitType
tDag q = SingleGate (TDG q)

public export
sx : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit ctx n n UnitType
sx q = SingleGate (SX q)

public export
sxDag : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit ctx n n UnitType
sxDag q = SingleGate (SXDG q)

public export
rx : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> (q : Fin n) -> Circuit ctx n n UnitType
rx angle q = SingleGate (RX angle q)

public export
ry : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> (q : Fin n) -> Circuit ctx n n UnitType
ry angle q = SingleGate (RY angle q)

public export
rz : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> (q : Fin n) -> Circuit ctx n n UnitType
rz angle q = SingleGate (RZ angle q)

public export
u : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> Radians -> Radians -> (q : Fin n) -> Circuit ctx n n UnitType
u theta phi lambda q = SingleGate (U theta phi lambda q)

public export
u1 : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> (q : Fin n) -> Circuit ctx n n UnitType
u1 lambda q = SingleGate (U1 lambda q)

public export
u2 : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> Radians -> (q : Fin n) -> Circuit ctx n n UnitType
u2 phi lambda q = SingleGate (U2 phi lambda q)

public export
u3 : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> Radians -> Radians -> (q : Fin n) -> Circuit ctx n n UnitType
u3 theta phi lambda q = SingleGate (U3 theta phi lambda q)

public export
measure : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit ctx n n BitType
measure q = Measure q

public export
measureArray : {0 ctx : ClassicalContext} -> {0 n : Nat} -> {k : Nat} -> (wires : Vect k (Fin n)) -> {auto 0 distinct : AllDistinct wires} -> Circuit ctx n n (BitArrayType k)
measureArray wires = MeasureArray wires

public export
reset : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit ctx n n UnitType
reset q = Reset q

-- Removes wire q, so the register has one wire fewer after this line.
public export
discard : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin (S n)) -> Circuit ctx (S n) n UnitType
discard q = DiscardQubit q

-- Appends one fresh qubit per initial state, in list order, so the register
-- has that many more wires after this line.
public export
allocate : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (states : List QState) -> Circuit ctx n (n + length states) UnitType
allocate states = AllocateQubits states

-- Runs two circuits side by side: the left one on the first wires of the
-- register, the right one on the remaining wires.
public export
parallel : {0 ctx : ClassicalContext} ->
           {leftInputWidth, leftOutputWidth : Nat} ->
           {0 rightInputWidth, rightOutputWidth : Nat} ->
           Circuit ctx leftInputWidth leftOutputWidth UnitType ->
           Circuit ctx rightInputWidth rightOutputWidth UnitType ->
           Circuit ctx (leftInputWidth + rightInputWidth) (leftOutputWidth + rightOutputWidth) UnitType
parallel left right = Parallel left right

public export
cnot : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit ctx n n UnitType
cnot c t = SingleGate (CX c t)

public export
ctrlY : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit ctx n n UnitType
ctrlY c t = SingleGate (CY c t)

public export
ctrlZ : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit ctx n n UnitType
ctrlZ c t = SingleGate (CZ c t)

public export
swap : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (a, b : Fin n) -> {auto 0 neq : Not (a = b)} -> Circuit ctx n n UnitType
swap a b = SingleGate (SWAP a b)

public export
ctrlH : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit ctx n n UnitType
ctrlH c t = SingleGate (CH c t)

public export
ctrlS : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit ctx n n UnitType
ctrlS c t = SingleGate (CS c t)

public export
ctrlSDag : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit ctx n n UnitType
ctrlSDag c t = SingleGate (CSDG c t)

public export
ctrlT : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit ctx n n UnitType
ctrlT c t = SingleGate (CT c t)

public export
ctrlTDag : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit ctx n n UnitType
ctrlTDag c t = SingleGate (CTDG c t)

public export
ctrlSX : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit ctx n n UnitType
ctrlSX c t = SingleGate (CSX c t)

public export
ctrlSXDag : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit ctx n n UnitType
ctrlSXDag c t = SingleGate (CSXDG c t)

public export
ctrlRx : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit ctx n n UnitType
ctrlRx angle c t = SingleGate (CRX angle c t)

public export
ctrlRy : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit ctx n n UnitType
ctrlRy angle c t = SingleGate (CRY angle c t)

public export
ctrlRz : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit ctx n n UnitType
ctrlRz angle c t = SingleGate (CRZ angle c t)

public export
ctrlU1 : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit ctx n n UnitType
ctrlU1 lambda c t = SingleGate (CU1 lambda c t)

public export
ctrlU2 : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> Radians -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit ctx n n UnitType
ctrlU2 phi lambda c t = SingleGate (CU2 phi lambda c t)

public export
ctrlU3 : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> Radians -> Radians -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit ctx n n UnitType
ctrlU3 theta phi lambda c t = SingleGate (CU3 theta phi lambda c t)

public export
rxx : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> (a, b : Fin n) -> {auto 0 neq : Not (a = b)} -> Circuit ctx n n UnitType
rxx angle a b = SingleGate (RXX angle a b)

public export
ryy : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> (a, b : Fin n) -> {auto 0 neq : Not (a = b)} -> Circuit ctx n n UnitType
ryy angle a b = SingleGate (RYY angle a b)

public export
rzz : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> (a, b : Fin n) -> {auto 0 neq : Not (a = b)} -> Circuit ctx n n UnitType
rzz angle a b = SingleGate (RZZ angle a b)

public export
rzx : {0 ctx : ClassicalContext} -> {0 n : Nat} -> Radians -> (a, b : Fin n) -> {auto 0 neq : Not (a = b)} -> Circuit ctx n n UnitType
rzx angle a b = SingleGate (RZX angle a b)

public export
toffoli : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c1, c2, t : Fin n)
        -> {auto 0 d12 : Not (c1 = c2)}
        -> {auto 0 d1t : Not (c1 = t)}
        -> {auto 0 d2t : Not (c2 = t)}
        -> Circuit ctx n n UnitType
toffoli c1 c2 t = SingleGate (CCX c1 c2 t)

public export
fredkin : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, a, b : Fin n)
        -> {auto 0 ab  : Not (a = b)}
        -> {auto 0 ca  : Not (c = a)}
        -> {auto 0 cb  : Not (c = b)}
        -> Circuit ctx n n UnitType
fredkin c a b = SingleGate (CSWAP c a b)

public export
ctrl : {0 ctx : ClassicalContext} ->
       {0 n : Nat} ->
       {k : Nat} ->
       (cs : Vect k (Fin n)) ->           -- control wires
       (bs : Vect k QState) ->            -- required qubits states
       (inner : UnitaryGate n) ->         -- gate to be controlled
       {auto 0 hasControls : IsSucc k} ->
       {auto 0 distinct : AllDistinct cs} ->
       {auto 0 disjoint : Disjoint cs (snd (wiresUnitary inner))} ->
       Circuit ctx n n UnitType
ctrl cs bs inner {hasControls} {distinct} {disjoint} =
  SingleGate (Controlled cs bs inner {hasControls = hasControls} {distinct = distinct} {disjoint = disjoint})
