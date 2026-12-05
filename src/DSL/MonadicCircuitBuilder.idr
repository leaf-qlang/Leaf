module DSL.MonadicCircuitBuilder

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
(>>) : {0 ctx : ClassicalContext} -> {0 l, m, n : Nat} -> {0 resultType : ClassicalType} -> Circuit angle ctx l m UnitType -> Circuit angle ctx m n resultType -> Circuit angle ctx l n resultType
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
        Circuit angle ctx n m boundType ->
        ({0 entry : ClassicalType} ->
          ({0 contextAtUse : ClassicalContext} ->
           {auto extension : ContextExtension (entry :: ctx) contextAtUse} ->
           Elem boundType contextAtUse) ->
          Circuit angle (entry :: ctx) m k resultType) ->
        Circuit angle ctx n k resultType
(>>=) circuit continuation =
  Bind circuit (continuation {entry = boundType} (innermostVariableInExtendedContext {ctx = ctx}))

--------------------------------------------------------------------------------
-- Gates and measurement as circuits
--------------------------------------------------------------------------------

public export
identity : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit angle ctx n n UnitType
identity q = SingleGate (Id q)

public export
x : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit angle ctx n n UnitType
x q = SingleGate (X q)

public export
y : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit angle ctx n n UnitType
y q = SingleGate (Y q)

public export
z : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit angle ctx n n UnitType
z q = SingleGate (Z q)

public export
h : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit angle ctx n n UnitType
h q = SingleGate (H q)

public export
s : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit angle ctx n n UnitType
s q = SingleGate (S q)

public export
t : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit angle ctx n n UnitType
t q = SingleGate (T q)

public export
sdg : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit angle ctx n n UnitType
sdg q = SingleGate (SDG q)

public export
tdg : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit angle ctx n n UnitType
tdg q = SingleGate (TDG q)

public export
sx : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit angle ctx n n UnitType
sx q = SingleGate (SX q)

public export
sxdg : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit angle ctx n n UnitType
sxdg q = SingleGate (SXDG q)

public export
rx : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> (q : Fin n) -> Circuit angle ctx n n UnitType
rx theta q = SingleGate (RX theta q)

public export
ry : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> (q : Fin n) -> Circuit angle ctx n n UnitType
ry theta q = SingleGate (RY theta q)

public export
rz : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> (q : Fin n) -> Circuit angle ctx n n UnitType
rz theta q = SingleGate (RZ theta q)

public export
u : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> angle -> angle -> (q : Fin n) -> Circuit angle ctx n n UnitType
u theta phi lambda q = SingleGate (U theta phi lambda q)

public export
u1 : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> (q : Fin n) -> Circuit angle ctx n n UnitType
u1 lambda q = SingleGate (U1 lambda q)

public export
u2 : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> angle -> (q : Fin n) -> Circuit angle ctx n n UnitType
u2 phi lambda q = SingleGate (U2 phi lambda q)

public export
u3 : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> angle -> angle -> (q : Fin n) -> Circuit angle ctx n n UnitType
u3 theta phi lambda q = SingleGate (U3 theta phi lambda q)

-- Global phase: it uses no wire, so it takes only the angle.
public export
gphase : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> Circuit angle ctx n n UnitType
gphase theta = SingleGate (GPHASE theta)

public export
p : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> (q : Fin n) -> Circuit angle ctx n n UnitType
p lambda q = SingleGate (P lambda q)

public export
measure : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit angle ctx n n BitType
measure q = Measure q

public export
measureRegister : {0 ctx : ClassicalContext} -> {0 n : Nat} -> {k : Nat} -> (wires : Vect k (Fin n)) -> {auto 0 distinct : AllDistinct wires} -> Circuit angle ctx n n (BitArrayType k)
measureRegister wires = MeasureArray wires

public export
reset : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit angle ctx n n UnitType
reset q = Reset q

-- Removes wire q, so the register has one wire fewer after this line.
public export
discard : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin (S n)) -> Circuit angle ctx (S n) n UnitType
discard q = DiscardQubit q

-- Appends one fresh qubit per initial state, in list order, so the register
-- has that many more wires after this line.
public export
allocate : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (states : List QState) -> Circuit angle ctx n (n + length states) UnitType
allocate states = AllocateQubits states

-- Runs two circuits side by side: the left one on the first wires of the
-- register, the right one on the remaining wires.
public export
parallel : {0 ctx : ClassicalContext} ->
           {leftInputWidth, leftOutputWidth : Nat} ->
           {0 rightInputWidth, rightOutputWidth : Nat} ->
           Circuit angle ctx leftInputWidth leftOutputWidth UnitType ->
           Circuit angle ctx rightInputWidth rightOutputWidth UnitType ->
           Circuit angle ctx (leftInputWidth + rightInputWidth) (leftOutputWidth + rightOutputWidth) UnitType
parallel left right = Parallel left right

public export
cx : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
cx c t = SingleGate (CX c t)

public export
cy : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
cy c t = SingleGate (CY c t)

public export
cz : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
cz c t = SingleGate (CZ c t)

public export
swap : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (a, b : Fin n) -> {auto 0 neq : Not (a = b)} -> Circuit angle ctx n n UnitType
swap a b = SingleGate (SWAP a b)

public export
ch : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
ch c t = SingleGate (CH c t)

public export
cs : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
cs c t = SingleGate (CS c t)

public export
csdg : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
csdg c t = SingleGate (CSDG c t)

public export
ct : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
ct c t = SingleGate (CT c t)

public export
ctdg : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
ctdg c t = SingleGate (CTDG c t)

public export
csx : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
csx c t = SingleGate (CSX c t)

public export
csxdg : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
csxdg c t = SingleGate (CSXDG c t)

public export
crx : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
crx theta c t = SingleGate (CRX theta c t)

public export
cry : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
cry theta c t = SingleGate (CRY theta c t)

public export
crz : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
crz theta c t = SingleGate (CRZ theta c t)

public export
cu1 : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
cu1 lambda c t = SingleGate (CU1 lambda c t)

public export
cu2 : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> angle -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
cu2 phi lambda c t = SingleGate (CU2 phi lambda c t)

public export
cu3 : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> angle -> angle -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
cu3 theta phi lambda c t = SingleGate (CU3 theta phi lambda c t)

public export
cu : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> angle -> angle -> angle -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
cu theta phi lambda gamma c t = SingleGate (CU theta phi lambda gamma c t)

public export
cp : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit angle ctx n n UnitType
cp lambda c t = SingleGate (CP lambda c t)

public export
rxx : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> (a, b : Fin n) -> {auto 0 neq : Not (a = b)} -> Circuit angle ctx n n UnitType
rxx theta a b = SingleGate (RXX theta a b)

public export
ryy : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> (a, b : Fin n) -> {auto 0 neq : Not (a = b)} -> Circuit angle ctx n n UnitType
ryy theta a b = SingleGate (RYY theta a b)

public export
rzz : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> (a, b : Fin n) -> {auto 0 neq : Not (a = b)} -> Circuit angle ctx n n UnitType
rzz theta a b = SingleGate (RZZ theta a b)

public export
rzx : {0 ctx : ClassicalContext} -> {0 n : Nat} -> angle -> (a, b : Fin n) -> {auto 0 neq : Not (a = b)} -> Circuit angle ctx n n UnitType
rzx theta a b = SingleGate (RZX theta a b)

public export
ccx : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c1, c2, t : Fin n)
        -> {auto 0 d12 : Not (c1 = c2)}
        -> {auto 0 d1t : Not (c1 = t)}
        -> {auto 0 d2t : Not (c2 = t)}
        -> Circuit angle ctx n n UnitType
ccx c1 c2 t = SingleGate (CCX c1 c2 t)

public export
cswap : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, a, b : Fin n)
        -> {auto 0 ab  : Not (a = b)}
        -> {auto 0 ca  : Not (c = a)}
        -> {auto 0 cb  : Not (c = b)}
        -> Circuit angle ctx n n UnitType
cswap c a b = SingleGate (CSWAP c a b)

public export
ctrl : {0 ctx : ClassicalContext} ->
       {0 n : Nat} ->
       {k : Nat} ->
       (cs : Vect k (Fin n)) ->           -- control wires
       (bs : Vect k QState) ->            -- required qubits states
       (inner : UnitaryGate angle n) ->         -- gate to be controlled
       {auto 0 hasControls : IsSucc k} ->
       {auto 0 distinct : AllDistinct cs} ->
       {auto 0 disjoint : Disjoint cs (snd (wiresUnitary inner))} ->
       Circuit angle ctx n n UnitType
ctrl cs bs inner {hasControls} {distinct} {disjoint} =
  SingleGate (Controlled cs bs inner {hasControls = hasControls} {distinct = distinct} {disjoint = disjoint})
