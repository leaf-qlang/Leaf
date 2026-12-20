module DSL.CircuitBuilder

import Data.Fin
import Data.Vect
import public DSL.Circuit
import DSL.Core
import DSL.Gates

%default total

--------------------------------------------------------------------------------
-- do-notation on Circuit
--------------------------------------------------------------------------------
-- A line without `<-` runs a circuit without a result and continues:
-- `(>>)` is Sequence. `outcome <- measure q` binds the outcome for the rest of
-- the block: `(>>=)` is Bind, so a block that binds is a General circuit.
-- `return outcome` makes a bound outcome the result of the block, and
-- `returnBits [b0, b1]` makes bound bits, together, the result of the block.
--
-- Gates, `return` and `returnBits` build circuits of either effect, so a block
-- of gates is a Unitary or a General circuit, whichever its type asks for.

public export
(>>) : {0 effect : CircuitEffect} ->
       {0 ctx : ClassicalContext} ->
       {0 l, m, n : Nat} ->
       {0 resultType : ClassicalType} ->
       Circuit effect ctx l m UnitTy ->
       Circuit effect ctx m n resultType ->
       Circuit effect ctx l n resultType
(>>) = Sequence

-- A bound variable resolves to its position wherever it is used: there it
-- takes the context at the point of use, and proof search finds the position
-- of the variable in that context.
public export
variablePositionFoundByProofSearch : {0 boundType : ClassicalType} ->
                                     {0 contextAtUse : ClassicalContext} ->
                                     {auto position : Elem boundType contextAtUse} ->
                                     Elem boundType contextAtUse
variablePositionFoundByProofSearch = position

-- The continuation works for a fresh, abstract context entry. Its handle is
-- the only link between this entry and the result type. Independent bindings
-- therefore have different entries even when both measurements produce bits.
-- An entry occurs once in any context, so proof search finds the one position
-- of the variable while Idris type checks.
--
-- A block that binds is a General circuit. The result takes the effect that
-- the type of the block asks for, and bindingIsGeneral requires it to be
-- General. If the result were always General, Idris would also try the >>= of
-- the Prelude in a Unitary block and report the failure of that one.
public export
(>>=) : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n, m, k : Nat} ->
        {boundType : ClassicalType} -> {0 resultType : ClassicalType} ->
        {auto 0 bindingIsGeneral : effect = General} ->
        Circuit General ctx n m boundType ->
        ({0 entry : ClassicalType} ->
          ({0 contextAtUse : ClassicalContext} ->
           {auto position : Elem entry contextAtUse} ->
           Elem boundType contextAtUse) ->
          Circuit General (entry :: ctx) m k resultType) ->
        Circuit effect ctx n k resultType
(>>=) {bindingIsGeneral = Refl} circuit continuation =
  Bind circuit (continuation {entry = boundType} variablePositionFoundByProofSearch)

--------------------------------------------------------------------------------
-- Gates and measurement as circuits
--------------------------------------------------------------------------------

-- A circuit with no gates; the register keeps its width.
public export
emptyCircuit : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> Circuit effect ctx n n UnitTy
emptyCircuit = EmptyCircuit

public export
identity : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit effect ctx n n UnitTy
identity q = SingleGate (ApplyGate Id [q])

public export
x : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit effect ctx n n UnitTy
x q = SingleGate (ApplyGate X [q])

public export
y : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit effect ctx n n UnitTy
y q = SingleGate (ApplyGate Y [q])

public export
z : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit effect ctx n n UnitTy
z q = SingleGate (ApplyGate Z [q])

public export
h : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit effect ctx n n UnitTy
h q = SingleGate (ApplyGate H [q])

public export
s : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit effect ctx n n UnitTy
s q = SingleGate (ApplyGate S [q])

public export
t : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit effect ctx n n UnitTy
t q = SingleGate (ApplyGate T [q])

public export
sdg : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit effect ctx n n UnitTy
sdg q = SingleGate (ApplyGate SDG [q])

public export
tdg : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit effect ctx n n UnitTy
tdg q = SingleGate (ApplyGate TDG [q])

public export
sx : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit effect ctx n n UnitTy
sx q = SingleGate (ApplyGate SX [q])

public export
sxdg : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit effect ctx n n UnitTy
sxdg q = SingleGate (ApplyGate SXDG [q])

public export
rx : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> (q : Fin n) -> Circuit effect ctx n n UnitTy
rx theta q = SingleGate (ApplyGate (RX theta) [q])

public export
ry : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> (q : Fin n) -> Circuit effect ctx n n UnitTy
ry theta q = SingleGate (ApplyGate (RY theta) [q])

public export
rz : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> (q : Fin n) -> Circuit effect ctx n n UnitTy
rz theta q = SingleGate (ApplyGate (RZ theta) [q])

public export
u : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {thetaBitWidth, phiBitWidth, lambdaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> AngleExpr ctx phiBitWidth -> AngleExpr ctx lambdaBitWidth -> (q : Fin n) -> Circuit effect ctx n n UnitTy
u theta phi lambda q = SingleGate (ApplyGate (U theta phi lambda) [q])

public export
u1 : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {lambdaBitWidth : Nat} -> AngleExpr ctx lambdaBitWidth -> (q : Fin n) -> Circuit effect ctx n n UnitTy
u1 lambda q = SingleGate (ApplyGate (U1 lambda) [q])

public export
u2 : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {phiBitWidth, lambdaBitWidth : Nat} -> AngleExpr ctx phiBitWidth -> AngleExpr ctx lambdaBitWidth -> (q : Fin n) -> Circuit effect ctx n n UnitTy
u2 phi lambda q = SingleGate (ApplyGate (U2 phi lambda) [q])

public export
u3 : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {thetaBitWidth, phiBitWidth, lambdaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> AngleExpr ctx phiBitWidth -> AngleExpr ctx lambdaBitWidth -> (q : Fin n) -> Circuit effect ctx n n UnitTy
u3 theta phi lambda q = SingleGate (ApplyGate (U3 theta phi lambda) [q])

-- Global phase: it uses no wire, so it takes only the angle.
public export
gphase : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> Circuit effect ctx n n UnitTy
gphase theta = SingleGate (ApplyGate (GPHASE theta) [])

public export
p : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {lambdaBitWidth : Nat} -> AngleExpr ctx lambdaBitWidth -> (q : Fin n) -> Circuit effect ctx n n UnitTy
p lambda q = SingleGate (ApplyGate (P lambda) [q])

public export
measure : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) -> Circuit General ctx n n BitTy
measure q = Measure q

public export
measureMany : {0 ctx : ClassicalContext} -> {0 n : Nat} -> {k : Nat} -> (wires : Vect k (Fin n)) -> {auto 0 distinct : AllDistinct wires} -> Circuit General ctx n n (BitsTy k)
measureMany wires = MeasureMany wires

-- Returns a bound variable as the result of the block.
public export
return : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {0 t : ClassicalType} -> (variable : Elem t ctx) -> Circuit effect ctx n n t
return variable = Return variable

-- Returns bound bits together, in the order listed, as the result of the block.
public export
returnBits : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {k : Nat} -> (bitVariables : Vect k (Elem BitTy ctx)) -> Circuit effect ctx n n (BitsTy k)
returnBits bitVariables = ReturnBits bitVariables

-- Resets distinct wires, listed in any order, to |0>.
public export
reset : {0 ctx : ClassicalContext} -> {0 n, k : Nat} -> (wires : Vect k (Fin n)) -> {auto 0 distinct : AllDistinct wires} -> Circuit General ctx n n UnitTy
reset wires = Reset wires

-- Removes distinct wires, listed in any order, so the register has that many
-- wires fewer after this line. The remaining wires keep their order.
public export
discard : {0 ctx : ClassicalContext} -> {0 n, k : Nat} -> (wires : Vect k (Fin (k + n))) -> {auto 0 distinct : AllDistinct wires} -> Circuit General ctx (k + n) n UnitTy
discard wires = Discard wires

-- Appends one fresh qubit per initial state, in list order, so the register
-- has that many more wires after this line.
public export
allocate : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (states : List QState) -> Circuit General ctx n (n + length states) UnitTy
allocate states = Allocate states

-- Runs two circuits side by side: the left one on the first wires of the
-- register, the right one on the remaining wires.
public export
parallel : {0 effect : CircuitEffect} ->
           {0 ctx : ClassicalContext} ->
           {leftInputWidth, leftOutputWidth : Nat} ->
           {0 rightInputWidth, rightOutputWidth : Nat} ->
           Circuit effect ctx leftInputWidth leftOutputWidth UnitTy ->
           Circuit effect ctx rightInputWidth rightOutputWidth UnitTy ->
           Circuit effect ctx (leftInputWidth + rightInputWidth) (leftOutputWidth + rightOutputWidth) UnitTy
parallel left right = Parallel left right

public export
cx : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
cx c t = SingleGate (ApplyGate CX [c, t])

public export
cy : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
cy c t = SingleGate (ApplyGate CY [c, t])

public export
cz : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
cz c t = SingleGate (ApplyGate CZ [c, t])

public export
swap : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (a, b : Fin n) -> {auto 0 neq : Not (a = b)} -> Circuit effect ctx n n UnitTy
swap a b = SingleGate (ApplyGate SWAP [a, b])

public export
ch : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
ch c t = SingleGate (ApplyGate CH [c, t])

public export
cs : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
cs c t = SingleGate (ApplyGate CS [c, t])

public export
csdg : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
csdg c t = SingleGate (ApplyGate CSDG [c, t])

public export
ct : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
ct c t = SingleGate (ApplyGate CT [c, t])

public export
ctdg : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
ctdg c t = SingleGate (ApplyGate CTDG [c, t])

public export
csx : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
csx c t = SingleGate (ApplyGate CSX [c, t])

public export
csxdg : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
csxdg c t = SingleGate (ApplyGate CSXDG [c, t])

public export
crx : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
crx theta c t = SingleGate (ApplyGate (CRX theta) [c, t])

public export
cry : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
cry theta c t = SingleGate (ApplyGate (CRY theta) [c, t])

public export
crz : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
crz theta c t = SingleGate (ApplyGate (CRZ theta) [c, t])

public export
cu1 : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {lambdaBitWidth : Nat} -> AngleExpr ctx lambdaBitWidth -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
cu1 lambda c t = SingleGate (ApplyGate (CU1 lambda) [c, t])

public export
cu2 : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {phiBitWidth, lambdaBitWidth : Nat} -> AngleExpr ctx phiBitWidth -> AngleExpr ctx lambdaBitWidth -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
cu2 phi lambda c t = SingleGate (ApplyGate (CU2 phi lambda) [c, t])

public export
cu3 : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {thetaBitWidth, phiBitWidth, lambdaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> AngleExpr ctx phiBitWidth -> AngleExpr ctx lambdaBitWidth -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
cu3 theta phi lambda c t = SingleGate (ApplyGate (CU3 theta phi lambda) [c, t])

public export
cu : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {thetaBitWidth, phiBitWidth, lambdaBitWidth, gammaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> AngleExpr ctx phiBitWidth -> AngleExpr ctx lambdaBitWidth -> AngleExpr ctx gammaBitWidth -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
cu theta phi lambda gamma c t = SingleGate (ApplyGate (CU theta phi lambda gamma) [c, t])

public export
cp : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {lambdaBitWidth : Nat} -> AngleExpr ctx lambdaBitWidth -> (c, t : Fin n) -> {auto 0 neq : Not (c = t)} -> Circuit effect ctx n n UnitTy
cp lambda c t = SingleGate (ApplyGate (CP lambda) [c, t])

public export
rxx : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> (a, b : Fin n) -> {auto 0 neq : Not (a = b)} -> Circuit effect ctx n n UnitTy
rxx theta a b = SingleGate (ApplyGate (RXX theta) [a, b])

public export
ryy : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> (a, b : Fin n) -> {auto 0 neq : Not (a = b)} -> Circuit effect ctx n n UnitTy
ryy theta a b = SingleGate (ApplyGate (RYY theta) [a, b])

public export
rzz : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> (a, b : Fin n) -> {auto 0 neq : Not (a = b)} -> Circuit effect ctx n n UnitTy
rzz theta a b = SingleGate (ApplyGate (RZZ theta) [a, b])

public export
rzx : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> (a, b : Fin n) -> {auto 0 neq : Not (a = b)} -> Circuit effect ctx n n UnitTy
rzx theta a b = SingleGate (ApplyGate (RZX theta) [a, b])

public export
ccx : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c1, c2, t : Fin n)
        -> {auto 0 d12 : Not (c1 = c2)}
        -> {auto 0 d1t : Not (c1 = t)}
        -> {auto 0 d2t : Not (c2 = t)}
        -> Circuit effect ctx n n UnitTy
ccx c1 c2 t = SingleGate (ApplyGate CCX [c1, c2, t])

public export
cswap : {0 effect : CircuitEffect} -> {0 ctx : ClassicalContext} -> {0 n : Nat} -> (c, a, b : Fin n)
        -> {auto 0 ab  : Not (a = b)}
        -> {auto 0 ca  : Not (c = a)}
        -> {auto 0 cb  : Not (c = b)}
        -> Circuit effect ctx n n UnitTy
cswap c a b = SingleGate (ApplyGate CSWAP [c, a, b])

public export
ctrl : {0 effect : CircuitEffect} ->
       {0 ctx : ClassicalContext} ->
       {0 n : Nat} ->
       {k, arity : Nat} ->
       (controls : Vect k (Fin n)) ->         -- control wires
       (controlStates : Vect k QState) ->     -- the state of each control wire
       (kind : GateKind ctx arity) ->         -- gate to be controlled
       (targets : Vect arity (Fin n)) ->      -- wires of the gate to be controlled
       {auto 0 hasControls : IsSucc k} ->
       {auto 0 distinct : AllDistinct (controls ++ targets)} ->
       Circuit effect ctx n n UnitTy
ctrl controls controlStates kind targets {hasControls} {distinct} =
  SingleGate (ApplyGate (Controlled controlStates kind {hasControls = hasControls}) (controls ++ targets) {distinct = distinct})
