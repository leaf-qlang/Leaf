module DSL.Circuit

import Data.Fin
import Data.Vect
import public Data.List.Quantifiers

import public DSL.AngleExpression
-- Clients need DSL.Wires so that proof search can show that the wires of a
-- gate or a call are distinct.
import public DSL.Wires
import DSL.Core
import DSL.Gates

%default total

||| A subroutine accepts expressions for angle parameters and variables
||| for the remaining parameters.
public export
ClassicalArgument : ClassicalContext -> ClassicalType -> Type
ClassicalArgument ctx (AngleTy bitWidth) = AngleExpr ctx bitWidth
ClassicalArgument ctx t                  = Elem t ctx

||| What a circuit may do. A Unitary circuit only applies gates, calls Unitary
||| subroutines and returns variables in scope, so it always has an inverse. A
||| General circuit may also allocate, discard, reset and measure wires, bind
||| results and call General subroutines. The constructors that a Unitary
||| circuit uses build circuits of either effect, so a circuit that only applies
||| gates can leave its effect open, as in `Circuit effect ctx n m t`. It is
||| then a Unitary circuit where it is inverted and a General circuit where it
||| is a part of one.
public export
data CircuitEffect = Unitary | General

public export
data Circuit : (effect : CircuitEffect) -> (ctx : ClassicalContext) -> (n, m : Nat) -> (t : ClassicalType) -> Type

||| True if the circuit neither allocates nor discards a wire, including inside
||| Sequence, Parallel and Bind. A call is not looked into: the body of the
||| called subroutine was checked when its definition was made.
public export
neitherAllocatesNorDiscardsWires : Circuit effect ctx n m t -> Bool

||| Evidence that neitherAllocatesNorDiscardsWires holds for the circuit. A
||| failed search for it names the rule and shows the circuit.
public export
data NoAllocateOrDiscard : Circuit effect ctx n m t -> Type

||| A named circuit that a call runs on the caller's wires. Its body neither
||| allocates nor discards wires: OpenQASM declares qubits only at global
||| scope, so only circuits outside subroutines allocate them, and a subroutine
||| that needs scratch wires takes them as extra wire parameters. Every other
||| constructor keeps each wire in its slot, so a call leaves the caller's wires
||| where they were. A Unitary subroutine only applies gates and calls Unitary
||| subroutines, so its call has an inverse.
public export
record SubroutineDefinition (effect : CircuitEffect) (params : ClassicalContext) (k : Nat) (t : ClassicalType) where
  constructor MkSubroutineDefinition
  name : String
  body : Circuit effect params k k t
  {auto 0 noAllocateOrDiscard : NoAllocateOrDiscard body}

-- Quantum circuits with n inputs and m outputs
data Circuit where

  -- Empty circuit: n wires and no gates
  EmptyCircuit : {0 effect : CircuitEffect} ->
                 {0 ctx : ClassicalContext} ->
                 {0 n : Nat} ->
                 Circuit effect ctx n n UnitTy

  -- A single unitary gate
  SingleGate : {0 effect : CircuitEffect} ->
               {0 ctx : ClassicalContext} ->
               {0 n : Nat} ->
               UnitaryGate ctx n ->
               Circuit effect ctx n n UnitTy

  -- Sequential composition
  Sequence : {0 effect : CircuitEffect} ->
             {0 ctx : ClassicalContext} ->
             {0 l, m, n : Nat} ->
             {0 t : ClassicalType} ->
             Circuit effect ctx l m UnitTy ->
             Circuit effect ctx m n t ->
             Circuit effect ctx l n t

  -- The left branch occupies the first n1 input slots and the first m1 output
  -- slots. Both offsets are kept at run time.
  Parallel : {0 effect : CircuitEffect} ->
             {0 ctx : ClassicalContext} ->
             {n1, m1 : Nat} ->
             {0 n2, m2 : Nat} ->
             Circuit effect ctx n1 m1 UnitTy ->
             Circuit effect ctx n2 m2 UnitTy ->
             Circuit effect ctx (n1 + n2) (m1 + m2) UnitTy

  -- Appends one fresh qubit per initial state, in list order.
  Allocate : {0 ctx : ClassicalContext} ->
             {0 n : Nat} ->
             (states : List QState) ->
             Circuit General ctx n (n + length states) UnitTy

  -- Drops the slots of distinct wires, listed in any order, preserving the order
  -- of the surviving wires. Discarding one wire q is Discard [q], of type
  -- Circuit General ctx (S n) n UnitTy.
  Discard : {0 ctx : ClassicalContext} ->
            {0 n, k : Nat} ->
            (wires : Vect k (Fin (k + n))) ->
            {auto 0 distinct : AllDistinct wires} ->
            Circuit General ctx (k + n) n UnitTy

  -- Resets distinct wires, listed in any order, to |0>.
  Reset : {0 ctx : ClassicalContext} ->
          {0 n, k : Nat} ->
          (wires : Vect k (Fin n)) ->
          {auto 0 distinct : AllDistinct wires} ->
          Circuit General ctx n n UnitTy

  -- Measures one wire; the outcome is the circuit's result.
  Measure : {0 ctx : ClassicalContext} ->
            {0 n : Nat} ->
            (q : Fin n) ->
            Circuit General ctx n n BitTy

  -- Measures distinct wires together; the outcomes, in the order the wires are
  -- listed, form an array of bits.
  MeasureMany : {0 ctx : ClassicalContext} ->
                {0 n : Nat} ->
                {k : Nat} ->
                (wires : Vect k (Fin n)) ->
                {auto 0 distinct : AllDistinct wires} ->
                Circuit General ctx n n (BitsTy k)

  -- The result of the first circuit is the innermost variable of the second.
  Bind : {0 ctx : ClassicalContext} ->
         {0 n, m, k : Nat} ->
         {s : ClassicalType} ->
         {0 t : ClassicalType} ->
         Circuit General ctx n m s -> Circuit General (s :: ctx) m k t -> Circuit General ctx n k t

  -- Returns a classical variable in scope as the circuit's result.
  Return : {0 effect : CircuitEffect} ->
           {0 ctx : ClassicalContext} ->
           {0 n : Nat} ->
           {0 t : ClassicalType} ->
           Elem t ctx ->
           Circuit effect ctx n n t

  -- Returns bit variables in scope together, in the order listed, as one BitsTy k result.
  ReturnBits : {0 effect : CircuitEffect} ->
               {0 ctx : ClassicalContext} ->
               {0 n : Nat} ->
               {k : Nat} ->
               Vect k (Elem BitTy ctx) ->
               Circuit effect ctx n n (BitsTy k)

  -- A call of a General subroutine. The definition guarantees that every
  -- operand retains its caller slot.
  CallSubroutine : {0 ctx : ClassicalContext} ->
                   {0 n : Nat} ->
                   {k : Nat} ->
                   {params : ClassicalContext} ->
                   {0 t : ClassicalType} ->
                   (definition : SubroutineDefinition General params k t) ->
                   (arguments : All (ClassicalArgument ctx) params) ->
                   (wires : Vect k (Fin n)) ->
                   {auto 0 distinct : AllDistinct wires} ->
                   Circuit General ctx n n t

  -- A call of a Unitary subroutine, or of its inverse when inverted is True.
  -- Like a gate, the call builds circuits of either effect, and the inverse of
  -- the call is the call with inverted toggled.
  CallUnitarySubroutine : {0 effect : CircuitEffect} ->
                          {0 ctx : ClassicalContext} ->
                          {0 n : Nat} ->
                          {k : Nat} ->
                          {params : ClassicalContext} ->
                          (definition : SubroutineDefinition Unitary params k UnitTy) ->
                          (inverted : Bool) ->
                          (arguments : All (ClassicalArgument ctx) params) ->
                          (wires : Vect k (Fin n)) ->
                          {auto 0 distinct : AllDistinct wires} ->
                          Circuit effect ctx n n UnitTy

neitherAllocatesNorDiscardsWires EmptyCircuit = True
neitherAllocatesNorDiscardsWires (SingleGate _) = True
neitherAllocatesNorDiscardsWires (Sequence first second) =
  neitherAllocatesNorDiscardsWires first && neitherAllocatesNorDiscardsWires second
neitherAllocatesNorDiscardsWires (Parallel left right) =
  neitherAllocatesNorDiscardsWires left && neitherAllocatesNorDiscardsWires right
neitherAllocatesNorDiscardsWires (Allocate _) = False
neitherAllocatesNorDiscardsWires (Discard _) = False
neitherAllocatesNorDiscardsWires (Reset _) = True
neitherAllocatesNorDiscardsWires (Measure _) = True
neitherAllocatesNorDiscardsWires (MeasureMany _) = True
neitherAllocatesNorDiscardsWires (Bind first rest) =
  neitherAllocatesNorDiscardsWires first && neitherAllocatesNorDiscardsWires rest
neitherAllocatesNorDiscardsWires (Return _) = True
neitherAllocatesNorDiscardsWires (ReturnBits _) = True
neitherAllocatesNorDiscardsWires (CallSubroutine _ _ _) = True
neitherAllocatesNorDiscardsWires (CallUnitarySubroutine _ _ _ _) = True

data NoAllocateOrDiscard where
  NeitherAllocatesNorDiscards : {0 body : Circuit effect ctx n m t} ->
                                (0 checked : So (neitherAllocatesNorDiscardsWires body)) ->
                                NoAllocateOrDiscard body

-- Repeated application of a circuit
public export
pow : (k : Nat) -> Circuit effect ctx n n UnitTy -> Circuit effect ctx n n UnitTy
pow Z     _ = EmptyCircuit
pow (S k) c = Sequence c (pow k c)
