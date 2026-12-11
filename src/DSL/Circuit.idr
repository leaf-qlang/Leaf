module DSL.Circuit

import Data.Fin
import Data.Vect
import public Data.List.Elem

import public DSL.Adjoint
import public DSL.Angle
import public DSL.Classical
import public DSL.Control
import DSL.Core
import DSL.Gates

%default total

public export
data Circuit : (ctx : ClassicalContext) -> (n, m : Nat) -> (t : ClassicalType) -> Type

-- Quantum circuits with n inputs and m outputs
data Circuit where

  -- Empty circuit: n wires and no gates
  EmptyCircuit : {0 ctx : ClassicalContext} -> {0 n : Nat} ->
                 Circuit ctx n n UnitTy

  -- A single unitary gate
  SingleGate : {0 ctx : ClassicalContext} -> {0 n : Nat} -> UnitaryGate n ->
               Circuit ctx n n UnitTy

  -- Sequential composition
  Sequence : {0 ctx : ClassicalContext} ->
             {0 l, m, n : Nat} ->
             {0 t : ClassicalType} ->
             Circuit ctx l m UnitTy ->
             Circuit ctx m n t ->
             Circuit ctx l n t

  -- The left branch occupies the first n1 input slots and the first m1 output
  -- slots. Both offsets are kept at run time.
  Parallel : {0 ctx : ClassicalContext} ->
             {n1, m1 : Nat} ->
             {0 n2, m2 : Nat} ->
             Circuit ctx n1 m1 UnitTy ->
             Circuit ctx n2 m2 UnitTy ->
             Circuit ctx (n1 + n2) (m1 + m2) UnitTy

  -- Append one fresh qubit per initial state, in list order.
  AllocateQubits : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (states : List QState) ->
                   Circuit ctx n (n + length states) UnitTy

  -- Drops the slots of distinct wires, listed in any order, preserving the order
  -- of the surviving wires. Discarding one wire q is DiscardQubits [q], of type
  -- Circuit ctx (S n) n UnitTy.
  DiscardQubits : {0 ctx : ClassicalContext} -> {0 n, k : Nat} ->
                  (wires : Vect k (Fin (k + n))) -> {auto 0 distinct : AllDistinct wires} ->
                  Circuit ctx (k + n) n UnitTy

  -- Resets distinct wires, listed in any order, to |0>. Resetting a wire is not
  -- unitary, so a reset of at least one wire has no inverse.
  ResetQubits : {0 ctx : ClassicalContext} -> {0 n, k : Nat} ->
                (wires : Vect k (Fin n)) -> {auto 0 distinct : AllDistinct wires} ->
                Circuit ctx n n UnitTy

  -- Measurement outcome is the circuit's result
  Measure : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) ->
            Circuit ctx n n BitTy

  -- Measures distinct wires together; the outcomes, in wire order, form an array of bits.
  MeasureMany : {0 ctx : ClassicalContext} -> {0 n : Nat} -> {k : Nat} ->
                (wires : Vect k (Fin n)) -> {auto 0 distinct : AllDistinct wires} ->
                Circuit ctx n n (BitsTy k)

  -- The result of the first circuit is the innermost variable of the second.
  Bind : {0 ctx : ClassicalContext} ->
         {0 n, m, k : Nat} ->
         {s : ClassicalType} ->
         {0 t : ClassicalType} ->
         Circuit ctx n m s -> Circuit (s :: ctx) m k t -> Circuit ctx n k t

  -- Returns a classical variable in scope as the circuit's result.
  Return : {0 ctx : ClassicalContext} ->
           {0 n : Nat} ->
           {0 t : ClassicalType} ->
           Elem t ctx ->
           Circuit ctx n n t

  -- Returns bit variables in scope together, in the order listed, as one BitsTy k result.
  ReturnBits : {0 ctx : ClassicalContext} -> {0 n : Nat} -> {k : Nat} ->
               Vect k (Elem BitTy ctx) ->
               Circuit ctx n n (BitsTy k)

||| An empty circuit between two widths proved equal.
public export
emptyCircuitAtEqualWidths : (0 equalWidths : n = m) -> Circuit ctx n m UnitTy
emptyCircuitAtEqualWidths Refl = EmptyCircuit

-- Construct an inverse for the circuit forms described by
-- DSL.CircuitInverse.SupportsInverse. Only unit-result circuits are eligible.
public export
inv : Circuit ctx n m UnitTy -> Maybe (Circuit ctx m n UnitTy)

inv EmptyCircuit = Just EmptyCircuit

inv (SingleGate gate) = Just (SingleGate (adjointUnitary gate))

inv (Sequence c1 c2) = do
  c1' <- inv c1
  c2' <- inv c2
  pure (Sequence c2' c1')

inv (Parallel c1 c2) = do
  c1' <- inv c1
  c2' <- inv c2
  pure (Parallel c1' c2')

-- An empty allocation adds no wire, so its inverse is the empty circuit.
inv {n} (AllocateQubits []) = Just (emptyCircuitAtEqualWidths (plusZeroRightNeutral n))
inv (AllocateQubits (_ :: _)) = Nothing

-- An empty discard removes no wire, so its inverse is the empty circuit.
inv (DiscardQubits []) = Just EmptyCircuit
inv (DiscardQubits (_ :: _)) = Nothing

-- An empty reset acts on no wire, so its inverse is the empty circuit.
inv (ResetQubits []) = Just EmptyCircuit
inv (ResetQubits (_ :: _)) = Nothing

-- This procedure rejects every Bind, including a binding of a gate's unit result.
inv (Bind _ _) = Nothing

-- Returning a variable has no quantum effect.
inv (Return _) = Just EmptyCircuit

-- Repeated application of a circuit
public export
pow : (k : Nat) -> Circuit ctx n n UnitTy -> Circuit ctx n n UnitTy
pow Z     _ = EmptyCircuit
pow (S k) c = Sequence c (pow k c)
