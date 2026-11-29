module DSL.Circuit

import Data.Fin
import Data.Vect
import public Data.List.Elem

import public DSL.Adjoint
import public DSL.Classical
import public DSL.Control
import DSL.Core
import DSL.Gates

%default total

-- Quantum circuits with n inputs and m outputs
public export
data Circuit : (ctx : ClassicalContext) -> (n, m : Nat) -> (t : ClassicalType) -> Type where

  -- Empty circuit: n wires and no gates
  EmptyCircuit : {0 ctx : ClassicalContext} -> {0 n : Nat} ->
                 Circuit ctx n n UnitType

  -- A single unitary gate
  SingleGate : {0 ctx : ClassicalContext} -> {0 n : Nat} -> UnitaryGate n ->
               Circuit ctx n n UnitType

  -- Sequential composition
  Sequence : {0 ctx : ClassicalContext} ->
             {0 l, m, n : Nat} ->
             {0 t : ClassicalType} ->
             Circuit ctx l m UnitType ->
             Circuit ctx m n t ->
             Circuit ctx l n t

  -- The left branch occupies the first n1 input slots and the first m1 output
  -- slots. Both offsets are kept at run time (see DSL.WireMapping).
  Parallel : {0 ctx : ClassicalContext} ->
             {n1, m1 : Nat} ->
             {0 n2, m2 : Nat} ->
             Circuit ctx n1 m1 UnitType ->
             Circuit ctx n2 m2 UnitType ->
             Circuit ctx (n1 + n2) (m1 + m2) UnitType

  -- Append one fresh qubit per initial state, in list order.
  AllocateQubits : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (states : List QState) ->
                   Circuit ctx n (n + length states) UnitType

  -- Drop slot q, preserving the order of the surviving wires. DSL.WireMapping
  -- relates their positions before and after this operation.
  DiscardQubit : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin (S n)) ->
                 Circuit ctx (S n) n UnitType

  -- Resets wire q to |0>. It is not unitary, so it has no inverse.
  Reset : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) ->
          Circuit ctx n n UnitType

  -- Measurement outcome is the circuit's result
  Measure : {0 ctx : ClassicalContext} -> {0 n : Nat} -> (q : Fin n) ->
            Circuit ctx n n BitType

  -- Measures distinct wires together; the outcomes, in wire order, form an array of bits.
  MeasureArray : {0 ctx : ClassicalContext} -> {0 n : Nat} -> {k : Nat} ->
                 (wires : Vect k (Fin n)) -> {auto 0 distinct : AllDistinct wires} ->
                 Circuit ctx n n (BitArrayType k)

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

  -- Returns bit variables in scope as a tuple of bits.
  ReturnBitTuple : {0 ctx : ClassicalContext} -> {0 n : Nat} -> {k : Nat} ->
                   Vect k (Elem BitType ctx) ->
                   Circuit ctx n n (BitTupleType k)

  -- Returns bit variables in scope as an array of bits.
  ReturnBitArray : {0 ctx : ClassicalContext} -> {0 n : Nat} -> {k : Nat} ->
                   Vect k (Elem BitType ctx) ->
                   Circuit ctx n n (BitArrayType k)

||| An empty circuit between two widths proved equal.
public export
emptyCircuitAtEqualWidths : (0 equalWidths : n = m) -> Circuit ctx n m UnitType
emptyCircuitAtEqualWidths Refl = EmptyCircuit

-- Construct an inverse for the circuit forms described by
-- DSL.CircuitInverse.SupportsInverse. Only unit-result circuits are eligible.
public export
inv : Circuit ctx n m UnitType -> Maybe (Circuit ctx m n UnitType)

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

inv (DiscardQubit _) = Nothing

inv (Reset _) = Nothing

-- This procedure rejects every Bind, including a binding of a gate's unit result.
inv (Bind _ _) = Nothing

-- Returning a variable has no quantum effect.
inv (Return _) = Just EmptyCircuit

-- Repeated application of a circuit
public export
pow : (k : Nat) -> Circuit ctx n n UnitType -> Circuit ctx n n UnitType
pow Z     _ = EmptyCircuit
pow (S k) c = Sequence c (pow k c)
