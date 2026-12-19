module DSL.Circuit

import Data.Fin
import Data.Vect
import public Data.List.Quantifiers

import public DSL.AngleExpression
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

public export
data Circuit : (ctx : ClassicalContext) -> (n, m : Nat) -> (t : ClassicalType) -> Type

public export
record SubroutineDefinition (params : ClassicalContext) (k : Nat) (t : ClassicalType) where
  constructor MkSubroutineDefinition
  name : String
  body : Circuit params k k t

-- Quantum circuits with n inputs and m outputs
data Circuit where

  -- Empty circuit: n wires and no gates
  EmptyCircuit : {0 ctx : ClassicalContext} ->
                 {0 n : Nat} ->
                 Circuit ctx n n UnitTy

  -- A single unitary gate
  SingleGate : {0 ctx : ClassicalContext} ->
               {0 n : Nat} ->
               UnitaryGate ctx n ->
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
  Allocate : {0 ctx : ClassicalContext} ->
             {0 n : Nat} ->
             (states : List QState) ->
             Circuit ctx n (n + length states) UnitTy

  -- Drops the slots of distinct wires, listed in any order, preserving the order
  -- of the surviving wires. Discarding one wire q is Discard [q], of type
  -- Circuit ctx (S n) n UnitTy.
  Discard : {0 ctx : ClassicalContext} ->
            {0 n, k : Nat} ->
            (wires : Vect k (Fin (k + n))) ->
            {auto 0 distinct : AllDistinct wires} ->
            Circuit ctx (k + n) n UnitTy

  -- Resets distinct wires, listed in any order, to |0>. Resetting a wire is not
  -- unitary, so a reset of at least one wire has no inverse.
  Reset : {0 ctx : ClassicalContext} ->
          {0 n, k : Nat} ->
          (wires : Vect k (Fin n)) ->
          {auto 0 distinct : AllDistinct wires} ->
          Circuit ctx n n UnitTy

  -- Measurement outcome is the circuit's result
  Measure : {0 ctx : ClassicalContext} ->
            {0 n : Nat} ->
            (q : Fin n) ->
            Circuit ctx n n BitTy

  -- Measures distinct wires together; the outcomes, in wire order, form an array of bits.
  MeasureMany : {0 ctx : ClassicalContext} ->
                {0 n : Nat} ->
                {k : Nat} ->
                (wires : Vect k (Fin n)) ->
                {auto 0 distinct : AllDistinct wires} ->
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
  ReturnBits : {0 ctx : ClassicalContext} ->
               {0 n : Nat} ->
               {k : Nat} ->
               Vect k (Elem BitTy ctx) ->
               Circuit ctx n n (BitsTy k)

  CallSubroutine : {0 ctx : ClassicalContext} ->
                   {0 n : Nat} ->
                   {k : Nat} ->
                   {params : ClassicalContext} ->
                   {0 t : ClassicalType} ->
                   (definition : SubroutineDefinition params k t) ->
                   (arguments : All (ClassicalArgument ctx) params) ->
                   (wires : Vect k (Fin n)) ->
                   {auto 0 distinct : AllDistinct wires} ->
                   Circuit ctx n n t

||| An empty circuit between two widths proved equal.
public export
emptyCircuitAtEqualWidths : (0 equalWidths : n = m) -> Circuit ctx n m UnitTy
emptyCircuitAtEqualWidths Refl = EmptyCircuit

-- Repeated application of a circuit
public export
pow : (k : Nat) -> Circuit ctx n n UnitTy -> Circuit ctx n n UnitTy
pow Z     _ = EmptyCircuit
pow (S k) c = Sequence c (pow k c)
