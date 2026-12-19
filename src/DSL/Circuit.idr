module DSL.Circuit

import Data.Fin
import Data.Vect
import public Data.List.Quantifiers

import public DSL.AngleExpression
-- Clients must be able to reduce wire deletion when checking subroutine bodies.
import public DSL.WireDeletion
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

||| Each output slot must hold the wire that occupied that slot on entry.
||| Gates, resets and measurements may change the state of those wires.
public export
data PreservesWireIdentity : Circuit ctx k k t -> Type

||| A subroutine may allocate temporary wires, provided it discards all of
||| them and keeps every input wire in its original position on return.
public export
record SubroutineDefinition (params : ClassicalContext) (k : Nat) (t : ClassicalType) where
  constructor MkSubroutineDefinition
  name : String
  body : Circuit params k k t
  {auto 0 preservesWires : PreservesWireIdentity body}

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

  -- The definition guarantees that every operand retains its caller slot.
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

||| Track input labels through the circuit. Fresh wires have no input label.
||| A nested call already carries its own wire preservation guarantee.
public export
0 wireLayoutAfter : Circuit ctx n m t -> Vect n (Maybe label) -> Vect m (Maybe label)
wireLayoutAfter EmptyCircuit layout = layout
wireLayoutAfter (SingleGate _) layout = layout
wireLayoutAfter (Sequence first second) layout = wireLayoutAfter second (wireLayoutAfter first layout)
wireLayoutAfter (Parallel {n1} left right) layout =
  let (leftInput, rightInput) = splitAt n1 layout
  in wireLayoutAfter left leftInput ++ wireLayoutAfter right rightInput
wireLayoutAfter (Allocate states) layout = layout ++ replicate (length states) Nothing
wireLayoutAfter (Discard wires {distinct}) layout = deleteAtDistinctWires wires distinct layout
wireLayoutAfter (Reset _) layout = layout
wireLayoutAfter (Measure _) layout = layout
wireLayoutAfter (MeasureMany _) layout = layout
wireLayoutAfter (Bind first body) layout = wireLayoutAfter body (wireLayoutAfter first layout)
wireLayoutAfter (Return _) layout = layout
wireLayoutAfter (ReturnBits _) layout = layout
wireLayoutAfter (CallSubroutine _ _ _) layout = layout

-- Label each input with its original index. A missing or displaced input
-- changes the output layout even when the circuit has equal widths.
data PreservesWireIdentity where
  KeepsInputWires : {0 body : Circuit ctx k k t} ->
    (0 sameLayout : wireLayoutAfter body (map Just (allFins k)) = map Just (allFins k)) ->
    PreservesWireIdentity body

||| An empty circuit between two widths proved equal.
public export
emptyCircuitAtEqualWidths : (0 equalWidths : n = m) -> Circuit ctx n m UnitTy
emptyCircuitAtEqualWidths Refl = EmptyCircuit

-- Repeated application of a circuit
public export
pow : (k : Nat) -> Circuit ctx n n UnitTy -> Circuit ctx n n UnitTy
pow Z     _ = EmptyCircuit
pow (S k) c = Sequence c (pow k c)
