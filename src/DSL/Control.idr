module DSL.Control

import Data.Vect
import Data.Fin
import Decidable.Equality
-- Clients must see the All constructors to build Disjoint proofs by search.
import public Data.Vect.Quantifiers
-- Clients must find the wire-inequality proof hint that NotThere relies on.
import public DSL.Proofs.WireInequality

%default total

public export
data NotElem : (x : a) -> Vect n a -> Type where
  NotHere  : NotElem x []
  NotThere : NotElem x xs -> {auto 0 neq : Not (x = y)} -> NotElem x (y :: xs)

public export
data AllDistinct : Vect n a -> Type where
  ADNil  : AllDistinct []
  ADCons : {xs : Vect n a} ->
           NotElem x xs ->
           AllDistinct xs ->
           AllDistinct (x :: xs)

public export
Disjoint : {a : Type} -> Vect m a -> Vect n a -> Type
Disjoint xs ys = Data.Vect.Quantifiers.All.All (\x => NotElem x ys) xs

||| Decide absence even when the vector is computed at run time.
public export
decNotElem : DecEq a => (value : a) -> (values : Vect n a) -> Dec (NotElem value values)
decNotElem value [] = Yes NotHere
decNotElem value (first :: rest) with (decEq value first)
  decNotElem value (value :: rest) | Yes Refl =
    No (\(NotThere _ {neq}) => void (neq Refl))
  decNotElem value (first :: rest) | No different =
    case decNotElem value rest of
      Yes absent => Yes (NotThere absent {neq = different})
      No present => No (\(NotThere absent) => present absent)

public export
decAllDistinct : DecEq a => (values : Vect n a) -> Dec (AllDistinct values)
decAllDistinct [] = Yes ADNil
decAllDistinct (first :: rest) =
  case decNotElem first rest of
    No repeated => No (\(ADCons absent _) => repeated absent)
    Yes absent => case decAllDistinct rest of
      No repeated => No (\(ADCons _ distinct) => repeated distinct)
      Yes distinct => Yes (ADCons absent distinct)

public export
decDisjoint : DecEq a => (left : Vect m a) -> (right : Vect n a) -> Dec (Disjoint left right)
decDisjoint left right = All.all (\value => decNotElem value right) left

--------------------------------------------------------------------------------
-- Deleting distinct wires from a register
--------------------------------------------------------------------------------
-- Deleting a wire moves every wire above it down by one. Deleting several
-- distinct wires deletes them one at a time, moving the wires still to be
-- deleted after each step. Distinctness rules out the one impossible case:
-- a wire still to be deleted that was deleted already.

||| The position of a wire once wire `deleted` is gone: a wire below it keeps
||| its position and a wire above it moves down by one.
public export
wireAfterDeletion : (deleted : Fin (S n)) -> (wire : Fin (S n)) -> (0 different : Not (deleted = wire)) -> Fin n
wireAfterDeletion FZ FZ different = void (different Refl)
wireAfterDeletion FZ (FS wire) _ = wire
wireAfterDeletion (FS FZ) FZ _ = FZ
wireAfterDeletion (FS (FS _)) FZ _ = FZ
wireAfterDeletion (FS FZ) (FS wire) different =
  FS (wireAfterDeletion FZ wire (\sameWire => different (cong FS sameWire)))
wireAfterDeletion (FS (FS deleted)) (FS wire) different =
  FS (wireAfterDeletion (FS deleted) wire (\sameWire => different (cong FS sameWire)))

||| The position a wire had before wire `deleted` was removed.
public export
wireBeforeDeletion : (deleted : Fin (S n)) -> Fin n -> Fin (S n)
wireBeforeDeletion FZ wire = FS wire
wireBeforeDeletion (FS _) FZ = FZ
wireBeforeDeletion (FS deleted) (FS wire) = FS (wireBeforeDeletion deleted wire)

||| The positions of wires other than `deleted` once `deleted` is gone.
public export
wiresAfterDeletion : (deleted : Fin (S n)) -> (wires : Vect k (Fin (S n))) -> (0 absent : NotElem deleted wires) ->
                     Vect k (Fin n)
wiresAfterDeletion deleted [] NotHere = []
wiresAfterDeletion deleted (wire :: wires) (NotThere absent {neq}) =
  wireAfterDeletion deleted wire neq :: wiresAfterDeletion deleted wires absent
