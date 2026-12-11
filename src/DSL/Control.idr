module DSL.Control

import Data.Vect
import Data.Fin
import Data.So
-- Clients must see the All constructors to build Disjoint proofs by search.
import public Data.Vect.Quantifiers
-- Clients must be able to reduce the decision used by the public proof hint.
import public Decidable.Decidable
import public Decidable.Equality

%default total

-- Decide inequality only after the wire indices are known. Structural hints
-- such as Not (FZ = FS q) can otherwise force an unresolved index to FZ while
-- Idris is still elaborating the gate's arguments.
%hint
public export
wireIndicesAreDifferent : {left, right : Fin n} ->
  {auto 0 different : So (isNo (decEq left right))} -> Not (left = right)
wireIndicesAreDifferent {left} {right} {different} with (decEq left right)
  wireIndicesAreDifferent {different = Oh} | Yes _ impossible
  wireIndicesAreDifferent | No inequalityProof = inequalityProof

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

public export
0 notElemAppend : NotElem value left -> NotElem value right -> NotElem value (left ++ right)
notElemAppend NotHere rightAbsent = rightAbsent
notElemAppend (NotThere leftAbsent) rightAbsent = NotThere (notElemAppend leftAbsent rightAbsent)

0 splitAbsenceOnAppend : (left : Vect m a) -> NotElem wire (left ++ right) ->
                         (NotElem wire left, NotElem wire right)
splitAbsenceOnAppend [] absent = (NotHere, absent)
splitAbsenceOnAppend (_ :: rest) (NotThere absent) =
  let (absentFromRest, absentFromRight) = splitAbsenceOnAppend rest absent
  in (NotThere absentFromRest, absentFromRight)

||| Separate the evidence that outer controls avoid both inner controls and targets.
export
0 splitDisjointOnAppend : (left : Vect m a) -> Disjoint controls (left ++ right) ->
                          (Disjoint controls left, Disjoint controls right)
splitDisjointOnAppend left [] = ([], [])
splitDisjointOnAppend left (absent :: remaining) =
  let (absentFromLeft, absentFromRight) = splitAbsenceOnAppend left absent
      (remainingLeft, remainingRight) = splitDisjointOnAppend left remaining
  in (absentFromLeft :: remainingLeft, absentFromRight :: remainingRight)

||| Concatenating two lists of operands preserves distinctness exactly when
||| operands from the first list also avoid the second.
public export
0 allDistinctAppend : AllDistinct left -> AllDistinct right -> Disjoint left right ->
                      AllDistinct (left ++ right)
allDistinctAppend ADNil rightDistinct [] = rightDistinct
allDistinctAppend (ADCons absent restDistinct) rightDistinct (absentFromRight :: restDisjoint) =
  ADCons (notElemAppend absent absentFromRight) (allDistinctAppend restDistinct rightDistinct restDisjoint)

||| An injective change of wire positions preserves each operand constraint.
public export
0 mapPreservesNotElem : {values : Vect n a} -> (rename : a -> b) -> Injective rename =>
                        NotElem value values -> NotElem (rename value) (map rename values)
mapPreservesNotElem rename NotHere = NotHere
mapPreservesNotElem rename (NotThere absent {neq}) =
  NotThere (mapPreservesNotElem rename absent) {neq = neq . injective}

public export
0 mapPreservesAllDistinct : {values : Vect n a} -> (rename : a -> b) -> Injective rename =>
                            AllDistinct values -> AllDistinct (map rename values)
mapPreservesAllDistinct rename ADNil = ADNil
mapPreservesAllDistinct rename (ADCons absent distinct) =
  ADCons (mapPreservesNotElem rename absent) (mapPreservesAllDistinct rename distinct)

public export
0 mapPreservesDisjoint : {left : Vect m a} -> {right : Vect n a} ->
                         (rename : a -> b) -> Injective rename =>
                         Disjoint left right -> Disjoint (map rename left) (map rename right)
mapPreservesDisjoint rename [] = []
mapPreservesDisjoint rename (absent :: rest) =
  mapPreservesNotElem rename absent :: mapPreservesDisjoint rename rest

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

public export
0 wireBeforeDeletionUndoesWireAfterDeletion : (deleted, wire : Fin (S n)) -> (0 different : Not (deleted = wire)) ->
  wireBeforeDeletion deleted (wireAfterDeletion deleted wire different) = wire
wireBeforeDeletionUndoesWireAfterDeletion FZ FZ different = absurd (different Refl)
wireBeforeDeletionUndoesWireAfterDeletion FZ (FS wire) _ = Refl
wireBeforeDeletionUndoesWireAfterDeletion (FS FZ) FZ _ = Refl
wireBeforeDeletionUndoesWireAfterDeletion (FS (FS _)) FZ _ = Refl
wireBeforeDeletionUndoesWireAfterDeletion (FS FZ) (FS wire) different =
  cong FS (wireBeforeDeletionUndoesWireAfterDeletion FZ wire (\sameWire => different (cong FS sameWire)))
wireBeforeDeletionUndoesWireAfterDeletion (FS (FS deleted)) (FS wire) different =
  cong FS (wireBeforeDeletionUndoesWireAfterDeletion (FS deleted) wire (\sameWire => different (cong FS sameWire)))

||| Two different surviving wires do not move to the same position.
public export
0 wireAfterDeletionIsInjective : (deleted, left, right : Fin (S n)) ->
  (0 leftDifferent : Not (deleted = left)) -> (0 rightDifferent : Not (deleted = right)) ->
  wireAfterDeletion deleted left leftDifferent = wireAfterDeletion deleted right rightDifferent -> left = right
wireAfterDeletionIsInjective deleted left right leftDifferent rightDifferent samePosition =
  trans (sym (wireBeforeDeletionUndoesWireAfterDeletion deleted left leftDifferent))
        (trans (cong (wireBeforeDeletion deleted) samePosition)
               (wireBeforeDeletionUndoesWireAfterDeletion deleted right rightDifferent))

||| The positions of wires other than `deleted` once `deleted` is gone.
public export
wiresAfterDeletion : (deleted : Fin (S n)) -> (wires : Vect k (Fin (S n))) -> (0 absent : NotElem deleted wires) ->
                     Vect k (Fin n)
wiresAfterDeletion deleted [] NotHere = []
wiresAfterDeletion deleted (wire :: wires) (NotThere absent {neq}) =
  wireAfterDeletion deleted wire neq :: wiresAfterDeletion deleted wires absent

public export
0 wireAfterDeletionStaysAbsent : (deleted, wire : Fin (S n)) -> (0 different : Not (deleted = wire)) ->
  (wires : Vect k (Fin (S n))) -> (0 wiresAbsent : NotElem deleted wires) -> NotElem wire wires ->
  NotElem (wireAfterDeletion deleted wire different) (wiresAfterDeletion deleted wires wiresAbsent)
wireAfterDeletionStaysAbsent deleted wire different [] NotHere NotHere = NotHere
wireAfterDeletionStaysAbsent deleted wire different (other :: others) (NotThere othersAbsent {neq = otherDifferent})
                             (NotThere wireAbsent {neq = wireIsNotOther}) =
  NotThere (wireAfterDeletionStaysAbsent deleted wire different others othersAbsent wireAbsent)
    {neq = \samePosition => wireIsNotOther (wireAfterDeletionIsInjective deleted wire other different otherDifferent samePosition)}

||| Distinct wires stay distinct once another wire is deleted.
public export
0 wiresAfterDeletionStayDistinct : (deleted : Fin (S n)) -> (wires : Vect k (Fin (S n))) ->
  (0 absent : NotElem deleted wires) -> AllDistinct wires -> AllDistinct (wiresAfterDeletion deleted wires absent)
wiresAfterDeletionStayDistinct deleted [] NotHere ADNil = ADNil
wiresAfterDeletionStayDistinct deleted (wire :: wires) (NotThere absent {neq}) (ADCons wireAbsent distinct) =
  ADCons (wireAfterDeletionStaysAbsent deleted wire neq wires absent wireAbsent)
         (wiresAfterDeletionStayDistinct deleted wires absent distinct)

||| Deletes the entries at the given distinct wires, keeping the other entries
||| in order. The wires may be listed in any order.
public export
deleteAtDistinctWires : (wires : Vect k (Fin (k + n))) -> (0 distinct : AllDistinct wires) -> Vect (k + n) a -> Vect n a
deleteAtDistinctWires [] ADNil entries = entries
deleteAtDistinctWires (wire :: laterWires) (ADCons absent laterDistinct) entries =
  deleteAtDistinctWires (wiresAfterDeletion wire laterWires absent)
                        (wiresAfterDeletionStayDistinct wire laterWires absent laterDistinct)
                        (deleteAt wire entries)
