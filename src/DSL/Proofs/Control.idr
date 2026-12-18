module DSL.Proofs.Control

import Data.Vect
import Data.Fin
import DSL.Control

%default total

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
