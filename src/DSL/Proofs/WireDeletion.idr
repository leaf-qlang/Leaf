module DSL.Proofs.WireDeletion

import Data.Fin
import Data.Vect
import DSL.Wires

%default total

export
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
export
0 wireAfterDeletionIsInjective : (deleted, left, right : Fin (S n)) ->
  (0 leftDifferent : Not (deleted = left)) -> (0 rightDifferent : Not (deleted = right)) ->
  wireAfterDeletion deleted left leftDifferent = wireAfterDeletion deleted right rightDifferent -> left = right
wireAfterDeletionIsInjective deleted left right leftDifferent rightDifferent samePosition =
  trans (sym (wireBeforeDeletionUndoesWireAfterDeletion deleted left leftDifferent))
        (trans (cong (wireBeforeDeletion deleted) samePosition)
               (wireBeforeDeletionUndoesWireAfterDeletion deleted right rightDifferent))

-- Recursive deletion matches on NotElem and AllDistinct, so these two proofs
-- must reduce to constructors in client modules.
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
