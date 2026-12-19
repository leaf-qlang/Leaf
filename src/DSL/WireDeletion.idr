module DSL.WireDeletion

import Data.Fin
import Data.Vect
import public DSL.Wires
-- Clients must be able to reduce the distinctness proof that deleteAtDistinctWires matches on.
import public DSL.Proofs.WireDeletion

%default total

||| Deletes the entries at the given distinct wires, keeping the other entries
||| in order. The wires may be listed in any order.
public export
deleteAtDistinctWires : (wires : Vect k (Fin (k + n))) -> (0 distinct : AllDistinct wires) -> Vect (k + n) a -> Vect n a
deleteAtDistinctWires [] ADNil entries = entries
deleteAtDistinctWires (wire :: laterWires) (ADCons absent laterDistinct) entries =
  deleteAtDistinctWires (wiresAfterDeletion wire laterWires absent)
                        (wiresAfterDeletionStayDistinct wire laterWires absent laterDistinct)
                        (deleteAt wire entries)
