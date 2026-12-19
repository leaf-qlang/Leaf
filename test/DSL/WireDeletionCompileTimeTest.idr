module DSL.WireDeletionCompileTimeTest

-- Importing DSL.WireDeletion alone must make the wire inequality hint and the
-- proofs needed to reduce recursive deletions available to clients.

import Data.Fin
import Data.Vect
import DSL.WireDeletion

%default total

-- deleteAtDistinctWires keeps the other entries in order, for wires listed in any order.

-- Deletes two wires listed in decreasing order.
deleteTwoWiresInDecreasingOrder : deleteAtDistinctWires {n = 2} [2, 0] %search ['a', 'b', 'c', 'd'] = ['b', 'd']
deleteTwoWiresInDecreasingOrder = Refl

-- Rejects an equation that keeps a deleted entry.
failing "Mismatch between"
  deleteTwoWiresKeepingDeletedEntry : deleteAtDistinctWires {n = 2} [2, 0] %search ['a', 'b', 'c', 'd'] = ['a', 'd']
  deleteTwoWiresKeepingDeletedEntry = Refl

-- Deletes three wires listed out of order, so later wires move down past earlier deletions.
deleteThreeWiresOutOfOrder : deleteAtDistinctWires {n = 2} [1, 3, 0] %search ['a', 'b', 'c', 'd', 'e'] = ['c', 'e']
deleteThreeWiresOutOfOrder = Refl

-- Deleting no wire keeps every entry.
deleteNoWire : deleteAtDistinctWires {n = 3} [] %search ['a', 'b', 'c'] = ['a', 'b', 'c']
deleteNoWire = Refl
