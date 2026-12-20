module DSL.WireDeletionCompileTimeTest

-- Importing DSL.WireDeletion alone must make the wire inequality hint and the
-- proofs needed to reduce recursive deletions available to clients.

import Data.Fin
import Data.Vect
import DSL.WireDeletion

%default total

-- deleteAtDistinctWires keeps the other entries in order, for wires listed in any order.

-- Deletes three wires listed out of order, so later wires move down past earlier deletions.
deleteThreeWiresOutOfOrder : deleteAtDistinctWires {n = 2} [1, 3, 0] %search ['a', 'b', 'c', 'd', 'e'] = ['c', 'e']
deleteThreeWiresOutOfOrder = Refl
