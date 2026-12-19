module DSL.Proofs.WiresCompileTimeTest

-- Deletion needs to inspect distinctness evidence even when the caller
-- constructs it by combining or renaming wires.

import Data.Fin
import Data.Vect
import DSL.Proofs.Wires
import DSL.WireDeletion

%default total

deleteAppendedWires :
  deleteAtDistinctWires {n = 2} [2, 0]
    (allDistinctAppend {left = [2]} {right = [0]} %search %search %search)
    ['a', 'b', 'c', 'd'] = ['b', 'd']
deleteAppendedWires = Refl

deleteRenamedWires :
  deleteAtDistinctWires {n = 2} [3, 1]
    (mapPreservesAllDistinct {values = [2, 0]} FS %search)
    ['a', 'b', 'c', 'd'] = ['a', 'c']
deleteRenamedWires = Refl

-- allDistinctAppend inspects the disjointness proof for the renamed wires.
deleteAppendedRenamedWires :
  deleteAtDistinctWires {n = 2} [3, 1]
    (allDistinctAppend {left = [3]} {right = [1]} %search %search
      (mapPreservesDisjoint {a = Fin 3} {left = [2]} {right = [0]} FS %search))
    ['a', 'b', 'c', 'd'] = ['a', 'c']
deleteAppendedRenamedWires = Refl
