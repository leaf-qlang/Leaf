module DSL.WiresCompileTimeTest

-- Check proof search on gate operands. DSL.Wires re-exports the wire
-- inequality hint from DSL.Proofs.WireInequality.
--
-- A broken check stops the test package from compiling; nothing runs at test time.

import Data.Fin
import Data.Vect
import DSL.Classical
import DSL.Wires
import DSL.Gates

%default total

-- The accepted calls must infer every inequality using the production proof
-- hint. Nonzero operands and permutations catch hints that prematurely choose FZ.

-- Accepts Toffoli gates in every wire order, with all three inequalities
-- inferred automatically.
toffoliWirePermutations : List (UnitaryGate [] 3)
toffoliWirePermutations =
  [ApplyGate CCX [0, 1, 2], ApplyGate CCX [0, 2, 1], ApplyGate CCX [1, 0, 2], ApplyGate CCX [1, 2, 0], ApplyGate CCX [2, 0, 1], ApplyGate CCX [2, 1, 0]]
