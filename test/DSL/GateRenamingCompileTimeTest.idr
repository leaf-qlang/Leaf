module DSL.GateRenamingCompileTimeTest

-- Compile-time checks for DSL.GateRenaming: renaming a gate keeps every operand
-- in order, including the controls of nested layers, and a gate moved to the
-- right branch of a Parallel register keeps its operands. A broken check stops
-- the test package from compiling; nothing runs at test time.

import Data.Fin
import Data.Vect
import DSL.Core
import DSL.GateRenaming
import DSL.Gates
import DSL.WireMapping

%default total

-- Relocating a controlled three-wire gate shifts its outer and primitive operands.
renamedControlledToffoli :
  wiresUnitary (renameUnitaryWires (shift 2) @{rightWireEmbeddingIsInjective {leftWidth = 2, rightWidth = 4}}
    (Controlled {n = 4} [3] [MinusI] (CCX 2 0 1))) = (4 ** [5, 4, 2, 3])
renamedControlledToffoli = Refl

-- A generic gate moved to the right branch keeps its exact ordered operand
-- vector. The result type of renameGateWithOperands carries that equation.
0 embedGateOnRight : (offset : Nat) -> (gate : UnitaryGate n) ->
  wiresUnitary (renameUnitaryWires (shift offset) @{rightWireEmbeddingIsInjective {leftWidth = offset, rightWidth = n}} gate) =
    mapGateOperands (shift offset) (wiresUnitary gate)
embedGateOnRight offset gate =
  (renameGateWithOperands (shift offset) @{rightWireEmbeddingIsInjective {leftWidth = offset, rightWidth = n}} gate).snd
