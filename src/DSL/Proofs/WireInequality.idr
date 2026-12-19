module DSL.Proofs.WireInequality

import Data.Fin
import Data.So
-- Clients must be able to reduce the decision used by the public proof hint.
import public Decidable.Decidable
import public Decidable.Equality

%default total

-- Decide inequality only after the wire indices are known. Structural hints
-- such as Not (FZ = FS q) can otherwise force an unresolved index to FZ while
-- Idris is still elaborating the gate's arguments.
-- Proof search evaluates the decEq premise and only needs the hint's type.
%hint
export
0 wireIndicesAreDifferent : {left, right : Fin n} ->
  {auto 0 different : So (isNo (decEq left right))} -> Not (left = right)
wireIndicesAreDifferent {left} {right} {different} with (decEq left right)
  wireIndicesAreDifferent {different = Oh} | Yes _ impossible
  wireIndicesAreDifferent | No inequalityProof = inequalityProof
