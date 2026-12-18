module DSL.CircuitInversion

import Data.Maybe
-- Clients must see SupportsInverse to find the proof invertWithSupport asks for.
import public DSL.CircuitInverse
import DSL.Proofs.CircuitInverse

%default total

||| Inverts a circuit whose support for inversion is checked while the caller
||| type checks, so a measurement, or a reset, discard or allocation of at
||| least one qubit is rejected at compile time. Proof search finds the
||| evidence for a circuit written out in full; a caller supplies the evidence
||| for a circuit passed in as a parameter.
public export
invertWithSupport : (circuit : Circuit ctx n m UnitTy) ->
                    {auto 0 supported : SupportsInverse circuit} ->
                    Circuit ctx m n UnitTy
invertWithSupport circuit = fromJust (inv circuit) @{supportedCircuitHasInverse supported}
