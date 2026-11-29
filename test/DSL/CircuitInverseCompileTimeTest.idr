module DSL.CircuitInverseCompileTimeTest

-- Compile-time checks for inv, the inverse of a circuit. Each equation below is
-- proved by Refl, so the compiler must evaluate `inv` on a concrete circuit
-- while this module type checks. A broken check stops the test package from
-- compiling; nothing runs at test time.
--
-- The module does not import DSL.Adjoint, so it also checks that importing
-- DSL.Circuit is enough: inv calls adjointUnitary, which Idris unfolds only when
-- DSL.Adjoint is visible, so DSL.Circuit must re-export it.

import Data.Fin
import DSL.Circuit
import DSL.Core
import DSL.Gates

%default total

-- The inverse of a gate is its adjoint.
inverseOfSGateIsSDaggerGate : inv (SingleGate (S {n = 1} 0)) = Just (SingleGate (SDG 0))
inverseOfSGateIsSDaggerGate = Refl

-- Inverting a concrete rotation evaluates its negated angle as well.
inverseOfLiteralRotationReduces :
  inv (SingleGate (RZ {n = 1} (MkRadians 0.25) 0))
    = Just (SingleGate (RZ (MkRadians (-0.25)) 0))
inverseOfLiteralRotationReduces = Refl

-- The inverse of "allocate nothing, then H" is "H, then the empty circuit".
inverseOfEmptyAllocationBeforeHadamard :
  inv (Sequence (AllocateQubits {n = 1} []) (SingleGate (H 0)))
    = Just (Sequence (SingleGate (H 0)) EmptyCircuit)
inverseOfEmptyAllocationBeforeHadamard = Refl
