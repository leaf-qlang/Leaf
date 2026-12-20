module DSL.Transformations.CircuitInversion

import public DSL.Circuit
-- Reducing a gate inverse in a client module needs the definition of adjointUnitary.
import public DSL.Transformations.Adjoint

%default total

||| The inverse of a unitary circuit: the adjoints of its gates and the inverse
||| calls of its subroutines, in reverse order. Only Unitary circuits have one,
||| so a circuit that allocates, discards, resets or measures a wire, binds a
||| result or calls a General subroutine is rejected by its type. The inverse is
||| a circuit of either effect.
public export
inv : Circuit Unitary ctx n m UnitTy -> Circuit effect ctx m n UnitTy
inv EmptyCircuit = EmptyCircuit
inv (SingleGate gate) = SingleGate (adjointUnitary gate)
inv (Sequence first second) = Sequence (inv second) (inv first)
inv (Parallel left right) = Parallel (inv left) (inv right)
-- Returning a variable in scope has no quantum effect.
inv (Return _) = EmptyCircuit
-- The arguments stay as they are: the inverse of the body negates the angles.
inv (CallUnitarySubroutine definition inverted arguments wires {distinct}) =
  CallUnitarySubroutine definition (not inverted) arguments wires {distinct}
