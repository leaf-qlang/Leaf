module DSL.Transformations.CircuitInversionCompileTimeTest

-- DSL.Transformations.CircuitInversion must expose everything needed for
-- reduction without a separate import of the adjoint module.
--
-- inv takes only Unitary circuits. A circuit that allocates, discards, resets
-- or measures a wire, binds a result or calls a General subroutine is
-- General, so inverting it is rejected while this module type checks. The
-- inverse is a circuit of either effect.

import Data.Fin
import Data.Vect
import DSL.Core
import DSL.Gates
import DSL.Transformations.CircuitInversion

%default total

-- Inverting a concrete rotation evaluates its negated angle as well.
inverseOfLiteralRotationReduces :
  inv (SingleGate (ApplyGate {ctx = []} {n = 1} (RZ (Const (angleFromFractionOfPi 32 1 7))) [0]))
    = SingleGate (ApplyGate (RZ (Const (angleFromFractionOfPi 32 (-1) 7))) [0])
inverseOfLiteralRotationReduces = Refl

-- The empty circuit is its own inverse.
inverseOfEmptyCircuitIsEmptyCircuit : inv (EmptyCircuit {n = 1}) = EmptyCircuit
inverseOfEmptyCircuitIsEmptyCircuit = Refl

-- Inverting a sequence reverses its order and takes each gate's adjoint.
inverseReversesSequence : {n : Nat} -> (q : Fin n) ->
  inv (Sequence (SingleGate (ApplyGate S [q])) (SingleGate (ApplyGate T [q])))
    = Sequence (SingleGate (ApplyGate TDG [q])) (SingleGate (ApplyGate SDG [q]))
inverseReversesSequence q = Refl

-- Inverting a parallel composition inverts each side in place.
inverseOfParallelInvertsEachSide :
  inv (Parallel (SingleGate (ApplyGate {n = 1} S [0])) (SingleGate (ApplyGate {n = 1} T [0])))
    = Parallel (SingleGate (ApplyGate {n = 1} SDG [0])) (SingleGate (ApplyGate {n = 1} TDG [0]))
inverseOfParallelInvertsEachSide = Refl

-- Returning a variable has no quantum effect, so its inverse is the empty circuit.
inverseOfReturnIsEmptyCircuit : inv (Return {ctx = [UnitTy]} {n = 1} Here) = EmptyCircuit
inverseOfReturnIsEmptyCircuit = Refl

-- A gate call inverts by toggling its direction and keeping its arguments.
inverseOfGateCall : (definition : GateDefinition 1 32 1) -> (angle : AngleExpr [] 32) ->
  inv (SingleGate (ApplyGate {n = 1} (CallGate definition False [angle]) [0]))
    = SingleGate (ApplyGate (CallGate definition True [angle]) [0])
inverseOfGateCall definition angle = Refl

-- A Unitary subroutine: H on its first wire, then CX from its first wire to
-- its second.
entanglingSubroutine : SubroutineDefinition Unitary [] 2 UnitTy
entanglingSubroutine =
  MkSubroutineDefinition "entangling" (Sequence (SingleGate (ApplyGate H [0])) (SingleGate (ApplyGate CX [0, 1])))

-- A Unitary subroutine with one 32-bit angle parameter: an RZ by that angle on its wire.
rotationByParameterSubroutine : SubroutineDefinition Unitary [AngleTy 32] 1 UnitTy
rotationByParameterSubroutine =
  MkSubroutineDefinition "rotation_by_parameter" (SingleGate (ApplyGate (RZ (Var Here)) [0]))

-- Inverting calls of Unitary subroutines reverses their order and toggles
-- inverted in each call. The arguments stay as they are.
inverseOfUnitarySubroutineCalls :
  inv (Sequence (CallUnitarySubroutine {n = 2} CircuitInversionCompileTimeTest.entanglingSubroutine False [] [1, 0])
                (CallUnitarySubroutine CircuitInversionCompileTimeTest.rotationByParameterSubroutine False
                                       [Const (angleFromFractionOfPi 32 1 7)] [1]))
    = Sequence (CallUnitarySubroutine CircuitInversionCompileTimeTest.rotationByParameterSubroutine True
                                      [Const (angleFromFractionOfPi 32 1 7)] [1])
               (CallUnitarySubroutine {n = 2} CircuitInversionCompileTimeTest.entanglingSubroutine True [] [1, 0])
inverseOfUnitarySubroutineCalls = Refl

-- The inverse of an inverted call is the call itself.
inverseOfInvertedCallIsCall :
  inv (CallUnitarySubroutine {ctx = []} {n = 2} CircuitInversionCompileTimeTest.entanglingSubroutine True [] [0, 1])
    = CallUnitarySubroutine CircuitInversionCompileTimeTest.entanglingSubroutine False [] [0, 1]
inverseOfInvertedCallIsCall = Refl

-- Accepts gates around a circuit passed in as a parameter, since its type says
-- that it is unitary. The inverse of the parameter is computed when the
-- program runs.
invertedAroundUnitaryOracle : (oracle : Circuit Unitary [] 2 2 UnitTy) ->
  inv (Sequence (SingleGate (ApplyGate H [0])) (Sequence oracle (SingleGate (ApplyGate X [0]))))
    = Sequence (Sequence (SingleGate (ApplyGate X [0])) (inv oracle)) (SingleGate (ApplyGate H [0]))
invertedAroundUnitaryOracle oracle = Refl

-- Accepts the inverse as a part of a General circuit.
inverseAsPartOfGeneralCircuit : (oracle : Circuit Unitary [] 2 2 UnitTy) -> Circuit General [] 2 2 UnitTy
inverseAsPartOfGeneralCircuit oracle = Sequence (inv oracle) (Reset [0])

-- Accepts the inverse as the circuit to invert: the inverse of the inverse is
-- the original circuit.
inverseOfInverseIsOriginal :
  inv (inv (Sequence (SingleGate (ApplyGate {n = 1} S [0])) (SingleGate (ApplyGate T [0]))))
    = Sequence (SingleGate (ApplyGate S [0])) (SingleGate (ApplyGate T [0]))
inverseOfInverseIsOriginal = Refl

-- Rejects the same circuit around a parameter whose type allows any circuit.
failing "Mismatch between: General and Unitary"
  invertedAroundGeneralOracle : (oracle : Circuit General [] 2 2 UnitTy) -> Circuit Unitary [] 2 2 UnitTy
  invertedAroundGeneralOracle oracle =
    inv (Sequence (SingleGate (ApplyGate H [0])) (Sequence oracle (SingleGate (ApplyGate X [0]))))

-- Rejects inverting a measurement: inv takes only circuits without a result.
failing "Mismatch between: BitTy and UnitTy"
  measurementHasNoInverse : Circuit Unitary [] 1 1 UnitTy
  measurementHasNoInverse = inv (Measure 0)

-- Rejects inverting a discard.
failing "Mismatch between: General and Unitary"
  discardHasNoInverse : Circuit Unitary [] 0 1 UnitTy
  discardHasNoInverse = inv (Discard [0])
