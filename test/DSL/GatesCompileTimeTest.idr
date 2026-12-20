module DSL.GatesCompileTimeTest

-- Compile-time checks for DSL.Gates. ApplyGate rejects wires outside the
-- register and repeated wires, which include controls that overlap the wires
-- of the controlled gate. Controlled rejects control states that do not match
-- the controls. The angles of a gate may have different bit widths, but the
-- operands of a sum, and a gate definition and the arguments of its call,
-- share one. A gate definition acts on at least one qubit.
--
-- Each rejection sits in a failing block, which the compiler accepts only if
-- the code inside fails to type check with the expected error. Each rejection
-- is followed by an accepted construction that differs only in the invalid
-- part; the accepted constructions guard against unrelated proof-search
-- failures in the rejection tests.
--
-- A broken check stops the test package from compiling; nothing runs at test time.

import Data.Fin
import Data.Vect
import DSL.AngleExpression
import DSL.Core
import DSL.Gates

%default total

-- The angle fixture stays outside failing blocks so that an invalid fixture
-- cannot satisfy a rejection test intended to check an outer construction.
testAngle : AngleExpr [] 32
testAngle = Const (angleFromFractionOfPi 32 1 7)

-- Wire bounds apply to gate operands and control wires.

-- Rejects a wire index equal to the register width (off-by-one bound).
failing "Can't find an implementation for So"
  wireAtRegisterBound : UnitaryGate [] 2
  wireAtRegisterBound = ApplyGate X [2]

-- Accepts the same wire index once it is the last wire of a wider register.
lastWireInRegister : UnitaryGate [] 3
lastWireInRegister = ApplyGate X [2]

-- ApplyGate checks that the wires are distinct in the same way for every gate
-- kind, so CX stands for the two-wire gates and CCX for the three-wire gates.

-- Rejects CX with the same wire as control and target. Its counterpart is
-- innerCnot in DSL.Helper.
failing "Can't find an implementation for AllDistinct"
  cxWithRepeatedWire : UnitaryGate [] 1
  cxWithRepeatedWire = ApplyGate CX [0, 0]

-- A repeated wire is found with other wires between its copies, and when
-- neither copy is the first wire. The accepted counterparts are the Toffoli
-- gates in every wire order in DSL.WiresCompileTimeTest.

-- Rejects a Toffoli gate whose first control is also the target.
failing "Can't find an implementation for AllDistinct"
  toffoliFirstControlIsTarget : UnitaryGate [] 2
  toffoliFirstControlIsTarget = ApplyGate CCX [0, 1, 0]

-- Rejects a Toffoli gate whose second control is also the target.
failing "Can't find an implementation for AllDistinct"
  toffoliSecondControlIsTarget : UnitaryGate [] 2
  toffoliSecondControlIsTarget = ApplyGate CCX [0, 1, 1]

-- Generic controls must be unique and disjoint from every inner wire.

-- Rejects a control placed on the wire of the gate it controls.
failing "Can't find an implementation for AllDistinct"
  controlOverlapsTarget : UnitaryGate [] 1
  controlOverlapsTarget = ApplyGate (Controlled [One] X) [0, 0]

-- Accepts a control on a wire separate from the controlled gate.
controlDisjointFromTarget : UnitaryGate [] 2
controlDisjointFromTarget = ApplyGate (Controlled [One] X) [0, 1]

-- Accepts an outer control on a wire unused by a nested Controlled gate.
nestedControlledRotation : UnitaryGate [] 3
nestedControlledRotation = ApplyGate (Controlled [Zero] (Controlled [One] (RZ testAngle))) [0, 1, 2]

-- Accepts a global phase, which acts on no wire, on two distinct control wires.
globalPhaseWithDistinctControls : UnitaryGate [] 2
globalPhaseWithDistinctControls = ApplyGate (Controlled [One, One] (GPHASE testAngle)) [0, 1]

-- Control states and controls have the same length.

-- Rejects fewer control states than control wires.
failing "Mismatch between"
  controlsWithTooFewStates : UnitaryGate [] 3
  controlsWithTooFewStates = ApplyGate (Controlled {k = 2} [One] X) [0, 1, 2]

-- Accepts one control state per control wire, using non-computational bases.
mixedBasisControls : UnitaryGate [] 3
mixedBasisControls = ApplyGate (Controlled [Plus, MinusI] X) [0, 1, 2]

-- Rejects an empty control list, even with an empty state list: a gate
-- without controls is written as the gate itself. Its counterpart with one
-- control on two wires is controlDisjointFromTarget.
failing "Can't find an implementation for IsSucc"
  emptyControls : UnitaryGate [] 1
  emptyControls = ApplyGate (Controlled [] X) [0]

-- Bit widths of angles. Each angle of a gate has its own width, but the
-- operands of a sum, and a gate definition and the arguments of its call,
-- share one.

-- Accepts a U3 whose angles have different bit widths.
u3WithAnglesOfDifferentBitWidths : UnitaryGate [] 1
u3WithAnglesOfDifferentBitWidths =
  ApplyGate (U3 (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 64 1 7)) (Const (angleFromFractionOfPi 32 2 7))) [0]

-- Rejects a sum of a 32-bit and a 64-bit angle. The accepted counterpart is
-- sumOfAnglesOfOneBitWidth below.
failing "Mismatch between"
  sumOfAnglesOfDifferentBitWidths : UnitaryGate [] 1
  sumOfAnglesOfDifferentBitWidths =
    ApplyGate (RX (Add (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 64 1 7)))) [0]

-- Accepts the same sum with both angles of 32 bits.
sumOfAnglesOfOneBitWidth : UnitaryGate [] 1
sumOfAnglesOfOneBitWidth =
  ApplyGate (RX (Add (Const (angleFromFractionOfPi 32 1 7)) (Const (angleFromFractionOfPi 32 1 7)))) [0]

-- A gate definition with one 32-bit angle parameter: an RX by that angle.
rotationByParameterDefinition : GateDefinition 1 32 1
rotationByParameterDefinition = MkGateDefinition "rotation_by_parameter" [ApplyGate (RX (Var Here)) [0]]

-- Rejects a gate definition without qubits: OpenQASM cannot write one.
failing "Can't find an implementation for IsSucc 0"
  definitionWithoutQubits : GateDefinition 0 32 0
  definitionWithoutQubits = MkGateDefinition "without_qubits" []

-- Accepts the same definition on one qubit.
definitionOnOneQubit : GateDefinition 0 32 1
definitionOnOneQubit = MkGateDefinition "on_one_qubit" []

-- Rejects a call that passes a 64-bit angle for the 32-bit parameter. The
-- accepted counterpart is callWithArgumentOfParameterBitWidth below.
failing "Mismatch between"
  callWithArgumentOfOtherBitWidth : UnitaryGate [] 1
  callWithArgumentOfOtherBitWidth =
    ApplyGate (CallGate rotationByParameterDefinition False [Const (angleFromFractionOfPi 64 1 7)]) [0]

-- Accepts the same call with a 32-bit angle.
callWithArgumentOfParameterBitWidth : UnitaryGate [] 1
callWithArgumentOfParameterBitWidth =
  ApplyGate (CallGate rotationByParameterDefinition False [Const (angleFromFractionOfPi 32 1 7)]) [0]
