module Compiler.Backend.OpenQASM3.UnitaryGateSerializer

import Data.Fin
import Data.String
import Data.Vect
import Compiler.Backend.OpenQASM3.GateDefinitions
import DSL.Core    -- Radians, QState, etc.
import DSL.Gates   -- UnitaryGate, etc.

%default total

--------------------------------------------------------------------------------
-- Operands and angles
--------------------------------------------------------------------------------

-- The operand of the qubit at the given index of a qubit register.
public export
qasmQubit : (qubitRegisterName : String) -> (qubitIndex : Nat) -> String
qasmQubit qubitRegisterName qubitIndex = "\{qubitRegisterName}[\{show qubitIndex}]"

public export
angleToStr : Radians -> String
angleToStr = show

-- An angle of a gate, with the period after which the gate repeats.
--
-- OpenQASM 3 gate parameters behave as angles, which a target may store modulo
-- 2π, while Leaf angles lie in [-2π, 2π). Shifting a 4π-periodic angle by 2π
-- flips the sign of its gate, and once the gate is controlled that sign is an
-- observable relative phase. So a negative 4π-periodic angle is written shifted
-- into [0, 2π), where a target keeps it as it is, and its statement is followed
-- by a ctrl @ gphase(pi) that restores the sign.
public export
data GateAngle
  = -- Shifting the angle by 2π leaves the gate unchanged.
    TwoPiPeriodic Radians
  | -- Shifting the angle by 2π flips the sign of the gate.
    FourPiPeriodic Radians

-- An angle moved into [0, 2π), the range of an OpenQASM angle, and whether
-- moving it shifted it by 2π.
record AngleInOpenQasmRange where
  constructor MkAngleInOpenQasmRange
  angleValue : Double
  shiftedByTwoPi : Bool

-- A negative Leaf angle moves up by 2π. An angle so close below 0 that adding
-- 2π rounds to 2π is within rounding of 0, so it is written as 0, unshifted.
angleInOpenQasmRange : Radians -> AngleInOpenQasmRange
angleInOpenQasmRange (MkRadians angle) =
  if angle >= 0 then MkAngleInOpenQasmRange angle False
  else if angle + twoPi < twoPi then MkAngleInOpenQasmRange (angle + twoPi) True
  else MkAngleInOpenQasmRange 0 False

gateAngleToStr : GateAngle -> String
gateAngleToStr (TwoPiPeriodic angle)  = angleToStr angle
gateAngleToStr (FourPiPeriodic angle) = show (angleValue (angleInOpenQasmRange angle))

flipsGateSign : GateAngle -> Bool
flipsGateSign (TwoPiPeriodic _)      = False
flipsGateSign (FourPiPeriodic angle) = shiftedByTwoPi (angleInOpenQasmRange angle)

--------------------------------------------------------------------------------
-- OpenQasmGateCall: one OpenQASM 3 gate call, gname(params) on qubits under
-- the ctrl @ and negctrl @ modifiers of ctrls, with what writing it needs.
--
-- ctrls: one QState per control qubit at the START of 'qubits'.
-- Keep the full state until serialization so X/Y-basis controls can be
-- converted to computational-basis controls and restored afterward.
--
-- gateDefinition: the definition, from GateDefinitions, that a program needs
-- when stdgates.inc does not define gname; Nothing for the gates of
-- stdgates.inc and the built-in U and gphase.
--
-- ownControlCount: how many of the qubits after those of ctrls are controls of
-- gname itself, such as the control of crx. A sign that shifted angles flip
-- applies where these controls are |1>.
--
-- additionalGlobalPhase: a phase in radians that the gate has on top of
-- gname(params), such as the phase of u3 when the gate is written with the
-- built-in U; Nothing for a gate that gname(params) states in full. Under
-- controls this phase is relative, so it is written as a gphase on the same
-- controls as the sign correction.
--------------------------------------------------------------------------------

public export
record OpenQasmGateCall (n : Nat) where
  constructor MkOpenQasmGateCall
  ctrls                 : List QState
  gname                 : String
  gateDefinition        : Maybe String
  ownControlCount       : Nat
  params                : List GateAngle
  qubits                : List (Fin n)
  additionalGlobalPhase : Maybe Double

--------------------------------------------------------------------------------
-- U2 and U3 under a Controlled wrapper
--
-- Under a control, the global phase of U2 and U3 is a relative phase. u2 and
-- u3 in stdgates.inc compute it by halving a sum of angles, which a target
-- that computes with angles modulo 2π may wrap before the halving. That flips
-- the sign of the gate. So a controlled U2 or U3 is written as the built-in
-- U, which repeats every 2π in each angle, and its phase is computed here and
-- written as a gphase on the same controls. (CU2 and CU3 have definitions in
-- GateDefinitions that halve each angle on its own.)
--------------------------------------------------------------------------------

-- U3(θ, φ, λ) as the built-in U(θ, φ, λ) with the phase -(θ+φ+λ)/2. U2(φ, λ)
-- is U3(π/2, φ, λ).
u3AsBuiltInUWithPhase : (theta, phi, lambda : Radians) -> (qubit : Fin n) -> OpenQasmGateCall n
u3AsBuiltInUWithPhase
    theta@(MkRadians thetaValue) phi@(MkRadians phiValue) lambda@(MkRadians lambdaValue) qubit =
  MkOpenQasmGateCall [] "U" Nothing 0
    [TwoPiPeriodic theta, TwoPiPeriodic phi, TwoPiPeriodic lambda] [qubit]
    (Just (negate (thetaValue + phiValue + lambdaValue) / 2))

--------------------------------------------------------------------------------
-- Flatten UnitaryGate (including Controlled wrapper) into OpenQasmGateCall
--------------------------------------------------------------------------------

public export
unitaryToOpenQasmGateCall : UnitaryGate n -> OpenQasmGateCall n

-- 1-qubit (Clifford + T and friends)

unitaryToOpenQasmGateCall (Id q)    = MkOpenQasmGateCall [] "id"   Nothing 0 [] [q] Nothing
unitaryToOpenQasmGateCall (X q)     = MkOpenQasmGateCall [] "x"    Nothing 0 [] [q] Nothing
unitaryToOpenQasmGateCall (Y q)     = MkOpenQasmGateCall [] "y"    Nothing 0 [] [q] Nothing
unitaryToOpenQasmGateCall (Z q)     = MkOpenQasmGateCall [] "z"    Nothing 0 [] [q] Nothing
unitaryToOpenQasmGateCall (H q)     = MkOpenQasmGateCall [] "h"    Nothing 0 [] [q] Nothing
unitaryToOpenQasmGateCall (S q)     = MkOpenQasmGateCall [] "s"    Nothing 0 [] [q] Nothing
unitaryToOpenQasmGateCall (SDG q)   = MkOpenQasmGateCall [] "sdg"  Nothing 0 [] [q] Nothing
unitaryToOpenQasmGateCall (T q)     = MkOpenQasmGateCall [] "t"    Nothing 0 [] [q] Nothing
unitaryToOpenQasmGateCall (TDG q)   = MkOpenQasmGateCall [] "tdg"  Nothing 0 [] [q] Nothing
unitaryToOpenQasmGateCall (SX q)    = MkOpenQasmGateCall [] "sx"   Nothing 0 [] [q] Nothing
unitaryToOpenQasmGateCall (SXDG q)  =
  MkOpenQasmGateCall [] "sxdg" (Just sxdgGateDefinition) 0 [] [q] Nothing

-- Parametric 1-qubit rotations

unitaryToOpenQasmGateCall (RX th q) = MkOpenQasmGateCall [] "rx" Nothing 0 [FourPiPeriodic th] [q] Nothing
unitaryToOpenQasmGateCall (RY th q) = MkOpenQasmGateCall [] "ry" Nothing 0 [FourPiPeriodic th] [q] Nothing
unitaryToOpenQasmGateCall (RZ th q) = MkOpenQasmGateCall [] "rz" Nothing 0 [FourPiPeriodic th] [q] Nothing

-- U-family

unitaryToOpenQasmGateCall (U th ph la q) =
  MkOpenQasmGateCall [] "U" Nothing 0 [TwoPiPeriodic th, TwoPiPeriodic ph, TwoPiPeriodic la] [q] Nothing

unitaryToOpenQasmGateCall (U1 la q) =
  MkOpenQasmGateCall [] "u1" Nothing 0 [TwoPiPeriodic la] [q] Nothing

unitaryToOpenQasmGateCall (U2 ph la q) =
  MkOpenQasmGateCall [] "u2" Nothing 0 [FourPiPeriodic ph, FourPiPeriodic la] [q] Nothing

unitaryToOpenQasmGateCall (U3 th ph la q) =
  MkOpenQasmGateCall [] "u3" Nothing 0
    [FourPiPeriodic th, FourPiPeriodic ph, FourPiPeriodic la] [q] Nothing

-- Global phase: no qubit operands

unitaryToOpenQasmGateCall (GPHASE th) =
  MkOpenQasmGateCall [] "gphase" Nothing 0 [TwoPiPeriodic th] [] Nothing

-- P (phase) gate is equivalent to controlled GPHASE(λ)

unitaryToOpenQasmGateCall (P la q) =
  MkOpenQasmGateCall [] "p" Nothing 0 [TwoPiPeriodic la] [q] Nothing

-- 2-qubit gates

unitaryToOpenQasmGateCall (CX c t {neq}) =
  MkOpenQasmGateCall [] "cx" Nothing 1 [] [c, t] Nothing

unitaryToOpenQasmGateCall (CY c t {neq}) =
  MkOpenQasmGateCall [] "cy" Nothing 1 [] [c, t] Nothing

unitaryToOpenQasmGateCall (CZ c t {neq}) =
  MkOpenQasmGateCall [] "cz" Nothing 1 [] [c, t] Nothing

unitaryToOpenQasmGateCall (CH c t {neq}) =
  MkOpenQasmGateCall [] "ch" Nothing 1 [] [c, t] Nothing

unitaryToOpenQasmGateCall (CS c t {neq}) =
  MkOpenQasmGateCall [] "cs" (Just csGateDefinition) 1 [] [c, t] Nothing

unitaryToOpenQasmGateCall (CSDG c t {neq}) =
  MkOpenQasmGateCall [] "csdg" (Just csdgGateDefinition) 1 [] [c, t] Nothing

unitaryToOpenQasmGateCall (CT c t {neq}) =
  MkOpenQasmGateCall [] "ct" (Just ctGateDefinition) 1 [] [c, t] Nothing

unitaryToOpenQasmGateCall (CTDG c t {neq}) =
  MkOpenQasmGateCall [] "ctdg" (Just ctdgGateDefinition) 1 [] [c, t] Nothing

unitaryToOpenQasmGateCall (CSX c t {neq}) =
  MkOpenQasmGateCall [] "csx" (Just csxGateDefinition) 1 [] [c, t] Nothing

unitaryToOpenQasmGateCall (CSXDG c t {neq}) =
  MkOpenQasmGateCall [] "csxdg" (Just csxdgGateDefinition) 1 [] [c, t] Nothing

-- Controlled parametric rotations / U-family

unitaryToOpenQasmGateCall (CRX th c t {neq}) =
  MkOpenQasmGateCall [] "crx" Nothing 1 [FourPiPeriodic th] [c, t] Nothing

unitaryToOpenQasmGateCall (CRY th c t {neq}) =
  MkOpenQasmGateCall [] "cry" Nothing 1 [FourPiPeriodic th] [c, t] Nothing

unitaryToOpenQasmGateCall (CRZ th c t {neq}) =
  MkOpenQasmGateCall [] "crz" Nothing 1 [FourPiPeriodic th] [c, t] Nothing

unitaryToOpenQasmGateCall (CU1 la c t {neq}) =
  MkOpenQasmGateCall [] "cu1" (Just cu1GateDefinition) 1 [TwoPiPeriodic la] [c, t] Nothing

unitaryToOpenQasmGateCall (CU2 ph la c t {neq}) =
  MkOpenQasmGateCall [] "cu2" (Just cu2GateDefinition) 1
    [FourPiPeriodic ph, FourPiPeriodic la] [c, t] Nothing

unitaryToOpenQasmGateCall (CU3 th ph la c t {neq}) =
  MkOpenQasmGateCall [] "cu3" (Just cu3GateDefinition) 1
    [FourPiPeriodic th, FourPiPeriodic ph, FourPiPeriodic la] [c, t] Nothing

unitaryToOpenQasmGateCall (CU th ph la ga c t {neq}) =
  MkOpenQasmGateCall [] "cu" Nothing 1
    [FourPiPeriodic th, TwoPiPeriodic ph, TwoPiPeriodic la, TwoPiPeriodic ga] [c, t] Nothing

-- Controlled phase gate

unitaryToOpenQasmGateCall (CP la c t {neq}) =
  MkOpenQasmGateCall [] "cp" Nothing 1 [TwoPiPeriodic la] [c, t] Nothing

-- Two-qubit non-controlled interactions

unitaryToOpenQasmGateCall (SWAP a b {neq}) =
  MkOpenQasmGateCall [] "swap" Nothing 0 [] [a, b] Nothing

unitaryToOpenQasmGateCall (RXX th a b {neq}) =
  MkOpenQasmGateCall [] "rxx" (Just rxxGateDefinition) 0 [FourPiPeriodic th] [a, b] Nothing

unitaryToOpenQasmGateCall (RYY th a b {neq}) =
  MkOpenQasmGateCall [] "ryy" (Just ryyGateDefinition) 0 [FourPiPeriodic th] [a, b] Nothing

unitaryToOpenQasmGateCall (RZZ th a b {neq}) =
  MkOpenQasmGateCall [] "rzz" (Just rzzGateDefinition) 0 [FourPiPeriodic th] [a, b] Nothing

unitaryToOpenQasmGateCall (RZX th a b {neq}) =
  MkOpenQasmGateCall [] "rzx" (Just rzxGateDefinition) 0 [FourPiPeriodic th] [a, b] Nothing

-- 3-qubit gates

unitaryToOpenQasmGateCall (CCX c1 c2 t {d12} {d1t} {d2t}) =
  MkOpenQasmGateCall [] "ccx" Nothing 2 [] [c1, c2, t] Nothing

unitaryToOpenQasmGateCall (CSWAP c a b {ab} {ca} {cb}) =
  MkOpenQasmGateCall [] "cswap" Nothing 1 [] [c, a, b] Nothing

-- Generic Controlled wrapper:
-- We FLATTEN all nested controls into:
--   - extra control states at the FRONT of 'ctrls'
--   - extra control qubits at the FRONT of 'qubits'
--
-- So the resulting OpenQasmGateCall has the qubits
--   [all controls] ++ [inner’s qubits]
-- and the ctrls [state for each control] ++ inner.ctrls.
-- The gate name, and so its definition and its own controls, stay the inner
-- gate's, except for U2 and U3, which become the built-in U with their phase
-- (see "U2 and U3 under a Controlled wrapper" above).

unitaryToOpenQasmGateCall (Controlled {k} cs bs inner) =
  { ctrls $= (toList bs ++), qubits $= (toList cs ++) } (controlledGateToOpenQasmGateCall inner)
  where
    controlledGateToOpenQasmGateCall : UnitaryGate n -> OpenQasmGateCall n
    controlledGateToOpenQasmGateCall (U2 phi lambda q) =
      u3AsBuiltInUWithPhase (MkRadians (onePi / 2)) phi lambda q
    controlledGateToOpenQasmGateCall (U3 theta phi lambda q) =
      u3AsBuiltInUWithPhase theta phi lambda q
    controlledGateToOpenQasmGateCall gate = unitaryToOpenQasmGateCall gate

--------------------------------------------------------------------------------
-- OpenQasmGateCall -> OpenQASM 3 statements
--
-- After changing each control's basis, we emit:
--   ctrl @ ... @ negctrl @ gname(theta, ...) q[...], q[...], ...;
-- followed, when shifted angles flip the sign of the gate, by:
--   ctrl @ ... @ negctrl @ ctrl @ gphase(pi) q[...], ...;
-- on the same controls and the gate's own controls, and, when the
-- OpenQasmGateCall has an additional global phase other than 0, by a gphase of
-- that phase on the same controls. Then we undo the basis changes in reverse
-- order.
--
-- Number of ctrl/negctrl = length ctrls
-- Number of leading qubits used as controls = SAME length
--------------------------------------------------------------------------------

controlModifier : QState -> String
controlModifier Zero   = "negctrl @ "
controlModifier One    = "ctrl @ "
controlModifier Plus   = "negctrl @ "
controlModifier Minus  = "ctrl @ "
controlModifier PlusI  = "negctrl @ "
controlModifier MinusI = "ctrl @ "

-- The statements that take a control qubit from the basis of its control state
-- to the computational basis. H maps |+> to |0> and |-> to |1>; for Y-basis
-- controls, S-dagger before H maps |+i> to |0> and |-i> to |1>.
statementsIntoComputationalBasis : QState -> (controlOperand : String) -> List String
statementsIntoComputationalBasis Zero   _              = []
statementsIntoComputationalBasis One    _              = []
statementsIntoComputationalBasis Plus   controlOperand = ["h \{controlOperand};"]
statementsIntoComputationalBasis Minus  controlOperand = ["h \{controlOperand};"]
statementsIntoComputationalBasis PlusI  controlOperand = ["sdg \{controlOperand};", "h \{controlOperand};"]
statementsIntoComputationalBasis MinusI controlOperand = ["sdg \{controlOperand};", "h \{controlOperand};"]

-- The statements that undo statementsIntoComputationalBasis.
statementsOutOfComputationalBasis : QState -> (controlOperand : String) -> List String
statementsOutOfComputationalBasis Zero   _              = []
statementsOutOfComputationalBasis One    _              = []
statementsOutOfComputationalBasis Plus   controlOperand = ["h \{controlOperand};"]
statementsOutOfComputationalBasis Minus  controlOperand = ["h \{controlOperand};"]
statementsOutOfComputationalBasis PlusI  controlOperand = ["h \{controlOperand};", "s \{controlOperand};"]
statementsOutOfComputationalBasis MinusI controlOperand = ["h \{controlOperand};", "s \{controlOperand};"]

-- The operands of a statement, with the space that separates them from the gate
-- name, so a gate without qubits, such as gphase(θ), ends directly with ";".
operandList : List String -> String
operandList []       = ""
operandList operands = " \{joinBy ", " operands}"

-- The statements of an OpenQasmGateCall, with each qubit written by qubitOperand.
public export
gateCallStatements : (qubitOperand : Fin n -> String) -> OpenQasmGateCall n -> List String
gateCallStatements qubitOperand
    (MkOpenQasmGateCall ctrls name _ ownControlCount params qubits additionalGlobalPhase) =
  let
    operands : List String
    operands = map qubitOperand qubits

    -- One modifier per control qubit, in order.
    modifiers : String
    modifiers = concatMap controlModifier ctrls

    parameterList : String
    parameterList =
      case params of
        [] => ""
        _  => "(\{joinBy ", " (map gateAngleToStr params)})"

    -- The gate's own controls, such as the control of crx, act on |1>.
    ownControlStates : List QState
    ownControlStates = replicate ownControlCount One

    -- A gphase that applies its phase where every control of the statement,
    -- and every own control of the gate, holds.
    phaseOnAllControlsStatement : (phase : String) -> String
    phaseOnAllControlsStatement phase =
      let phaseModifiers = concatMap controlModifier (ctrls ++ ownControlStates)
          controlOperands = take (length ctrls + ownControlCount) operands
      in "\{phaseModifiers}gphase(\{phase})\{operandList controlOperands};"

    -- Each shifted 4π-periodic angle flips the sign of the gate once. An odd
    -- number of flips is undone by a phase of π.
    signCorrection : List String
    signCorrection =
      if length (filter flipsGateSign params) `mod` 2 == 1
        then [phaseOnAllControlsStatement "pi"]
        else []

    -- A phase of 0 changes nothing, so it is not written.
    additionalGlobalPhaseStatement : List String
    additionalGlobalPhaseStatement =
      case additionalGlobalPhase of
        Just phase => if phase /= 0 then [phaseOnAllControlsStatement (show phase)] else []
        Nothing    => []

    -- zipWith pairs each control state with the operand of its control qubit,
    -- the leading qubits, and drops the remaining operands.
    controlsIntoComputationalBasis : List String
    controlsIntoComputationalBasis =
      concat (zipWith statementsIntoComputationalBasis ctrls operands)

    controlsOutOfComputationalBasis : List String
    controlsOutOfComputationalBasis =
      concat (reverse (zipWith statementsOutOfComputationalBasis ctrls operands))
  in
    controlsIntoComputationalBasis
      ++ ["\{modifiers}\{name}\{parameterList}\{operandList operands};"]
      ++ signCorrection
      ++ additionalGlobalPhaseStatement
      ++ controlsOutOfComputationalBasis

public export
gateCallToOpenQasm3 :
  {0 n : Nat} ->
  (qubitRegisterName : String) ->
  OpenQasmGateCall n ->
  String
gateCallToOpenQasm3 qubitRegisterName gate =
  joinBy "\n" (gateCallStatements (qasmQubit qubitRegisterName . finToNat) gate)

--------------------------------------------------------------------------------
-- Public entry: UnitaryGate n -> OpenQASM 3 statements
--------------------------------------------------------------------------------

public export
unitaryToOpenQasm3 :
  {0 n : Nat} ->
  (qubitRegisterName : String) ->
  UnitaryGate n ->
  String
unitaryToOpenQasm3 qubitRegisterName u =
  gateCallToOpenQasm3 qubitRegisterName (unitaryToOpenQasmGateCall u)
