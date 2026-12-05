module Compiler.Backend.OpenQASM3.UnitaryGateSerializer

import Data.Fin
import Data.String
import Data.Vect
import Compiler.Backend.OpenQASM3.GateDefinitions
import DSL.Angle   -- Int4PiAngle, etc.
import DSL.Core    -- QState, etc.
import DSL.Gates   -- UnitaryGate, etc.

%default total

--------------------------------------------------------------------------------
-- Operands and angles
--------------------------------------------------------------------------------

-- The operand of the qubit at the given index of a qubit register.
public export
qasmQubit : (qubitRegisterName : String) -> (qubitIndex : Nat) -> String
qasmQubit qubitRegisterName qubitIndex = "\{qubitRegisterName}[\{show qubitIndex}]"

--------------------------------------------------------------------------------
-- Angles as OpenQASM angle values
--
-- The raw value r of a w-bit angle stands for r·π/2^(w-2), where 2^(w-2) is
-- the raw value of π. So the angle is written as that multiple of π, in lowest
-- terms and cast to the OpenQASM angle[w], such as angle[32](3*pi/4).
--
-- An OpenQASM angle[w] is unsigned, with steps of 2π/2^w = π/2^(w-1) that
-- cover [0, 2π). So it holds every w-bit angle exactly once the angle is moved
-- into [0, 2π), and also half of every such angle, such as the phase of U3. A
-- target computes the multiple of π as a double and rounds it to the nearest
-- step. That is exact for 32-bit angles, but a double has too few bits for
-- every 64-bit one.
--------------------------------------------------------------------------------

-- numerator/denominator in lowest terms, for a denominator that is a power of
-- 2: both are halved while the numerator is even.
fractionInLowestTerms : (numerator, denominator : Integer) -> (Integer, Integer)
fractionInLowestTerms numerator denominator =
  if denominator > 1 && numerator `mod` 2 == 0
    then fractionInLowestTerms (numerator `div` 2) (assert_smaller denominator (denominator `div` 2))
    else (numerator, denominator)

-- The angle[width] value numerator·π/denominator, for a denominator that is a
-- power of 2, written as a multiple of π. An integer cannot be cast to an
-- angle, so 0 is written as 0.0.
openQasmAngleToStr : (width : Nat) -> (numerator, denominator : Integer) -> String
openQasmAngleToStr width numerator denominator =
  let multipleOfPi =
        case fractionInLowestTerms numerator denominator of
          (0, _)                  => "0.0"
          (1, 1)                  => "pi"
          (reducedNumerator, 1)   => "\{show reducedNumerator}*pi"
          (1, reducedDenominator) => "pi/\{show reducedDenominator}"
          (reducedNumerator, reducedDenominator) =>
            "\{show reducedNumerator}*pi/\{show reducedDenominator}"
  in "angle[\{show width}](\{multipleOfPi})"

-- An angle of a gate, with the period after which the gate repeats.
--
-- An OpenQASM angle lies in [0, 2π), while DSL angles lie in [-2π, 2π), so a
-- negative angle is written moved up by 2π. Shifting a 4π-periodic angle by 2π
-- flips the sign of its gate, and once the gate is controlled that sign is an
-- observable relative phase. So the statement of a gate with a shifted
-- 4π-periodic angle is followed by a ctrl @ gphase(pi) that restores the sign.
public export
data GateAngle angle
  = -- Shifting the angle by 2π leaves the gate unchanged.
    TwoPiPeriodic angle
  | -- Shifting the angle by 2π flips the sign of the gate.
    FourPiPeriodic angle

-- The raw value of an angle moved into [0, 2π), and whether moving it shifted
-- it by 2π.
record AngleInOpenQasmRange where
  constructor MkAngleInOpenQasmRange
  rawAngleInRange : Integer
  shiftedByTwoPi : Bool

-- A negative angle moves up by 2π, which keeps its raw value exact. A target
-- computes the written multiple of π, k*pi/d, as a double. k/d is the raw
-- value over that of π, reduced by a power of 2, so it is the same double as
-- the one computed here from the raw values. Only an angle wider than 53 bits
-- can lie so close below 2π that this double is 2π, which the target stores as
-- 0. Such an angle is within rounding of 0, so it is written as 0, shifted by
-- 2π once more.
angleInOpenQasmRange : Int4PiAngle angle => angle -> AngleInOpenQasmRange
angleInOpenQasmRange theta =
  let rawAngleOfPi : Integer
      rawAngleOfPi = rawAngle (the angle piAngle)
      shiftedByTwoPi = rawAngle theta < 0
      rawAngleInRange : Integer
      rawAngleInRange =
        if shiftedByTwoPi then rawAngle theta + 2 * rawAngleOfPi else rawAngle theta
      radiansComputedByTarget : Double
      radiansComputedByTarget = cast rawAngleInRange / cast rawAngleOfPi * Prelude.pi
  in if radiansComputedByTarget < 2 * Prelude.pi
       then MkAngleInOpenQasmRange rawAngleInRange shiftedByTwoPi
       else MkAngleInOpenQasmRange 0 (not shiftedByTwoPi)

-- An angle, moved into [0, 2π), as an OpenQASM angle value.
public export
angleToStr : Int4PiAngle angle => angle -> String
angleToStr theta =
  openQasmAngleToStr
    (angleBitWidth {angle})
    (rawAngleInRange (angleInOpenQasmRange theta))
    (rawAngle (the angle piAngle))

-- The angle of a gate angle. Both periods write it the same way; the period
-- decides only whether moving the angle flips the sign of the gate.
gateAngleValue : GateAngle angle -> angle
gateAngleValue (TwoPiPeriodic theta)  = theta
gateAngleValue (FourPiPeriodic theta) = theta

flipsGateSign : Int4PiAngle angle => GateAngle angle -> Bool
flipsGateSign (TwoPiPeriodic _)      = False
flipsGateSign (FourPiPeriodic theta) = shiftedByTwoPi (angleInOpenQasmRange theta)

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
-- additionalGlobalPhase: a phase that the gate has on top of gname(params),
-- such as the phase of u3 when the gate is written with the built-in U, as the
-- p of p·π/2^(w-1), with p in [0, 2^w) for a phase in [0, 2π), where w is the
-- bit width of the angle type; Nothing for a gate that gname(params) states in
-- full. Under controls this phase is relative, so it is written as a gphase on
-- the same controls as the sign correction.
--------------------------------------------------------------------------------

public export
record OpenQasmGateCall (angle : Type) (n : Nat) where
  constructor MkOpenQasmGateCall
  ctrls                 : List QState
  gname                 : String
  gateDefinition        : Maybe String
  ownControlCount       : Nat
  params                : List (GateAngle angle)
  qubits                : List (Fin n)
  additionalGlobalPhase : Maybe Integer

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
-- is U3(π/2, φ, λ). With r the sum of the raw values of the angles, the phase
-- is -r·π/2^(w-1), exactly, and 2π is 2^w·π/2^(w-1), 4 times the raw value of
-- π.
u3AsBuiltInUWithPhase :
  Int4PiAngle angle => (theta, phi, lambda : angle) -> (qubit : Fin n) -> OpenQasmGateCall angle n
u3AsBuiltInUWithPhase theta phi lambda qubit =
  let rawAngleSum = rawAngle theta + rawAngle phi + rawAngle lambda
  in MkOpenQasmGateCall [] "U" Nothing 0
       [TwoPiPeriodic theta, TwoPiPeriodic phi, TwoPiPeriodic lambda] [qubit]
       (Just (negate rawAngleSum `mod` (4 * rawAngle (the angle piAngle))))

--------------------------------------------------------------------------------
-- Flatten UnitaryGate (including Controlled wrapper) into OpenQasmGateCall
--------------------------------------------------------------------------------

public export
unitaryToOpenQasmGateCall : Int4PiAngle angle => UnitaryGate angle n -> OpenQasmGateCall angle n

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
    controlledGateToOpenQasmGateCall : UnitaryGate angle n -> OpenQasmGateCall angle n
    controlledGateToOpenQasmGateCall (U2 phi lambda q) =
      u3AsBuiltInUWithPhase halfPiAngle phi lambda q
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
gateCallStatements :
  Int4PiAngle angle => (qubitOperand : Fin n -> String) -> OpenQasmGateCall angle n -> List String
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
        _  => "(\{joinBy ", " (map (angleToStr . gateAngleValue) params)})"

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
    --
    -- TODO: the phase is written as a multiple of π/2^(w-1), half a step of a
    -- w-bit angle. When the raw angles of a 64-bit U2 or U3 add up to an odd
    -- number, the fraction keeps the denominator 2^63, and its numerator can
    -- reach 2^64 - 1. Both exceed the largest signed 64-bit integer, and
    -- OpenQASM leaves the width of integer literals, and what happens when
    -- they overflow, to the target. A target with 64-bit integers may reject
    -- the program, or wrap both numbers, which negates the phase. For example,
    -- a controlled U3 with the raw angles 1, 2^61 and 0 has the phase 7π/4,
    -- written as 16140901064495857663*pi/9223372036854775808. For 32-bit
    -- angles the numbers fit in 64 bits but not in 32. Writing such numbers
    -- as float literals would give the target the same double, since it
    -- computes the multiple of π as a double anyway.
    additionalGlobalPhaseStatement : List String
    additionalGlobalPhaseStatement =
      case additionalGlobalPhase of
        Just phase =>
          if phase /= 0
            then [ phaseOnAllControlsStatement
                     (openQasmAngleToStr (angleBitWidth {angle}) phase (2 * rawAngle (the angle piAngle))) ]
            else []
        Nothing => []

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
  Int4PiAngle angle =>
  {0 n : Nat} ->
  (qubitRegisterName : String) ->
  OpenQasmGateCall angle n ->
  String
gateCallToOpenQasm3 qubitRegisterName gate =
  joinBy "\n" (gateCallStatements (qasmQubit qubitRegisterName . finToNat) gate)

--------------------------------------------------------------------------------
-- Public entry: UnitaryGate angle n -> OpenQASM 3 statements
--------------------------------------------------------------------------------

public export
unitaryToOpenQasm3 :
  Int4PiAngle angle =>
  {0 n : Nat} ->
  (qubitRegisterName : String) ->
  UnitaryGate angle n ->
  String
unitaryToOpenQasm3 qubitRegisterName u =
  gateCallToOpenQasm3 qubitRegisterName (unitaryToOpenQasmGateCall u)
