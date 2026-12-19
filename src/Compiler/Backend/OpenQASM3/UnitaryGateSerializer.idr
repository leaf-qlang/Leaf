module Compiler.Backend.OpenQASM3.UnitaryGateSerializer

import Data.Bits
import Data.Fin
import Data.String
import Data.Vect
import Compiler.Backend.OpenQASM3.GateDefinitions
import DSL.Angle   -- Angle, etc.
import DSL.Classical   -- ClassicalContext, etc.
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
-- An angle numerator·π/denominator is written as that multiple of π, cast to
-- the OpenQASM angle[w] of its bit width, such as angle[32](3*pi/7). An
-- OpenQASM angle[w] is unsigned, with steps of 2π/2^w that cover [0, 2π). A
-- target computes the multiple of π as a double and rounds it to the nearest
-- step, so the written angle is exact only up to that rounding.
--------------------------------------------------------------------------------

-- The angle[width] value numerator·π/denominator, for a fraction in lowest
-- terms, written as a multiple of π. An integer cannot be cast to an angle, so
-- 0 is written as 0.0.
openQasmAngleToStr : (width : Nat) -> (numerator, denominator : Integer) -> String
openQasmAngleToStr width numerator denominator =
  let multipleOfPi =
        case (numerator, denominator) of
          (0, _) => "0.0"
          (1, 1) => "pi"
          (_, 1) => "\{show numerator}*pi"
          (1, _) => "pi/\{show denominator}"
          _      => "\{show numerator}*pi/\{show denominator}"
  in "angle[\{show width}](\{multipleOfPi})"

-- An angle of a gate, with the period after which the gate repeats, and the
-- bit width that the angle is written with.
--
-- An OpenQASM angle lies in [0, 2π), while DSL angles lie in [-2π, 2π), so a
-- negative angle is written moved up by 2π. Shifting a 4π-periodic angle by 2π
-- flips the sign of its gate, and once the gate is controlled that sign is an
-- observable relative phase. So the statement of a gate with a shifted
-- 4π-periodic angle is followed by a ctrl @ gphase(pi) that restores the sign.
public export
data GateAngle : Type where
  -- Shifting the angle by 2pi leaves the gate unchanged.
  TwoPiPeriodic : {bitWidth : Nat} -> Angle bitWidth -> GateAngle
  -- Shifting the angle by 2pi flips the sign of the gate.
  FourPiPeriodic : {bitWidth : Nat} -> Angle bitWidth -> GateAngle

-- The numerator of an angle moved into [0, 2π), over the denominator of the
-- angle, and whether moving it shifted it by 2π.
record AngleInOpenQasmRange where
  constructor MkAngleInOpenQasmRange
  numeratorInRange : Integer
  shiftedByTwoPi : Bool

-- An angle is negative exactly when its numerator is. Moving a negative angle
-- up by 2π adds 2 to numerator/denominator, which keeps the fraction in lowest
-- terms.
--
-- The target rounds an angle[w] to the nearest step of 2π/2^w. An angle within
-- half a step below 2π rounds to 2π, which the target stores as 0: a second
-- shift by 2π. So such an angle is written as 0, shifted by 2π once more, and
-- the target has no boundary case left to round, not even a tie. That is the
-- case when n/d >= 2 - 2^-w, for the numerator n moved into range and the
-- denominator d. The target also computes the written multiple of pi as a
-- double, which for a width above about 50 bits can be 2pi for an angle more
-- than half a step below 2pi. The double computed here is the one of the
-- written expression: OpenQASM groups k*pi/d as (k*pi)/d, and so does Idris
-- for the computation below. Multiplying or dividing by 1 is exact, so the
-- computation also matches the written forms pi/d and k*pi. Only the use of
-- doubles by the target is assumed.
angleInOpenQasmRange : {bitWidth : Nat} -> Angle bitWidth -> AngleInOpenQasmRange
angleInOpenQasmRange theta =
  let shiftedByTwoPi = numerator theta < 0
      numeratorInRange =
        if shiftedByTwoPi then numerator theta + 2 * denominator theta else numerator theta
      stepsInTwoPi : Integer
      stepsInTwoPi = shiftL 1 bitWidth
      roundsUpToTwoPi =
        numeratorInRange * stepsInTwoPi >= (2 * stepsInTwoPi - 1) * denominator theta
      radiansComputedByTarget : Double
      radiansComputedByTarget = cast numeratorInRange * Prelude.pi / cast (denominator theta)
  in if roundsUpToTwoPi || radiansComputedByTarget >= 2 * Prelude.pi
       then MkAngleInOpenQasmRange 0 (not shiftedByTwoPi)
       else MkAngleInOpenQasmRange numeratorInRange shiftedByTwoPi

-- An angle, moved into [0, 2π), as an OpenQASM angle value.
public export
angleToStr : {bitWidth : Nat} -> Angle bitWidth -> String
angleToStr theta =
  openQasmAngleToStr bitWidth (numeratorInRange (angleInOpenQasmRange theta)) (denominator theta)

-- A gate angle as an OpenQASM angle value. Both periods write it the same way;
-- the period decides only whether moving the angle flips the sign of the gate.
gateAngleToStr : GateAngle -> String
gateAngleToStr (TwoPiPeriodic theta)  = angleToStr theta
gateAngleToStr (FourPiPeriodic theta) = angleToStr theta

flipsGateSign : GateAngle -> Bool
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
-- such as the phase of u3 when the gate is written with the built-in U;
-- Nothing for a gate that gname(params) states in full. Under controls this
-- phase is relative, so it is written as a gphase on the same controls as the
-- sign correction.
--
-- The record is abstract: other modules get an OpenQasmGateCall only from
-- unitaryToOpenQasmGateCall, whose ApplyGate carries the proof that the wires
-- are distinct. So the qubits of every gate call are distinct, and its
-- controls are among them.
--------------------------------------------------------------------------------

export
record OpenQasmGateCall (n : Nat) where
  constructor MkOpenQasmGateCall
  ctrls                 : List QState
  gname                 : String
  gateDefinition        : Maybe String
  ownControlCount       : Nat
  params                : List GateAngle
  qubits                : List (Fin n)
  additionalGlobalPhase : Maybe (phaseBitWidth : Nat ** Angle phaseBitWidth)

-- The definition that a program needs for the gate call (see gateDefinition
-- above). The record is abstract, so other modules read it through this.
export
gateDefinitionRequiredBy : OpenQasmGateCall n -> Maybe String
gateDefinitionRequiredBy gateCall = gateDefinition gateCall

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

-- The phase -(θ+φ+λ)/2 of U3(θ, φ, λ), with the bit width of θ. The sum is a
-- fraction whose denominator is the product of the three denominators. In
-- lowest terms, the phase is exact if its denominator is at most
-- largestAngleDenominator, and otherwise rounded to the nearest multiple of
-- π/largestAngleDenominator, halfway cases up. That is an error of at most
-- π/2^63, one step of an angle[64]. The denominator is positive, so the crash
-- cannot happen; Idris cannot prove this about Integer arithmetic.
u3Phase : (theta : Angle thetaBitWidth) -> (phi : Angle phiBitWidth) -> (lambda : Angle lambdaBitWidth) ->
          Angle thetaBitWidth
u3Phase theta@(MkAngle _ _ _ _ _ _ validBitWidth) phi lambda =
  let sumNumerator =
        numerator theta * denominator phi * denominator lambda
          + numerator phi * denominator theta * denominator lambda
          + numerator lambda * denominator theta * denominator phi
      sumDenominator = 2 * denominator theta * denominator phi * denominator lambda
      commonDivisor = greatestCommonDivisor sumNumerator sumDenominator
      phaseNumerator = negate sumNumerator `div` commonDivisor
      phaseDenominator = sumDenominator `div` commonDivisor
      roundedPhaseNumerator =
        (2 * phaseNumerator * largestAngleDenominator + phaseDenominator) `div` (2 * phaseDenominator)
  in case (soIfTrue (phaseDenominator > 0), soIfTrue (phaseDenominator <= largestAngleDenominator)) of
       (Just denominatorPos, Just denominatorBounded) =>
         angleFromFractionOfPi thetaBitWidth phaseNumerator phaseDenominator
       (Just _, Nothing) =>
         angleFromFractionOfPi thetaBitWidth roundedPhaseNumerator largestAngleDenominator
       (Nothing, _) => assert_total (idris_crash "u3Phase: the product of positive denominators is not positive")

-- U3(θ, φ, λ) as the built-in U(θ, φ, λ) with the phase -(θ+φ+λ)/2. U2(φ, λ)
-- is U3(π/2, φ, λ).
u3AsBuiltInUWithPhase : {thetaBitWidth, phiBitWidth, lambdaBitWidth : Nat} ->
                        (theta : Angle thetaBitWidth) -> (phi : Angle phiBitWidth) -> (lambda : Angle lambdaBitWidth) ->
                        (qubit : Fin n) -> OpenQasmGateCall n
u3AsBuiltInUWithPhase theta phi lambda qubit =
  MkOpenQasmGateCall [] "U" Nothing 0
    [TwoPiPeriodic theta, TwoPiPeriodic phi, TwoPiPeriodic lambda] [qubit]
    (Just (thetaBitWidth ** u3Phase theta phi lambda))

--------------------------------------------------------------------------------
-- Angle expressions without variables
--
-- An angle expression that reads no variable is evaluated when the serializer
-- runs, and its gate is written with the resulting angle like any constant
-- angle: through GateAngle, angleToStr, the sign correction and u3Phase. The
-- value of an expression that reads a variable is known only when the OpenQASM
-- program runs, and such an expression is not written yet (see "TODO: writing
-- AngleExpr angles" below).
--
-- The expression is evaluated exactly, and only its value is rounded to an
-- Angle. Rounding after each step would let Times multiply the rounding error,
-- and would make the result depend on how the expression is grouped.
--------------------------------------------------------------------------------

-- An angle numerator*pi/denominator, kept modulo 4pi in [-2pi, 2pi) and in
-- lowest terms like an Angle, but whose denominator may exceed
-- largestAngleDenominator, so that no step of an evaluation loses anything.
record ExactAngle (bitWidth : Nat) where
  constructor MkExactAngle
  exactNumerator : Integer
  exactDenominator : Integer
  0 validExactBitWidth : So (bitWidth >= 32 && bitWidth <= 64)

-- The exact angle numerator*pi/denominator, for a positive denominator, reduced
-- modulo 4pi into [-2pi, 2pi) and to lowest terms, as angleFromFractionOfPi
-- reduces an Angle, but with no bound on the denominator.
exactAngleFromFractionOfPi :
  (0 validBitWidth : So (bitWidth >= 32 && bitWidth <= 64)) ->
  (numerator, denominator : Integer) -> ExactAngle bitWidth
exactAngleFromFractionOfPi validBitWidth numerator denominator =
  let numeratorInRange = (numerator + 2 * denominator) `mod` (4 * denominator) - 2 * denominator
      commonDivisor = greatestCommonDivisor numeratorInRange denominator
  in MkExactAngle (numeratorInRange `div` commonDivisor) (denominator `div` commonDivisor) validBitWidth

-- The exact value of an expression without variables; Nothing for an
-- expression that reads a variable.
exactAngleOf : AngleExpr ctx bitWidth -> Maybe (ExactAngle bitWidth)
exactAngleOf (Const (MkAngle numerator denominator _ _ _ _ validBitWidth)) =
  Just (MkExactAngle numerator denominator validBitWidth)
exactAngleOf (Var _) = Nothing
exactAngleOf (Neg angle) = do
  MkExactAngle numerator denominator validBitWidth <- exactAngleOf angle
  pure (exactAngleFromFractionOfPi validBitWidth (negate numerator) denominator)
exactAngleOf (Add left right) = do
  MkExactAngle leftNumerator leftDenominator validBitWidth <- exactAngleOf left
  MkExactAngle rightNumerator rightDenominator _ <- exactAngleOf right
  pure (exactAngleFromFractionOfPi validBitWidth
          (leftNumerator * rightDenominator + rightNumerator * leftDenominator)
          (leftDenominator * rightDenominator))
exactAngleOf (Times multiplier angle) = do
  MkExactAngle numerator denominator validBitWidth <- exactAngleOf angle
  pure (exactAngleFromFractionOfPi validBitWidth (multiplier * numerator) denominator)

-- An exact angle as an Angle: exact if its denominator is at most
-- largestAngleDenominator, and otherwise rounded to the nearest multiple of
-- pi/largestAngleDenominator, halfway cases up, as in u3Phase. The denominator
-- of an exact angle is positive, so the crash cannot happen; Idris cannot prove
-- this about Integer arithmetic.
angleRoundedToLargestDenominator : ExactAngle bitWidth -> Angle bitWidth
angleRoundedToLargestDenominator (MkExactAngle numerator denominator validBitWidth) =
  let roundedNumerator =
        (2 * numerator * largestAngleDenominator + denominator) `div` (2 * denominator)
  in case (soIfTrue (denominator > 0), soIfTrue (denominator <= largestAngleDenominator)) of
       (Just denominatorPos, Just denominatorBounded) =>
         angleFromFractionOfPi bitWidth numerator denominator
       (Just _, Nothing) =>
         angleFromFractionOfPi bitWidth roundedNumerator largestAngleDenominator
       (Nothing, _) =>
         assert_total (idris_crash "angleRoundedToLargestDenominator: the denominator of an exact angle is not positive")

-- The angle of an expression without variables, evaluated exactly and rounded
-- once at the end; Nothing for an expression that reads a variable.
constantAngleOf : AngleExpr ctx bitWidth -> Maybe (Angle bitWidth)
constantAngleOf expression = map angleRoundedToLargestDenominator (exactAngleOf expression)

--------------------------------------------------------------------------------
-- TODO: writing AngleExpr angles
--
-- Gate angles are AngleExpr ctx w values. An expression without variables is
-- written as its constant angle (see "Angle expressions without variables"
-- above), but an expression that reads a variable is not written yet. Until it
-- is, a gate with such an angle is written as a call of a gate named
-- TODO_AngleExpr_<gate name>, without parameters. No OpenQASM program defines
-- such a gate, so the output is obviously not a valid program.
--
-- The plan for writing an AngleExpr:
--
-- The problem is the 4pi period. A DSL angle is kept modulo 4pi, but an
-- OpenQASM angle[w] holds an angle modulo 2pi. For a constant angle, the
-- serializer decides when it runs whether moving the angle into [0, 2pi)
-- shifted it by 2pi. For a 4pi-periodic gate it then adds a ctrl @ gphase(pi)
-- that restores the sign of the gate (see GateAngle). The value of an angle
-- variable is known only when the OpenQASM program runs, so the serializer
-- cannot make that decision for it.
--
-- 1. An expression without variables is evaluated to an Angle when the
--    serializer runs, and written exactly as before: through GateAngle,
--    angleToStr, the sign correction and u3Phase. The output for circuits
--    whose angles are all constant does not change. This step is done: see
--    constantAngleOf.
--
-- 2. An angle variable of type AngleTy w is an OpenQASM angle[w] that holds
--    HALF the angle: theta/2 for the angle theta. theta/2 modulo 2pi gives
--    theta modulo 4pi, and the steps of an angle[w], 2pi/2^w, are half the
--    steps of a w-bit DSL angle, 4pi/2^w. So the half holds the angle exactly.
--
-- 3. AngleExpr only negates, adds and multiplies by integers, so the half of an
--    expression is the same expression built from the halves of its parts:
--
--      Var v      is written as  the name of the OpenQASM variable of v
--      Const c    is written as  the angle[w] value of c/2
--      Neg e      is written as  -(e)
--      Add a b    is written as  (a + b)
--      Times k e  is written as  k*(e)
--
--    Nothing is divided, so the pitfall of -theta/2, which OpenQASM reads as
--    (-theta)/2, cannot arise. All operands of an expression have its width,
--    which is the width of the gate parameter, so no operand needs a cast.
--
-- 4. A 2pi-periodic parameter, such as the parameter of p, gphase or u1, is
--    given 2*(h) for the written half h. Doubling an angle[w] wraps it modulo
--    2pi, which the parameter does not notice.
--
-- 5. A 4pi-periodic gate, such as rx, ry, rz, crx, u2, u3, rxx or rzz, is
--    called through a named definition in GateDefinitions that takes the half
--    angle h. Inside it, every angle is 2pi-periodic, so the gate needs no
--    sign correction. For example:
--
--      rz(theta)   is  gphase(-h); p(2*h)
--      rx(theta)   is  h; rz(theta); h
--      ry(theta)   is  sdg; rx(theta); s
--      crz(theta)  is  p(-h) on the control; cp(2*h) on control and target
--
--    Under a control, ctrl @ gphase(-h) is p(-h) on the control, so the same
--    definitions serve the controlled gates. The phase -(theta+phi+lambda)/2
--    of u3 becomes -(h_theta + h_phi + h_lambda), which is exact and needs
--    none of the rounding of u3Phase.
--
-- Open questions:
--
--   - A top-level input angle[w] holds an angle modulo 2pi, so it cannot fill
--     a variable that holds half an angle without ambiguity. Either an input
--     angle holds the half angle, or input angles are only allowed where a
--     gate repeats every 2pi.
--   - unitaryToOpenQasmGateCall needs the names of the OpenQASM variables in
--     scope, such as the OpenQasmVariablesInScope ctx of CircuitSerializer.
--     That changes its signature and the signature of unitaryToOpenQasm3.
--------------------------------------------------------------------------------

--------------------------------------------------------------------------------
-- Flatten UnitaryGate (including Controlled wrapper) into OpenQasmGateCall
--------------------------------------------------------------------------------

-- Private: its wires carry no proof that they are distinct, so clients go
-- through unitaryToOpenQasmGateCall, whose ApplyGate carries that proof.
gateKindToOpenQasmGateCall : GateKind ctx arity -> Vect arity (Fin n) -> OpenQasmGateCall n

-- 1-qubit (Clifford + T and friends)

gateKindToOpenQasmGateCall Id [q]    = MkOpenQasmGateCall [] "id"   Nothing 0 [] [q] Nothing
gateKindToOpenQasmGateCall X [q]     = MkOpenQasmGateCall [] "x"    Nothing 0 [] [q] Nothing
gateKindToOpenQasmGateCall Y [q]     = MkOpenQasmGateCall [] "y"    Nothing 0 [] [q] Nothing
gateKindToOpenQasmGateCall Z [q]     = MkOpenQasmGateCall [] "z"    Nothing 0 [] [q] Nothing
gateKindToOpenQasmGateCall H [q]     = MkOpenQasmGateCall [] "h"    Nothing 0 [] [q] Nothing
gateKindToOpenQasmGateCall S [q]     = MkOpenQasmGateCall [] "s"    Nothing 0 [] [q] Nothing
gateKindToOpenQasmGateCall SDG [q]   = MkOpenQasmGateCall [] "sdg"  Nothing 0 [] [q] Nothing
gateKindToOpenQasmGateCall T [q]     = MkOpenQasmGateCall [] "t"    Nothing 0 [] [q] Nothing
gateKindToOpenQasmGateCall TDG [q]   = MkOpenQasmGateCall [] "tdg"  Nothing 0 [] [q] Nothing
gateKindToOpenQasmGateCall SX [q]    = MkOpenQasmGateCall [] "sx"   Nothing 0 [] [q] Nothing
gateKindToOpenQasmGateCall SXDG [q]  =
  MkOpenQasmGateCall [] "sxdg" (Just sxdgGateDefinition) 0 [] [q] Nothing

-- Parametric 1-qubit rotations

gateKindToOpenQasmGateCall (RX th) [q] =
  case constantAngleOf th of
    Just theta => MkOpenQasmGateCall [] "rx" Nothing 0 [FourPiPeriodic theta] [q] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    Nothing => MkOpenQasmGateCall [] "TODO_AngleExpr_rx" Nothing 0 [] [q] Nothing

gateKindToOpenQasmGateCall (RY th) [q] =
  case constantAngleOf th of
    Just theta => MkOpenQasmGateCall [] "ry" Nothing 0 [FourPiPeriodic theta] [q] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    Nothing => MkOpenQasmGateCall [] "TODO_AngleExpr_ry" Nothing 0 [] [q] Nothing

gateKindToOpenQasmGateCall (RZ th) [q] =
  case constantAngleOf th of
    Just theta => MkOpenQasmGateCall [] "rz" Nothing 0 [FourPiPeriodic theta] [q] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    Nothing => MkOpenQasmGateCall [] "TODO_AngleExpr_rz" Nothing 0 [] [q] Nothing

-- U-family

gateKindToOpenQasmGateCall (U th ph la) [q] =
  case (constantAngleOf th, constantAngleOf ph, constantAngleOf la) of
    (Just theta, Just phi, Just lambda) =>
      MkOpenQasmGateCall [] "U" Nothing 0
        [TwoPiPeriodic theta, TwoPiPeriodic phi, TwoPiPeriodic lambda] [q] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    _ => MkOpenQasmGateCall [] "TODO_AngleExpr_U" Nothing 0 [] [q] Nothing

gateKindToOpenQasmGateCall (U1 la) [q] =
  case constantAngleOf la of
    Just lambda => MkOpenQasmGateCall [] "u1" Nothing 0 [TwoPiPeriodic lambda] [q] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    Nothing => MkOpenQasmGateCall [] "TODO_AngleExpr_u1" Nothing 0 [] [q] Nothing

gateKindToOpenQasmGateCall (U2 ph la) [q] =
  case (constantAngleOf ph, constantAngleOf la) of
    (Just phi, Just lambda) =>
      MkOpenQasmGateCall [] "u2" Nothing 0 [FourPiPeriodic phi, FourPiPeriodic lambda] [q] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    _ => MkOpenQasmGateCall [] "TODO_AngleExpr_u2" Nothing 0 [] [q] Nothing

gateKindToOpenQasmGateCall (U3 th ph la) [q] =
  case (constantAngleOf th, constantAngleOf ph, constantAngleOf la) of
    (Just theta, Just phi, Just lambda) =>
      MkOpenQasmGateCall [] "u3" Nothing 0
        [FourPiPeriodic theta, FourPiPeriodic phi, FourPiPeriodic lambda] [q] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    _ => MkOpenQasmGateCall [] "TODO_AngleExpr_u3" Nothing 0 [] [q] Nothing

-- Global phase: no qubit operands

gateKindToOpenQasmGateCall (GPHASE th) [] =
  case constantAngleOf th of
    Just theta => MkOpenQasmGateCall [] "gphase" Nothing 0 [TwoPiPeriodic theta] [] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    Nothing => MkOpenQasmGateCall [] "TODO_AngleExpr_gphase" Nothing 0 [] [] Nothing

-- P (phase) gate is equivalent to controlled GPHASE(λ)

gateKindToOpenQasmGateCall (P la) [q] =
  case constantAngleOf la of
    Just lambda => MkOpenQasmGateCall [] "p" Nothing 0 [TwoPiPeriodic lambda] [q] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    Nothing => MkOpenQasmGateCall [] "TODO_AngleExpr_p" Nothing 0 [] [q] Nothing

-- 2-qubit gates

gateKindToOpenQasmGateCall CX [c, t] =
  MkOpenQasmGateCall [] "cx" Nothing 1 [] [c, t] Nothing

gateKindToOpenQasmGateCall CY [c, t] =
  MkOpenQasmGateCall [] "cy" Nothing 1 [] [c, t] Nothing

gateKindToOpenQasmGateCall CZ [c, t] =
  MkOpenQasmGateCall [] "cz" Nothing 1 [] [c, t] Nothing

gateKindToOpenQasmGateCall CH [c, t] =
  MkOpenQasmGateCall [] "ch" Nothing 1 [] [c, t] Nothing

gateKindToOpenQasmGateCall CS [c, t] =
  MkOpenQasmGateCall [] "cs" (Just csGateDefinition) 1 [] [c, t] Nothing

gateKindToOpenQasmGateCall CSDG [c, t] =
  MkOpenQasmGateCall [] "csdg" (Just csdgGateDefinition) 1 [] [c, t] Nothing

gateKindToOpenQasmGateCall CT [c, t] =
  MkOpenQasmGateCall [] "ct" (Just ctGateDefinition) 1 [] [c, t] Nothing

gateKindToOpenQasmGateCall CTDG [c, t] =
  MkOpenQasmGateCall [] "ctdg" (Just ctdgGateDefinition) 1 [] [c, t] Nothing

gateKindToOpenQasmGateCall CSX [c, t] =
  MkOpenQasmGateCall [] "csx" (Just csxGateDefinition) 1 [] [c, t] Nothing

gateKindToOpenQasmGateCall CSXDG [c, t] =
  MkOpenQasmGateCall [] "csxdg" (Just csxdgGateDefinition) 1 [] [c, t] Nothing

-- Controlled parametric rotations / U-family

gateKindToOpenQasmGateCall (CRX th) [c, t] =
  case constantAngleOf th of
    Just theta => MkOpenQasmGateCall [] "crx" Nothing 1 [FourPiPeriodic theta] [c, t] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    Nothing => MkOpenQasmGateCall [] "TODO_AngleExpr_crx" Nothing 1 [] [c, t] Nothing

gateKindToOpenQasmGateCall (CRY th) [c, t] =
  case constantAngleOf th of
    Just theta => MkOpenQasmGateCall [] "cry" Nothing 1 [FourPiPeriodic theta] [c, t] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    Nothing => MkOpenQasmGateCall [] "TODO_AngleExpr_cry" Nothing 1 [] [c, t] Nothing

gateKindToOpenQasmGateCall (CRZ th) [c, t] =
  case constantAngleOf th of
    Just theta => MkOpenQasmGateCall [] "crz" Nothing 1 [FourPiPeriodic theta] [c, t] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    Nothing => MkOpenQasmGateCall [] "TODO_AngleExpr_crz" Nothing 1 [] [c, t] Nothing

gateKindToOpenQasmGateCall (CU1 la) [c, t] =
  case constantAngleOf la of
    Just lambda =>
      MkOpenQasmGateCall [] "cu1" (Just cu1GateDefinition) 1 [TwoPiPeriodic lambda] [c, t] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    Nothing => MkOpenQasmGateCall [] "TODO_AngleExpr_cu1" Nothing 1 [] [c, t] Nothing

gateKindToOpenQasmGateCall (CU2 ph la) [c, t] =
  case (constantAngleOf ph, constantAngleOf la) of
    (Just phi, Just lambda) =>
      MkOpenQasmGateCall [] "cu2" (Just cu2GateDefinition) 1
        [FourPiPeriodic phi, FourPiPeriodic lambda] [c, t] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    _ => MkOpenQasmGateCall [] "TODO_AngleExpr_cu2" Nothing 1 [] [c, t] Nothing

gateKindToOpenQasmGateCall (CU3 th ph la) [c, t] =
  case (constantAngleOf th, constantAngleOf ph, constantAngleOf la) of
    (Just theta, Just phi, Just lambda) =>
      MkOpenQasmGateCall [] "cu3" (Just cu3GateDefinition) 1
        [FourPiPeriodic theta, FourPiPeriodic phi, FourPiPeriodic lambda] [c, t] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    _ => MkOpenQasmGateCall [] "TODO_AngleExpr_cu3" Nothing 1 [] [c, t] Nothing

gateKindToOpenQasmGateCall (CU th ph la ga) [c, t] =
  case (constantAngleOf th, constantAngleOf ph, constantAngleOf la, constantAngleOf ga) of
    (Just theta, Just phi, Just lambda, Just gamma) =>
      MkOpenQasmGateCall [] "cu" Nothing 1
        [FourPiPeriodic theta, TwoPiPeriodic phi, TwoPiPeriodic lambda, TwoPiPeriodic gamma] [c, t] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    _ => MkOpenQasmGateCall [] "TODO_AngleExpr_cu" Nothing 1 [] [c, t] Nothing

-- Controlled phase gate

gateKindToOpenQasmGateCall (CP la) [c, t] =
  case constantAngleOf la of
    Just lambda => MkOpenQasmGateCall [] "cp" Nothing 1 [TwoPiPeriodic lambda] [c, t] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    Nothing => MkOpenQasmGateCall [] "TODO_AngleExpr_cp" Nothing 1 [] [c, t] Nothing

-- Two-qubit non-controlled interactions

gateKindToOpenQasmGateCall SWAP [a, b] =
  MkOpenQasmGateCall [] "swap" Nothing 0 [] [a, b] Nothing

gateKindToOpenQasmGateCall (RXX th) [a, b] =
  case constantAngleOf th of
    Just theta =>
      MkOpenQasmGateCall [] "rxx" (Just rxxGateDefinition) 0 [FourPiPeriodic theta] [a, b] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    Nothing => MkOpenQasmGateCall [] "TODO_AngleExpr_rxx" Nothing 0 [] [a, b] Nothing

gateKindToOpenQasmGateCall (RYY th) [a, b] =
  case constantAngleOf th of
    Just theta =>
      MkOpenQasmGateCall [] "ryy" (Just ryyGateDefinition) 0 [FourPiPeriodic theta] [a, b] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    Nothing => MkOpenQasmGateCall [] "TODO_AngleExpr_ryy" Nothing 0 [] [a, b] Nothing

gateKindToOpenQasmGateCall (RZZ th) [a, b] =
  case constantAngleOf th of
    Just theta =>
      MkOpenQasmGateCall [] "rzz" (Just rzzGateDefinition) 0 [FourPiPeriodic theta] [a, b] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    Nothing => MkOpenQasmGateCall [] "TODO_AngleExpr_rzz" Nothing 0 [] [a, b] Nothing

gateKindToOpenQasmGateCall (RZX th) [a, b] =
  case constantAngleOf th of
    Just theta =>
      MkOpenQasmGateCall [] "rzx" (Just rzxGateDefinition) 0 [FourPiPeriodic theta] [a, b] Nothing
    -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
    Nothing => MkOpenQasmGateCall [] "TODO_AngleExpr_rzx" Nothing 0 [] [a, b] Nothing

-- 3-qubit gates

gateKindToOpenQasmGateCall CCX [c1, c2, t] =
  MkOpenQasmGateCall [] "ccx" Nothing 2 [] [c1, c2, t] Nothing

gateKindToOpenQasmGateCall CSWAP [c, a, b] =
  MkOpenQasmGateCall [] "cswap" Nothing 1 [] [c, a, b] Nothing

-- Calls of gate definitions

-- TODO: write the gate declaration of the definition, the call with its
-- arguments (see "TODO: writing AngleExpr angles" above), and inv @ when the
-- call is inverted.
gateKindToOpenQasmGateCall (CallGate definition inverted arguments) wires =
  MkOpenQasmGateCall [] "TODO_CallGate" Nothing 0 [] (toList wires) Nothing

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

gateKindToOpenQasmGateCall (Controlled {k} bs inner) wires =
  let (controlWires, innerWires) = splitAt k wires
  in { ctrls $= (toList bs ++), qubits $= (toList controlWires ++) } (controlledGateToOpenQasmGateCall inner innerWires)
  where
    controlledGateToOpenQasmGateCall : GateKind ctx innerArity -> Vect innerArity (Fin n) -> OpenQasmGateCall n
    controlledGateToOpenQasmGateCall (U2 ph la) [q] =
      case (constantAngleOf ph, constantAngleOf la) of
        (Just phi, Just lambda) => u3AsBuiltInUWithPhase (halfPiAngleWithBitWidthOf phi) phi lambda q
        -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
        _ => MkOpenQasmGateCall [] "TODO_AngleExpr_U_for_u2" Nothing 0 [] [q] Nothing
    controlledGateToOpenQasmGateCall (U3 th ph la) [q] =
      case (constantAngleOf th, constantAngleOf ph, constantAngleOf la) of
        (Just theta, Just phi, Just lambda) => u3AsBuiltInUWithPhase theta phi lambda q
        -- TODO: angle variables (see "TODO: writing AngleExpr angles" above)
        _ => MkOpenQasmGateCall [] "TODO_AngleExpr_U_for_u3" Nothing 0 [] [q] Nothing
    controlledGateToOpenQasmGateCall gate gateWires = gateKindToOpenQasmGateCall gate gateWires

public export
unitaryToOpenQasmGateCall : UnitaryGate ctx n -> OpenQasmGateCall n
unitaryToOpenQasmGateCall (ApplyGate kind wires) = gateKindToOpenQasmGateCall kind wires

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
  (qubitOperand : Fin n -> String) -> OpenQasmGateCall n -> List String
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

    -- The phase is 2π-periodic, so moving it into [0, 2π) changes nothing. A
    -- phase of 0 there changes nothing either, so it is not written.
    additionalGlobalPhaseStatement : List String
    additionalGlobalPhaseStatement =
      case additionalGlobalPhase of
        Just (phaseBitWidth ** phase) =>
          if numeratorInRange (angleInOpenQasmRange phase) /= 0
            then [phaseOnAllControlsStatement (angleToStr phase)]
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
  {0 n : Nat} ->
  (qubitRegisterName : String) ->
  OpenQasmGateCall n ->
  String
gateCallToOpenQasm3 qubitRegisterName gate =
  joinBy "\n" (gateCallStatements (qasmQubit qubitRegisterName . finToNat) gate)

--------------------------------------------------------------------------------
-- Public entry: UnitaryGate ctx n -> OpenQASM 3 statements
--------------------------------------------------------------------------------

public export
unitaryToOpenQasm3 :
  {0 ctx : ClassicalContext} ->
  {0 n : Nat} ->
  (qubitRegisterName : String) ->
  UnitaryGate ctx n ->
  String
unitaryToOpenQasm3 qubitRegisterName u =
  gateCallToOpenQasm3 qubitRegisterName (unitaryToOpenQasmGateCall u)
