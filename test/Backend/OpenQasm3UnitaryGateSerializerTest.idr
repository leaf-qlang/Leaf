module Backend.OpenQasm3UnitaryGateSerializerTest

import TestFramework

import Data.Fin
import Data.String
import Data.Vect
import Backend.Helper
import Compiler.Backend.OpenQASM3.UnitaryGateSerializer
import DSL.Adjoint
import DSL.Angle
import DSL.Classical
import DSL.Control
import DSL.Core
import DSL.Gates

%default total

--------------------------------------------------------------------------------
-- OpenQASM 3 statements of single gates
--------------------------------------------------------------------------------
-- One test for each gate constructor of DSL.Gates.UnitaryGate, checking the
-- gate name, its angles in order and its qubits in order. Every one-qubit gate
-- acts on a wire other than 0, and every two-qubit and three-qubit gate uses
-- its wires out of index order, so that a test fails if the serializer drops,
-- sorts or swaps operands. The Controlled tests then cover each control state,
-- nested controls, and the basis changes around X-basis and Y-basis controls.
--------------------------------------------------------------------------------

-- 1-qubit gates without angles
singleQubitGateTests : List TestResult
singleQubitGateTests = Test.do
  test "Id is written as id" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} Id [1]) `shouldBe` "id q[1];"

  test "X is written as x" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} X [1]) `shouldBe` "x q[1];"

  test "Y is written as y" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} Y [1]) `shouldBe` "y q[1];"

  test "Z is written as z" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} Z [1]) `shouldBe` "z q[1];"

  test "H is written as h and keeps the register name it is given" $
    unitaryToOpenQasm3 "register" (ApplyGate {ctx = []} {n = 2} H [1]) `shouldBe` "h register[1];"

  test "S is written as s" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} S [1]) `shouldBe` "s q[1];"

  test "SDG is written as sdg" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} SDG [1]) `shouldBe` "sdg q[1];"

  test "T is written as t" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} T [1]) `shouldBe` "t q[1];"

  test "TDG is written as tdg" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} TDG [1]) `shouldBe` "tdg q[1];"

  test "SX is written as sx" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} SX [1]) `shouldBe` "sx q[1];"

  test "SXDG is written as sxdg" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} SXDG [1]) `shouldBe` "sxdg q[1];"

-- 1-qubit rotations and the U family
singleQubitParametricGateTests : List TestResult
singleQubitParametricGateTests = Test.do
  test "RX is written as rx with its angle" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RX (Const (quartersOfPiAngle32 1))) [1]) `shouldBe` "rx(angle[32](pi/4)) q[1];"

  test "RY is written as ry with its angle" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RY (Const (quartersOfPiAngle32 1))) [1]) `shouldBe` "ry(angle[32](pi/4)) q[1];"

  test "RZ is written as rz with its angle" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RZ (Const (quartersOfPiAngle32 1))) [1]) `shouldBe` "rz(angle[32](pi/4)) q[1];"

  test "U is written as the built-in U with its three angles in order" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (U (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 2)) (Const (quartersOfPiAngle32 3))) [1]) `shouldBe`
      "U(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[1];"

  test "U1 is written as u1 with its angle" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (U1 (Const (quartersOfPiAngle32 1))) [1]) `shouldBe` "u1(angle[32](pi/4)) q[1];"

  test "U2 is written as u2 with its two angles in order" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (U2 (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 2))) [1]) `shouldBe` "u2(angle[32](pi/4), angle[32](pi/2)) q[1];"

  test "U3 is written as u3 with its three angles in order" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (U3 (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 2)) (Const (quartersOfPiAngle32 3))) [1]) `shouldBe`
      "u3(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[1];"

-- The global phase and the phase gates
phaseGateTests : List TestResult
phaseGateTests = Test.do
  test "GPHASE is written as gphase with no operands and no space before the semicolon" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 1} (GPHASE (Const (quartersOfPiAngle32 1))) []) `shouldBe` "gphase(angle[32](pi/4));"

  test "GPHASE is written the same in a register with no wires" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 0} (GPHASE (Const (quartersOfPiAngle32 1))) []) `shouldBe` "gphase(angle[32](pi/4));"

  test "P is written as p with its angle" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (P (Const (quartersOfPiAngle32 1))) [1]) `shouldBe` "p(angle[32](pi/4)) q[1];"

  test "CP is written as cp with its angle before the control and target" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (CP (Const (quartersOfPiAngle32 1))) [1, 0]) `shouldBe` "cp(angle[32](pi/4)) q[1], q[0];"

-- 2-qubit controlled gates without angles
twoQubitControlledGateTests : List TestResult
twoQubitControlledGateTests = Test.do
  test "CX is written as cx with the control first" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} CX [1, 0]) `shouldBe` "cx q[1], q[0];"

  test "CY is written as cy with the control first" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} CY [1, 0]) `shouldBe` "cy q[1], q[0];"

  test "CZ is written as cz with the control first" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} CZ [1, 0]) `shouldBe` "cz q[1], q[0];"

  test "CH is written as ch with the control first" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} CH [1, 0]) `shouldBe` "ch q[1], q[0];"

  test "CS is written as cs with the control first" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} CS [1, 0]) `shouldBe` "cs q[1], q[0];"

  test "CSDG is written as csdg with the control first" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} CSDG [1, 0]) `shouldBe` "csdg q[1], q[0];"

  test "CT is written as ct with the control first" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} CT [1, 0]) `shouldBe` "ct q[1], q[0];"

  test "CTDG is written as ctdg with the control first" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} CTDG [1, 0]) `shouldBe` "ctdg q[1], q[0];"

  test "CSX is written as csx with the control first" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} CSX [1, 0]) `shouldBe` "csx q[1], q[0];"

  test "CSXDG is written as csxdg with the control first" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} CSXDG [1, 0]) `shouldBe` "csxdg q[1], q[0];"

-- 2-qubit controlled rotations and the controlled U family
twoQubitControlledParametricGateTests : List TestResult
twoQubitControlledParametricGateTests = Test.do
  test "CRX is written as crx with its angle before the control and target" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (CRX (Const (quartersOfPiAngle32 1))) [1, 0]) `shouldBe` "crx(angle[32](pi/4)) q[1], q[0];"

  test "CRY is written as cry with its angle before the control and target" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (CRY (Const (quartersOfPiAngle32 1))) [1, 0]) `shouldBe` "cry(angle[32](pi/4)) q[1], q[0];"

  test "CRZ is written as crz with its angle before the control and target" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (CRZ (Const (quartersOfPiAngle32 1))) [1, 0]) `shouldBe` "crz(angle[32](pi/4)) q[1], q[0];"

  test "CU1 is written as cu1 with its angle before the control and target" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (CU1 (Const (quartersOfPiAngle32 1))) [1, 0]) `shouldBe` "cu1(angle[32](pi/4)) q[1], q[0];"

  test "CU2 is written as cu2 with its two angles in order" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (CU2 (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 2))) [1, 0]) `shouldBe`
      "cu2(angle[32](pi/4), angle[32](pi/2)) q[1], q[0];"

  test "CU3 is written as cu3 with its three angles in order" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (CU3 (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 2)) (Const (quartersOfPiAngle32 3))) [1, 0]) `shouldBe`
      "cu3(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[1], q[0];"

  test "CU is written as cu with its four angles in order before the control and target" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2} (CU (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 2)) (Const (quartersOfPiAngle32 3)) (Const (quartersOfPiAngle32 4))) [1, 0]) `shouldBe`
      "cu(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4), angle[32](pi)) q[1], q[0];"

-- 2-qubit gates that are not controlled gates
twoQubitInteractionGateTests : List TestResult
twoQubitInteractionGateTests = Test.do
  test "SWAP is written as swap with its operands in order" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} SWAP [1, 0]) `shouldBe` "swap q[1], q[0];"

  test "RXX is written as rxx with its angle before its operands" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RXX (Const (quartersOfPiAngle32 1))) [1, 0]) `shouldBe` "rxx(angle[32](pi/4)) q[1], q[0];"

  test "RYY is written as ryy with its angle before its operands" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RYY (Const (quartersOfPiAngle32 1))) [1, 0]) `shouldBe` "ryy(angle[32](pi/4)) q[1], q[0];"

  test "RZZ is written as rzz with its angle before its operands" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RZZ (Const (quartersOfPiAngle32 1))) [1, 0]) `shouldBe` "rzz(angle[32](pi/4)) q[1], q[0];"

  test "RZX is written as rzx with its angle before the Z operand and the X operand" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RZX (Const (quartersOfPiAngle32 1))) [1, 0]) `shouldBe` "rzx(angle[32](pi/4)) q[1], q[0];"

-- 3-qubit gates
threeQubitGateTests : List TestResult
threeQubitGateTests = Test.do
  test "CCX is written as ccx with both controls before the target" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 3} CCX [2, 0, 1]) `shouldBe` "ccx q[2], q[0], q[1];"

  test "CSWAP is written as cswap with the control before the swapped qubits" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 3} CSWAP [2, 0, 1]) `shouldBe` "cswap q[2], q[0], q[1];"

-- The Controlled wrapper
controlledGateTests : List TestResult
controlledGateTests = Test.do
  test "a controlled global phase lists only its control wires" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (Controlled [One, Zero] (GPHASE (Const (quartersOfPiAngle32 1)))) [1, 0]) `shouldBe`
      "ctrl @ negctrl @ gphase(angle[32](pi/4)) q[1], q[0];"

  test "a plus control on a global phase changes the control's basis around it" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 1} (Controlled [Plus] (GPHASE (Const (quartersOfPiAngle32 1)))) [0]) `shouldBe`
      "h q[0];\nnegctrl @ gphase(angle[32](pi/4)) q[0];\nh q[0];"

  test "a zero control uses negctrl" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (Controlled [Zero] X) [0, 1]) `shouldBe`
      "negctrl @ x q[0], q[1];"

  test "a one control uses ctrl" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (Controlled [One] X) [0, 1]) `shouldBe`
      "ctrl @ x q[0], q[1];"

  test "a plus control changes basis around a negative control" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (Controlled [Plus] X) [0, 1]) `shouldBe`
      "h q[0];\nnegctrl @ x q[0], q[1];\nh q[0];"

  test "a minus control changes basis around a positive control" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (Controlled [Minus] X) [0, 1]) `shouldBe`
      "h q[0];\nctrl @ x q[0], q[1];\nh q[0];"

  test "a plus-i control applies S-dagger then H and restores with H then S" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (Controlled [PlusI] X) [0, 1]) `shouldBe`
      "sdg q[0];\nh q[0];\nnegctrl @ x q[0], q[1];\nh q[0];\ns q[0];"

  test "a minus-i control uses the opposite computational polarity to plus-i" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (Controlled [MinusI] X) [0, 1]) `shouldBe`
      "sdg q[0];\nh q[0];\nctrl @ x q[0], q[1];\nh q[0];\ns q[0];"

  test "nested controls retain their states, wire order and gate parameters" $
    unitaryToOpenQasm3 "qs"
      (ApplyGate {ctx = []} {n = 3} (Controlled [PlusI] (Controlled [Minus] (RZ (Const (quartersOfPiAngle32 1))))) [0, 1, 2]) `shouldBe`
      joinBy "\n"
        [ "sdg qs[0];"
        , "h qs[0];"
        , "h qs[1];"
        , "negctrl @ ctrl @ rz(angle[32](pi/4)) qs[0], qs[1], qs[2];"
        , "h qs[1];"
        , "h qs[0];"
        , "s qs[0];"
        ]

  test "mixed controls change only control wires and restore them in reverse order" $
    gateCallToOpenQasm3 "q"
      (MkOpenQasmGateCall {n = 7} [Zero, One, Plus, Minus, PlusI, MinusI] "x" Nothing 0 []
        [0, 1, 2, 3, 4, 5, 6] Nothing) `shouldBe`
      joinBy "\n"
        [ "h q[2];"
        , "h q[3];"
        , "sdg q[4];"
        , "h q[4];"
        , "sdg q[5];"
        , "h q[5];"
        , "negctrl @ ctrl @ negctrl @ ctrl @ negctrl @ ctrl @ x q[0], q[1], q[2], q[3], q[4], q[5], q[6];"
        , "h q[5];"
        , "s q[5];"
        , "h q[4];"
        , "s q[4];"
        , "h q[3];"
        , "h q[2];"
        ]

-- Negative angles. An OpenQASM angle lies in [0, 2π), so a negative angle is
-- written moved up by 2π. That flips the sign of a gate with a 4π-periodic
-- angle, and an odd number of such flips is undone by a phase of π on the
-- gate's controls.
negativeAngleTests : List TestResult
negativeAngleTests = Test.do
  test "a negative 2π-periodic angle moves up by 2π without a correction" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (P (Const (quartersOfPiAngle32 (-1)))) [1]) `shouldBe` "p(angle[32](7*pi/4)) q[1];"

  test "a negative 4π-periodic angle moves up by 2π, and a global phase of π restores the sign" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RX (Const (quartersOfPiAngle32 (-1)))) [1]) `shouldBe`
      "rx(angle[32](7*pi/4)) q[1];\ngphase(pi);"

  test "a two-qubit rotation without controls restores the sign with a global phase" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RZZ (Const (quartersOfPiAngle32 (-1)))) [1, 0]) `shouldBe`
      "rzz(angle[32](7*pi/4)) q[1], q[0];\ngphase(pi);"

  test "a controlled rotation restores the sign on its control" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (CRX (Const (quartersOfPiAngle32 (-1)))) [1, 0]) `shouldBe`
      "crx(angle[32](7*pi/4)) q[1], q[0];\nctrl @ gphase(pi) q[1];"

  test "two shifted angles flip the sign twice, so the gate needs no correction" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2} (CU3 (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 (-1))) (Const (quartersOfPiAngle32 (-2)))) [1, 0]) `shouldBe`
      "cu3(angle[32](pi/4), angle[32](7*pi/4), angle[32](3*pi/2)) q[1], q[0];"

  test "one shifted angle of CU2 flips the sign once, so the correction applies on its control" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (CU2 (Const (quartersOfPiAngle32 (-1))) (Const (quartersOfPiAngle32 2))) [1, 0]) `shouldBe`
      "cu2(angle[32](7*pi/4), angle[32](pi/2)) q[1], q[0];\nctrl @ gphase(pi) q[1];"

  test "only the first angle of CU is 4π-periodic, so only its shift flips the sign" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2} (CU (Const (quartersOfPiAngle32 (-1))) (Const (quartersOfPiAngle32 (-2))) (Const (quartersOfPiAngle32 (-3))) (Const (quartersOfPiAngle32 (-4)))) [1, 0])
        `shouldBe`
      "cu(angle[32](7*pi/4), angle[32](3*pi/2), angle[32](5*pi/4), angle[32](pi)) q[1], q[0];\nctrl @ gphase(pi) q[1];"

  test "the controls of a Controlled wrapper come before the gate's own control in the correction" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 3} (Controlled [One] (CRX (Const (quartersOfPiAngle32 (-1))))) [2, 1, 0]) `shouldBe`
      "ctrl @ crx(angle[32](7*pi/4)) q[2], q[1], q[0];\nctrl @ ctrl @ gphase(pi) q[2], q[1];"

  test "the correction stays inside the basis changes of an X-basis control" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (Controlled [Plus] (RZ (Const (quartersOfPiAngle32 (-1))))) [0, 1]) `shouldBe`
      joinBy "\n"
        [ "h q[0];"
        , "negctrl @ rz(angle[32](7*pi/4)) q[0], q[1];"
        , "negctrl @ gphase(pi) q[0];"
        , "h q[0];"
        ]

  test "a negative angle whose denominator is not a power of 2 moves up by 2π" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RX (Const (angleFromFractionOfPi 32 (-3) 7))) [1]) `shouldBe`
      "rx(angle[32](11*pi/7)) q[1];\ngphase(pi);"

  -- 9π/4 reduces modulo 4π to -7π/4, which moves up by 2π to π/4. RX(9π/4) is
  -- -RX(π/4), so the global phase of π restores the sign.
  test "an angle of 2π or more is reduced modulo 4π, and a global phase of π restores the sign" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RX (Const (angleFromFractionOfPi 32 9 4))) [1]) `shouldBe`
      "rx(angle[32](pi/4)) q[1];\ngphase(pi);"

  test "an angle is written in lowest terms" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RX (Const (angleFromFractionOfPi 32 6 42))) [1]) `shouldBe`
      "rx(angle[32](pi/7)) q[1];"

  -- Negating -2π gives 2π, which reduces modulo 4π to -2π again.
  -- DSL.AdjointCompileTimeTest checks the wrap-around while type checking; this
  -- test checks it in compiled code.
  test "the adjoint of RX(-2π) is RX(-2π) again, written as 0 with a global phase of π" $
    unitaryToOpenQasm3 "q" (adjointUnitary (ApplyGate {ctx = []} {n = 2} (RX (Const (angleFromFractionOfPi 32 (-2) 1))) [1])) `shouldBe`
      "rx(angle[32](0.0)) q[1];\ngphase(pi);"

  test "a 64-bit angle is written as an angle[64]" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RX (Const (angleFromFractionOfPi 64 1 4))) [1]) `shouldBe`
      "rx(angle[64](pi/4)) q[1];"

  -- A 32-bit angle has steps of π/2^31. Moved up by 2π, -π/2^34 lies less than
  -- half a step below 2π, so the target would round it to 2π and store 0, a
  -- second shift by 2π. It is written as 0, and the two shifts cancel.
  test "a negative angle that would round up to 2π is written as 0 and flips no sign" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (CRX (Const (angleFromFractionOfPi 32 (-1) 17179869184))) [1, 0]) `shouldBe`
      "crx(angle[32](0.0)) q[1], q[0];"

  test "a positive angle that would round up to 2π is written as 0, and a global phase of π restores the sign" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (CRX (Const (angleFromFractionOfPi 32 34359738367 17179869184))) [1, 0]) `shouldBe`
      "crx(angle[32](0.0)) q[1], q[0];\nctrl @ gphase(pi) q[1];"

  test "an angle exactly half a step below 2π is written as 0" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (CRX (Const (angleFromFractionOfPi 32 (-1) 4294967296))) [1, 0]) `shouldBe`
      "crx(angle[32](0.0)) q[1], q[0];"

  test "an angle more than half a step below 2π keeps its value and its sign correction" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (CRX (Const (angleFromFractionOfPi 32 (-1) 4294967295))) [1, 0]) `shouldBe`
      "crx(angle[32](8589934589*pi/4294967295)) q[1], q[0];\nctrl @ gphase(pi) q[1];"

  -- -3π/2^62 lies 6 steps of an angle[64] below 0, but moved up by 2π, the
  -- target computes it as a double that rounds to 2π, which it stores as 0.
  test "a 64-bit angle whose double rounds to 2π is written as 0 and flips no sign" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RX (Const (angleFromFractionOfPi 64 (-3) 4611686018427387904))) [1]) `shouldBe`
      "rx(angle[64](0.0)) q[1];"

  -- -pi/(2^52 - 1) moves up by 2pi to (2^53 - 3)pi/(2^52 - 1), well over half a
  -- step of an angle[64] below 2pi. As a double, (n/d)*pi stays below 2pi, but
  -- the written (n*pi)/d is exactly 2pi, which the target stores as 0.
  test "a 64-bit angle whose written expression evaluates to 2pi is written as 0 and flips no sign" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (CRX (Const (angleFromFractionOfPi 64 (-1) 4503599627370495))) [1, 0]) `shouldBe`
      "crx(angle[64](0.0)) q[1], q[0];"

-- U2 and U3 under a Controlled wrapper. u2 and u3 in stdgates.inc halve a sum
-- of angles that a target may wrap first, so a controlled U2 or U3 is written
-- as the built-in U, and the serializer computes its phase and writes it as a
-- gphase on the controls.
controlledU2AndU3Tests : List TestResult
controlledU2AndU3Tests = Test.do
  test "a controlled U3 is written as U, with its phase -(θ+φ+λ)/2 on the control" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2} (Controlled [One] (U3 (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 2)) (Const (quartersOfPiAngle32 3)))) [0, 1]) `shouldBe`
      "ctrl @ U(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[0], q[1];\nctrl @ gphase(angle[32](5*pi/4)) q[0];"

  test "a controlled U2 is written as U with θ = π/2, with its phase -(φ+λ+π/2)/2 on the control" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (Controlled [One] (U2 (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 2)))) [0, 1]) `shouldBe`
      "ctrl @ U(angle[32](pi/2), angle[32](pi/4), angle[32](pi/2)) q[0], q[1];\nctrl @ gphase(angle[32](11*pi/8)) q[0];"

  test "U repeats every 2π, so the negative angles of a controlled U3 move up by 2π without a correction" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2} (Controlled [One] (U3 (Const (quartersOfPiAngle32 (-1))) (Const (quartersOfPiAngle32 (-2))) (Const (quartersOfPiAngle32 (-3))))) [0, 1])
        `shouldBe`
      "ctrl @ U(angle[32](7*pi/4), angle[32](3*pi/2), angle[32](5*pi/4)) q[0], q[1];\nctrl @ gphase(angle[32](3*pi/4)) q[0];"

  test "a controlled U3 whose phase is 0 is written without a gphase" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2} (Controlled [One] (U3 (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 (-1))) (Const (quartersOfPiAngle32 0)))) [0, 1]) `shouldBe`
      "ctrl @ U(angle[32](pi/4), angle[32](7*pi/4), angle[32](0.0)) q[0], q[1];"

  -- π/3 + π/4 = 7π/12, so the phase is -7π/24, which moves up by 2π to 41π/24.
  test "the phase of a controlled U3 adds angles with different denominators exactly" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2}
        (Controlled [One] (U3 (Const (angleFromFractionOfPi 32 1 3)) (Const (angleFromFractionOfPi 32 1 4)) (Const (angleFromFractionOfPi 32 0 1)))) [0, 1]) `shouldBe`
      "ctrl @ U(angle[32](pi/3), angle[32](pi/4), angle[32](0.0)) q[0], q[1];\nctrl @ gphase(angle[32](41*pi/24)) q[0];"

  test "the phase of a controlled U3 with 64-bit angles is written as an angle[64]" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2}
        (Controlled [One] (U3 (Const (angleFromFractionOfPi 64 1 4)) (Const (angleFromFractionOfPi 64 1 2)) (Const (angleFromFractionOfPi 64 3 4)))) [0, 1]) `shouldBe`
      "ctrl @ U(angle[64](pi/4), angle[64](pi/2), angle[64](3*pi/4)) q[0], q[1];\nctrl @ gphase(angle[64](5*pi/4)) q[0];"

  test "the phase of a controlled U3 takes the bit width of θ" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2}
        (Controlled [One] (U3 (Const (angleFromFractionOfPi 64 1 4)) (Const (quartersOfPiAngle32 2)) (Const (quartersOfPiAngle32 3)))) [0, 1]) `shouldBe`
      "ctrl @ U(angle[64](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[0], q[1];\nctrl @ gphase(angle[64](5*pi/4)) q[0];"

  -- θ = (2^61+1)π/2^62 and φ = π/3 give the exact phase -(5·2^61+3)π/(3·2^63),
  -- whose denominator exceeds 2^62. It is rounded to -1921535841011411627π/2^62,
  -- which moves up by 2π.
  test "the phase of a controlled U3 is rounded to a denominator of at most 2^62" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2}
        (Controlled [One] (U3 (Const (angleFromFractionOfPi 64 2305843009213693953 4611686018427387904)) (Const (angleFromFractionOfPi 64 1 3))
                              (Const (angleFromFractionOfPi 64 0 1)))) [0, 1]) `shouldBe`
      joinBy "\n"
        [ "ctrl @ U(angle[64](2305843009213693953*pi/4611686018427387904), angle[64](pi/3), angle[64](0.0)) q[0], q[1];"
        , "ctrl @ gphase(angle[64](7301836195843364181*pi/4611686018427387904)) q[0];"
        ]

  test "the phase of a controlled U3 is on every control of nested wrappers, inside their basis changes" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 3}
        (Controlled [Plus] (Controlled [Zero] (U3 (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 2)) (Const (quartersOfPiAngle32 3))))) [0, 1, 2]) `shouldBe`
      joinBy "\n"
        [ "h q[0];"
        , "negctrl @ negctrl @ U(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[0], q[1], q[2];"
        , "negctrl @ negctrl @ gphase(angle[32](5*pi/4)) q[0], q[1];"
        , "h q[0];"
        ]

  test "an additional global phase is written on the controls of the statement and of the gate" $
    gateCallToOpenQasm3 "q"
      (MkOpenQasmGateCall {n = 3} [One] "cx" Nothing 1 [] [2, 1, 0] (Just (quartersOfPiAngle32 1))) `shouldBe`
      "ctrl @ cx q[2], q[1], q[0];\nctrl @ ctrl @ gphase(angle[32](pi/4)) q[2], q[1];"

-- Angle expressions. An expression without variables is evaluated to one angle
-- and written like a constant angle, so the sign correction and the phase of a
-- controlled U2 or U3 depend on the evaluated angle, not on the parts of the
-- expression.
angleExpressionTests : List TestResult
angleExpressionTests = Test.do
  test "a sum of constant angles is written as the angle it evaluates to" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RX (Add (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 2)))) [1]) `shouldBe`
      "rx(angle[32](3*pi/4)) q[1];"

  test "an integer multiple of a constant angle is written as the angle it evaluates to" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RX (Times 3 (Const (quartersOfPiAngle32 1)))) [1]) `shouldBe`
      "rx(angle[32](3*pi/4)) q[1];"

  test "a negated constant angle moves up by 2pi like a negative constant" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (P (Neg (Const (quartersOfPiAngle32 1)))) [1]) `shouldBe`
      "p(angle[32](7*pi/4)) q[1];"

  test "a nested expression is evaluated from its innermost parts" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2} (RX (Add (Const (quartersOfPiAngle32 1)) (Times 2 (Const (angleFromFractionOfPi 32 1 8))))) [1]) `shouldBe`
      "rx(angle[32](pi/2)) q[1];"

  test "a negated angle of a controlled rotation restores the sign on its control" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (CRX (Neg (Const (quartersOfPiAngle32 1)))) [1, 0]) `shouldBe`
      "crx(angle[32](7*pi/4)) q[1], q[0];\nctrl @ gphase(pi) q[1];"

  -- -pi/4 + pi/2 is pi/4, which is not moved, so a negative part flips no sign.
  test "a sum with a negative part but a positive value needs no sign correction" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2} (RX (Add (Const (quartersOfPiAngle32 (-1))) (Const (quartersOfPiAngle32 2)))) [1]) `shouldBe`
      "rx(angle[32](pi/4)) q[1];"

  -- 9 * pi/4 reduces modulo 4pi to -7pi/4, which moves up by 2pi to pi/4.
  test "a multiple of an angle is reduced modulo 4pi, and a global phase of pi restores the sign" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = []} {n = 2} (RX (Times 9 (Const (quartersOfPiAngle32 1)))) [1]) `shouldBe`
      "rx(angle[32](pi/4)) q[1];\ngphase(pi);"

  test "a sum of angles of different bit widths takes the bit width of the left operand" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2} (P (Add (Const (quartersOfPiAngle32 1)) (Const (angleFromFractionOfPi 64 1 4)))) [1]) `shouldBe`
      "p(angle[32](pi/2)) q[1];"

  test "a sum with a 64-bit left operand is written as an angle[64]" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2} (P (Add (Const (angleFromFractionOfPi 64 1 4)) (Const (quartersOfPiAngle32 1)))) [1]) `shouldBe`
      "p(angle[64](pi/2)) q[1];"

  -- pi/2^62 + pi/(2^62 - 1) is (2^63 - 1)pi/(2^62 (2^62 - 1)) in lowest terms,
  -- whose denominator exceeds 2^62. It is rounded to 2pi/2^62, which is pi/2^61.
  test "a sum is rounded to a denominator of at most 2^62" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2}
        (RX (Add (Const (angleFromFractionOfPi 64 1 4611686018427387904))
                 (Const (angleFromFractionOfPi 64 1 4611686018427387903)))) [1]) `shouldBe`
      "rx(angle[64](pi/2305843009213693952)) q[1];"

  -- With a = pi/2^32 and b = -pi/(2^32 + 1), a + b is pi/(2^32 (2^32 + 1)),
  -- whose denominator exceeds 2^62; rounded on its own, it would be 0. Times
  -- 2^32 (2^32 + 1), its exact value is pi, so the expression is rounded only
  -- after the multiplication, and both forms are written as pi.
  test "a multiple of a sum is rounded only after the multiplication" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2}
        (RX (Times (4294967296 * 4294967297)
                   (Add (Const (angleFromFractionOfPi 64 1 4294967296))
                        (Const (angleFromFractionOfPi 64 (-1) 4294967297))))) [1]) `shouldBe`
      "rx(angle[64](pi)) q[1];"

  test "a sum of multiples is written as the same angle as the multiple of the sum" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2}
        (RX (Add (Times (4294967296 * 4294967297) (Const (angleFromFractionOfPi 64 1 4294967296)))
                 (Times (4294967296 * 4294967297) (Const (angleFromFractionOfPi 64 (-1) 4294967297))))) [1]) `shouldBe`
      "rx(angle[64](pi)) q[1];"

  -- With a and b as above, (a + b) - b and a + (b - b) are both exactly a, but
  -- rounding a + b on its own would lose a and leave -b.
  test "a sum whose first part does not fit an angle keeps its exact value" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2}
        (RX (Add (Add (Const (angleFromFractionOfPi 64 1 4294967296)) (Const (angleFromFractionOfPi 64 (-1) 4294967297)))
                 (Neg (Const (angleFromFractionOfPi 64 (-1) 4294967297))))) [1]) `shouldBe`
      "rx(angle[64](pi/4294967296)) q[1];"

  test "a sum grouped the other way is written as the same angle" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2}
        (RX (Add (Const (angleFromFractionOfPi 64 1 4294967296))
                 (Add (Const (angleFromFractionOfPi 64 (-1) 4294967297)) (Neg (Const (angleFromFractionOfPi 64 (-1) 4294967297)))))) [1]) `shouldBe`
      "rx(angle[64](pi/4294967296)) q[1];"

  -- phi is pi/4 + pi/4 = pi/2 and lambda is -pi/8, so the phase is
  -- -(pi/2 + pi/2 - pi/8)/2 = -7pi/16, which moves up by 2pi to 25pi/16.
  test "a controlled U2 computes its phase from the evaluated angles" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = []} {n = 2}
        (Controlled [One] (U2 (Add (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 1)))
                              (Neg (Const (angleFromFractionOfPi 32 1 8))))) [0, 1]) `shouldBe`
      "ctrl @ U(angle[32](pi/2), angle[32](pi/2), angle[32](15*pi/8)) q[0], q[1];\nctrl @ gphase(angle[32](25*pi/16)) q[0];"

  -- An expression that reads a variable is not written yet: these tests pin the
  -- placeholder, a call of a gate that no program defines, until it is.
  test "a gate whose angle is a variable is written as a placeholder" $
    unitaryToOpenQasm3 "q" (ApplyGate {ctx = [AngleTy 32]} {n = 2} (RX (Var Here)) [1]) `shouldBe`
      "TODO_AngleExpr_rx q[1];"

  test "a gate whose angle expression reads a variable is written as a placeholder" $
    unitaryToOpenQasm3 "q"
      (ApplyGate {ctx = [AngleTy 32]} {n = 2} (RX (Add (Var Here) (Const (quartersOfPiAngle32 1)))) [1]) `shouldBe`
      "TODO_AngleExpr_rx q[1];"

export
runOpenQasm3UnitaryGateSerializerTests : IO Bool
runOpenQasm3UnitaryGateSerializerTests =
  runTests $ singleQubitGateTests
    ++ singleQubitParametricGateTests
    ++ phaseGateTests
    ++ twoQubitControlledGateTests
    ++ twoQubitControlledParametricGateTests
    ++ twoQubitInteractionGateTests
    ++ threeQubitGateTests
    ++ controlledGateTests
    ++ negativeAngleTests
    ++ controlledU2AndU3Tests
    ++ angleExpressionTests
