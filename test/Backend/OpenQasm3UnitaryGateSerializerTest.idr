module Backend.OpenQasm3UnitaryGateSerializerTest

import TestFramework

import Data.Fin
import Data.String
import Data.Vect
import Backend.Helper
import Compiler.Backend.OpenQASM3.UnitaryGateSerializer
import DSL.Adjoint
import DSL.Angle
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
    unitaryToOpenQasm3 "q" (Id {n = 2} 1) `shouldBe` "id q[1];"

  test "X is written as x" $
    unitaryToOpenQasm3 "q" (X {n = 2} 1) `shouldBe` "x q[1];"

  test "Y is written as y" $
    unitaryToOpenQasm3 "q" (Y {n = 2} 1) `shouldBe` "y q[1];"

  test "Z is written as z" $
    unitaryToOpenQasm3 "q" (Z {n = 2} 1) `shouldBe` "z q[1];"

  test "H is written as h and keeps the register name it is given" $
    unitaryToOpenQasm3 "register" (H {n = 2} 1) `shouldBe` "h register[1];"

  test "S is written as s" $
    unitaryToOpenQasm3 "q" (S {n = 2} 1) `shouldBe` "s q[1];"

  test "SDG is written as sdg" $
    unitaryToOpenQasm3 "q" (SDG {n = 2} 1) `shouldBe` "sdg q[1];"

  test "T is written as t" $
    unitaryToOpenQasm3 "q" (T {n = 2} 1) `shouldBe` "t q[1];"

  test "TDG is written as tdg" $
    unitaryToOpenQasm3 "q" (TDG {n = 2} 1) `shouldBe` "tdg q[1];"

  test "SX is written as sx" $
    unitaryToOpenQasm3 "q" (SX {n = 2} 1) `shouldBe` "sx q[1];"

  test "SXDG is written as sxdg" $
    unitaryToOpenQasm3 "q" (SXDG {n = 2} 1) `shouldBe` "sxdg q[1];"

-- 1-qubit rotations and the U family
singleQubitParametricGateTests : List TestResult
singleQubitParametricGateTests = Test.do
  test "RX is written as rx with its angle" $
    unitaryToOpenQasm3 "q" (RX {n = 2} (quartersOfPiAngle32 1) 1) `shouldBe` "rx(angle[32](pi/4)) q[1];"

  test "RY is written as ry with its angle" $
    unitaryToOpenQasm3 "q" (RY {n = 2} (quartersOfPiAngle32 1) 1) `shouldBe` "ry(angle[32](pi/4)) q[1];"

  test "RZ is written as rz with its angle" $
    unitaryToOpenQasm3 "q" (RZ {n = 2} (quartersOfPiAngle32 1) 1) `shouldBe` "rz(angle[32](pi/4)) q[1];"

  test "U is written as the built-in U with its three angles in order" $
    unitaryToOpenQasm3 "q" (U {n = 2} (quartersOfPiAngle32 1) (quartersOfPiAngle32 2) (quartersOfPiAngle32 3) 1) `shouldBe`
      "U(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[1];"

  test "U1 is written as u1 with its angle" $
    unitaryToOpenQasm3 "q" (U1 {n = 2} (quartersOfPiAngle32 1) 1) `shouldBe` "u1(angle[32](pi/4)) q[1];"

  test "U2 is written as u2 with its two angles in order" $
    unitaryToOpenQasm3 "q" (U2 {n = 2} (quartersOfPiAngle32 1) (quartersOfPiAngle32 2) 1) `shouldBe` "u2(angle[32](pi/4), angle[32](pi/2)) q[1];"

  test "U3 is written as u3 with its three angles in order" $
    unitaryToOpenQasm3 "q" (U3 {n = 2} (quartersOfPiAngle32 1) (quartersOfPiAngle32 2) (quartersOfPiAngle32 3) 1) `shouldBe`
      "u3(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[1];"

-- The global phase and the phase gates
phaseGateTests : List TestResult
phaseGateTests = Test.do
  test "GPHASE is written as gphase with no operands and no space before the semicolon" $
    unitaryToOpenQasm3 "q" (GPHASE {n = 1} (quartersOfPiAngle32 1)) `shouldBe` "gphase(angle[32](pi/4));"

  test "GPHASE is written the same in a register with no wires" $
    unitaryToOpenQasm3 "q" (GPHASE {n = 0} (quartersOfPiAngle32 1)) `shouldBe` "gphase(angle[32](pi/4));"

  test "P is written as p with its angle" $
    unitaryToOpenQasm3 "q" (P {n = 2} (quartersOfPiAngle32 1) 1) `shouldBe` "p(angle[32](pi/4)) q[1];"

  test "CP is written as cp with its angle before the control and target" $
    unitaryToOpenQasm3 "q" (CP {n = 2} (quartersOfPiAngle32 1) 1 0) `shouldBe` "cp(angle[32](pi/4)) q[1], q[0];"

-- 2-qubit controlled gates without angles
twoQubitControlledGateTests : List TestResult
twoQubitControlledGateTests = Test.do
  test "CX is written as cx with the control first" $
    unitaryToOpenQasm3 "q" (CX {n = 2} 1 0) `shouldBe` "cx q[1], q[0];"

  test "CY is written as cy with the control first" $
    unitaryToOpenQasm3 "q" (CY {n = 2} 1 0) `shouldBe` "cy q[1], q[0];"

  test "CZ is written as cz with the control first" $
    unitaryToOpenQasm3 "q" (CZ {n = 2} 1 0) `shouldBe` "cz q[1], q[0];"

  test "CH is written as ch with the control first" $
    unitaryToOpenQasm3 "q" (CH {n = 2} 1 0) `shouldBe` "ch q[1], q[0];"

  test "CS is written as cs with the control first" $
    unitaryToOpenQasm3 "q" (CS {n = 2} 1 0) `shouldBe` "cs q[1], q[0];"

  test "CSDG is written as csdg with the control first" $
    unitaryToOpenQasm3 "q" (CSDG {n = 2} 1 0) `shouldBe` "csdg q[1], q[0];"

  test "CT is written as ct with the control first" $
    unitaryToOpenQasm3 "q" (CT {n = 2} 1 0) `shouldBe` "ct q[1], q[0];"

  test "CTDG is written as ctdg with the control first" $
    unitaryToOpenQasm3 "q" (CTDG {n = 2} 1 0) `shouldBe` "ctdg q[1], q[0];"

  test "CSX is written as csx with the control first" $
    unitaryToOpenQasm3 "q" (CSX {n = 2} 1 0) `shouldBe` "csx q[1], q[0];"

  test "CSXDG is written as csxdg with the control first" $
    unitaryToOpenQasm3 "q" (CSXDG {n = 2} 1 0) `shouldBe` "csxdg q[1], q[0];"

-- 2-qubit controlled rotations and the controlled U family
twoQubitControlledParametricGateTests : List TestResult
twoQubitControlledParametricGateTests = Test.do
  test "CRX is written as crx with its angle before the control and target" $
    unitaryToOpenQasm3 "q" (CRX {n = 2} (quartersOfPiAngle32 1) 1 0) `shouldBe` "crx(angle[32](pi/4)) q[1], q[0];"

  test "CRY is written as cry with its angle before the control and target" $
    unitaryToOpenQasm3 "q" (CRY {n = 2} (quartersOfPiAngle32 1) 1 0) `shouldBe` "cry(angle[32](pi/4)) q[1], q[0];"

  test "CRZ is written as crz with its angle before the control and target" $
    unitaryToOpenQasm3 "q" (CRZ {n = 2} (quartersOfPiAngle32 1) 1 0) `shouldBe` "crz(angle[32](pi/4)) q[1], q[0];"

  test "CU1 is written as cu1 with its angle before the control and target" $
    unitaryToOpenQasm3 "q" (CU1 {n = 2} (quartersOfPiAngle32 1) 1 0) `shouldBe` "cu1(angle[32](pi/4)) q[1], q[0];"

  test "CU2 is written as cu2 with its two angles in order" $
    unitaryToOpenQasm3 "q" (CU2 {n = 2} (quartersOfPiAngle32 1) (quartersOfPiAngle32 2) 1 0) `shouldBe`
      "cu2(angle[32](pi/4), angle[32](pi/2)) q[1], q[0];"

  test "CU3 is written as cu3 with its three angles in order" $
    unitaryToOpenQasm3 "q" (CU3 {n = 2} (quartersOfPiAngle32 1) (quartersOfPiAngle32 2) (quartersOfPiAngle32 3) 1 0) `shouldBe`
      "cu3(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[1], q[0];"

  test "CU is written as cu with its four angles in order before the control and target" $
    unitaryToOpenQasm3 "q"
      (CU {n = 2} (quartersOfPiAngle32 1) (quartersOfPiAngle32 2) (quartersOfPiAngle32 3) (quartersOfPiAngle32 4) 1 0) `shouldBe`
      "cu(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4), angle[32](pi)) q[1], q[0];"

-- 2-qubit gates that are not controlled gates
twoQubitInteractionGateTests : List TestResult
twoQubitInteractionGateTests = Test.do
  test "SWAP is written as swap with its operands in order" $
    unitaryToOpenQasm3 "q" (SWAP {n = 2} 1 0) `shouldBe` "swap q[1], q[0];"

  test "RXX is written as rxx with its angle before its operands" $
    unitaryToOpenQasm3 "q" (RXX {n = 2} (quartersOfPiAngle32 1) 1 0) `shouldBe` "rxx(angle[32](pi/4)) q[1], q[0];"

  test "RYY is written as ryy with its angle before its operands" $
    unitaryToOpenQasm3 "q" (RYY {n = 2} (quartersOfPiAngle32 1) 1 0) `shouldBe` "ryy(angle[32](pi/4)) q[1], q[0];"

  test "RZZ is written as rzz with its angle before its operands" $
    unitaryToOpenQasm3 "q" (RZZ {n = 2} (quartersOfPiAngle32 1) 1 0) `shouldBe` "rzz(angle[32](pi/4)) q[1], q[0];"

  test "RZX is written as rzx with its angle before the Z operand and the X operand" $
    unitaryToOpenQasm3 "q" (RZX {n = 2} (quartersOfPiAngle32 1) 1 0) `shouldBe` "rzx(angle[32](pi/4)) q[1], q[0];"

-- 3-qubit gates
threeQubitGateTests : List TestResult
threeQubitGateTests = Test.do
  test "CCX is written as ccx with both controls before the target" $
    unitaryToOpenQasm3 "q" (CCX {n = 3} 2 0 1) `shouldBe` "ccx q[2], q[0], q[1];"

  test "CSWAP is written as cswap with the control before the swapped qubits" $
    unitaryToOpenQasm3 "q" (CSWAP {n = 3} 2 0 1) `shouldBe` "cswap q[2], q[0], q[1];"

-- The Controlled wrapper
controlledGateTests : List TestResult
controlledGateTests = Test.do
  test "a controlled global phase lists only its control wires" $
    unitaryToOpenQasm3 "q" (Controlled {n = 2} [1, 0] [One, Zero] (GPHASE (quartersOfPiAngle32 1))) `shouldBe`
      "ctrl @ negctrl @ gphase(angle[32](pi/4)) q[1], q[0];"

  test "a plus control on a global phase changes the control's basis around it" $
    unitaryToOpenQasm3 "q" (Controlled {n = 1} [0] [Plus] (GPHASE (quartersOfPiAngle32 1))) `shouldBe`
      "h q[0];\nnegctrl @ gphase(angle[32](pi/4)) q[0];\nh q[0];"

  test "a zero control uses negctrl" $
    unitaryToOpenQasm3 "q" (Controlled {n = 2} [0] [Zero] (X 1)) `shouldBe`
      "negctrl @ x q[0], q[1];"

  test "a one control uses ctrl" $
    unitaryToOpenQasm3 "q" (Controlled {n = 2} [0] [One] (X 1)) `shouldBe`
      "ctrl @ x q[0], q[1];"

  test "a plus control changes basis around a negative control" $
    unitaryToOpenQasm3 "q" (Controlled {n = 2} [0] [Plus] (X 1)) `shouldBe`
      "h q[0];\nnegctrl @ x q[0], q[1];\nh q[0];"

  test "a minus control changes basis around a positive control" $
    unitaryToOpenQasm3 "q" (Controlled {n = 2} [0] [Minus] (X 1)) `shouldBe`
      "h q[0];\nctrl @ x q[0], q[1];\nh q[0];"

  test "a plus-i control applies S-dagger then H and restores with H then S" $
    unitaryToOpenQasm3 "q" (Controlled {n = 2} [0] [PlusI] (X 1)) `shouldBe`
      "sdg q[0];\nh q[0];\nnegctrl @ x q[0], q[1];\nh q[0];\ns q[0];"

  test "a minus-i control uses the opposite computational polarity to plus-i" $
    unitaryToOpenQasm3 "q" (Controlled {n = 2} [0] [MinusI] (X 1)) `shouldBe`
      "sdg q[0];\nh q[0];\nctrl @ x q[0], q[1];\nh q[0];\ns q[0];"

  test "nested controls retain their states, wire order and gate parameters" $
    unitaryToOpenQasm3 "qs"
      (Controlled {n = 3} [0] [PlusI]
        (Controlled [1] [Minus] (RZ (quartersOfPiAngle32 1) 2))) `shouldBe`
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
    unitaryToOpenQasm3 "q" (P {n = 2} (quartersOfPiAngle32 (-1)) 1) `shouldBe` "p(angle[32](7*pi/4)) q[1];"

  test "a negative 4π-periodic angle moves up by 2π, and a global phase of π restores the sign" $
    unitaryToOpenQasm3 "q" (RX {n = 2} (quartersOfPiAngle32 (-1)) 1) `shouldBe`
      "rx(angle[32](7*pi/4)) q[1];\ngphase(pi);"

  test "a two-qubit rotation without controls restores the sign with a global phase" $
    unitaryToOpenQasm3 "q" (RZZ {n = 2} (quartersOfPiAngle32 (-1)) 1 0) `shouldBe`
      "rzz(angle[32](7*pi/4)) q[1], q[0];\ngphase(pi);"

  test "a controlled rotation restores the sign on its control" $
    unitaryToOpenQasm3 "q" (CRX {n = 2} (quartersOfPiAngle32 (-1)) 1 0) `shouldBe`
      "crx(angle[32](7*pi/4)) q[1], q[0];\nctrl @ gphase(pi) q[1];"

  test "two shifted angles flip the sign twice, so the gate needs no correction" $
    unitaryToOpenQasm3 "q"
      (CU3 {n = 2} (quartersOfPiAngle32 1) (quartersOfPiAngle32 (-1)) (quartersOfPiAngle32 (-2)) 1 0) `shouldBe`
      "cu3(angle[32](pi/4), angle[32](7*pi/4), angle[32](3*pi/2)) q[1], q[0];"

  test "one shifted angle of CU2 flips the sign once, so the correction applies on its control" $
    unitaryToOpenQasm3 "q" (CU2 {n = 2} (quartersOfPiAngle32 (-1)) (quartersOfPiAngle32 2) 1 0) `shouldBe`
      "cu2(angle[32](7*pi/4), angle[32](pi/2)) q[1], q[0];\nctrl @ gphase(pi) q[1];"

  test "only the first angle of CU is 4π-periodic, so only its shift flips the sign" $
    unitaryToOpenQasm3 "q"
      (CU {n = 2} (quartersOfPiAngle32 (-1)) (quartersOfPiAngle32 (-2)) (quartersOfPiAngle32 (-3)) (quartersOfPiAngle32 (-4)) 1 0)
        `shouldBe`
      "cu(angle[32](7*pi/4), angle[32](3*pi/2), angle[32](5*pi/4), angle[32](pi)) q[1], q[0];\nctrl @ gphase(pi) q[1];"

  test "the controls of a Controlled wrapper come before the gate's own control in the correction" $
    unitaryToOpenQasm3 "q" (Controlled {n = 3} [2] [One] (CRX (quartersOfPiAngle32 (-1)) 1 0)) `shouldBe`
      "ctrl @ crx(angle[32](7*pi/4)) q[2], q[1], q[0];\nctrl @ ctrl @ gphase(pi) q[2], q[1];"

  test "the correction stays inside the basis changes of an X-basis control" $
    unitaryToOpenQasm3 "q" (Controlled {n = 2} [0] [Plus] (RZ (quartersOfPiAngle32 (-1)) 1)) `shouldBe`
      joinBy "\n"
        [ "h q[0];"
        , "negctrl @ rz(angle[32](7*pi/4)) q[0], q[1];"
        , "negctrl @ gphase(pi) q[0];"
        , "h q[0];"
        ]

  test "a negative angle whose denominator is not a power of 2 moves up by 2π" $
    unitaryToOpenQasm3 "q" (RX {n = 2} (angleFromFractionOfPi 32 (-3) 7) 1) `shouldBe`
      "rx(angle[32](11*pi/7)) q[1];\ngphase(pi);"

  -- 9π/4 reduces modulo 4π to -7π/4, which moves up by 2π to π/4. RX(9π/4) is
  -- -RX(π/4), so the global phase of π restores the sign.
  test "an angle of 2π or more is reduced modulo 4π, and a global phase of π restores the sign" $
    unitaryToOpenQasm3 "q" (RX {n = 2} (angleFromFractionOfPi 32 9 4) 1) `shouldBe`
      "rx(angle[32](pi/4)) q[1];\ngphase(pi);"

  test "an angle is written in lowest terms" $
    unitaryToOpenQasm3 "q" (RX {n = 2} (angleFromFractionOfPi 32 6 42) 1) `shouldBe`
      "rx(angle[32](pi/7)) q[1];"

  -- Negating -2π gives 2π, which reduces modulo 4π to -2π again.
  -- DSL.AdjointCompileTimeTest checks the wrap-around while type checking; this
  -- test checks it in compiled code.
  test "the adjoint of RX(-2π) is RX(-2π) again, written as 0 with a global phase of π" $
    unitaryToOpenQasm3 "q" (adjointUnitary (RX {n = 2} (angleFromFractionOfPi 32 (-2) 1) 1)) `shouldBe`
      "rx(angle[32](0.0)) q[1];\ngphase(pi);"

  test "a 64-bit angle is written as an angle[64]" $
    unitaryToOpenQasm3 "q" (RX {n = 2} (angleFromFractionOfPi 64 1 4) 1) `shouldBe`
      "rx(angle[64](pi/4)) q[1];"

  -- A 32-bit angle has steps of π/2^31. Moved up by 2π, -π/2^34 lies less than
  -- half a step below 2π, so the target would round it to 2π and store 0, a
  -- second shift by 2π. It is written as 0, and the two shifts cancel.
  test "a negative angle that would round up to 2π is written as 0 and flips no sign" $
    unitaryToOpenQasm3 "q" (CRX {n = 2} (angleFromFractionOfPi 32 (-1) 17179869184) 1 0) `shouldBe`
      "crx(angle[32](0.0)) q[1], q[0];"

  test "a positive angle that would round up to 2π is written as 0, and a global phase of π restores the sign" $
    unitaryToOpenQasm3 "q" (CRX {n = 2} (angleFromFractionOfPi 32 34359738367 17179869184) 1 0) `shouldBe`
      "crx(angle[32](0.0)) q[1], q[0];\nctrl @ gphase(pi) q[1];"

  test "an angle exactly half a step below 2π is written as 0" $
    unitaryToOpenQasm3 "q" (CRX {n = 2} (angleFromFractionOfPi 32 (-1) 4294967296) 1 0) `shouldBe`
      "crx(angle[32](0.0)) q[1], q[0];"

  test "an angle more than half a step below 2π keeps its value and its sign correction" $
    unitaryToOpenQasm3 "q" (CRX {n = 2} (angleFromFractionOfPi 32 (-1) 4294967295) 1 0) `shouldBe`
      "crx(angle[32](8589934589*pi/4294967295)) q[1], q[0];\nctrl @ gphase(pi) q[1];"

  -- -3π/2^62 lies 6 steps of an angle[64] below 0, but moved up by 2π, the
  -- target computes it as a double that rounds to 2π, which it stores as 0.
  test "a 64-bit angle whose double rounds to 2π is written as 0 and flips no sign" $
    unitaryToOpenQasm3 "q" (RX {n = 2} (angleFromFractionOfPi 64 (-3) 4611686018427387904) 1) `shouldBe`
      "rx(angle[64](0.0)) q[1];"

-- U2 and U3 under a Controlled wrapper. u2 and u3 in stdgates.inc halve a sum
-- of angles that a target may wrap first, so a controlled U2 or U3 is written
-- as the built-in U, and the serializer computes its phase and writes it as a
-- gphase on the controls.
controlledU2AndU3Tests : List TestResult
controlledU2AndU3Tests = Test.do
  test "a controlled U3 is written as U, with its phase -(θ+φ+λ)/2 on the control" $
    unitaryToOpenQasm3 "q"
      (Controlled {n = 2} [0] [One] (U3 (quartersOfPiAngle32 1) (quartersOfPiAngle32 2) (quartersOfPiAngle32 3) 1)) `shouldBe`
      "ctrl @ U(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[0], q[1];\nctrl @ gphase(angle[32](5*pi/4)) q[0];"

  test "a controlled U2 is written as U with θ = π/2, with its phase -(φ+λ+π/2)/2 on the control" $
    unitaryToOpenQasm3 "q" (Controlled {n = 2} [0] [One] (U2 (quartersOfPiAngle32 1) (quartersOfPiAngle32 2) 1)) `shouldBe`
      "ctrl @ U(angle[32](pi/2), angle[32](pi/4), angle[32](pi/2)) q[0], q[1];\nctrl @ gphase(angle[32](11*pi/8)) q[0];"

  test "U repeats every 2π, so the negative angles of a controlled U3 move up by 2π without a correction" $
    unitaryToOpenQasm3 "q"
      (Controlled {n = 2} [0] [One] (U3 (quartersOfPiAngle32 (-1)) (quartersOfPiAngle32 (-2)) (quartersOfPiAngle32 (-3)) 1))
        `shouldBe`
      "ctrl @ U(angle[32](7*pi/4), angle[32](3*pi/2), angle[32](5*pi/4)) q[0], q[1];\nctrl @ gphase(angle[32](3*pi/4)) q[0];"

  test "a controlled U3 whose phase is 0 is written without a gphase" $
    unitaryToOpenQasm3 "q"
      (Controlled {n = 2} [0] [One] (U3 (quartersOfPiAngle32 1) (quartersOfPiAngle32 (-1)) (quartersOfPiAngle32 0) 1)) `shouldBe`
      "ctrl @ U(angle[32](pi/4), angle[32](7*pi/4), angle[32](0.0)) q[0], q[1];"

  -- π/3 + π/4 = 7π/12, so the phase is -7π/24, which moves up by 2π to 41π/24.
  test "the phase of a controlled U3 adds angles with different denominators exactly" $
    unitaryToOpenQasm3 "q"
      (Controlled {n = 2} [0] [One]
        (U3 (angleFromFractionOfPi 32 1 3) (angleFromFractionOfPi 32 1 4) (angleFromFractionOfPi 32 0 1) 1)) `shouldBe`
      "ctrl @ U(angle[32](pi/3), angle[32](pi/4), angle[32](0.0)) q[0], q[1];\nctrl @ gphase(angle[32](41*pi/24)) q[0];"

  test "the phase of a controlled U3 with 64-bit angles is written as an angle[64]" $
    unitaryToOpenQasm3 "q"
      (Controlled {n = 2} [0] [One]
        (U3 (angleFromFractionOfPi 64 1 4) (angleFromFractionOfPi 64 1 2) (angleFromFractionOfPi 64 3 4) 1)) `shouldBe`
      "ctrl @ U(angle[64](pi/4), angle[64](pi/2), angle[64](3*pi/4)) q[0], q[1];\nctrl @ gphase(angle[64](5*pi/4)) q[0];"

  test "the phase of a controlled U3 takes the bit width of θ" $
    unitaryToOpenQasm3 "q"
      (Controlled {n = 2} [0] [One]
        (U3 (angleFromFractionOfPi 64 1 4) (quartersOfPiAngle32 2) (quartersOfPiAngle32 3) 1)) `shouldBe`
      "ctrl @ U(angle[64](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[0], q[1];\nctrl @ gphase(angle[64](5*pi/4)) q[0];"

  -- θ = (2^61+1)π/2^62 and φ = π/3 give the exact phase -(5·2^61+3)π/(3·2^63),
  -- whose denominator exceeds 2^62. It is rounded to -1921535841011411627π/2^62,
  -- which moves up by 2π.
  test "the phase of a controlled U3 is rounded to a denominator of at most 2^62" $
    unitaryToOpenQasm3 "q"
      (Controlled {n = 2} [0] [One]
        (U3 (angleFromFractionOfPi 64 2305843009213693953 4611686018427387904) (angleFromFractionOfPi 64 1 3)
            (angleFromFractionOfPi 64 0 1) 1)) `shouldBe`
      joinBy "\n"
        [ "ctrl @ U(angle[64](2305843009213693953*pi/4611686018427387904), angle[64](pi/3), angle[64](0.0)) q[0], q[1];"
        , "ctrl @ gphase(angle[64](7301836195843364181*pi/4611686018427387904)) q[0];"
        ]

  test "the phase of a controlled U3 is on every control of nested wrappers, inside their basis changes" $
    unitaryToOpenQasm3 "q"
      (Controlled {n = 3} [0] [Plus]
        (Controlled [1] [Zero] (U3 (quartersOfPiAngle32 1) (quartersOfPiAngle32 2) (quartersOfPiAngle32 3) 2))) `shouldBe`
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
