module Backend.OpenQasm3UnitaryGateSerializerTest

import TestFramework

import Data.Fin
import Data.String
import Data.Vect
import Compiler.Backend.OpenQASM3.UnitaryGateSerializer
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
    unitaryToOpenQasm3 "q" (RX {n = 2} (MkRadians 0.25) 1) `shouldBe` "rx(0.25) q[1];"

  test "RY is written as ry with its angle" $
    unitaryToOpenQasm3 "q" (RY {n = 2} (MkRadians 0.25) 1) `shouldBe` "ry(0.25) q[1];"

  test "RZ is written as rz with its angle" $
    unitaryToOpenQasm3 "q" (RZ {n = 2} (MkRadians 0.25) 1) `shouldBe` "rz(0.25) q[1];"

  test "U is written as the built-in U with its three angles in order" $
    unitaryToOpenQasm3 "q" (U {n = 2} (MkRadians 0.25) (MkRadians 0.5) (MkRadians 0.75) 1) `shouldBe`
      "U(0.25, 0.5, 0.75) q[1];"

  test "U1 is written as u1 with its angle" $
    unitaryToOpenQasm3 "q" (U1 {n = 2} (MkRadians 0.25) 1) `shouldBe` "u1(0.25) q[1];"

  test "U2 is written as u2 with its two angles in order" $
    unitaryToOpenQasm3 "q" (U2 {n = 2} (MkRadians 0.25) (MkRadians 0.5) 1) `shouldBe` "u2(0.25, 0.5) q[1];"

  test "U3 is written as u3 with its three angles in order" $
    unitaryToOpenQasm3 "q" (U3 {n = 2} (MkRadians 0.25) (MkRadians 0.5) (MkRadians 0.75) 1) `shouldBe`
      "u3(0.25, 0.5, 0.75) q[1];"

-- The global phase and the phase gates
phaseGateTests : List TestResult
phaseGateTests = Test.do
  test "GPHASE is written as gphase with no operands and no space before the semicolon" $
    unitaryToOpenQasm3 "q" (GPHASE {n = 1} (MkRadians 0.25)) `shouldBe` "gphase(0.25);"

  test "GPHASE is written the same in a register with no wires" $
    unitaryToOpenQasm3 "q" (GPHASE {n = 0} (MkRadians 0.25)) `shouldBe` "gphase(0.25);"

  test "P is written as p with its angle" $
    unitaryToOpenQasm3 "q" (P {n = 2} (MkRadians 0.25) 1) `shouldBe` "p(0.25) q[1];"

  test "CP is written as cp with its angle before the control and target" $
    unitaryToOpenQasm3 "q" (CP {n = 2} (MkRadians 0.25) 1 0) `shouldBe` "cp(0.25) q[1], q[0];"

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
    unitaryToOpenQasm3 "q" (CRX {n = 2} (MkRadians 0.25) 1 0) `shouldBe` "crx(0.25) q[1], q[0];"

  test "CRY is written as cry with its angle before the control and target" $
    unitaryToOpenQasm3 "q" (CRY {n = 2} (MkRadians 0.25) 1 0) `shouldBe` "cry(0.25) q[1], q[0];"

  test "CRZ is written as crz with its angle before the control and target" $
    unitaryToOpenQasm3 "q" (CRZ {n = 2} (MkRadians 0.25) 1 0) `shouldBe` "crz(0.25) q[1], q[0];"

  test "CU1 is written as cu1 with its angle before the control and target" $
    unitaryToOpenQasm3 "q" (CU1 {n = 2} (MkRadians 0.25) 1 0) `shouldBe` "cu1(0.25) q[1], q[0];"

  test "CU2 is written as cu2 with its two angles in order" $
    unitaryToOpenQasm3 "q" (CU2 {n = 2} (MkRadians 0.25) (MkRadians 0.5) 1 0) `shouldBe`
      "cu2(0.25, 0.5) q[1], q[0];"

  test "CU3 is written as cu3 with its three angles in order" $
    unitaryToOpenQasm3 "q" (CU3 {n = 2} (MkRadians 0.25) (MkRadians 0.5) (MkRadians 0.75) 1 0) `shouldBe`
      "cu3(0.25, 0.5, 0.75) q[1], q[0];"

  test "CU is written as cu with its four angles in order before the control and target" $
    unitaryToOpenQasm3 "q"
      (CU {n = 2} (MkRadians 0.25) (MkRadians 0.5) (MkRadians 0.75) (MkRadians 1.0) 1 0) `shouldBe`
      "cu(0.25, 0.5, 0.75, 1.0) q[1], q[0];"

-- 2-qubit gates that are not controlled gates
twoQubitInteractionGateTests : List TestResult
twoQubitInteractionGateTests = Test.do
  test "SWAP is written as swap with its operands in order" $
    unitaryToOpenQasm3 "q" (SWAP {n = 2} 1 0) `shouldBe` "swap q[1], q[0];"

  test "RXX is written as rxx with its angle before its operands" $
    unitaryToOpenQasm3 "q" (RXX {n = 2} (MkRadians 0.25) 1 0) `shouldBe` "rxx(0.25) q[1], q[0];"

  test "RYY is written as ryy with its angle before its operands" $
    unitaryToOpenQasm3 "q" (RYY {n = 2} (MkRadians 0.25) 1 0) `shouldBe` "ryy(0.25) q[1], q[0];"

  test "RZZ is written as rzz with its angle before its operands" $
    unitaryToOpenQasm3 "q" (RZZ {n = 2} (MkRadians 0.25) 1 0) `shouldBe` "rzz(0.25) q[1], q[0];"

  test "RZX is written as rzx with its angle before the Z operand and the X operand" $
    unitaryToOpenQasm3 "q" (RZX {n = 2} (MkRadians 0.25) 1 0) `shouldBe` "rzx(0.25) q[1], q[0];"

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
    unitaryToOpenQasm3 "q" (Controlled {n = 2} [1, 0] [One, Zero] (GPHASE (MkRadians 0.25))) `shouldBe`
      "ctrl @ negctrl @ gphase(0.25) q[1], q[0];"

  test "a plus control on a global phase changes the control's basis around it" $
    unitaryToOpenQasm3 "q" (Controlled {n = 1} [0] [Plus] (GPHASE (MkRadians 0.25))) `shouldBe`
      "h q[0];\nnegctrl @ gphase(0.25) q[0];\nh q[0];"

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
        (Controlled [1] [Minus] (RZ (MkRadians 0.25) 2))) `shouldBe`
      joinBy "\n"
        [ "sdg qs[0];"
        , "h qs[0];"
        , "h qs[1];"
        , "negctrl @ ctrl @ rz(0.25) qs[0], qs[1], qs[2];"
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

-- Negative angles, which a target may store modulo 2π. A 4π-periodic angle is
-- written shifted into [0, 2π), and an odd number of shifts, which flips the
-- sign of the gate, is undone by a phase of π on the gate's controls.
negativeAngleTests : List TestResult
negativeAngleTests = Test.do
  test "a negative 2π-periodic angle is written as it is" $
    unitaryToOpenQasm3 "q" (P {n = 2} (MkRadians (-0.25)) 1) `shouldBe` "p(-0.25) q[1];"

  test "a negative 4π-periodic angle moves up by 2π, and a global phase of π restores the sign" $
    unitaryToOpenQasm3 "q" (RX {n = 2} (MkRadians (-0.25)) 1) `shouldBe`
      "rx(6.033185307179586) q[1];\ngphase(pi);"

  test "a two-qubit rotation without controls restores the sign with a global phase" $
    unitaryToOpenQasm3 "q" (RZZ {n = 2} (MkRadians (-0.25)) 1 0) `shouldBe`
      "rzz(6.033185307179586) q[1], q[0];\ngphase(pi);"

  test "a controlled rotation restores the sign on its control" $
    unitaryToOpenQasm3 "q" (CRX {n = 2} (MkRadians (-0.25)) 1 0) `shouldBe`
      "crx(6.033185307179586) q[1], q[0];\nctrl @ gphase(pi) q[1];"

  test "two shifted angles flip the sign twice, so the gate needs no correction" $
    unitaryToOpenQasm3 "q"
      (CU3 {n = 2} (MkRadians 0.25) (MkRadians (-0.25)) (MkRadians (-0.5)) 1 0) `shouldBe`
      "cu3(0.25, 6.033185307179586, 5.783185307179586) q[1], q[0];"

  test "one shifted angle of CU2 flips the sign once, so the correction applies on its control" $
    unitaryToOpenQasm3 "q" (CU2 {n = 2} (MkRadians (-0.25)) (MkRadians 0.5) 1 0) `shouldBe`
      "cu2(6.033185307179586, 0.5) q[1], q[0];\nctrl @ gphase(pi) q[1];"

  test "only the first angle of CU is 4π-periodic, so its other negative angles are written as they are" $
    unitaryToOpenQasm3 "q"
      (CU {n = 2} (MkRadians (-0.25)) (MkRadians (-0.5)) (MkRadians (-0.75)) (MkRadians (-1.0)) 1 0)
        `shouldBe`
      "cu(6.033185307179586, -0.5, -0.75, -1.0) q[1], q[0];\nctrl @ gphase(pi) q[1];"

  test "the controls of a Controlled wrapper come before the gate's own control in the correction" $
    unitaryToOpenQasm3 "q" (Controlled {n = 3} [2] [One] (CRX (MkRadians (-0.25)) 1 0)) `shouldBe`
      "ctrl @ crx(6.033185307179586) q[2], q[1], q[0];\nctrl @ ctrl @ gphase(pi) q[2], q[1];"

  test "the correction stays inside the basis changes of an X-basis control" $
    unitaryToOpenQasm3 "q" (Controlled {n = 2} [0] [Plus] (RZ (MkRadians (-0.25)) 1)) `shouldBe`
      joinBy "\n"
        [ "h q[0];"
        , "negctrl @ rz(6.033185307179586) q[0], q[1];"
        , "negctrl @ gphase(pi) q[0];"
        , "h q[0];"
        ]

  test "an angle within rounding below 0 is written as 0 and flips no sign" $
    unitaryToOpenQasm3 "q" (RX {n = 2} (MkRadians (-1.0e-17)) 1) `shouldBe` "rx(0.0) q[1];"

-- U2 and U3 under a Controlled wrapper. u2 and u3 in stdgates.inc halve a sum
-- of angles that a target may wrap first, so a controlled U2 or U3 is written
-- as the built-in U, and the serializer computes its phase and writes it as a
-- gphase on the controls.
controlledU2AndU3Tests : List TestResult
controlledU2AndU3Tests = Test.do
  test "a controlled U3 is written as U, with its phase -(θ+φ+λ)/2 on the control" $
    unitaryToOpenQasm3 "q"
      (Controlled {n = 2} [0] [One] (U3 (MkRadians 0.25) (MkRadians 0.5) (MkRadians 0.75) 1)) `shouldBe`
      "ctrl @ U(0.25, 0.5, 0.75) q[0], q[1];\nctrl @ gphase(-0.75) q[0];"

  test "a controlled U2 is written as U with θ = π/2, with its phase -(φ+λ+π/2)/2 on the control" $
    unitaryToOpenQasm3 "q" (Controlled {n = 2} [0] [One] (U2 (MkRadians 0.25) (MkRadians 0.5) 1)) `shouldBe`
      "ctrl @ U(1.5707963267948966, 0.25, 0.5) q[0], q[1];\nctrl @ gphase(-1.1603981633974483) q[0];"

  test "U repeats every 2π, so the negative angles of a controlled U3 are written as they are" $
    unitaryToOpenQasm3 "q"
      (Controlled {n = 2} [0] [One] (U3 (MkRadians (-0.25)) (MkRadians (-0.5)) (MkRadians (-0.75)) 1))
        `shouldBe`
      "ctrl @ U(-0.25, -0.5, -0.75) q[0], q[1];\nctrl @ gphase(0.75) q[0];"

  test "a controlled U3 whose phase is 0 is written without a gphase" $
    unitaryToOpenQasm3 "q"
      (Controlled {n = 2} [0] [One] (U3 (MkRadians 0.25) (MkRadians (-0.25)) (MkRadians 0) 1)) `shouldBe`
      "ctrl @ U(0.25, -0.25, 0.0) q[0], q[1];"

  test "the phase of a controlled U3 is on every control of nested wrappers, inside their basis changes" $
    unitaryToOpenQasm3 "q"
      (Controlled {n = 3} [0] [Plus]
        (Controlled [1] [Zero] (U3 (MkRadians 0.25) (MkRadians 0.5) (MkRadians 0.75) 2))) `shouldBe`
      joinBy "\n"
        [ "h q[0];"
        , "negctrl @ negctrl @ U(0.25, 0.5, 0.75) q[0], q[1], q[2];"
        , "negctrl @ negctrl @ gphase(-0.75) q[0], q[1];"
        , "h q[0];"
        ]

  test "an additional global phase is written on the controls of the statement and of the gate" $
    gateCallToOpenQasm3 "q"
      (MkOpenQasmGateCall {n = 3} [One] "cx" Nothing 1 [] [2, 1, 0] (Just 0.25)) `shouldBe`
      "ctrl @ cx q[2], q[1], q[0];\nctrl @ ctrl @ gphase(0.25) q[2], q[1];"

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
