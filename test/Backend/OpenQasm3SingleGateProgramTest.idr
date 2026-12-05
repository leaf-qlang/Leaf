module Backend.OpenQasm3SingleGateProgramTest

import TestFramework

import Data.Fin
import Data.Vect
import Backend.Helper
import Compiler.Backend.OpenQASM3.CircuitSerializer
import DSL.Core
import DSL.Gates
import DSL.MonadicCircuitBuilder

%default total

--------------------------------------------------------------------------------
-- OpenQASM 3 programs of one-gate circuits
--------------------------------------------------------------------------------
-- For each gate constructor of DSL.Gates.UnitaryGate, a circuit made of that
-- one gate, written with its DSL.MonadicCircuitBuilder helper, becomes a complete
-- program. Each of the 14 gates that stdgates.inc does not define brings its
-- gate definition; every other gate brings none. Each circuit is exactly as
-- wide as its gate.
--------------------------------------------------------------------------------

-- 1-qubit gates without angles
singleQubitGateProgramTests : List TestResult
singleQubitGateProgramTests = Test.do
  test "identity becomes a program with an id statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (identity 0)) `shouldBe`
      programWithoutGateDefinitions 1 "id q[0];"

  test "x becomes a program with an x statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (x 0)) `shouldBe`
      programWithoutGateDefinitions 1 "x q[0];"

  test "y becomes a program with a y statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (y 0)) `shouldBe`
      programWithoutGateDefinitions 1 "y q[0];"

  test "z becomes a program with a z statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (z 0)) `shouldBe`
      programWithoutGateDefinitions 1 "z q[0];"

  test "h becomes a program with an h statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (h 0)) `shouldBe`
      programWithoutGateDefinitions 1 "h q[0];"

  test "s becomes a program with an s statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (s 0)) `shouldBe`
      programWithoutGateDefinitions 1 "s q[0];"

  test "sdg becomes a program with an sdg statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (sdg 0)) `shouldBe`
      programWithoutGateDefinitions 1 "sdg q[0];"

  test "t becomes a program with a t statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (t 0)) `shouldBe`
      programWithoutGateDefinitions 1 "t q[0];"

  test "tdg becomes a program with a tdg statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (tdg 0)) `shouldBe`
      programWithoutGateDefinitions 1 "tdg q[0];"

  test "sx becomes a program with an sx statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (sx 0)) `shouldBe`
      programWithoutGateDefinitions 1 "sx q[0];"

  test "sxdg becomes a program that defines sxdg before using it" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (sxdg 0)) `shouldBe`
      programWithGateDefinition "gate sxdg a { inv @ sx a; }" 1 "sxdg q[0];"

-- 1-qubit rotations and the U family
singleQubitParametricGateProgramTests : List TestResult
singleQubitParametricGateProgramTests = Test.do
  test "rx becomes a program with an rx statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (rx (quartersOfPiAngle32 1) 0)) `shouldBe`
      programWithoutGateDefinitions 1 "rx(angle[32](pi/4)) q[0];"

  test "ry becomes a program with an ry statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (ry (quartersOfPiAngle32 1) 0)) `shouldBe`
      programWithoutGateDefinitions 1 "ry(angle[32](pi/4)) q[0];"

  test "rz becomes a program with an rz statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (rz (quartersOfPiAngle32 1) 0)) `shouldBe`
      programWithoutGateDefinitions 1 "rz(angle[32](pi/4)) q[0];"

  test "u becomes a program with a built-in U statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType)
      (u (quartersOfPiAngle32 1) (quartersOfPiAngle32 2) (quartersOfPiAngle32 3) 0)) `shouldBe`
      programWithoutGateDefinitions 1 "U(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[0];"

  test "u1 becomes a program with a u1 statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (u1 (quartersOfPiAngle32 1) 0)) `shouldBe`
      programWithoutGateDefinitions 1 "u1(angle[32](pi/4)) q[0];"

  test "u2 becomes a program with a u2 statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (u2 (quartersOfPiAngle32 1) (quartersOfPiAngle32 2) 0)) `shouldBe`
      programWithoutGateDefinitions 1 "u2(angle[32](pi/4), angle[32](pi/2)) q[0];"

  test "u3 becomes a program with a u3 statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType)
      (u3 (quartersOfPiAngle32 1) (quartersOfPiAngle32 2) (quartersOfPiAngle32 3) 0)) `shouldBe`
      programWithoutGateDefinitions 1 "u3(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[0];"

-- The global phase and the phase gates
phaseGateProgramTests : List TestResult
phaseGateProgramTests = Test.do
  test "gphase becomes a program with a gphase statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (gphase (quartersOfPiAngle32 1))) `shouldBe`
      programWithoutGateDefinitions 1 "gphase(angle[32](pi/4));"

  test "p becomes a program with a p statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 1 1 UnitType) (p (quartersOfPiAngle32 1) 0)) `shouldBe`
      programWithoutGateDefinitions 1 "p(angle[32](pi/4)) q[0];"

  test "cp becomes a program with a cp statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (cp (quartersOfPiAngle32 1) 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "cp(angle[32](pi/4)) q[0], q[1];"

-- 2-qubit controlled gates without angles
twoQubitControlledGateProgramTests : List TestResult
twoQubitControlledGateProgramTests = Test.do
  test "cx becomes a program with a cx statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (cx 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "cx q[0], q[1];"

  test "cy becomes a program with a cy statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (cy 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "cy q[0], q[1];"

  test "cz becomes a program with a cz statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (cz 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "cz q[0], q[1];"

  test "ch becomes a program with a ch statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (ch 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "ch q[0], q[1];"

  test "cs becomes a program that defines cs before using it" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (cs 0 1)) `shouldBe`
      programWithGateDefinition "gate cs a, b { ctrl @ s a, b; }" 2 "cs q[0], q[1];"

  test "csdg becomes a program that defines csdg before using it" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (csdg 0 1)) `shouldBe`
      programWithGateDefinition "gate csdg a, b { ctrl @ sdg a, b; }" 2 "csdg q[0], q[1];"

  test "ct becomes a program that defines ct before using it" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (ct 0 1)) `shouldBe`
      programWithGateDefinition "gate ct a, b { ctrl @ t a, b; }" 2 "ct q[0], q[1];"

  test "ctdg becomes a program that defines ctdg before using it" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (ctdg 0 1)) `shouldBe`
      programWithGateDefinition "gate ctdg a, b { ctrl @ tdg a, b; }" 2 "ctdg q[0], q[1];"

  test "csx becomes a program that defines csx before using it" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (csx 0 1)) `shouldBe`
      programWithGateDefinition "gate csx a, b { ctrl @ sx a, b; }" 2 "csx q[0], q[1];"

  test "csxdg becomes a program that defines csxdg before using it" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (csxdg 0 1)) `shouldBe`
      programWithGateDefinition "gate csxdg a, b { ctrl @ inv @ sx a, b; }" 2 "csxdg q[0], q[1];"

-- 2-qubit controlled rotations and the controlled U family
twoQubitControlledParametricGateProgramTests : List TestResult
twoQubitControlledParametricGateProgramTests = Test.do
  test "crx becomes a program with a crx statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (crx (quartersOfPiAngle32 1) 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "crx(angle[32](pi/4)) q[0], q[1];"

  test "cry becomes a program with a cry statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (cry (quartersOfPiAngle32 1) 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "cry(angle[32](pi/4)) q[0], q[1];"

  test "crz becomes a program with a crz statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (crz (quartersOfPiAngle32 1) 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "crz(angle[32](pi/4)) q[0], q[1];"

  test "cu1 becomes a program that defines cu1 before using it" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (cu1 (quartersOfPiAngle32 1) 0 1)) `shouldBe`
      programWithGateDefinition "gate cu1(lambda) a, b { ctrl @ u1(lambda) a, b; }" 2 "cu1(angle[32](pi/4)) q[0], q[1];"

  -- Each angle is halved before it is negated: a target computes -phi/2 as
  -- (-phi)/2, which at a fixed angle size is π - φ/2.
  test "cu2 becomes a program that defines cu2 before using it" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType)
      (cu2 (quartersOfPiAngle32 1) (quartersOfPiAngle32 2) 0 1)) `shouldBe`
      programWithGateDefinition
        ("gate cu2(phi, lambda) a, b { "
          ++ "p(-(pi/4)) a; p(-(phi/2)) a; p(-(lambda/2)) a; ctrl @ U(pi/2, phi, lambda) a, b; }") 2
        "cu2(angle[32](pi/4), angle[32](pi/2)) q[0], q[1];"

  test "cu3 becomes a program that defines cu3 before using it" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType)
      (cu3 (quartersOfPiAngle32 1) (quartersOfPiAngle32 2) (quartersOfPiAngle32 3) 0 1)) `shouldBe`
      programWithGateDefinition
        ("gate cu3(theta, phi, lambda) a, b { "
          ++ "p(-(theta/2)) a; p(-(phi/2)) a; p(-(lambda/2)) a; ctrl @ U(theta, phi, lambda) a, b; }") 2
        "cu3(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[0], q[1];"

  test "cu becomes a program with a cu statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType)
      (cu (quartersOfPiAngle32 1) (quartersOfPiAngle32 2) (quartersOfPiAngle32 3) (quartersOfPiAngle32 4) 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "cu(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4), angle[32](pi)) q[0], q[1];"

-- 2-qubit gates that are not controlled gates
twoQubitInteractionGateProgramTests : List TestResult
twoQubitInteractionGateProgramTests = Test.do
  test "swap becomes a program with a swap statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (swap 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "swap q[0], q[1];"

  test "rxx becomes a program that defines rxx before using it" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (rxx (quartersOfPiAngle32 1) 0 1)) `shouldBe`
      programWithGateDefinition
        "gate rxx(theta) a, b { h a; h b; cx a, b; rz(theta) b; cx a, b; h a; h b; }" 2
        "rxx(angle[32](pi/4)) q[0], q[1];"

  test "ryy becomes a program that defines ryy before using it" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (ryy (quartersOfPiAngle32 1) 0 1)) `shouldBe`
      programWithGateDefinition
        ("gate ryy(theta) a, b { rx(pi/2) a; rx(pi/2) b; cx a, b; rz(theta) b; "
          ++ "cx a, b; rx(-pi/2) a; rx(-pi/2) b; }") 2
        "ryy(angle[32](pi/4)) q[0], q[1];"

  test "rzz becomes a program that defines rzz before using it" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (rzz (quartersOfPiAngle32 1) 0 1)) `shouldBe`
      programWithGateDefinition "gate rzz(theta) a, b { cx a, b; rz(theta) b; cx a, b; }" 2
        "rzz(angle[32](pi/4)) q[0], q[1];"

  test "rzx becomes a program that defines rzx before using it" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (rzx (quartersOfPiAngle32 1) 0 1)) `shouldBe`
      programWithGateDefinition "gate rzx(theta) a, b { h b; cx a, b; rz(theta) b; cx a, b; h b; }" 2
        "rzx(angle[32](pi/4)) q[0], q[1];"

-- 3-qubit gates
threeQubitGateProgramTests : List TestResult
threeQubitGateProgramTests = Test.do
  test "ccx becomes a program with a ccx statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 3 3 UnitType) (ccx 0 1 2)) `shouldBe`
      programWithoutGateDefinitions 3 "ccx q[0], q[1], q[2];"

  test "cswap becomes a program with a cswap statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 3 3 UnitType) (cswap 0 1 2)) `shouldBe`
      programWithoutGateDefinitions 3 "cswap q[0], q[1], q[2];"

-- The Controlled wrapper
controlledGateProgramTests : List TestResult
controlledGateProgramTests = Test.do
  test "ctrl becomes a program with a ctrl-modified statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit Angle32 [] 2 2 UnitType) (ctrl [0] [One] (H 1))) `shouldBe`
      programWithoutGateDefinitions 2 "ctrl @ h q[0], q[1];"

export
runOpenQasm3SingleGateProgramTests : IO Bool
runOpenQasm3SingleGateProgramTests =
  runTests $ singleQubitGateProgramTests
    ++ singleQubitParametricGateProgramTests
    ++ phaseGateProgramTests
    ++ twoQubitControlledGateProgramTests
    ++ twoQubitControlledParametricGateProgramTests
    ++ twoQubitInteractionGateProgramTests
    ++ threeQubitGateProgramTests
    ++ controlledGateProgramTests
