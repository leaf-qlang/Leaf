module Backend.OpenQasm3SingleGateProgramTest

import TestFramework

import Data.Fin
import Data.Vect
import Backend.Helper
import Compiler.Backend.OpenQASM3.CircuitSerializer
import DSL.Core
import DSL.Gates
import DSL.CircuitBuilder

%default total

--------------------------------------------------------------------------------
-- OpenQASM 3 programs of one-gate circuits
--------------------------------------------------------------------------------
-- For each constructor of DSL.Gates.GateKind except CallGate, which the
-- serializer does not write yet, a circuit made of that one gate, written with
-- its DSL.CircuitBuilder helper, becomes a complete program. Each of the 14
-- gates that stdgates.inc does not define brings its gate definition; every
-- other gate brings none. Each circuit is exactly as wide as its gate, except
-- that gphase, which acts on no wire, runs on a circuit of one wire.
--------------------------------------------------------------------------------

-- 1-qubit gates without angles
singleQubitGateProgramTests : List TestResult
singleQubitGateProgramTests = Test.do
  test "identity becomes a program with an id statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (identity 0)) `shouldBe`
      programWithoutGateDefinitions 1 "id q[0];"

  test "x becomes a program with an x statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (x 0)) `shouldBe`
      programWithoutGateDefinitions 1 "x q[0];"

  test "y becomes a program with a y statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (y 0)) `shouldBe`
      programWithoutGateDefinitions 1 "y q[0];"

  test "z becomes a program with a z statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (z 0)) `shouldBe`
      programWithoutGateDefinitions 1 "z q[0];"

  test "h becomes a program with an h statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (h 0)) `shouldBe`
      programWithoutGateDefinitions 1 "h q[0];"

  test "s becomes a program with an s statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (s 0)) `shouldBe`
      programWithoutGateDefinitions 1 "s q[0];"

  test "sdg becomes a program with an sdg statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (sdg 0)) `shouldBe`
      programWithoutGateDefinitions 1 "sdg q[0];"

  test "t becomes a program with a t statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (t 0)) `shouldBe`
      programWithoutGateDefinitions 1 "t q[0];"

  test "tdg becomes a program with a tdg statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (tdg 0)) `shouldBe`
      programWithoutGateDefinitions 1 "tdg q[0];"

  test "sx becomes a program with an sx statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (sx 0)) `shouldBe`
      programWithoutGateDefinitions 1 "sx q[0];"

  test "sxdg becomes a program that defines sxdg before using it" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (sxdg 0)) `shouldBe`
      programWithGateDefinition "gate sxdg a { inv @ sx a; }" 1 "sxdg q[0];"

-- 1-qubit rotations and the U family
singleQubitParametricGateProgramTests : List TestResult
singleQubitParametricGateProgramTests = Test.do
  test "rx becomes a program with an rx statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (rx (Const (quartersOfPiAngle32 1)) 0)) `shouldBe`
      programWithoutGateDefinitions 1 "rx(angle[32](pi/4)) q[0];"

  test "ry becomes a program with an ry statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (ry (Const (quartersOfPiAngle32 1)) 0)) `shouldBe`
      programWithoutGateDefinitions 1 "ry(angle[32](pi/4)) q[0];"

  test "rz becomes a program with an rz statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (rz (Const (quartersOfPiAngle32 1)) 0)) `shouldBe`
      programWithoutGateDefinitions 1 "rz(angle[32](pi/4)) q[0];"

  test "u becomes a program with a built-in U statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy)
      (u (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 2)) (Const (quartersOfPiAngle32 3)) 0)) `shouldBe`
      programWithoutGateDefinitions 1 "U(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[0];"

  test "u1 becomes a program with a u1 statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (u1 (Const (quartersOfPiAngle32 1)) 0)) `shouldBe`
      programWithoutGateDefinitions 1 "u1(angle[32](pi/4)) q[0];"

  test "u2 becomes a program with a u2 statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (u2 (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 2)) 0)) `shouldBe`
      programWithoutGateDefinitions 1 "u2(angle[32](pi/4), angle[32](pi/2)) q[0];"

  test "u3 becomes a program with a u3 statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy)
      (u3 (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 2)) (Const (quartersOfPiAngle32 3)) 0)) `shouldBe`
      programWithoutGateDefinitions 1 "u3(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[0];"

-- The global phase and the phase gates
phaseGateProgramTests : List TestResult
phaseGateProgramTests = Test.do
  test "gphase becomes a program with a gphase statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (gphase (Const (quartersOfPiAngle32 1)))) `shouldBe`
      programWithoutGateDefinitions 1 "gphase(angle[32](pi/4));"

  test "p becomes a program with a p statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 1 1 UnitTy) (p (Const (quartersOfPiAngle32 1)) 0)) `shouldBe`
      programWithoutGateDefinitions 1 "p(angle[32](pi/4)) q[0];"

  test "cp becomes a program with a cp statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (cp (Const (quartersOfPiAngle32 1)) 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "cp(angle[32](pi/4)) q[0], q[1];"

-- 2-qubit controlled gates without angles
twoQubitControlledGateProgramTests : List TestResult
twoQubitControlledGateProgramTests = Test.do
  test "cx becomes a program with a cx statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (cx 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "cx q[0], q[1];"

  test "cy becomes a program with a cy statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (cy 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "cy q[0], q[1];"

  test "cz becomes a program with a cz statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (cz 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "cz q[0], q[1];"

  test "ch becomes a program with a ch statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (ch 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "ch q[0], q[1];"

  test "cs becomes a program that defines cs before using it" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (cs 0 1)) `shouldBe`
      programWithGateDefinition "gate cs a, b { ctrl @ s a, b; }" 2 "cs q[0], q[1];"

  test "csdg becomes a program that defines csdg before using it" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (csdg 0 1)) `shouldBe`
      programWithGateDefinition "gate csdg a, b { ctrl @ sdg a, b; }" 2 "csdg q[0], q[1];"

  test "ct becomes a program that defines ct before using it" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (ct 0 1)) `shouldBe`
      programWithGateDefinition "gate ct a, b { ctrl @ t a, b; }" 2 "ct q[0], q[1];"

  test "ctdg becomes a program that defines ctdg before using it" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (ctdg 0 1)) `shouldBe`
      programWithGateDefinition "gate ctdg a, b { ctrl @ tdg a, b; }" 2 "ctdg q[0], q[1];"

  test "csx becomes a program that defines csx before using it" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (csx 0 1)) `shouldBe`
      programWithGateDefinition "gate csx a, b { ctrl @ sx a, b; }" 2 "csx q[0], q[1];"

  test "csxdg becomes a program that defines csxdg before using it" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (csxdg 0 1)) `shouldBe`
      programWithGateDefinition "gate csxdg a, b { ctrl @ inv @ sx a, b; }" 2 "csxdg q[0], q[1];"

-- 2-qubit controlled rotations and the controlled U family
twoQubitControlledParametricGateProgramTests : List TestResult
twoQubitControlledParametricGateProgramTests = Test.do
  test "crx becomes a program with a crx statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (crx (Const (quartersOfPiAngle32 1)) 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "crx(angle[32](pi/4)) q[0], q[1];"

  test "cry becomes a program with a cry statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (cry (Const (quartersOfPiAngle32 1)) 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "cry(angle[32](pi/4)) q[0], q[1];"

  test "crz becomes a program with a crz statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (crz (Const (quartersOfPiAngle32 1)) 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "crz(angle[32](pi/4)) q[0], q[1];"

  test "cu1 becomes a program that defines cu1 before using it" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (cu1 (Const (quartersOfPiAngle32 1)) 0 1)) `shouldBe`
      programWithGateDefinition "gate cu1(lambda) a, b { ctrl @ u1(lambda) a, b; }" 2 "cu1(angle[32](pi/4)) q[0], q[1];"

  -- Each angle is halved before it is negated: a target computes -phi/2 as
  -- (-phi)/2, which at a fixed angle size is π - φ/2.
  test "cu2 becomes a program that defines cu2 before using it" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy)
      (cu2 (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 2)) 0 1)) `shouldBe`
      programWithGateDefinition
        ("gate cu2(phi, lambda) a, b { "
          ++ "p(-(pi/4)) a; p(-(phi/2)) a; p(-(lambda/2)) a; ctrl @ U(pi/2, phi, lambda) a, b; }") 2
        "cu2(angle[32](pi/4), angle[32](pi/2)) q[0], q[1];"

  test "cu3 becomes a program that defines cu3 before using it" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy)
      (cu3 (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 2)) (Const (quartersOfPiAngle32 3)) 0 1)) `shouldBe`
      programWithGateDefinition
        ("gate cu3(theta, phi, lambda) a, b { "
          ++ "p(-(theta/2)) a; p(-(phi/2)) a; p(-(lambda/2)) a; ctrl @ U(theta, phi, lambda) a, b; }") 2
        "cu3(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4)) q[0], q[1];"

  test "cu becomes a program with a cu statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy)
      (cu (Const (quartersOfPiAngle32 1)) (Const (quartersOfPiAngle32 2)) (Const (quartersOfPiAngle32 3)) (Const (quartersOfPiAngle32 4)) 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "cu(angle[32](pi/4), angle[32](pi/2), angle[32](3*pi/4), angle[32](pi)) q[0], q[1];"

-- 2-qubit gates that are not controlled gates
twoQubitInteractionGateProgramTests : List TestResult
twoQubitInteractionGateProgramTests = Test.do
  test "swap becomes a program with a swap statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (swap 0 1)) `shouldBe`
      programWithoutGateDefinitions 2 "swap q[0], q[1];"

  test "rxx becomes a program that defines rxx before using it" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (rxx (Const (quartersOfPiAngle32 1)) 0 1)) `shouldBe`
      programWithGateDefinition
        "gate rxx(theta) a, b { h a; h b; cx a, b; rz(theta) b; cx a, b; h a; h b; }" 2
        "rxx(angle[32](pi/4)) q[0], q[1];"

  test "ryy becomes a program that defines ryy before using it" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (ryy (Const (quartersOfPiAngle32 1)) 0 1)) `shouldBe`
      programWithGateDefinition
        ("gate ryy(theta) a, b { rx(pi/2) a; rx(pi/2) b; cx a, b; rz(theta) b; "
          ++ "cx a, b; rx(-pi/2) a; rx(-pi/2) b; }") 2
        "ryy(angle[32](pi/4)) q[0], q[1];"

  test "rzz becomes a program that defines rzz before using it" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (rzz (Const (quartersOfPiAngle32 1)) 0 1)) `shouldBe`
      programWithGateDefinition "gate rzz(theta) a, b { cx a, b; rz(theta) b; cx a, b; }" 2
        "rzz(angle[32](pi/4)) q[0], q[1];"

  test "rzx becomes a program that defines rzx before using it" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (rzx (Const (quartersOfPiAngle32 1)) 0 1)) `shouldBe`
      programWithGateDefinition "gate rzx(theta) a, b { h b; cx a, b; rz(theta) b; cx a, b; h b; }" 2
        "rzx(angle[32](pi/4)) q[0], q[1];"

-- 3-qubit gates
threeQubitGateProgramTests : List TestResult
threeQubitGateProgramTests = Test.do
  test "ccx becomes a program with a ccx statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 3 3 UnitTy) (ccx 0 1 2)) `shouldBe`
      programWithoutGateDefinitions 3 "ccx q[0], q[1], q[2];"

  test "cswap becomes a program with a cswap statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 3 3 UnitTy) (cswap 0 1 2)) `shouldBe`
      programWithoutGateDefinitions 3 "cswap q[0], q[1], q[2];"

-- The Controlled wrapper
controlledGateProgramTests : List TestResult
controlledGateProgramTests = Test.do
  test "ctrl becomes a program with a ctrl-modified statement and no gate definitions" $
    circuitToOpenQasm3 "q" (the (Circuit General [] 2 2 UnitTy) (ctrl [0] [One] H [1])) `shouldBe`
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
