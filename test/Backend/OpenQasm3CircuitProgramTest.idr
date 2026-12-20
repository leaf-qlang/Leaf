module Backend.OpenQasm3CircuitProgramTest

import TestFramework

import Data.Fin
import Data.Vect
import Backend.Helper
import Compiler.Backend.OpenQASM3.CircuitSerializer
import DSL.Core
import DSL.Examples.Deutsch
import DSL.Gates
import DSL.CircuitBuilder

%default total

--------------------------------------------------------------------------------
-- OpenQASM 3 programs of whole circuits
--------------------------------------------------------------------------------
-- How circuitToOpenQasm3 lays out a program, maps circuit wires to the qubits
-- of the qubit register, and returns classical results. The translation of
-- each single gate is tested in OpenQasm3UnitaryGateSerializerTest and
-- OpenQasm3SingleGateProgramTest.
--
-- Each test defines its circuit with DSL.CircuitBuilder, in a let block above
-- the program it expects.
--
-- Each expected program is written out as a multi-line string. The closing
-- """ drops the newline before it, so every block ends with an empty line to
-- keep the newline that ends a program.
--------------------------------------------------------------------------------

-- The sections of a program and the gate definitions it includes
programLayoutTests : List TestResult
programLayoutTests = Test.do
  test "a program starts with the header and the standard gate library, then declares the input qubits" $
    let
      sampleCircuit : Circuit General [] 1 1 UnitTy
      sampleCircuit = emptyCircuit
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        qubit[1] q;

        """

  test "the qubit register and every qubit operand take the register name the program is given" $
    let
      sampleCircuit : Circuit General [] 1 2 BitTy
      sampleCircuit = do
        h 0
        allocate [One]
        measure 1
    in
      circuitToOpenQasm3 "register" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        qubit[2] register;
        output bit result;

        h register[0];
        reset register[1];
        x register[1];
        bit c0 = measure register[1];
        result = c0;

        """

  test "a circuit without qubits declares no qubit register" $
    let
      sampleCircuit : Circuit General [] 0 0 UnitTy
      sampleCircuit = do
        gphase (Const (quartersOfPiAngle32 1))
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        gphase(angle[32](pi/4));

        """

  test "a circuit of standard gates needs no gate definitions" $
    let
      sampleCircuit : Circuit General [] 2 2 UnitTy
      sampleCircuit = do
        h 0
        cx 0 1
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        qubit[2] q;

        h q[0];
        cx q[0], q[1];

        """

  test "a gate missing from stdgates.inc is defined once, before the circuit" $
    let
      sampleCircuit : Circuit General [] 2 2 UnitTy
      sampleCircuit = do
        sxdg 0
        sxdg 1
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        gate sxdg a { inv @ sx a; }

        qubit[2] q;

        sxdg q[0];
        sxdg q[1];

        """

  test "gate definitions follow the order in which the circuit first uses their gates" $
    let
      sampleCircuit : Circuit General [] 2 2 UnitTy
      sampleCircuit = do
        rzz (Const (quartersOfPiAngle32 1)) 0 1
        cs 0 1
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        gate rzz(theta) a, b { cx a, b; rz(theta) b; cx a, b; }
        gate cs a, b { ctrl @ s a, b; }

        qubit[2] q;

        rzz(angle[32](pi/4)) q[0], q[1];
        cs q[0], q[1];

        """

  test "a controlled gate brings the definition of the gate it controls" $
    let
      sampleCircuit : Circuit General [] 3 3 UnitTy
      sampleCircuit = do
        ctrl [0] [One] (CU1 (Const (quartersOfPiAngle32 1))) [1, 2]
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        gate cu1(lambda) a, b { ctrl @ u1(lambda) a, b; }

        qubit[3] q;

        ctrl @ cu1(angle[32](pi/4)) q[0], q[1], q[2];

        """

-- Allocation, discarding, parallel composition and reset
wireMappingTests : List TestResult
wireMappingTests = Test.do
  test "allocated qubits follow the input qubits and are reset, then prepared" $
    let
      sampleCircuit : Circuit General [] 1 3 UnitTy
      sampleCircuit = do
        allocate [One, MinusI]
        cx 1 2
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        qubit[3] q;

        reset q[1];
        x q[1];
        reset q[2];
        x q[2];
        h q[2];
        s q[2];
        cx q[1], q[2];

        """

  test "a discarded qubit's index is not reused, and the remaining wires shift down" $
    let
      sampleCircuit : Circuit General [] 2 2 UnitTy
      sampleCircuit = do
        discard [0]
        allocate [Zero]
        cx 0 1
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        qubit[3] q;

        reset q[2];
        cx q[1], q[2];

        """

  test "discarding several qubits at once keeps the remaining wires in order" $
    let
      sampleCircuit : Circuit General [] 5 2 UnitTy
      sampleCircuit = do
        discard [3, 0, 1]
        cx 0 1
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        qubit[5] q;

        cx q[2], q[4];

        """

  test "the right side of a parallel circuit acts on the wires after the left side's" $
    let
      hadamardOnOneWire : Circuit General [] 1 1 UnitTy
      hadamardOnOneWire = do
        h 0

      controlledNotOnTwoWires : Circuit General [] 2 2 UnitTy
      controlledNotOnTwoWires = do
        cx 0 1

      sampleCircuit : Circuit General [] 3 3 UnitTy
      sampleCircuit = do
        parallel hadamardOnOneWire controlledNotOnTwoWires
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        qubit[3] q;

        h q[0];
        cx q[1], q[2];

        """

  test "a reset of several qubits resets each one, in the order listed" $
    let
      sampleCircuit : Circuit General [] 3 3 UnitTy
      sampleCircuit = do
        reset [2, 0]
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        qubit[3] q;

        reset q[2];
        reset q[0];

        """

-- Measurements and the circuit's classical result
classicalResultTests : List TestResult
classicalResultTests = Test.do
  test "a measured bit is returned through an output variable" $
    let
      sampleCircuit : Circuit General [] 1 1 BitTy
      sampleCircuit = do
        outcome <- measure 0
        return outcome
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        qubit[1] q;
        output bit result;

        bit c0 = measure q[0];
        result = c0;

        """

  test "an array measurement fills a bit array in the order its wires are listed" $
    let
      sampleCircuit : Circuit General [] 3 3 (BitsTy 2)
      sampleCircuit = do
        measureMany [2, 0]
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        qubit[3] q;
        output bit[2] result;

        bit[2] c0;
        c0[0] = measure q[2];
        c0[1] = measure q[0];
        result = c0;

        """

  test "bits returned together fill a new bit array in the order listed" $
    let
      sampleCircuit : Circuit General [] 2 2 (BitsTy 2)
      sampleCircuit = do
        firstOutcome <- measure 0
        secondOutcome <- measure 1
        returnBits [secondOutcome, firstOutcome]
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        qubit[2] q;
        output bit[2] result;

        bit c0 = measure q[0];
        bit c1 = measure q[1];
        bit[2] c2;
        c2[0] = c1;
        c2[1] = c0;
        result = c2;

        """

-- Angles that a target may store modulo 2π
angleWrappingTests : List TestResult
angleWrappingTests = Test.do
  -- In Leaf, CU3(0, -2π, 0) is a Z on its control, so this circuit measures 1.
  -- A target that wraps -2π to 0 would run the identity and measure 0, unless
  -- the program restores the sign with a phase of π on the control.
  test "a controlled gate keeps the relative phase of an angle that a target may wrap to 0" $
    let
      sampleCircuit : Circuit General [] 0 2 BitTy
      sampleCircuit = do
        allocate [Plus, Zero]
        cu3 (Const (quartersOfPiAngle32 0)) (Const (quartersOfPiAngle32 (-8))) (Const (quartersOfPiAngle32 0)) 0 1
        h 0
        outcome <- measure 0
        return outcome
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        gate cu3(theta, phi, lambda) a, b { p(-(theta/2)) a; p(-(phi/2)) a; p(-(lambda/2)) a; ctrl @ U(theta, phi, lambda) a, b; }

        qubit[2] q;
        output bit result;

        reset q[0];
        h q[0];
        reset q[1];
        cu3(angle[32](0.0), angle[32](0.0), angle[32](0.0)) q[0], q[1];
        ctrl @ gphase(pi) q[0];
        h q[0];
        bit c0 = measure q[0];
        result = c0;

        """

  -- In Leaf, CU3(0, 0, π) gives the control a phase of -i, so the control
  -- ends in |-i⟩, which sdg and h take to |1⟩. The cu3 definition halves λ
  -- before negating it. A target computing at a fixed angle size would compute
  -- -lambda/2 as (2π - π)/2 = +π/2, a phase of +i, and measure 0.
  test "the cu3 definition halves an angle before negating it, so the phase keeps its sign" $
    let
      sampleCircuit : Circuit General [] 0 2 BitTy
      sampleCircuit = do
        allocate [Plus, Zero]
        cu3 (Const (quartersOfPiAngle32 0)) (Const (quartersOfPiAngle32 0)) (Const (quartersOfPiAngle32 4)) 0 1
        sdg 0
        h 0
        outcome <- measure 0
        return outcome
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        gate cu3(theta, phi, lambda) a, b { p(-(theta/2)) a; p(-(phi/2)) a; p(-(lambda/2)) a; ctrl @ U(theta, phi, lambda) a, b; }

        qubit[2] q;
        output bit result;

        reset q[0];
        h q[0];
        reset q[1];
        cu3(angle[32](0.0), angle[32](0.0), angle[32](pi)) q[0], q[1];
        sdg q[0];
        h q[0];
        bit c0 = measure q[0];
        result = c0;

        """

  -- In Leaf, U3(0, π, π) is -I, so under a control it is a Z on the control and
  -- this circuit measures 1. u3 in stdgates.inc computes its phase from
  -- φ + λ + θ = 2π, which a target may wrap to 0 and so run the identity. The
  -- program instead writes the built-in U and the phase it computed itself.
  test "a controlled U3 keeps the relative phase of an angle sum that a target may wrap to 0" $
    let
      sampleCircuit : Circuit General [] 0 2 BitTy
      sampleCircuit = do
        allocate [Plus, Zero]
        ctrl [0] [One] (U3 (Const (quartersOfPiAngle32 0)) (Const (quartersOfPiAngle32 4)) (Const (quartersOfPiAngle32 4))) [1]
        h 0
        outcome <- measure 0
        return outcome
    in
      circuitToOpenQasm3 "q" sampleCircuit `shouldBe` """
        OPENQASM 3.0;
        include "stdgates.inc";

        qubit[2] q;
        output bit result;

        reset q[0];
        h q[0];
        reset q[1];
        ctrl @ U(angle[32](0.0), angle[32](pi), angle[32](pi)) q[0], q[1];
        ctrl @ gphase(angle[32](pi)) q[0];
        h q[0];
        bit c0 = measure q[0];
        result = c0;

        """

-- A complete example circuit, written with DSL.CircuitBuilder in DSL.Examples.Deutsch
exampleProgramTests : List TestResult
exampleProgramTests = Test.do
  test "the balanced Deutsch example becomes a complete program" $
    circuitToOpenQasm3 "q" balancedExample `shouldBe` """
      OPENQASM 3.0;
      include "stdgates.inc";

      qubit[2] q;
      output bit result;

      reset q[0];
      reset q[1];
      x q[1];
      h q[0];
      h q[1];
      cx q[0], q[1];
      h q[0];
      bit c0 = measure q[0];
      result = c0;

      """

export
runOpenQasm3CircuitProgramTests : IO Bool
runOpenQasm3CircuitProgramTests =
  runTests $ programLayoutTests
    ++ wireMappingTests
    ++ classicalResultTests
    ++ angleWrappingTests
    ++ exampleProgramTests
