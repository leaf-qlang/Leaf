module Backend.OpenQasm3SerializerTest

import TestFramework

import Data.Fin
import Data.Vect
import Compiler.Backend.OpenQASM3.Serializer
import DSL.Control
import DSL.Core
import DSL.Gates

%default total

export
runSerializerTests : IO Bool
runSerializerTests = runTests $ Test.do
  test "an uncontrolled gate keeps its register name" $
    unitaryToOpenQasm3 "register" (H {n = 1} 0) `shouldBe` "h register[0];"

  test "an uncontrolled rotation keeps its angle and register name" $
    unitaryToOpenQasm3 "q" (RX {n = 1} (MkRadians 0.25) 0) `shouldBe` "rx(0.25) q[0];"

  test "a four-angle controlled U keeps its angles in order before the control and target" $
    unitaryToOpenQasm3 "q" (CU {n = 2} (MkRadians 0.25) (MkRadians 0.5) (MkRadians 0.75) (MkRadians 1.0) 0 1) `shouldBe`
      "cu(0.25, 0.5, 0.75, 1.0) q[0], q[1];"

  test "a phase gate keeps its angle and register name" $
    unitaryToOpenQasm3 "q" (P {n = 1} (MkRadians 0.25) 0) `shouldBe` "p(0.25) q[0];"

  test "a controlled phase gate keeps its angle before the control and target" $
    unitaryToOpenQasm3 "q" (CP {n = 2} (MkRadians 0.25) 0 1) `shouldBe` "cp(0.25) q[0], q[1];"

  test "a global phase has no operands and no space before the semicolon" $
    unitaryToOpenQasm3 "q" (GPHASE {n = 1} (MkRadians 0.25)) `shouldBe` "gphase(0.25);"

  test "a global phase is serialized for a register with no wires" $
    unitaryToOpenQasm3 "q" (GPHASE {n = 0} (MkRadians 0.25)) `shouldBe` "gphase(0.25);"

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
      joinWith "\n"
        [ "sdg qs[0];"
        , "h qs[0];"
        , "h qs[1];"
        , "negctrl @ ctrl @ rz(0.25) qs[0], qs[1], qs[2];"
        , "h qs[1];"
        , "h qs[0];"
        , "s qs[0];"
        ]

  test "mixed controls change only control wires and restore them in reverse order" $
    coreGateToOpenQasm3 "q"
      (MkCoreGate {n = 7} [Zero, One, Plus, Minus, PlusI, MinusI] "x" [] [0, 1, 2, 3, 4, 5, 6]) `shouldBe`
      joinWith "\n"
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
