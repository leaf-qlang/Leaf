module TypeChecker.Phases.ConstEvalMachineTest

import TestFramework

import Compiler.Frontend.TypeChecker.Data
import TypeChecker.Helper

%default total

--------------------------------------------------------------------------------
-- The constant evaluation machine
--------------------------------------------------------------------------------
-- Each program runs passes A and B, then the eligibility walk and the
-- interpreter on every constant initializer, in source order, and each test
-- compares the value published for each constant.
--------------------------------------------------------------------------------

literalTests : List TestResult
literalTests = Test.do
  test "an integer literal is evaluated from its spelling" $
    constantValuesOutcome "const A: u32 = 1_000; const B: u8 = 0xff_u8; const C: i64 = 0b101;"
      `shouldBe` Right (shownConstantValues [("A", ConstInteger 1000), ("B", ConstInteger 255), ("C", ConstInteger 5)])

  test "bool and unit literals are evaluated" $
    constantValuesOutcome "const T: bool = true; const F: bool = false; const U: () = ();"
      `shouldBe` Right (shownConstantValues [("T", ConstBool True), ("F", ConstBool False), ("U", ConstUnit)])

blockTests : List TestResult
blockTests = Test.do
  test "a block's value is its final expression, reading the local it names" $
    constantValuesOutcome "const N: u32 = { let a = 2; let b = 3; let c = 4; b }; const T: bool = { let t = true; let f = false; let u = t; u };"
      `shouldBe` Right (shownConstantValues [("N", ConstInteger 3), ("T", ConstBool True)])

  -- Locals are bound by SymbolId: the inner `a` is another local, so binding it
  -- leaves the outer `a` as it was.
  test "a local of an inner block does not replace an outer local with the same name" $
    constantValuesOutcome "const INNER: u32 = { let a = 2; let b = { let a = 5; a }; b }; const OUTER: u32 = { let a = 2; let b = { let a = 5; a }; a };"
      `shouldBe` Right (shownConstantValues [("INNER", ConstInteger 5), ("OUTER", ConstInteger 2)])

  test "a block without a final expression has the unit value" $
    constantValuesOutcome "const A: () = { let a = 1; }; const B: () = {};"
      `shouldBe` Right (shownConstantValues [("A", ConstUnit), ("B", ConstUnit)])

  test "the values of expression statements are discarded" $
    constantValuesOutcome "const N: u32 = { 4; { let a = 1; } 2 };"
      `shouldBe` Right (shownConstantValues [("N", ConstInteger 2)])

export
runConstEvalMachineTests : IO Bool
runConstEvalMachineTests =
  runTests $ concat
    [ literalTests
    , blockTests
    ]
