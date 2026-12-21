module TypeChecker.Phases.ConstEvalMachineTest

import Data.List
import Data.SortedMap

import TestFramework

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Phases.ConstEval
import Compiler.Frontend.TypeChecker.Type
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

  -- Unlike a `let`, whose own result is unit, `42;` produces a value, which the
  -- block must discard rather than take as its own.
  test "a block whose last statement ends in a semicolon has the unit value" $
    constantValuesOutcome "const U: () = { 42; };"
      `shouldBe` Right (shownConstantValues [("U", ConstUnit)])

  test "the values of expression statements are discarded" $
    constantValuesOutcome "const N: u32 = { 4; { let a = 1; } 2 };"
      `shouldBe` Right (shownConstantValues [("N", ConstInteger 2)])

-- Integer operators follow their operands' checked types, and an error points
-- at the operation that fails.
integerOperatorTests : List TestResult
integerOperatorTests = Test.do
  test "integer division truncates toward zero, and a remainder takes the dividend's sign" $
    constantValuesOutcome "const Q: i32 = -7 / 2; const R: i32 = -7 % 3;"
      `shouldBe` Right (shownConstantValues [("Q", ConstInteger (-3)), ("R", ConstInteger (-1))])

  test "a negated literal at the signed minimum is one value" $
    constantValuesOutcome "const M: i8 = -128;"
      `shouldBe` Right (shownConstantValues [("M", ConstInteger (-128))])

  test "an operation overflows at its operands' type, not at the constant's" $
    constantValuesOutcome "const N: u32 = { let a: u8 = 255; let b = a + 1; 7 };"
      `shouldBe` Left (show (ArithmeticOverflow u8 (spanAt 1 43)))

  test "negating the signed minimum overflows" $
    constantValuesOutcome "const X: i8 = { let m: i8 = -128; -m };"
      `shouldBe` Left (show (ArithmeticOverflow i8 (spanAt 1 35)))

  test "a shift keeps its left operand's width and takes a right operand of another type" $
    constantValuesOutcome "const A: u8 = 255u8 << 1; const B: i32 = -8 >> 1; const C: u64 = 1u64 << 3u8;"
      `shouldBe` Right (shownConstantValues [("A", ConstInteger 254), ("B", ConstInteger (-4)), ("C", ConstInteger 8)])

  test "bitwise operators work on the operand's width" $
    constantValuesOutcome "const A: u8 = !0u8; const B: i32 = !0; const C: i32 = 0b1100 & 0b1010 ^ 0b0011;"
      `shouldBe` Right (shownConstantValues [("A", ConstInteger 255), ("B", ConstInteger (-1)), ("C", ConstInteger 11)])

  test "integer comparisons produce bools" $
    constantValuesOutcome "const A: bool = 2 < 3; const B: bool = -1 >= 0; const C: bool = 5u8 == 5;"
      `shouldBe` Right (shownConstantValues [("A", ConstBool True), ("B", ConstBool False), ("C", ConstBool True)])

  test "binary operands are evaluated left to right" $
    constantValuesOutcome "const X: i32 = 1 / 0 + 2147483647 * 2;"
      `shouldBe` Left (show (DivisionByZeroInConstant (spanAt 1 16)))

-- `&&` and `||` evaluate their right operand only when the left one does not
-- decide the result.
shortCircuitTests : List TestResult
shortCircuitTests = Test.do
  test "&& does not evaluate its right operand when the left is false" $
    constantValuesOutcome "const B: bool = false && 1 / 0 == 0;"
      `shouldBe` Right (shownConstantValues [("B", ConstBool False)])

  test "|| does not evaluate its right operand when the left is true" $
    constantValuesOutcome "const B: bool = true || 1 / 0 == 0;"
      `shouldBe` Right (shownConstantValues [("B", ConstBool True)])

  test "otherwise && and || have their right operand's value" $
    constantValuesOutcome "const A: bool = true && false; const B: bool = false || true;"
      `shouldBe` Right (shownConstantValues [("A", ConstBool False), ("B", ConstBool True)])

  -- A short-circuit hands its value to the operation around it, which finishes.
  test "a skipped right operand leaves the enclosing operations to finish" $
    constantValuesOutcome "const A: bool = !(false && (1 / 0 == 0)); const B: bool = (true || (1 / 0 == 0)) && false;"
      `shouldBe` Right (shownConstantValues [("A", ConstBool True), ("B", ConstBool False)])

  -- Unlike && and ||, the bitwise & and | on bools evaluate both operands, even
  -- when the left one decides the result.
  test "& on bools evaluates its right operand when the left is false" $
    constantValuesOutcome "const A: bool = false & (1 / 0 == 0);"
      `shouldBe` Left (show (DivisionByZeroInConstant (spanAt 1 26)))

  test "| on bools evaluates its right operand when the left is true" $
    constantValuesOutcome "const B: bool = true | (1 / 0 == 0);"
      `shouldBe` Left (show (DivisionByZeroInConstant (spanAt 1 25)))

boolAndBitOperatorTests : List TestResult
boolAndBitOperatorTests = Test.do
  test "bool operators" $
    constantValuesOutcome "const A: bool = !true; const B: bool = true & false; const C: bool = true | false; const D: bool = true ^ true; const E: bool = false < true;"
      `shouldBe` Right (shownConstantValues [("A", ConstBool False), ("B", ConstBool False), ("C", ConstBool True), ("D", ConstBool False), ("E", ConstBool True)])

  test "bit operators keep a bit 0 or 1, and bit comparisons produce bools" $
    constantValuesOutcome "const A: bit = { let b: bit = 1; !b }; const B: bit = { let b: bit = 1; b ^ 1 }; const C: bit = { let b: bit = 0; b | 1 }; const D: bit = { let b: bit = 1; b & 0 }; const E: bool = { let b: bit = 1; b > 0 };"
      `shouldBe` Right (shownConstantValues [("A", ConstInteger 0), ("B", ConstInteger 0), ("C", ConstInteger 1), ("D", ConstInteger 0), ("E", ConstBool True)])

  -- The literal 1 stays an open integer until `let c: bit = a` fixes it to bit,
  -- so `!a` flips a bit; as the default i32 it would be -2.
  test "an operator follows the type a later statement gives its operand" $
    constantValuesOutcome "const X: i32 = { let a = 1; let b = !a; let c: bit = a; b as i32 };"
      `shouldBe` Right (shownConstantValues [("X", ConstInteger 0)])

castTests : List TestResult
castTests = Test.do
  test "an integer cast truncates, sign-extends a signed source and zero-extends an unsigned one" $
    constantValuesOutcome "const A: u8 = 300 as u8; const B: u8 = -1 as u8; const C: i64 = -1i8 as i64; const D: i8 = 255u8 as i8; const E: u64 = 255u8 as u64;"
      `shouldBe` Right (shownConstantValues [("A", ConstInteger 44), ("B", ConstInteger 255), ("C", ConstInteger (-1)), ("D", ConstInteger (-1)), ("E", ConstInteger 255)])

  test "each cast in a chain takes effect before the next" $
    constantValuesOutcome "const A: u16 = 511u16 as u8 as u16; const B: i32 = (255u8 as i8) as i32;"
      `shouldBe` Right (shownConstantValues [("A", ConstInteger 255), ("B", ConstInteger (-1))])

  test "a bool or a bit cast to an integer is 0 or 1" $
    constantValuesOutcome "const A: u32 = true as u32; const B: i8 = false as i8; const C: u8 = { let b: bit = 1; b as u8 };"
      `shouldBe` Right (shownConstantValues [("A", ConstInteger 1), ("B", ConstInteger 0), ("C", ConstInteger 1)])

-- Floats follow IEEE on Double. An `f32` value is held exactly in a Double, and
-- each `f32` literal, operation result and cast to `f32` is rounded once.
floatTests : List TestResult
floatTests = Test.do
  test "an f64 literal is its nearest f64" $
    constantValuesOutcome "const A: f64 = 1_000.5; const B: f64 = 2.5e-3; const C: f64 = 0.1;"
      `shouldBe` Right (shownConstantValues [("A", ConstFloat 1000.5), ("B", ConstFloat 0.0025), ("C", ConstFloat 0.1)])

  -- Through f64, A's literal would be 1 + 2^-24, halfway between two f32 values,
  -- and round to 1.0.
  test "an f32 literal is rounded once from its exact decimal value" $
    constantValuesOutcome "const A: f32 = 1.000000059604644785390625f32; const B: f32 = 0.1;"
      `shouldBe` Right (shownConstantValues [("A", ConstFloat 1.0000001192092896), ("B", ConstFloat 0.10000000149011612)])

  -- Rounding only the final result would make A 16777218.0, which is an f32.
  -- D is 16777217 and E 16785409 before rounding, each halfway between two f32
  -- values, so each rounds to the even one.
  test "each f32 operation rounds its result to f32" $
    constantValuesOutcome "const A: f32 = 16777216.0 + 1.0 + 1.0; const B: f32 = 1.0 / 3.0; const C: f64 = 16777216.0 + 1.0 + 1.0; const D: f32 = 16777218.0 - 1.0; const E: f32 = 4097.0 * 4097.0;"
      `shouldBe` Right (shownConstantValues [("A", ConstFloat 16777216.0), ("B", ConstFloat 0.3333333432674408), ("C", ConstFloat 16777218.0), ("D", ConstFloat 16777216.0), ("E", ConstFloat 16785408.0)])

  test "float comparisons compare the rounded values" $
    constantValuesOutcome "const A: bool = 0.1 + 0.2 == 0.3; const B: bool = 0.1f32 + 0.2 == 0.3; const C: bool = 1.5 < 2.5; const D: bool = 2.0f32 >= 2.5;"
      `shouldBe` Right (shownConstantValues [("A", ConstBool False), ("B", ConstBool True), ("C", ConstBool True), ("D", ConstBool False)])

  test "dividing a float by zero gives an infinity or NaN, and NaN is unequal to itself" $
    constantValuesOutcome "const A: f64 = 1.0 / 0.0; const B: f32 = -1.0 / 0.0; const C: bool = 0.0 / 0.0 == 0.0 / 0.0; const D: bool = 0.0 / 0.0 != 0.0 / 0.0;"
      `shouldBe` Right (shownConstantValues [("A", ConstFloat (1.0 / 0.0)), ("B", ConstFloat (negate (1.0 / 0.0))), ("C", ConstBool False), ("D", ConstBool True)])

  test "negating 0.0 gives -0.0, which equals 0.0 but divides 1.0 into negative infinity" $
    constantValuesOutcome "const E: bool = -0.0 == 0.0; const R: f64 = 1.0 / -0.0;"
      `shouldBe` Right (shownConstantValues [("E", ConstBool True), ("R", ConstFloat (negate (1.0 / 0.0)))])

  test "% on floats takes the dividend's sign and is exact" $
    constantValuesOutcome "const A: f64 = -5.5 % 2.0; const B: f64 = 0.1 % 0.01;"
      `shouldBe` Right (shownConstantValues [("A", ConstFloat (-1.5)), ("B", ConstFloat 3.469446951953614e-18)])

  test "an f64 or an f32 cast to an integer truncates toward zero" $
    constantValuesOutcome "const A: i32 = -3.9 as i32; const B: i64 = 2.5f32 as i64;"
      `shouldBe` Right (shownConstantValues [("A", ConstInteger (-3)), ("B", ConstInteger 2)])

  -- Through f64, C's integer 2^60 + 2^36 + 1 would become 2^60 + 2^36, halfway
  -- between two f32 values, and round to 2^60.
  test "an integer cast to a float rounds to the nearest value, ties to even" $
    constantValuesOutcome "const A: f64 = 9007199254740993i64 as f64; const B: f32 = 16777217 as f32; const C: f32 = 1152921573326323713i64 as f32;"
      `shouldBe` Right (shownConstantValues [("A", ConstFloat 9007199254740992.0), ("B", ConstFloat 16777216.0), ("C", ConstFloat 1.1529216420458004e18)])

  test "an f64 cast to f32 is rounded once, and an f32 cast to f64 keeps its value" $
    constantValuesOutcome "const A: f32 = 0.1 as f32; const B: f64 = 0.1f32 as f64;"
      `shouldBe` Right (shownConstantValues [("A", ConstFloat 0.10000000149011612), ("B", ConstFloat 0.10000000149011612)])

--------------------------------------------------------------------------------
-- The step budget
--------------------------------------------------------------------------------
-- Without loops or calls only a very long block exhausts the budget, and a
-- source program that long would take far longer to check than to evaluate. So
-- these tests build the resolved block directly and evaluate it with empty type
-- tables: a unit literal has no recorded type to read and no coercion.
--------------------------------------------------------------------------------

emptyTypeTables : TypeTables
emptyTypeTables = MkTypeTables empty empty empty empty empty empty empty empty empty empty empty

||| A `()` at line 2, apart from the block that holds it.
unitLiteralExpression : ResolvedExpr
unitLiteralExpression =
  resolvedAstNode (MkAstInfo (MkNodeId 2 0) (spanAt 2 1)) WrittenCode
    (ExprLiteral (resolvedAstNode (MkAstInfo (MkNodeId 3 0) (spanAt 2 1)) WrittenCode LiteralUnit))

||| A block at line 1, column 15, of `statementCount` statements `();`, then the
||| given final expression.
blockOfUnitStatements : (statementCount : Nat) -> Maybe ResolvedExpr -> ResolvedExpr
blockOfUnitStatements statementCount finalExpression =
  let unitStatement = resolvedAstNode (MkAstInfo (MkNodeId 4 0) (spanAt 2 1)) WrittenCode (StatementSemiExpression unitLiteralExpression)
      blockNode = MkBlockNode [] (replicate statementCount unitStatement) finalExpression
  in resolvedAstNode (MkAstInfo (MkNodeId 0 0) (spanAt 1 15)) WrittenCode
       (ExprBlock (resolvedAstNode (MkAstInfo (MkNodeId 1 0) (spanAt 1 15)) WrittenCode blockNode))

||| The value of a hand-built expression, or the error that stopped it, shown.
handBuiltExpressionOutcome : ResolvedExpr -> Either String String
handBuiltExpressionOutcome expression =
  case evaluateConstantExpression emptyTypeTables expression of
    Left typeError => Left (show typeError)
    Right constValue => Right (showConstValue constValue)

-- Starting the block is one step; each `();` takes two, one to evaluate `()`
-- and one to hand its value to the rest of the block; delivering the block's
-- value with nothing left to do is one more. So 499999 statements take
-- 1 + 2 * 499999 + 1 = 1000000 steps, the whole budget, and a final `()` takes
-- one step more, to evaluate it.
stepBudgetTests : List TestResult
stepBudgetTests = Test.do
  test "an evaluation that takes the whole step budget finishes" $
    handBuiltExpressionOutcome (blockOfUnitStatements 499999 Nothing)
      `shouldBe` Right "ConstUnit"

  test "one step past the budget is ConstEvaluationLimitExceeded at the evaluated expression" $
    handBuiltExpressionOutcome (blockOfUnitStatements 499999 (Just unitLiteralExpression))
      `shouldBe` Left (show (ConstEvaluationLimitExceeded (spanAt 1 15)))

export
runConstEvalMachineTests : IO Bool
runConstEvalMachineTests =
  runTests $ concat
    [ literalTests
    , blockTests
    , integerOperatorTests
    , shortCircuitTests
    , boolAndBitOperatorTests
    , castTests
    , floatTests
    , stepBudgetTests
    ]
