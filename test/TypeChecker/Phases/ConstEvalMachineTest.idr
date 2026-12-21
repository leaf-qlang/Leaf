module TypeChecker.Phases.ConstEvalMachineTest

import Data.List
import Data.List1
import Data.SortedMap

import TestFramework

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.TypeChecker.ArrayValue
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

-- A diagnostic may omit values that still matter to the comparison.
constantValueComparisonTests : List TestResult
constantValueComparisonTests = Test.do
  test "a change at the last index of a large published array affects equality" $
    let original = repeatedArrayValue 10000000 (ConstInteger 0)
        updated = arrayValueWithElementUpdated 9999999 (const (ConstInteger 9)) original
        actual = constantValuesOutcome "const A: [u8; 10000000] = { let mut a = [0; 10000000]; a[9999999] = 9; a };"
    in (actual == Right (expectedConstantValues [("A", ConstArray original)]),
        actual == Right (expectedConstantValues [("A", ConstArray updated)])) `shouldBe` (False, True)

  test "NaNs match inside tuples and arrays regardless of how the array was built" $
    let nan = ConstFloat (0.0 / 0.0)
    in constantValuesOutcome "const A: ([f64; 2],) = ([0.0 / 0.0; 2],);"
         `shouldBe` Right (expectedConstantValues [("A", ConstTuple (ConstArray (arrayValueOfElements [nan, nan]) ::: []))])

  test "float comparisons in the test helper distinguish signed zeros and reject a NaN against a number" $
    let positiveZero = MkTestConstValue (ConstFloat 0.0)
        negativeZero = MkTestConstValue (ConstFloat (negate 0.0))
        nan = MkTestConstValue (ConstFloat (0.0 / 0.0))
    in (positiveZero == negativeZero, negativeZero == negativeZero, nan == positiveZero) `shouldBe` (False, True, False)

  test "a diagnostic shares its budget across nested repeated arrays and tuple fields" $
    let row = ConstArray (repeatedArrayValue 16 (ConstInteger 7))
        matrix = ConstArray (repeatedArrayValue 16 row)
        rendered = show (MkTestConstValue (ConstTuple (matrix ::: [matrix])))
    in (isInfixOf (unpack "...") (unpack rendered), length (filter (== '7') (unpack rendered)) < 64)
         `shouldBe` (True, True)

literalTests : List TestResult
literalTests = Test.do
  test "an integer literal is evaluated from its spelling" $
    constantValuesOutcome "const A: u32 = 1_000; const B: u8 = 0xff_u8; const C: i64 = 0b101;"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 1000), ("B", ConstInteger 255), ("C", ConstInteger 5)])

  test "bool and unit literals are evaluated" $
    constantValuesOutcome "const T: bool = true; const F: bool = false; const U: () = ();"
      `shouldBe` Right (expectedConstantValues [("T", ConstBool True), ("F", ConstBool False), ("U", ConstUnit)])

blockTests : List TestResult
blockTests = Test.do
  test "a block's value is its final expression, reading the local it names" $
    constantValuesOutcome "const N: u32 = { let a = 2; let b = 3; let c = 4; b }; const T: bool = { let t = true; let f = false; let u = t; u };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 3), ("T", ConstBool True)])

  -- Locals are bound by SymbolId: the inner `a` is another local, so binding it
  -- leaves the outer `a` as it was.
  test "a local of an inner block does not replace an outer local with the same name" $
    constantValuesOutcome "const INNER: u32 = { let a = 2; let b = { let a = 5; a }; b }; const OUTER: u32 = { let a = 2; let b = { let a = 5; a }; a };"
      `shouldBe` Right (expectedConstantValues [("INNER", ConstInteger 5), ("OUTER", ConstInteger 2)])

  test "a block without a final expression has the unit value" $
    constantValuesOutcome "const A: () = { let a = 1; }; const B: () = {};"
      `shouldBe` Right (expectedConstantValues [("A", ConstUnit), ("B", ConstUnit)])

  -- Unlike a `let`, whose own result is unit, `42;` produces a value, which the
  -- block must discard rather than take as its own.
  test "a block whose last statement ends in a semicolon has the unit value" $
    constantValuesOutcome "const U: () = { 42; };"
      `shouldBe` Right (expectedConstantValues [("U", ConstUnit)])

  test "the values of expression statements are discarded" $
    constantValuesOutcome "const N: u32 = { 4; { let a = 1; } 2 };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 2)])

-- Integer operators follow their operands' checked types, and an error points
-- at the operation that fails.
integerOperatorTests : List TestResult
integerOperatorTests = Test.do
  test "integer division truncates toward zero, and a remainder takes the dividend's sign" $
    constantValuesOutcome "const Q: i32 = -7 / 2; const R: i32 = -7 % 3;"
      `shouldBe` Right (expectedConstantValues [("Q", ConstInteger (-3)), ("R", ConstInteger (-1))])

  test "a negated literal at the signed minimum is one value" $
    constantValuesOutcome "const M: i8 = -128;"
      `shouldBe` Right (expectedConstantValues [("M", ConstInteger (-128))])

  test "an operation overflows at its operands' type, not at the constant's" $
    constantValuesOutcome "const N: u32 = { let a: u8 = 255; let b = a + 1; 7 };"
      `shouldBe` Left (show (ArithmeticOverflow u8 (spanAt 1 43)))

  test "negating the signed minimum overflows" $
    constantValuesOutcome "const X: i8 = { let m: i8 = -128; -m };"
      `shouldBe` Left (show (ArithmeticOverflow i8 (spanAt 1 35)))

  test "a shift keeps its left operand's width and takes a right operand of another type" $
    constantValuesOutcome "const A: u8 = 255u8 << 1; const B: i32 = -8 >> 1; const C: u64 = 1u64 << 3u8;"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 254), ("B", ConstInteger (-4)), ("C", ConstInteger 8)])

  test "bitwise operators work on the operand's width" $
    constantValuesOutcome "const A: u8 = !0u8; const B: i32 = !0; const C: i32 = 0b1100 & 0b1010 ^ 0b0011;"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 255), ("B", ConstInteger (-1)), ("C", ConstInteger 11)])

  test "integer comparisons produce bools" $
    constantValuesOutcome "const A: bool = 2 < 3; const B: bool = -1 >= 0; const C: bool = 5u8 == 5;"
      `shouldBe` Right (expectedConstantValues [("A", ConstBool True), ("B", ConstBool False), ("C", ConstBool True)])

  test "binary operands are evaluated left to right" $
    constantValuesOutcome "const X: i32 = 1 / 0 + 2147483647 * 2;"
      `shouldBe` Left (show (DivisionByZeroInConstant (spanAt 1 16)))

-- `&&` and `||` evaluate their right operand only when the left one does not
-- decide the result.
shortCircuitTests : List TestResult
shortCircuitTests = Test.do
  test "&& does not evaluate its right operand when the left is false" $
    constantValuesOutcome "const B: bool = false && 1 / 0 == 0;"
      `shouldBe` Right (expectedConstantValues [("B", ConstBool False)])

  test "|| does not evaluate its right operand when the left is true" $
    constantValuesOutcome "const B: bool = true || 1 / 0 == 0;"
      `shouldBe` Right (expectedConstantValues [("B", ConstBool True)])

  test "otherwise && and || have their right operand's value" $
    constantValuesOutcome "const A: bool = true && false; const B: bool = false || true;"
      `shouldBe` Right (expectedConstantValues [("A", ConstBool False), ("B", ConstBool True)])

  -- A short-circuit hands its value to the operation around it, which finishes.
  test "a skipped right operand leaves the enclosing operations to finish" $
    constantValuesOutcome "const A: bool = !(false && (1 / 0 == 0)); const B: bool = (true || (1 / 0 == 0)) && false;"
      `shouldBe` Right (expectedConstantValues [("A", ConstBool True), ("B", ConstBool False)])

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
      `shouldBe` Right (expectedConstantValues [("A", ConstBool False), ("B", ConstBool False), ("C", ConstBool True), ("D", ConstBool False), ("E", ConstBool True)])

  test "bit operators keep a bit 0 or 1, and bit comparisons produce bools" $
    constantValuesOutcome "const A: bit = { let b: bit = 1; !b }; const B: bit = { let b: bit = 1; b ^ 1 }; const C: bit = { let b: bit = 0; b | 1 }; const D: bit = { let b: bit = 1; b & 0 }; const E: bool = { let b: bit = 1; b > 0 };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 0), ("B", ConstInteger 0), ("C", ConstInteger 1), ("D", ConstInteger 0), ("E", ConstBool True)])

  -- The literal 1 stays an open integer until `let c: bit = a` fixes it to bit,
  -- so `!a` flips a bit; as the default i32 it would be -2.
  test "an operator follows the type a later statement gives its operand" $
    constantValuesOutcome "const X: i32 = { let a = 1; let b = !a; let c: bit = a; b as i32 };"
      `shouldBe` Right (expectedConstantValues [("X", ConstInteger 0)])

castTests : List TestResult
castTests = Test.do
  test "an integer cast truncates, sign-extends a signed source and zero-extends an unsigned one" $
    constantValuesOutcome "const A: u8 = 300 as u8; const B: u8 = -1 as u8; const C: i64 = -1i8 as i64; const D: i8 = 255u8 as i8; const E: u64 = 255u8 as u64;"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 44), ("B", ConstInteger 255), ("C", ConstInteger (-1)), ("D", ConstInteger (-1)), ("E", ConstInteger 255)])

  test "each cast in a chain takes effect before the next" $
    constantValuesOutcome "const A: u16 = 511u16 as u8 as u16; const B: i32 = (255u8 as i8) as i32;"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 255), ("B", ConstInteger (-1))])

  test "a bool or a bit cast to an integer is 0 or 1" $
    constantValuesOutcome "const A: u32 = true as u32; const B: i8 = false as i8; const C: u8 = { let b: bit = 1; b as u8 };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 1), ("B", ConstInteger 0), ("C", ConstInteger 1)])

-- Floats follow IEEE on Double. An `f32` value is held exactly in a Double, and
-- each `f32` literal, operation result and cast to `f32` is rounded once.
floatTests : List TestResult
floatTests = Test.do
  test "an f64 literal is its nearest f64" $
    constantValuesOutcome "const A: f64 = 1_000.5; const B: f64 = 2.5e-3; const C: f64 = 0.1;"
      `shouldBe` Right (expectedConstantValues [("A", ConstFloat 1000.5), ("B", ConstFloat 0.0025), ("C", ConstFloat 0.1)])

  -- Through f64, A's literal would be 1 + 2^-24, halfway between two f32 values,
  -- and round to 1.0.
  test "an f32 literal is rounded once from its exact decimal value" $
    constantValuesOutcome "const A: f32 = 1.000000059604644785390625f32; const B: f32 = 0.1;"
      `shouldBe` Right (expectedConstantValues [("A", ConstFloat 1.0000001192092896), ("B", ConstFloat 0.10000000149011612)])

  -- Rounding only the final result would make A 16777218.0, which is an f32.
  -- D is 16777217 and E 16785409 before rounding, each halfway between two f32
  -- values, so each rounds to the even one.
  test "each f32 operation rounds its result to f32" $
    constantValuesOutcome "const A: f32 = 16777216.0 + 1.0 + 1.0; const B: f32 = 1.0 / 3.0; const C: f64 = 16777216.0 + 1.0 + 1.0; const D: f32 = 16777218.0 - 1.0; const E: f32 = 4097.0 * 4097.0;"
      `shouldBe` Right (expectedConstantValues [("A", ConstFloat 16777216.0), ("B", ConstFloat 0.3333333432674408), ("C", ConstFloat 16777218.0), ("D", ConstFloat 16777216.0), ("E", ConstFloat 16785408.0)])

  test "float comparisons compare the rounded values" $
    constantValuesOutcome "const A: bool = 0.1 + 0.2 == 0.3; const B: bool = 0.1f32 + 0.2 == 0.3; const C: bool = 1.5 < 2.5; const D: bool = 2.0f32 >= 2.5;"
      `shouldBe` Right (expectedConstantValues [("A", ConstBool False), ("B", ConstBool True), ("C", ConstBool True), ("D", ConstBool False)])

  test "dividing a float by zero gives an infinity or NaN, and NaN is unequal to itself" $
    constantValuesOutcome "const A: f64 = 1.0 / 0.0; const B: f32 = -1.0 / 0.0; const C: bool = 0.0 / 0.0 == 0.0 / 0.0; const D: bool = 0.0 / 0.0 != 0.0 / 0.0;"
      `shouldBe` Right (expectedConstantValues [("A", ConstFloat (1.0 / 0.0)), ("B", ConstFloat (negate (1.0 / 0.0))), ("C", ConstBool False), ("D", ConstBool True)])

  test "negating 0.0 gives -0.0, which equals 0.0 but divides 1.0 into negative infinity" $
    constantValuesOutcome "const E: bool = -0.0 == 0.0; const R: f64 = 1.0 / -0.0;"
      `shouldBe` Right (expectedConstantValues [("E", ConstBool True), ("R", ConstFloat (negate (1.0 / 0.0)))])

  test "% on floats takes the dividend's sign and is exact" $
    constantValuesOutcome "const A: f64 = -5.5 % 2.0; const B: f64 = 0.1 % 0.01;"
      `shouldBe` Right (expectedConstantValues [("A", ConstFloat (-1.5)), ("B", ConstFloat 3.469446951953614e-18)])

  test "an f64 or an f32 cast to an integer truncates toward zero" $
    constantValuesOutcome "const A: i32 = -3.9 as i32; const B: i64 = 2.5f32 as i64;"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger (-3)), ("B", ConstInteger 2)])

  -- Through f64, C's integer 2^60 + 2^36 + 1 would become 2^60 + 2^36, halfway
  -- between two f32 values, and round to 2^60.
  test "an integer cast to a float rounds to the nearest value, ties to even" $
    constantValuesOutcome "const A: f64 = 9007199254740993i64 as f64; const B: f32 = 16777217 as f32; const C: f32 = 1152921573326323713i64 as f32;"
      `shouldBe` Right (expectedConstantValues [("A", ConstFloat 9007199254740992.0), ("B", ConstFloat 16777216.0), ("C", ConstFloat 1.1529216420458004e18)])

  test "an f64 cast to f32 is rounded once, and an f32 cast to f64 keeps its value" $
    constantValuesOutcome "const A: f32 = 0.1 as f32; const B: f64 = 0.1f32 as f64;"
      `shouldBe` Right (expectedConstantValues [("A", ConstFloat 0.10000000149011612), ("B", ConstFloat 0.10000000149011612)])

-- An assignment writes a local's storage location, so every later read sees it.
mutableLocalTests : List TestResult
mutableLocalTests = Test.do
  test "an assignment replaces a local's value, and gives a let without an initializer its value" $
    constantValuesOutcome "const N: u32 = { let mut a = 1; a = 5; a }; const M: u32 = { let a; a = 7; a };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 5), ("M", ConstInteger 7)])

  -- B is 101 only if `b <<= 1` drops the u8's high bit; at a wider type B
  -- would be 229.
  test "a compound assignment applies its operator at the local's type" $
    constantValuesOutcome "const A: i32 = { let mut a = 7; a -= 10; a *= 5; a /= 2; a %= 4; a += 1; a }; const B: u8 = { let mut b: u8 = 0b1010_1010; b <<= 1; b >>= 1; b ^= 0x0F; b |= 0x40; b &= 0xF7; b };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger (-2)), ("B", ConstInteger 101)])

  test "a compound assignment that overflows is ArithmeticOverflow at the statement" $
    constantValuesOutcome "const X: u8 = { let mut a: u8 = 255; a += 1; a };"
      `shouldBe` Left (show (ArithmeticOverflow u8 (spanAt 1 38)))

  -- As in Rust for primitive types, the value runs first, so x is 5 when it is
  -- read; reading x first would give 2.
  test "a compound assignment evaluates its value before it reads the local" $
    constantValuesOutcome "const N: i32 = { let mut x = 1; x += { x = 5; 1 }; x };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 6)])

  test "reading a local before any assignment is UninitializedPlace at the read" $
    constantValuesOutcome "const N: u32 = { let a: u32; a };"
      `shouldBe` Left (show (UninitializedPlace "a" (spanAt 1 30)))

  test "a compound assignment to a local before any assignment is UninitializedPlace at the target" $
    constantValuesOutcome "const N: u32 = { let mut a: u32; a += 1; a };"
      `shouldBe` Left (show (UninitializedPlace "a" (spanAt 1 34)))

  test "a wildcard let evaluates its initializer and binds nothing" $
    constantValuesOutcome "const N: i32 = { let mut a = 1; let _ = { a = 2; 3 }; a };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 2)])

  test "a unit pattern binds nothing, with or without an initializer" $
    constantValuesOutcome "const A: i32 = { let (); 1 }; const B: i32 = { let () = (); 1 };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 1), ("B", ConstInteger 1)])

  test "a let naming a unit constant binds nothing" $
    constantValuesOutcome "const UNIT: () = (); const N: i32 = { let UNIT = (); 1 };"
      `shouldBe` Right (expectedConstantValues [("UNIT", ConstUnit), ("N", ConstInteger 1)])

controlFlowTests : List TestResult
controlFlowTests = Test.do
  test "if takes its then block when the condition holds and its else block otherwise" $
    constantValuesOutcome "const A: u32 = if 1 < 2 { 10 } else { 20 }; const B: u32 = if 1 > 2 { 10 } else { 20 };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 10), ("B", ConstInteger 20)])

  test "an else if chain takes the first branch whose condition holds" $
    constantValuesOutcome "const A: u32 = { let n = 2; if n == 1 { 10 } else if n == 2 { 20 } else { 30 } }; const B: u32 = { let n = 3; if n == 1 { 10 } else if n == 2 { 20 } else { 30 } };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 20), ("B", ConstInteger 30)])

  test "an if without else runs its block only when the condition holds, and the block's assignments stay" $
    constantValuesOutcome "const N: u32 = { let mut a = 1; if a == 1 { a = 2; } if a == 1 { a = 3; } a };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 2)])

  -- Pass B records a BitToBool coercion on a bit condition.
  test "a bit condition of an if or a while holds when the bit is 1" $
    constantValuesOutcome "const A: u32 = { let b: bit = 1; if b { 1 } else { 0 } }; const B: u32 = { let b: bit = 0; if b { 1 } else { 0 } }; const W: u32 = { let mut b: bit = 1; let mut n = 0; while b { n += 1; b = 0; } n };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 1), ("B", ConstInteger 0), ("W", ConstInteger 1)])

  -- P's break passes the cast, the multiplication and the let it interrupts.
  test "a loop runs its body until a break, whose value is the loop's" $
    constantValuesOutcome "const N: u32 = { let mut i = 0; loop { i += 1; if i == 5 { break i * 10; } } }; const M: u32 = { let mut i = 0; loop { if i == 3 { break; } i += 1; } i }; const P: u32 = loop { let x = 2 * ({ break 7; } as u32); };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 50), ("M", ConstInteger 3), ("P", ConstInteger 7)])

  test "while runs its body while the condition holds, possibly never, and a break ends it" $
    constantValuesOutcome "const S: u32 = { let mut i = 0; let mut s = 0; while i < 5 { i += 1; s += i; } s }; const Z: u32 = { let mut s = 7; while s > 10 { s = 0; } s }; const B: u32 = { let mut i = 0; while true { i += 1; if i == 4 { break; } } i };"
      `shouldBe` Right (expectedConstantValues [("S", ConstInteger 15), ("Z", ConstInteger 7), ("B", ConstInteger 4)])

  -- In W, a continue that skipped the condition would never end the loop.
  test "continue skips the rest of the body and starts the next iteration, after a while's condition" $
    constantValuesOutcome "const W: u32 = { let mut i = 0; let mut s = 0; while i < 6 { i += 1; if i % 2 == 0 { continue; } s += i; } s }; const L: u32 = { let mut i = 0; let mut s = 0; loop { i += 1; if i > 6 { break s; } if i % 2 == 0 { continue; } s += i; } };"
      `shouldBe` Right (expectedConstantValues [("W", ConstInteger 9), ("L", ConstInteger 9)])

  test "break and continue go to the innermost loop" $
    constantValuesOutcome "const N: u32 = { let mut total = 0; let mut i = 0; while i < 3 { i += 1; let mut j = 0; loop { j += 1; if j > i { break; } if j == 1 { continue; } total += 1; } } total };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 3)])

-- A tuple or an array holds its elements' values. An index, a tuple index and
-- an assignment's target are places: their indexes are evaluated first, and
-- the value is read or written after them, as in Rust.
aggregateTests : List TestResult
aggregateTests = Test.do
  test "tuple and array literals hold their elements' values" $
    constantValuesOutcome "const T: (i32, bool) = (1, true); const S: (u8,) = (5,); const A: [u8; 3] = [1, 2, 3]; const E: [i32; 0] = []; const N: ((i32, i32), [bool; 1]) = ((1, 2), [false]);"
      `shouldBe` Right (expectedConstantValues
                   [ ("T", ConstTuple (ConstInteger 1 ::: [ConstBool True]))
                   , ("S", ConstTuple (ConstInteger 5 ::: []))
                   , ("A", ConstArray (arrayValueOfElements [ConstInteger 1, ConstInteger 2, ConstInteger 3]))
                   , ("E", ConstArray (arrayValueOfElements []))
                   , ("N", ConstTuple (ConstTuple (ConstInteger 1 ::: [ConstInteger 2]) ::: [ConstArray (arrayValueOfElements [ConstBool False])]))
                   ])

  -- Rust accepts these lengths too: `()` takes no memory, and the u8 arrays are
  -- never laid out in memory here.
  test "a repeat expression of any length is evaluated without building its elements" $
    constantValuesOutcome "const A: () = [(); 18446744073709551615][0]; const B: u8 = { let mut a = [0u8; 18446744073709551615]; a[18446744073709551614] = 7; a[18446744073709551614] + a[3] }; const C: u8 = { let mut m = [[0u8; 18446744073709551615]; 18446744073709551615]; m[5][7] = 3; m[5][7] + m[4][7] };"
      `shouldBe` Right (expectedConstantValues [("A", ConstUnit), ("B", ConstInteger 7), ("C", ConstInteger 3)])

  test "a constant holds a repeated array of any length, with the elements assigned after the repetition" $
    constantValuesOutcome "const A: [(); 18446744073709551615] = [(); 18446744073709551615]; const B: [u8; 20] = { let mut a = [0u8; 20]; a[1] = 5; a };"
      `shouldBe` Right (expectedConstantValues
                   [ ("A", ConstArray (repeatedArrayValue 18446744073709551615 ConstUnit))
                   , ("B", ConstArray (arrayValueWithElementUpdated 1 (const (ConstInteger 5)) (repeatedArrayValue 20 (ConstInteger 0))))
                   ])

  test "tuple and array elements are evaluated left to right" $
    constantValuesOutcome "const T: (i32, i32) = { let mut n = 0; ({ n += 1; n }, { n *= 10; n }) }; const A: [i32; 2] = { let mut n = 0; [{ n += 1; n }, { n *= 10; n }] };"
      `shouldBe` Right (expectedConstantValues [("T", ConstTuple (ConstInteger 1 ::: [ConstInteger 10])), ("A", ConstArray (arrayValueOfElements [ConstInteger 1, ConstInteger 10]))])

  test "a repeat expression evaluates its element once, even for length 0" $
    constantValuesOutcome "const A: [i32; 3] = { let mut n = 0; [{ n += 1; n }; 3] }; const N: i32 = { let mut n = 0; let z: [i32; 0] = [{ n += 10; n }; 0]; n };"
      `shouldBe` Right (expectedConstantValues [("A", ConstArray (arrayValueOfElements [ConstInteger 1, ConstInteger 1, ConstInteger 1])), ("N", ConstInteger 10)])

  test "a tuple index reads an element of a local tuple or of a temporary one" $
    constantValuesOutcome "const N: i32 = { let t = (1, (2, 3)); (t.1).0 * 10 + t.0 }; const M: i32 = (4, 5).1;"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 21), ("M", ConstInteger 5)])

  test "an index reads an element of a local array or of a temporary one" $
    constantValuesOutcome "const N: i32 = { let a = [10, 20, 30]; let i = 2; a[i] + a[0] }; const M: i32 = [[1, 2], [3, 4]][1][0];"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 40), ("M", ConstInteger 3)])

  -- Pass B rejects an integer-literal index past a known length, so these
  -- indexes are locals.
  test "an index equal to the array's length is IndexOutOfBounds at the indexing expression" $
    constantValuesOutcome "const N: u32 = { let a = [1, 2, 3]; let i = 3; a[i] };"
      `shouldBe` Left (show (IndexOutOfBounds 3 3 (spanAt 1 48)))

  test "an assignment to an element past the array's end is IndexOutOfBounds at the target" $
    constantValuesOutcome "const N: u32 = { let mut a = [1, 2]; let i = 5; a[i] = 1; 0 };"
      `shouldBe` Left (show (IndexOutOfBounds 5 2 (spanAt 1 49)))

  test "an indexed element is read after its index is evaluated" $
    constantValuesOutcome "const N: i32 = { let mut a = [1, 2]; a[{ a[0] = 5; 0 }] }; const M: i32 = { let mut m = [[1, 2], [3, 4]]; let i = 1; m[i][{ m[1][0] = 9; 0 }] };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 5), ("M", ConstInteger 9)])

  -- In S and U the shift is at the element's type, u8, not at the amount's.
  test "an assignment writes an element or a tuple field, and a compound assignment updates one at its type" $
    constantValuesOutcome "const A: [i32; 3] = { let mut a = [1, 2, 3]; a[1] = 20; a[2] *= 3; a }; const T: (i32, [i32; 2]) = { let mut t = (1, [2, 3]); t.1[0] = 7; t.0 += 5; t }; const S: [u8; 1] = { let mut a: [u8; 1] = [200]; a[0] <<= 1u32; a }; const U: (u8, bool) = { let mut t: (u8, bool) = (200, true); t.0 <<= 1u32; t };"
      `shouldBe` Right (expectedConstantValues
                   [ ("A", ConstArray (arrayValueOfElements [ConstInteger 1, ConstInteger 20, ConstInteger 9]))
                   , ("T", ConstTuple (ConstInteger 6 ::: [ConstArray (arrayValueOfElements [ConstInteger 7, ConstInteger 3])]))
                   , ("S", ConstArray (arrayValueOfElements [ConstInteger 144]))
                   , ("U", ConstTuple (ConstInteger 144 ::: [ConstBool True]))
                   ])

  test "an assignment evaluates its value before its indexed target, and so does a compound one" $
    constantValuesOutcome "const A: u32 = { let mut a = [0u32, 0]; let mut i = 0; a[i] = { i = 1; 7 }; a[0] * 10 + a[1] }; const B: u32 = { let mut a = [0u32, 0]; let mut i = 0; a[i] += { i = 1; 7 }; a[0] * 10 + a[1] };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 7), ("B", ConstInteger 7)])

  test "a copy of an aggregate does not change when the original does" $
    constantValuesOutcome "const N: i32 = { let mut a = [1, 2]; let b = a; a[0] = 9; b[0] * 10 + a[0] }; const M: i32 = { let mut m = [[1, 2], [3, 4]]; let row = m[0]; m[0][0] = 9; row[0] * 10 + m[0][0] };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 19), ("M", ConstInteger 19)])

  test "an assignment to a part of a temporary changes nothing that remains" $
    constantValuesOutcome "const N: i32 = { [1, 2][0] = 5; (1, 2).0 = 7; 3 };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 3)])

  test "an assignment to an element of a local without a value is UninitializedPlace at its name" $
    constantValuesOutcome "const N: u32 = { let mut a: [u32; 2]; a[0] = 1; 0 };"
      `shouldBe` Left (show (UninitializedPlace "a" (spanAt 1 39)))

  test "tuple and array patterns bind the parts of the value they match" $
    constantValuesOutcome "const N: i32 = { let (a, (b, _), [c, d]) = (1, (2, 3), [4, 5]); a * 1000 + b * 100 + c * 10 + d };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 1245)])

  test "a tuple pattern without an initializer binds names that hold no value until assigned" $
    constantValuesOutcome "const N: i32 = { let (a, b); a = 1; b = 2; a * 10 + b };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 12)])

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

||| The value of a hand-built expression, or the first error, shown.
handBuiltExpressionOutcome : ResolvedExpr -> Either String TestConstValue
handBuiltExpressionOutcome expression =
  case evaluateConstantExpression emptyTypeTables expression of
    Left typeError => Left (show typeError)
    Right constValue => Right (MkTestConstValue constValue)

||| The type of `xN` after `doublingLets N`: `[u8; 2]` nested in N more `[_; 2]`.
doubledArrayType : (doublingCount : Nat) -> String
doubledArrayType Z = "[u8; 2]"
doubledArrayType (S innerDoublingCount) = "[\{doubledArrayType innerDoublingCount}; 2]"

||| ` let x1 = [x0, x0]; ... let xN = [x(N-1), x(N-1)];`, each with a leading
||| space, for a block that starts with `let x0 = [1u8, 2u8];`. The machine's
||| `[xK, xK]` holds one copy of xK, so each `let` takes a few steps, but the
||| published value of xN holds 2^(N+1) integers.
doublingLets : (doublingCount : Nat) -> String
doublingLets Z = ""
doublingLets (S earlierDoublingCount) =
  doublingLets earlierDoublingCount ++ " let x\{show (S earlierDoublingCount)} = [x\{show earlierDoublingCount}, x\{show earlierDoublingCount}];"

-- Starting the block is one step; each `();` takes two, one to evaluate `()`
-- and one to hand its value to the rest of the block; a final `()` takes one,
-- to evaluate it; handing the block's value to the release of its storage is
-- one more, and delivering it with nothing left to do is the machine's last.
-- Publishing the unit value then takes one more. So 499998 statements without
-- a final `()` take 1 + 2 * 499998 + 1 + 1 + 1 = 1000000 steps, the whole
-- budget; with a final `()` the machine takes the whole budget and leaves no
-- step for publishing; and 499999 statements without a final `()` run out in
-- the machine.
stepBudgetTests : List TestResult
stepBudgetTests = Test.do
  test "an evaluation and its publishing that take the whole step budget finish" $
    handBuiltExpressionOutcome (blockOfUnitStatements 499998 Nothing)
      `shouldBe` Right (MkTestConstValue ConstUnit)

  test "publishing past the budget is ConstEvaluationLimitExceeded at the evaluated expression" $
    handBuiltExpressionOutcome (blockOfUnitStatements 499998 (Just unitLiteralExpression))
      `shouldBe` Left (show (ConstEvaluationLimitExceeded (spanAt 1 15)))

  test "one step past the budget in the machine is ConstEvaluationLimitExceeded at the evaluated expression" $
    handBuiltExpressionOutcome (blockOfUnitStatements 499999 Nothing)
      `shouldBe` Left (show (ConstEvaluationLimitExceeded (spanAt 1 15)))

  test "publishing takes a step for each copy of an element that arrays share, so 30 doublings run out of budget" $
    constantValuesOutcome "const A: \{doubledArrayType 30} =\n{ let x0 = [1u8, 2u8];\{doublingLets 30} x30 };"
      `shouldBe` Left (show (ConstEvaluationLimitExceeded (spanAt 2 1)))

  test "publishing an empty repeat takes no step for its element, however large" $
    constantValuesOutcome "const A: [\{doubledArrayType 30}; 0] = { let x0 = [1u8, 2u8];\{doublingLets 30} [x30; 0] };"
      `shouldBe` Right (expectedConstantValues [("A", ConstArray (arrayValueOfElements []))])

export
runConstEvalMachineTests : IO Bool
runConstEvalMachineTests =
  runTests $ concat
    [ constantValueComparisonTests
    , literalTests
    , blockTests
    , integerOperatorTests
    , shortCircuitTests
    , boolAndBitOperatorTests
    , castTests
    , floatTests
    , mutableLocalTests
    , controlFlowTests
    , aggregateTests
    , stepBudgetTests
    ]
