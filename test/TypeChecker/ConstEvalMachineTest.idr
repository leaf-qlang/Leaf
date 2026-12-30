module TypeChecker.ConstEvalMachineTest

import Data.List
import Data.List1
import Data.SortedMap
import Data.SortedSet

import TestFramework

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.TypeChecker.ArrayValue
import Compiler.Frontend.TypeChecker.ConstEval
import Compiler.Frontend.TypeChecker.ConstEval.Values
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.TypeChecker.TypeError
import TypeChecker.Helper

%default total

--------------------------------------------------------------------------------
-- The constant evaluation machine
--------------------------------------------------------------------------------
-- Each program runs passes A and B. Pass B evaluates every constant
-- initializer and retries a blocked one. Tests compare the published values
-- in source order.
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
  test "an unsuffixed literal is evaluated in the integer type it is cast to" $
    constantValuesOutcome "const A: u64 = 3000000000 as u64; const B: i8 = -128 as i8; const C: u8 = !0 as u8;"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 3000000000), ("B", ConstInteger (-128)), ("C", ConstInteger 255)])

  test "an integer cast truncates, sign-extends a signed source and zero-extends an unsigned one" $
    constantValuesOutcome "const A: u8 = 300i32 as u8; const B: u8 = -1i32 as u8; const C: i64 = -1i8 as i64; const D: i8 = 255u8 as i8; const E: u64 = 255u8 as u64;"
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

  -- B converts the f64 1 + 2^-24, as in the test above.
  test "an unsuffixed literal cast to f32 is rounded once from its decimal value, and a suffixed f64 one from its f64" $
    constantValuesOutcome "const A: f32 = 1.000000059604644785390625 as f32; const B: f32 = 1.000000059604644785390625f64 as f32; const C: f64 = 0.1 as f64;"
      `shouldBe` Right (expectedConstantValues [("A", ConstFloat 1.0000001192092896), ("B", ConstFloat 1.0), ("C", ConstFloat 0.1)])

  -- Rounding only the final result would make A 16777218.0, which is an f32.
  -- D is 16777217 and E 16785409 before rounding, each halfway between two f32
  -- values, so each rounds to the even one.
  test "each f32 operation rounds its result to f32" $
    constantValuesOutcome "const A: f32 = 16777216.0 + 1.0 + 1.0; const B: f32 = 1.0 / 3.0; const C: f64 = 16777216.0 + 1.0 + 1.0; const D: f32 = 16777218.0 - 1.0; const E: f32 = 4097.0 * 4097.0;"
      `shouldBe` Right (expectedConstantValues [("A", ConstFloat 16777216.0), ("B", ConstFloat 0.3333333432674408), ("C", ConstFloat 16777218.0), ("D", ConstFloat 16777216.0), ("E", ConstFloat 16785408.0)])

  test "float comparisons compare the rounded values" $
    constantValuesOutcome "const A: bool = 0.1 + 0.2 == 0.3; const B: bool = 0.1f32 + 0.2 == 0.3; const C: bool = 1.5 < 2.5; const D: bool = 2.0f32 >= 2.5;"
      `shouldBe` Right (expectedConstantValues [("A", ConstBool False), ("B", ConstBool True), ("C", ConstBool True), ("D", ConstBool False)])

  test "> and <= on floats tell equal operands apart, and NaN is not <= any number" $
    constantValuesOutcome "const A: bool = 2.5 > 2.5; const B: bool = 3.5 > 2.5; const C: bool = 2.5 <= 2.5; const D: bool = 3.5 <= 2.5; const E: bool = 0.0 / 0.0 <= 1.0;"
      `shouldBe` Right (expectedConstantValues [("A", ConstBool False), ("B", ConstBool True), ("C", ConstBool True), ("D", ConstBool False), ("E", ConstBool False)])

  test "dividing a float by zero gives an infinity or NaN, and NaN is unequal to itself" $
    constantValuesOutcome "const A: f64 = 1.0 / 0.0; const B: f32 = -1.0 / 0.0; const C: bool = 0.0 / 0.0 == 0.0 / 0.0; const D: bool = 0.0 / 0.0 != 0.0 / 0.0;"
      `shouldBe` Right (expectedConstantValues [("A", ConstFloat (1.0 / 0.0)), ("B", ConstFloat (negate (1.0 / 0.0))), ("C", ConstBool False), ("D", ConstBool True)])

  test "a float literal beyond its type's range is an error, not an infinity" $
    constantValuesOutcome "const A: f32 = 1e39;" `shouldBe` Left (show (FloatLiteralOutOfRange "1e39" f32 (spanAt 1 16)))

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

-- An angle constant is a multiple of pi, numerator and denominator, in lowest
-- terms and in [-2 pi, 2 pi). One radian is 1467945251641000613 steps of
-- pi / 2^62, and 170891319 / 2^29 of pi for angle32.
angleTests : List TestResult
angleTests = Test.do
  -- C's literal is an f64, 1.0700000000000000621, before its cast.
  test "an angle literal is rounded once from its exact decimal value, and a cast rounds the f64 it is given" $
    constantValuesOutcome "const A: angle32 = 1.07; const B: angle64 = 1.07; const C: angle64 = 1.07 as angle64;"
      `shouldBe` Right (expectedConstantValues [("A", ConstAngle 731414845 2147483648), ("B", ConstAngle 24542209675872979 72057594037927936), ("C", ConstAngle 1570701419255870747 4611686018427387904)])

  -- The nearest angle32 step to C is 2 pi, which is -2 pi modulo 4 pi; the
  -- nearest angle64 step to D is below 2 pi.
  test "an angle literal is reduced modulo 4 pi into [-2 pi, 2 pi)" $
    constantValuesOutcome "const A: angle64 = 7.0; const B: angle64 = -7.0; const C: angle32 = 6.283185307179586; const D: angle64 = 6.283185307179586;"
      `shouldBe` Right (expectedConstantValues [("A", ConstAngle (-8171127312222547323) 4611686018427387904), ("B", ConstAngle 8171127312222547323 4611686018427387904), ("C", ConstAngle (-2) 1), ("D", ConstAngle 2305843009213693777 1152921504606846976)])

  test "floats and integers cast to angles as radians modulo 4 pi" $
    constantValuesOutcome "const A: angle32 = 7.0 as angle32; const B: angle64 = 0.1f32 as angle64; const C: angle64 = 10 as angle64; const D: angle32 = -1 as angle32;"
      `shouldBe` Right (expectedConstantValues [("A", ConstAngle (-3804977663) 2147483648), ("B", ConstAngle 146794527351508943 4611686018427387904), ("C", ConstAngle (-941822889324886371) 1152921504606846976), ("D", ConstAngle (-170891319) 536870912)])

  -- Through f64, the integer would become 2^128, a different angle.
  test "a u128 cast to an angle is rounded once, from the integer itself" $
    constantValuesOutcome "const A: angle64 = 340282366920938463463374607431768211455u128 as angle64;"
      `shouldBe` Right (expectedConstantValues [("A", ConstAngle 508100014283681635 4611686018427387904)])

  test "an angle cast to its own type keeps its value" $
    constantValuesOutcome "const A: angle64 = 1.07; const B: angle64 = A as angle64;"
      `shouldBe` Right (expectedConstantValues [("A", ConstAngle 24542209675872979 72057594037927936), ("B", ConstAngle 24542209675872979 72057594037927936)])

  test "NaN and the infinities do not cast to an angle" $
    ( constantValuesOutcome "const A: angle64 = (0.0 / 0.0) as angle64;"
    , constantValuesOutcome "const A: angle32 = (1.0 / 0.0) as angle32;"
    , constantValuesOutcome "const A: angle64 = 1.0 + (-1.0f32 / 0.0) as angle64;"
    ) `shouldBe`
      ( Left (show (NotAConstantExpression (spanAt 1 20)))
      , Left (show (NotAConstantExpression (spanAt 1 20)))
      , Left (show (NotAConstantExpression (spanAt 1 26))) )

  test "an angle literal of 10^309 or more is not a constant" $
    ( constantValuesOutcome "const A: angle64 = 1.0 + 1e309;"
    , constantValuesOutcome "const A: angle32 = 1e99999999999999999999;"
    ) `shouldBe`
      ( Left (show (NotAConstantExpression (spanAt 1 26)))
      , Left (show (NotAConstantExpression (spanAt 1 20))) )

  test "+ and - on angles add and subtract their multiples of pi modulo 4 pi" $
    constantValuesOutcome "const A: angle64 = 6.0 + 6.5; const B: angle32 = 1.0 - 3.0; const C: angle64 = -6.0 - 6.5; const D: angle32 = 1.0 - 1.0;"
      `shouldBe` Right (expectedConstantValues [("A", ConstAngle (-97428428197043951) 4611686018427387904), ("B", ConstAngle (-1367130551) 2147483648), ("C", ConstAngle 97428428197043951 4611686018427387904), ("D", ConstAngle 0 1)])

  test "negating -2 pi gives -2 pi again, since 2 pi is the same angle" $
    constantValuesOutcome "const A: angle32 = 6.283185307179586; const B: angle32 = -A; const C: bool = A == B; const D: angle32 = A + A;"
      `shouldBe` Right (expectedConstantValues [("A", ConstAngle (-2) 1), ("B", ConstAngle (-2) 1), ("C", ConstBool True), ("D", ConstAngle 0 1)])

  test "each comparison of two angles tells less, equal and greater apart" $
    constantValuesOutcome "const A: angle64 = 1.0; const B: angle64 = 1.5; const L: (bool, bool, bool) = (A < B, A < A, B < A); const M: (bool, bool, bool) = (A <= B, A <= A, B <= A); const G: (bool, bool, bool) = (A > B, A > A, B > A); const H: (bool, bool, bool) = (A >= B, A >= A, B >= A); const E: (bool, bool) = (A == B, A == A); const N: (bool, bool) = (A != B, A != A);"
      `shouldBe` Right (expectedConstantValues
        [ ("A", ConstAngle 1467945251641000613 4611686018427387904), ("B", ConstAngle 275239734682687615 576460752303423488)
        , ("L", ConstTuple (ConstBool True ::: [ConstBool False, ConstBool False])), ("M", ConstTuple (ConstBool True ::: [ConstBool True, ConstBool False]))
        , ("G", ConstTuple (ConstBool False ::: [ConstBool False, ConstBool True])), ("H", ConstTuple (ConstBool False ::: [ConstBool True, ConstBool True]))
        , ("E", ConstTuple (ConstBool False ::: [ConstBool True])), ("N", ConstTuple (ConstBool True ::: [ConstBool False])) ])

  -- 7.0 is held as 7.0 - 4 pi, about -5.57.
  test "a comparison orders angles as they are held, in [-2 pi, 2 pi)" $
    constantValuesOutcome "const A: bool = 7.0 as angle64 < 1.0; const B: bool = 7.0 as angle32 > -5.0;"
      `shouldBe` Right (expectedConstantValues [("A", ConstBool True), ("B", ConstBool False)])

  test "+= and -= update a mutable angle" $
    constantValuesOutcome "const A: angle32 = { let mut a = 1.0; a += 2.5; a -= 0.5; a };"
      `shouldBe` Right (expectedConstantValues [("A", ConstAngle 2050695827 2147483648)])

  test "an angle passes through calls, tuples, arrays, references and other constants unchanged" $
    constantValuesOutcome "const fn twice(a: angle64) -> angle64 { a + a } const A: angle64 = twice(1.0); const B: ([angle64; 2], angle32) = ([A; 2], 1.0); const C: angle64 = B.0[1]; const R: &angle64 = &A; const D: angle64 = R - 2.0;"
      `shouldBe` Right (expectedConstantValues
        [ ("A", ConstAngle 1467945251641000613 2305843009213693952)
        , ("B", ConstTuple (ConstArray (repeatedArrayValue 2 (ConstAngle 1467945251641000613 2305843009213693952)) ::: [ConstAngle 170891319 536870912]))
        , ("C", ConstAngle 1467945251641000613 2305843009213693952)
        , ("R", ConstReference (ConstAngle 1467945251641000613 2305843009213693952))
        , ("D", ConstAngle 0 1) ])

-- The prelude functions that are const. ConstEvalTest covers their results for ordinary arguments.
constantMathTests : List TestResult
constantMathTests = Test.do
  test "abs of a signed minimum is ArithmeticOverflow at the call" $
    map constantValuesOutcome
      [ "const A: i8 = abs(-128);"
      , "const A: i64 = { let m = -9223372036854775808; abs(m) };" ]
      `shouldBe`
      [ Left (show (ArithmeticOverflow i8 (spanAt 1 15)))
      , Left (show (ArithmeticOverflow i64 (spanAt 1 48))) ]

  test "abs of -0.0 is 0.0" $
    constantValuesOutcome "const A: f64 = abs(-0.0); const B: f32 = abs(-0.0);"
      `shouldBe` Right (expectedConstantValues [("A", ConstFloat 0.0), ("B", ConstFloat 0.0)])

  test "min and max of a NaN and a number are the number" $
    constantValuesOutcome "const NAN: f64 = 0.0 / 0.0; const A: f64 = min(NAN, 1.0); const B: f64 = min(1.0, NAN); const C: f64 = max(NAN, 1.0); const D: f64 = max(1.0, NAN); const E: f32 = min(0.0 / 0.0, 1.0);"
      `shouldBe` Right (expectedConstantValues
        [ ("NAN", ConstFloat (0.0 / 0.0))
        , ("A", ConstFloat 1.0), ("B", ConstFloat 1.0), ("C", ConstFloat 1.0), ("D", ConstFloat 1.0), ("E", ConstFloat 1.0) ])

  test "min and max of 0.0 and -0.0 are the left operand" $
    constantValuesOutcome "const A: f64 = min(0.0, -0.0); const B: f64 = min(-0.0, 0.0); const C: f64 = max(0.0, -0.0); const D: f64 = max(-0.0, 0.0);"
      `shouldBe` Right (expectedConstantValues
        [("A", ConstFloat 0.0), ("B", ConstFloat (negate 0.0)), ("C", ConstFloat 0.0), ("D", ConstFloat (negate 0.0))])

  -- Pass B checks a denominator only when it is constant, which the parameter `d` is not, so
  -- only the evaluation of a call can report it.
  test "a turns denominator that a const fn takes as a parameter must be in 1..2^62" $
    map (\denominator => constantValuesOutcome "const fn slice(d: i64) -> angle64 { turns(1, d) } const A: angle64 = slice(\{denominator});")
      ["4", "4611686018427387904", "0", "-4", "4611686018427387905"]
      `shouldBe`
      [ Right (expectedConstantValues [("A", ConstAngle 1 2)])
      , Right (expectedConstantValues [("A", ConstAngle 1 2305843009213693952)])
      , Left (show (TurnsDenominatorOutOfRange 0 (spanAt 1 46)))
      , Left (show (TurnsDenominatorOutOfRange (-4) (spanAt 1 46)))
      , Left (show (TurnsDenominatorOutOfRange 4611686018427387905 (spanAt 1 46))) ]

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

  -- The primitive value gives `a` a value before the target is read; a
  -- reference is evaluated only after the target is borrowed.
  test "only a primitive value may initialize the local that its compound assignment updates" $
    ( constantValuesOutcome "const N: u32 = { let mut a: u32; a += { a = 1; 2 }; a };"
    , constantValuesOutcome "const N: u32 = { let mut a: u32; a += &{ a = 1; 2 }; a };"
    ) `shouldBe` (Right (expectedConstantValues [("N", ConstInteger 3)]), Left (show (UninitializedPlace "a" (spanAt 1 34))))

  test "a wildcard let evaluates its initializer and binds nothing" $
    constantValuesOutcome "const N: i32 = { let mut a = 1; let _ = { a = 2; 3 }; a };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 2)])

  test "a wildcard let evaluates a slice, whose range is checked" $
    ( constantValuesOutcome "const N: usize = { let a = [1, 2, 3]; let s = &a[..]; let mut n = 0; let _ = a[{ n = 1; n }..3]; let _ = *s; n };"
    , constantValuesOutcome "const N: usize = { let a = [1, 2, 3]; let mut n = 0; let _: [u8]; let _: [i32] = a[{ n = 1; n }..3]; n };"
    , constantValuesOutcome "const N: i32 = { let a = [1, 2, 3]; let n = 5; let _ = a[1..n]; 1 };"
    ) `shouldBe`
      ( Right (expectedConstantValues [("N", ConstInteger 1)])
      , Right (expectedConstantValues [("N", ConstInteger 1)])
      , Left (show (IndexOutOfBounds 5 3 (spanAt 1 56)))
      )

  test "a unit pattern binds nothing, with or without an initializer" $
    constantValuesOutcome "const A: i32 = { let (); 1 }; const B: i32 = { let () = (); 1 };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 1), ("B", ConstInteger 1)])

  test "a let naming a unit constant binds nothing" $
    constantValuesOutcome "const UNIT: () = (); const N: i32 = { let UNIT = (); 1 };"
      `shouldBe` Right (expectedConstantValues [("UNIT", ConstUnit), ("N", ConstInteger 1)])

  test "a let naming a constant whose type has one value binds nothing" $
    constantValuesOutcome "const UNITS: ((), ()) = ((), ()); const N: i32 = { let (UNITS, a) = (((), ()), 2); let UNITS = ((), ()); a };"
      `shouldBe` Right (expectedConstantValues [("UNITS", ConstTuple (ConstUnit ::: [ConstUnit])), ("N", ConstInteger 2)])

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
    constantValuesOutcome "const A: [i32; 3] = { let mut a = [1, 2, 3]; a[1] = 20; a[2] *= 3; a }; const T: (i32, [i32; 2]) = { let mut t = (1, [2, 3]); t.1[0] = 7; t.0 += 5; t }; const S: [u8; 1] = { let mut a: [u8; 1] = [200]; a[0] <<= 1u32; a }; const U: (u8, bool) = { let mut t: (u8, bool) = (200, true); t.0 <<= 1u32; t }; const V: (i32, i32, i32) = { let mut v = (1, 2, 3); v.2 = 9; v };"
      `shouldBe` Right (expectedConstantValues
                   [ ("A", ConstArray (arrayValueOfElements [ConstInteger 1, ConstInteger 20, ConstInteger 9]))
                   , ("T", ConstTuple (ConstInteger 6 ::: [ConstArray (arrayValueOfElements [ConstInteger 7, ConstInteger 3])]))
                   , ("S", ConstArray (arrayValueOfElements [ConstInteger 144]))
                   , ("U", ConstTuple (ConstInteger 144 ::: [ConstBool True]))
                   , ("V", ConstTuple (ConstInteger 1 ::: [ConstInteger 2, ConstInteger 9]))
                   ])

  test "an assignment evaluates its value before its indexed target, and so does a compound one" $
    constantValuesOutcome "const A: u32 = { let mut a = [0u32, 0]; let mut i = 0; a[i] = { i = 1; 7 }; a[0] * 10 + a[1] }; const B: u32 = { let mut a = [0u32, 0]; let mut i = 0; a[i] += { i = 1; 7 }; a[0] * 10 + a[1] };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 7), ("B", ConstInteger 7)])

  -- As in Rust, `a[i] += &b` borrows its target before it evaluates `&b`.
  test "a compound assignment of a reference evaluates its indexed, tuple or dereferenced target first" $
    constantValuesOutcome "const A: u32 = { let mut a = [0u32, 0]; let mut i = 0; a[i] += &{ i = 1; 7 }; a[0] * 10 + a[1] }; const B: u8 = { let mut t = ([1u8, 1], 0); let mut i = 0; t.0[i] <<= &{ i = 1; 3u32 }; t.0[0] * 10 + t.0[1] }; const C: bool = { let mut a = [(true, 0), (true, 0)]; let mut i = 0; a[i].0 &= &{ i = 1; false }; !a[0].0 && a[1].0 }; const D: i32 = { let mut a = [1, 2]; let mut i = 0; *{ i += 1; &mut a[i] } *= &{ i = 5; i as i32 }; a[0] * 100 + a[1] };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 70), ("B", ConstInteger 81), ("C", ConstBool True), ("D", ConstInteger 110)])

  test "a compound assignment of a reference writes the place its target reached before the value changed the path to it" $
    constantValuesOutcome "const A: i32 = { let mut a = [1, 1]; let mut b = [5, 5]; let mut r = &mut a; r[0] += &{ r = &mut b; 7 }; a[0] * 100 + b[0] }; const B: i32 = { let mut a = 1; let mut b = 5; let mut r = &mut a; *r += &{ r = &mut b; 7 }; a * 100 + b }; const C: i32 = { let mut a = [1, 1]; let mut b = [5, 5]; let mut r = &mut a; r[0] += { r = &mut b; 7 }; a[0] * 100 + b[0] };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 805), ("B", ConstInteger 805), ("C", ConstInteger 112)])

  test "a compound assignment of a reference checks its target's index before it evaluates the value" $
    constantValuesOutcome "const N: i32 = { let mut a = [0, 0]; let i = 2; a[i] += &(1 / 0); a[0] };"
      `shouldBe` Left (show (IndexOutOfBounds 2 2 (spanAt 1 49)))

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

  test "a pattern on a reference binds references to the parts, through every reference around the value" $
    constantValuesOutcome "const A: i32 = { let p = &(3, [4, 5]); let (a, [b, c]) = p; *a * 100 + *b * 10 + *c }; const B: i32 = { let t = (1, 2); let r = &t; let o = (&r, 3); let ((a, b), c) = &o; *a * 100 + *b * 10 + *c }; const T: &(i32, i32) = &(6, 7); const C: i32 = { let (a, b) = T; *a * 10 + *b };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 345), ("B", ConstInteger 123), ("T", ConstReference (ConstTuple (ConstInteger 6 ::: [ConstInteger 7]))), ("C", ConstInteger 67)])

  test "a write through a name that a pattern bound to a mutable reference changes the matched value" $
    constantValuesOutcome "const N: i32 = { let mut t = ((1, 2), [3, 4]); { let ((a, _), [_, d]) = &mut t; *a = 5; *d += 5; } let ((a, b), [c, d]) = t; a * 1000 + b * 100 + c * 10 + d };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 5239)])

  test "a pattern on a reference to a finished block's local is EscapingReference at the borrow" $
    constantValuesOutcome "const N: i32 = { let r = { let t = (1, 2); let s = &t; &s }; let (a, b) = r; 0 };"
      `shouldBe` Left (show (EscapingReference (spanAt 1 56)))

  test "a tuple or an array pattern without an initializer binds names that hold no value until assigned" $
    constantValuesOutcome "const N: i32 = { let (a, b); a = 1; b = 2; a * 10 + b }; const M: i32 = { let [a, b]: [i32; 2]; a = 3; b = 4; a * 10 + b };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 12), ("M", ConstInteger 34)])

constantDependencyTests : List TestResult
constantDependencyTests = Test.do
  test "a forward chain retries missing values and publishes in source order" $
    constantValuesOutcome "const A: i32 = B + C; const B: i32 = C * 2; const C: i32 = 7;"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 21), ("B", ConstInteger 14), ("C", ConstInteger 7)])

  test "a constant inside a callee can block the whole initializer" $
    constantValuesOutcome "const fn add(x: i32) -> i32 { x + B } const A: i32 = { let mut n = 1; n += 1; add(n) }; const B: i32 = 40;"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 42), ("B", ConstInteger 40)])

  test "a call waits for a later body to pass eligibility before executing it" $
    constantValuesOutcome "const A: i32 = bad(); fn runtime() -> i32 { 3 } const fn bad() -> i32 { 1 / 0 +\nruntime() }"
      `shouldBe` Left (show (NotAConstantExpression (spanAt 2 1)))

  test "a dead read does not block even when the dependency would form a cycle" $
    constantValuesOutcome "const A: bool = false && B; const B: bool = A;"
      `shouldBe` Right (expectedConstantValues [("A", ConstBool False), ("B", ConstBool False)])

  test "a cycle through a checked function waits on the constants involved" $
    constantValuesOutcome "const A: i32 = get(); const B: i32 = A; const fn get() -> i32 { B }"
      `shouldBe` Left (show (CyclicDeclaration ["B", "A"] (spanAt 1 7)))

  test "a float or a unit constant is read as its value" $
    constantValuesOutcome "const F: f64 = 1.5; const G: f64 = F + 1.0; const U: () = (); const V: () = U;"
      `shouldBe` Right (expectedConstantValues [("F", ConstFloat 1.5), ("G", ConstFloat 2.5), ("U", ConstUnit), ("V", ConstUnit)])

  test "a projected constant retains its sparse updates and is independent of a local copy" $
    let array = arrayValueWithElementUpdated 9999999 (const (ConstInteger 9)) (repeatedArrayValue 10000000 (ConstInteger 1))
    in constantValuesOutcome "const A: ([u8; 10000000], bool) = { let mut a = [1; 10000000]; a[9999999] = 9; (a, true) }; const B: u8 = { let mut b = A.0; b[9999999] = 0; if A.1 { A.0[9999999] + A.0[0] } else { 0 } };"
         `shouldBe` Right (expectedConstantValues [("A", ConstTuple (ConstArray array ::: [ConstBool True])), ("B", ConstInteger 10)])

  test "a write two levels into a copy of a constant changes the copy only, and a whole copy publishes the constant's elements" $
    let row : List Integer -> ConstValue
        row elements = ConstArray (arrayValueOfElements (map ConstInteger elements))
        original = ConstArray (arrayValueOfElements [row [1, 2], row [3, 4]])
        changed = ConstArray (arrayValueOfElements [row [1, 2], row [9, 4]])
    in constantValuesOutcome "const A: [[u8; 2]; 2] = [[1, 2], [3, 4]]; const B: [[u8; 2]; 2] = A; const C: ([[u8; 2]; 2], u8) = { let mut m = A; m[1][0] = 9; (m, A[1][0]) };"
         `shouldBe` Right (expectedConstantValues [("A", original), ("B", original), ("C", ConstTuple (changed ::: [ConstInteger 3]))])

  test "tuple and array patterns bind the parts of a constant" $
    constantValuesOutcome "const T: (u8, [u8; 2]) = (1, [2, 3]); const N: u8 = { let (a, [b, c]) = T; a * 100 + b * 10 + c };"
      `shouldBe` Right (expectedConstantValues [("T", ConstTuple (ConstInteger 1 ::: [ConstArray (arrayValueOfElements [ConstInteger 2, ConstInteger 3])])), ("N", ConstInteger 123)])

constFunctionTests : List TestResult
constFunctionTests = Test.do
  test "a const fn shadowing abs executes its own body" $
    constantValuesOutcome "const N: i32 = abs(-3); const fn abs(x: i32) -> i32 { x + 1 }"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger (-2))])

  test "arguments run left to right in the caller and bind in parameter order" $
    constantValuesOutcome "const fn pair(a: i32, b: i32) -> i32 { a * 10 + b } const A: i32 = { let mut i = 0; pair({ i += 1; i }, { i += 1; i }) + i };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 14)])

  test "a recursive call restores the caller's parameters and locals" $
    constantValuesOutcome "const fn sum(n: i32) -> i32 { let x = 2 * n; if n == 0 { 0 } else { sum(n - 1) + x + n } } const A: i32 = sum(1000);"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 1501500)])

  test "mutually recursive calls can refer to later functions" $
    constantValuesOutcome "const A: bool = even(12); const fn even(n: u32) -> bool { n == 0 || odd(n - 1) } const fn odd(n: u32) -> bool { n != 0 && even(n - 1) }"
      `shouldBe` Right (expectedConstantValues [("A", ConstBool True)])

  test "an early return crosses nested blocks and loops and stops at its call" $
    constantValuesOutcome "const fn early(mut n: i32) -> i32 { loop { let x = n; if x > 2 { return x; } n += 1; } } const A: i32 = early(1) + early(7);"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 10)])

  test "a return in an argument exits the caller before entering the callee" $
    constantValuesOutcome "const fn fail(x: i32) -> i32 { x / 0 } const fn f() -> i32 { fail({ return 7; }) } const A: i32 = f();"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 7)])

  test "a bare return produces unit and skips the rest of the body" $
    constantValuesOutcome "const fn stop() { return; let _ = 1 / 0; } const A: () = stop();"
      `shouldBe` Right (expectedConstantValues [("A", ConstUnit)])

  test "a mutable array parameter is a copy and the returned value survives the call" $
    constantValuesOutcome "const fn change(mut a: [u32; 1]) -> [u32; 1] { a[0] = 7; a } const A: u32 = { let a = [1u32]; change(a)[0] + a[0] };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 8)])

  test "repeated calls in a loop preserve the caller's updates between calls" $
    constantValuesOutcome "const fn bump(mut a: [u32; 1]) -> u32 { a[0] += 1; a[0] } const A: u32 = { let mut n = 0u32; while n < 10000 { n = bump([n]); } n };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 10000)])

  test "a unit constant pattern consumes its argument without binding a parameter" $
    constantValuesOutcome "const UNIT: () = (); const fn second(UNIT: (), x: i32) -> i32 { x } const A: i32 = second((), 3);"
      `shouldBe` Right (expectedConstantValues [("UNIT", ConstUnit), ("A", ConstInteger 3)])

  test "a constant pattern whose type has one value consumes its argument without binding a parameter" $
    constantValuesOutcome "const NONE: [i32; 0] = []; const fn second(NONE: [i32; 0], x: i32) -> i32 { x } const A: i32 = second([], 3);"
      `shouldBe` Right (expectedConstantValues [("NONE", ConstArray (arrayValueOfElements [])), ("A", ConstInteger 3)])

  test "a function that returns from the operand of ! has the returned value" $
    constantValuesOutcome "const fn seven() -> i32 { !return 7 } const A: i32 = seven();"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 7)])

  test "a failure in a callee is reported at the failing operation" $
    constantValuesOutcome "const fn divide(n: i32) -> i32 {\n10 / n } const A: i32 = divide(0);"
      `shouldBe` Left (show (DivisionByZeroInConstant (spanAt 2 1)))

-- A reference reaches the place it borrows, not a copy of its value.
referenceTests : List TestResult
referenceTests = Test.do
  test "a write through a mutable reference, or through a reference to it, changes the borrowed local" $
    constantValuesOutcome "const A: i32 = { let mut x = 5; let r = &mut x; *r += 2; *r = *r * 3; x }; const B: i32 = { let mut x = 1; let r = &mut x; let rr = &mut r; **rr = 4; x };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 21), ("B", ConstInteger 4)])

  test "an if joined with a reference to an array whose element type is open is dereferenced as often as its type requires" $
    constantValuesOutcome "const A: [i32; 0] = { let v = []; let a: [i32; 0] = []; let r = &a; let t = [&v, if true { &r } else { &r }]; *t[1] };"
      `shouldBe` Right (expectedConstantValues [("A", ConstArray (arrayValueOfElements []))])

  test "a reference to an element or a field reaches that part of the local" $
    constantValuesOutcome "const N: i32 = { let mut t = (1, [2, 3]); let r = &mut t.1[0]; *r += 10; t.1[0] };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 12)])

  -- The callee's frame does not bind the caller's local, so the reference must
  -- carry the local's storage.
  test "a callee writes its caller's local through a mutable reference parameter" $
    constantValuesOutcome "const fn bump(xs: &mut [u32; 1]) { xs[0] += 1; } const N: u32 = { let mut a = [1]; bump(&mut a); bump(&mut a); a[0] };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 3)])

  test "indexing and tuple indexing read through any number of references, and write through a mutable one" $
    constantValuesOutcome "const A: i32 = { let a = [1, 2, 3]; let r = &a; let rr = &r; rr[2] }; const B: i32 = { let t = (1, 2); let r = &t; let rr = &r; rr.1 }; const C: u32 = { let a = [2u32, 3, 4]; let t = (&a, 1usize); t.0[t.1] }; const D: i32 = { let mut a = [1, 2]; let r = &mut a; r[0] = 10; let mut t = (1, 2); let q = &mut t; q.1 = 9; a[0] + t.1 };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 3), ("B", ConstInteger 2), ("C", ConstInteger 3), ("D", ConstInteger 19)])

  -- E and F compare referents whose order and equality differ from those of
  -- their storage locations.
  test "operators read through a shared reference, and comparisons through two references" $
    constantValuesOutcome "const A: i32 = { let x = 5; let r = &x; r + 1 }; const B: i32 = { let x = 1; let y = &x; -y }; const C: bool = { let x = true; let r = &x; !r }; const D: i32 = { let mut x = 1; let y = 2; let r = &y; x += r; x }; const E: bool = { let x = 6; let y = 5; let a = &x; let b = &y; a > b }; const F: bool = { let mut x = 1; let mut y = 1; let a = &mut x; let b = &mut y; a == b };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 6), ("B", ConstInteger (-1)), ("C", ConstBool False), ("D", ConstInteger 3), ("E", ConstBool True), ("F", ConstBool True)])

  test "a borrowed temporary keeps its storage, so writes through it persist and a callee can return a reference to a literal" $
    constantValuesOutcome "const A: i32 = { let r = &mut [5]; r[0] = 6; r[0] }; const fn five() -> &u32 { &5 } const B: u32 = *five();"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 6), ("B", ConstInteger 5)])

  test "a reference to a constant or to its element reads the constant's value" $
    constantValuesOutcome "const A: [u32; 3] = [4, 5, 6]; const fn second(xs: &[u32]) -> u32 { xs[1] } const B: u32 = second(&A); const C: u32 = { let r = &A[2]; *r };"
      `shouldBe` Right (expectedConstantValues [("A", ConstArray (arrayValueOfElements [ConstInteger 4, ConstInteger 5, ConstInteger 6])), ("B", ConstInteger 5), ("C", ConstInteger 6)])

  test "reading through a returned reference to a callee's local or parameter is EscapingReference at the borrow" $
    ( constantValuesOutcome "const fn r() -> &u32 { let x = 5; &x } const N: u32 = *r();"
    , constantValuesOutcome "const fn r(x: u32) -> &u32 { &x } const N: u32 = *r(5);"
    ) `shouldBe` (Left (show (EscapingReference (spanAt 1 35))), Left (show (EscapingReference (spanAt 1 30))))

  -- The return leaves an inner block first, and then the function, whose local
  -- it must still release.
  test "a break or a return releases the storage of every block it leaves" $
    ( constantValuesOutcome "const N: i32 = { let r = loop { let x = 5; break &x; }; *r };"
    , constantValuesOutcome "const fn f() -> &i32 { let x = 5; { return &x; } } const N: i32 = *f();"
    ) `shouldBe` (Left (show (EscapingReference (spanAt 1 50))), Left (show (EscapingReference (spanAt 1 44))))

  test "a block still releases its own local when an inner block or a call ended before it" $
    ( constantValuesOutcome "const N: i32 = { let r = { let x = 5; { let y = 1; } &x }; *r };"
    , constantValuesOutcome "const fn f() {} const N: i32 = { let r = { let x = 5; f(); &x }; *r };"
    ) `shouldBe` (Left (show (EscapingReference (spanAt 1 54))), Left (show (EscapingReference (spanAt 1 60))))

  test "writing through a reference to a finished block's local is EscapingReference at the borrow" $
    constantValuesOutcome "const N: i32 = { let s = { let mut y = 2; &mut y }; *s = 3; 0 };"
      `shouldBe` Left (show (EscapingReference (spanAt 1 43)))

  -- rustc rejects both constants (E0597), as it rejects every use of such a
  -- reference: that is pass C's check, since the machine reads and writes
  -- none of the released storage here.
  test "a borrow through a reference to a finished block's local is accepted, as an implicit reborrow is" $
    constantValuesOutcome "const fn ignore(x: &mut i32) {} const A: i32 = { let s = { let mut y = 2; &mut y }; ignore(&mut *s); let t = &*s; 0 }; const B: i32 = { let s = { let mut y = 2; &mut y }; ignore(s); let t: &mut i32 = s; 0 };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 0), ("B", ConstInteger 0)])

  test "reading through a borrow made through a reference to a finished block's local is EscapingReference at the first borrow" $
    constantValuesOutcome "const N: i32 = { let s = { let y = 2; &y }; let t = &*s; *t };"
      `shouldBe` Left (show (EscapingReference (spanAt 1 39)))

  test "borrowing a local that holds no value is UninitializedPlace at its name" $
    constantValuesOutcome "const N: i32 = { let x: i32; let r = &x; 0 };"
      `shouldBe` Left (show (UninitializedPlace "x" (spanAt 1 39)))

-- A slice covers part of an array; a range's value, not its syntax, selects it.
sliceAndRangeTests : List TestResult
sliceAndRangeTests = Test.do
  test "a slice of a slice starts at the outer slice's start, and an unborrowed slice can be indexed" $
    constantValuesOutcome "const A: i32 = { let a = [10, 20, 30, 40, 50]; let s: &[i32] = &a[1..4]; let t = &s[1..3]; t[1] }; const B: i32 = { let a = [10, 20, 30, 40]; a[1..3][1] };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 40), ("B", ConstInteger 30)])

  test "a write through a mutable slice reaches the array" $
    constantValuesOutcome "const N: i32 = { let mut a = [1, 2, 3, 4]; let s = &mut a[1..]; s[0] = 7; a[1] };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 7)])

  test "an inclusive end, a missing start and a missing end select as in Rust" $
    constantValuesOutcome "const A: i32 = { let a = [10, 20, 30, 40]; let j = 2usize; let s = &a[..=j]; s[2] }; const B: i32 = { let a = [10, 20, 30, 40]; let i = 1usize; let s = &a[i..]; s[2] }; const C: i32 = { let a = [10, 20, 30, 40]; let s = &a[..]; s[3] }; const D: i32 = { let a = [10, 20, 30]; let i = 2usize; let j = 1usize; let s = &a[i..=j]; 0 };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 30), ("B", ConstInteger 40), ("C", ConstInteger 40), ("D", ConstInteger 0)])

  test "a range stored in a local slices, and a range evaluates its start before its end" $
    constantValuesOutcome "const A: usize = { let a = [1usize, 4, 8, 16]; let range = 1usize..3usize; let s = &a[range]; s[0] + s[1] }; const B: usize = { let a = [1usize, 2, 3, 4, 5]; let mut k = 1usize; let s = &a[{ k += 1; k }..{ k *= 2; k }]; s[0] * 10 + s[1] };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 12), ("B", ConstInteger 34)])

  test "an element index past a slice's end is IndexOutOfBounds for the slice's length" $
    constantValuesOutcome "const N: i32 = { let a = [1, 2, 3, 4, 5]; let s = &a[1..3]; s[2] };"
      `shouldBe` Left (show (IndexOutOfBounds 2 2 (spanAt 1 61)))

  test "a range that runs backwards at run time is BackwardsRange at the range" $
    constantValuesOutcome "const N: i32 = { let a = [1, 2, 3]; let i = 2usize; let j = 1usize; let s = &a[i..j]; 0 };"
      `shouldBe` Left (show (BackwardsRange 2 RangeExclusive 1 (spanAt 1 80)))

  test "a literal start and a computed inclusive end are compared once both are known" $
    constantValuesOutcome "const N: i32 = { let a = [1, 2, 3]; let j = 0usize; let s = &a[2..=j]; 0 };"
      `shouldBe` Left (show (BackwardsRange 2 RangeInclusive 0 (spanAt 1 64)))

  -- As in Rust and in pass B's check of literal endpoints.
  test "a range start past the length is reported before an end past it and before a backwards range" $
    constantValuesOutcome "const N: i32 = { let a = [1, 2, 3]; let i = 5usize; let j = 4usize; let s = &a[i..j]; 0 };"
      `shouldBe` Left (show (IndexOutOfBounds 5 3 (spanAt 1 78)))

  test "a range end past the length is IndexOutOfBounds at the indexing" $
    constantValuesOutcome "const N: i32 = { let a = [1, 2, 3]; let j = 4usize; let s = &a[..j]; 0 };"
      `shouldBe` Left (show (IndexOutOfBounds 4 3 (spanAt 1 62)))

  test "a range start past the length is IndexOutOfBounds at the indexing" $
    constantValuesOutcome "const N: i32 = { let a = [1, 2, 3]; let i = 4usize; let s = &a[i..]; 0 };"
      `shouldBe` Left (show (IndexOutOfBounds 4 3 (spanAt 1 62)))

  test "an inclusive range past the array's end, or running backwards, is reported with its end as written" $
    ( constantValuesOutcome "const N: i32 = { let a = [1, 2, 3]; let j = 3usize; let s = &a[..=j]; 0 };"
    , constantValuesOutcome "const N: i32 = { let a = [1, 2, 3]; let i = 2usize; let j = 0usize; let s = &a[i..=j]; 0 };"
    ) `shouldBe` (Left (show (IndexOutOfBounds 3 3 (spanAt 1 62))), Left (show (BackwardsRange 2 RangeInclusive 0 (spanAt 1 80))))

  test "a mutable array reference passed as a shared slice reference reaches the array's elements" $
    constantValuesOutcome "const N: i32 = { let mut a = [1, 2]; let r: &mut [i32; 2] = &mut a; let s: &[i32] = r; s[1] };"
      `shouldBe` Right (expectedConstantValues [("N", ConstInteger 2)])

  test "a reference passed as the reference it reaches reads and writes that reference's place" $
    constantValuesOutcome "const A: i32 = { let mut x = 5; let r = &mut x; let s: &i32 = & &r; *s }; const fn set(x: &mut i32) { *x = 9; } const B: i32 = { let mut x = 5; { let mut r = &mut x; set(&mut r); let mut s = &mut r; let t: &mut i32 = &mut s; *t += 1; } x }; const fn last(xs: &[i32]) -> i32 { xs[1] } const C: i32 = { let a: &[i32] = &[6, 7]; last(&a) };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 5), ("B", ConstInteger 10), ("C", ConstInteger 7)])

  test "a coercion that reads a reference in a finished block's local is EscapingReference at the borrow" $
    constantValuesOutcome "const N: i32 = { let r = { let x = 1; let s = &x; &s }; let t: &i32 = r; *t };"
      `shouldBe` Left (show (EscapingReference (spanAt 1 51)))

  test "references that branches, elements and breaks join are coerced in each of them" $
    constantValuesOutcome "const fn pick(xs: &[i32], c: bool) -> i32 { let r = if c { &[7, 8] } else if xs[0] == 1 { &[5, 6] } else { xs }; r[1] } const A: i32 = pick(&[1], true) * 100 + pick(&[1], false) * 10 + pick(&[3, 4, 5], false); const B: i32 = { let mut m = [1, 2]; let n = [3, 4]; let s: &[i32] = &[5]; let a = [&mut m, &n, s]; a[0][1] * 100 + a[1][0] * 10 + a[2][0] }; const fn first(xs: &[i32], c: bool) -> i32 { let r = loop { if c { break xs; } break &[8, 9]; }; r[0] } const C: i32 = first(&[1], true) * 10 + first(&[1], false);"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 864), ("B", ConstInteger 235), ("C", ConstInteger 18)])

  test "the parts of a later element or break value are coerced to the first one's type" $
    constantValuesOutcome "const A: i32 = { let s: &[i32] = &[7, 8]; let c = false; let r = [s, if c { &[1] } else { &[2, 3] }]; r[0][1] * 10 + r[1][1] }; const B: i32 = { let s: &[i32] = &[7, 8]; let r = [(s, 1), (&[4, 5, 6], 2)]; r[1].0[2] * 10 + r[1].1 }; const C: i32 = { let s: &[i32] = &[7, 8]; let c = false; let r = loop { if c { break s; } break if c { &[1] } else { &[2, 3] }; }; r[1] };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 83), ("B", ConstInteger 62), ("C", ConstInteger 3)])

-- `len` measures the place that its operand names, so an operand without a value of its own,
-- such as `a[1..3]`, has a length too.
lengthTests : List TestResult
lengthTests = Test.do
  test "len of a bare slice is the number of elements that the slice covers" $
    constantValuesOutcome "const A: usize = { let a = [1, 2, 3, 4, 5]; len(a[1..3]) }; const B: usize = { let a = [1, 2, 3, 4, 5]; let s = &a[1..]; len(s[2..]) }; const C: usize = { let a = [1, 2, 3, 4, 5]; len(a[2..2]) };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 2), ("B", ConstInteger 2), ("C", ConstInteger 0)])

  test "len reaches an array or a slice through any number of references" $
    constantValuesOutcome "const A: usize = { let a = [1, 2, 3]; let r = &a; len(&r) }; const B: usize = { let a = [1, 2, 3]; let s = &a[1..]; let r = &s; len(&r) }; const R: &[u8; 4] = &[5, 6, 7, 8]; const C: usize = len(&R);"
      `shouldBe` Right (expectedConstantValues
        [ ("A", ConstInteger 3), ("B", ConstInteger 2)
        , ("R", ConstReference (ConstArray (arrayValueOfElements (map ConstInteger [5, 6, 7, 8])))), ("C", ConstInteger 4) ])

  test "len of a local that holds no value is UninitializedPlace at its name" $
    map constantValuesOutcome
      [ "const N: usize = { let a: [i32; 3]; len(a) };"
      , "const N: usize = { let a: [i32; 3]; len(&a) };"
      , "const N: usize = { let s: &[i32]; len(s) };" ]
      `shouldBe`
      [ Left (show (UninitializedPlace "a" (spanAt 1 41)))
      , Left (show (UninitializedPlace "a" (spanAt 1 42)))
      , Left (show (UninitializedPlace "s" (spanAt 1 39))) ]

  test "len evaluates its operand, once" $
    constantValuesOutcome "const A: usize = { let mut i = 0usize; let n = len({ i += 1; [7, 8] }); n * 10 + i }; const B: usize = { let a = [1, 2, 3, 4]; let mut i = 0usize; let n = len(a[{ i += 1; i }..]); n * 10 + i };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 21), ("B", ConstInteger 31)])

  test "arithmetic on the result of len overflows as usize" $
    constantValuesOutcome "const N: usize = len([1, 2, 3]) - 4;"
      `shouldBe` Left (show (ArithmeticOverflow usize (spanAt 1 18)))

-- As in Rust, an element index reads the references on its object's path when
-- the element is used, after the index is evaluated, while a range index
-- borrows its object before the range is evaluated. Each index below changes a
-- reference on its object's path; each expected value is the one rustc's
-- program gives.
referenceReadOrderTests : List TestResult
referenceReadOrderTests = Test.do
  test "an element index is evaluated before the reference to its array or slice is read" $
    constantValuesOutcome "const A: i32 = { let a = [1]; let b = [2]; let mut r = &a; r[{ r = &b; 0 }] }; const B: i32 = { let a = [1]; let b = [2]; let mut r = &a; (*r)[{ r = &b; 0 }] }; const C: i32 = { let a = [1]; let b = [2]; let mut r: &[i32] = &a; r[{ r = &b; 0 }] };"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 2), ("B", ConstInteger 2), ("C", ConstInteger 2)])

  test "an element index is evaluated before a reference further up its object's path is read" $
    constantValuesOutcome "const F: i32 = { let t1 = ([1],); let t2 = ([2],); let mut r = &t1; r.0[{ r = &t2; 0 }] }; const G: i32 = { let a = [1]; let b = [2]; let mut r = &a; let rr = &mut r; rr[{ *rr = &b; 0 }] }; const J: i32 = { let a = [[1]]; let b = [[2]]; let mut r = &a; r[0][{ r = &b; 0 }] };"
      `shouldBe` Right (expectedConstantValues [("F", ConstInteger 2), ("G", ConstInteger 2), ("J", ConstInteger 2)])

  test "a write, a compound assignment and a borrow of an indexed element reach the array the reference holds after the index" $
    constantValuesOutcome "const D: i32 = { let mut a = [1]; let mut b = [2]; let mut r = &mut a; r[{ r = &mut b; 0 }] = 3; a[0] * 10 + b[0] }; const I: i32 = { let mut a = [1]; let mut b = [2]; let mut r = &mut a; r[{ r = &mut b; 0 }] += 10; a[0] * 100 + b[0] }; const H: i32 = { let a = [1]; let b = [2]; let mut r = &a; let e = &r[{ r = &b; 0 }]; *e };"
      `shouldBe` Right (expectedConstantValues [("D", ConstInteger 13), ("I", ConstInteger 112), ("H", ConstInteger 2)])

  test "a slice's length is read after the element index is evaluated" $
    constantValuesOutcome "const E: i32 = { let a = [1]; let b = [5, 6, 7]; let mut r: &[i32] = &a; r[{ r = &b; 2 }] };"
      `shouldBe` Right (expectedConstantValues [("E", ConstInteger 7)])

  test "a range index borrows its array or slice before the range is evaluated" $
    constantValuesOutcome "const M: i32 = { let a = [1, 2]; let b = [5, 6]; let mut r = &a; let s = &r[{ r = &b; 0..1 }]; s[0] }; const N: i32 = { let a = [1, 2]; let b = [5, 6]; let mut r: &[i32] = &a; let s = &r[{ r = &b; 0..1 }]; s[0] };"
      `shouldBe` Right (expectedConstantValues [("M", ConstInteger 1), ("N", ConstInteger 1)])

  -- rustc rejects this program (E0510). The inner index has already checked
  -- its element of a, so the outer index reads that element's slice, and is
  -- checked against its length rather than against the slice that b holds.
  test "an index that changes a reference whose slice element an outer index has checked is checked against that element" $
    constantValuesOutcome "const L: i32 = { let a: [&[i32]; 1] = [&[1]]; let b: [&[i32]; 1] = [&[5, 6, 7]]; let mut r: &[&[i32]] = &a; r[0][{ r = &b; 2 }] };"
      `shouldBe` Left (show (IndexOutOfBounds 2 1 (spanAt 1 109)))

  -- rustc rejects all four programs (E0597 for B, E0381 for the others): the
  -- inner index uses the array or the reference before the outer index assigns it.
  test "an index through a place that reaches no value is an error even when an outer index assigns one" $
    ( constantValuesOutcome "const A: i32 = { let c = [[5, 6], [7, 8]]; let mut r: &[[i32; 2]; 2]; r[0][{ r = &c; 1 }] };"
    , constantValuesOutcome "const B: i32 = { let c = [[5, 6], [7, 8]]; let mut r = &c; { let b = [[1, 2], [3, 4]]; r = &b; } r[0][{ r = &c; 1 }] };"
    , constantValuesOutcome "const C: i32 = { let mut a: [[i32; 2]; 2]; a[0][{ a = [[1, 2], [3, 4]]; 1 }] };"
    , constantValuesOutcome "const D: i32 = { let mut c = [[5, 6], [7, 8]]; let mut r: &mut [[i32; 2]; 2]; r[0][{ r = &mut c; 1 }] = 9; c[0][1] };"
    ) `shouldBe`
      ( Left (show (UninitializedPlace "r" (spanAt 1 71)))
      , Left (show (EscapingReference (spanAt 1 92)))
      , Left (show (UninitializedPlace "a" (spanAt 1 44)))
      , Left (show (UninitializedPlace "r" (spanAt 1 79)))
      )

--------------------------------------------------------------------------------
-- Publishing references and functions
--------------------------------------------------------------------------------
-- A published reference holds its referent, and a published slice reference
-- the elements the slice covers, so neither names the machine's storage.
--------------------------------------------------------------------------------

publishedArrayReference : List Integer -> ConstValue
publishedArrayReference elements = ConstReference (ConstArray (arrayValueOfElements (map ConstInteger elements)))

publishedReferenceTests : List TestResult
publishedReferenceTests = Test.do
  test "a reference is published with its referent, wherever its storage came from" $
    constantValuesOutcome "const A: &i32 = &5; const B: &i32 = { let r = &6; r }; const fn same(x: &i32) -> &i32 { x } const C: &i32 = same(&7); const D: (&i32, bool) = (&8, true); const E: &i32 = &(1, [2, 3]).1[1];"
      `shouldBe` Right (expectedConstantValues
                   [ ("A", ConstReference (ConstInteger 5))
                   , ("B", ConstReference (ConstInteger 6))
                   , ("C", ConstReference (ConstInteger 7))
                   , ("D", ConstTuple (ConstReference (ConstInteger 8) ::: [ConstBool True]))
                   , ("E", ConstReference (ConstInteger 3))
                   ])

  test "a reference is published with its referent's value at the end of the evaluation" $
    constantValuesOutcome "const A: &i32 = { let r = &mut 5; *r += 1; &*r };"
      `shouldBe` Right (expectedConstantValues [("A", ConstReference (ConstInteger 6))])

  test "a mutable reference coerced to a shared one is published as a shared one" $
    constantValuesOutcome "const A: &i32 = { let r = &mut 5; *r += 1; r };"
      `shouldBe` Right (expectedConstantValues [("A", ConstReference (ConstInteger 6))])

  test "a slice reference is published with the elements it covers" $
    constantValuesOutcome "const A: [i32; 4] = [1, 2, 3, 4]; const S: &[i32] = &A[1..3]; const T: &[i32] = &[5, 6, 7][1..]; const U: &[i32] = &[8, 9]; const E: &[i32] = &A[4..]; const F: &[i32] = &(1, [5, 6, 7]).1[1..];"
      `shouldBe` Right (expectedConstantValues
                   [ ("A", ConstArray (arrayValueOfElements [ConstInteger 1, ConstInteger 2, ConstInteger 3, ConstInteger 4]))
                   , ("S", publishedArrayReference [2, 3])
                   , ("T", publishedArrayReference [6, 7])
                   , ("U", publishedArrayReference [8, 9])
                   , ("E", publishedArrayReference [])
                   , ("F", publishedArrayReference [6, 7])
                   ])

  test "borrowed arrays and tuples of slices of different lengths are published and read" $
    constantValuesOutcome "const S: &[&[i32]] = &[&[1, 2], &[3]]; const A: i32 = S[0][1] * 10 + S[1][0]; const T: &(&[i32], i32) = &(&[4, 5], 6); const B: i32 = T.0[1] * 10 + T.1;"
      `shouldBe` Right (expectedConstantValues
                   [ ("S", ConstReference (ConstArray (arrayValueOfElements [publishedArrayReference [1, 2], publishedArrayReference [3]])))
                   , ("A", ConstInteger 23)
                   , ("T", ConstReference (ConstTuple (publishedArrayReference [4, 5] ::: [ConstInteger 6])))
                   , ("B", ConstInteger 56)
                   ])

  test "a slice of an array of the largest usize length is published without visiting every index" $
    constantValuesOutcome "const S: &[u8] = &[7; 18446744073709551615][1..];"
      `shouldBe` Right (expectedConstantValues [("S", ConstReference (ConstArray (repeatedArrayValue 18446744073709551614 (ConstInteger 7))))])

  test "a constant's reference is read, compared and borrowed through like any other" $
    constantValuesOutcome "const R: &i32 = &5; const RR: & &i32 = &R; const A: i32 = **RR * 10 + R; const T: (&i32, i32) = (&1, 2); const B: i32 = { let mut t = T; t.1 = 6; t.0 = &4; *t.0 * 100 + t.1 * 10 + *T.0 }; const C: &i32 = &*R;"
      `shouldBe` Right (expectedConstantValues
                   [ ("R", ConstReference (ConstInteger 5))
                   , ("RR", ConstReference (ConstReference (ConstInteger 5)))
                   , ("A", ConstInteger 55)
                   , ("T", ConstTuple (ConstReference (ConstInteger 1) ::: [ConstInteger 2]))
                   , ("B", ConstInteger 461)
                   , ("C", ConstReference (ConstInteger 5))
                   ])

  test "a constant's slice reference is indexed, sliced and passed to a callee" $
    constantValuesOutcome "const S: &[i32] = &[1, 2, 3, 4][1..]; const A: i32 = S[0] * 10 + S[1..][1]; const T: &[i32] = &S[1..]; const fn last(xs: &[i32]) -> i32 { xs[2] } const B: i32 = last(S);"
      `shouldBe` Right (expectedConstantValues
                   [ ("S", publishedArrayReference [2, 3, 4])
                   , ("A", ConstInteger 24)
                   , ("T", publishedArrayReference [3, 4])
                   , ("B", ConstInteger 4)
                   ])

  test "a constant's array reference is copied through, and coerced to a slice reference" $
    constantValuesOutcome "const P: &[i32; 3] = &[1, 2, 3]; const A: i32 = { let mut a = *P; a[0] = 9; a[0] * 10 + P[0] }; const S: &[i32] = P; const B: i32 = S[2];"
      `shouldBe` Right (expectedConstantValues
                   [("P", publishedArrayReference [1, 2, 3]), ("A", ConstInteger 91), ("S", publishedArrayReference [1, 2, 3]), ("B", ConstInteger 3)])

  test "an element index past a constant slice's end is IndexOutOfBounds for the slice's length" $
    constantValuesOutcome "const S: &[i32] = &[1, 2, 3][1..]; const N: i32 = S[2];"
      `shouldBe` Left (show (IndexOutOfBounds 2 2 (spanAt 1 51)))

  test "a range end past a constant slice's end is IndexOutOfBounds for the slice's length" $
    constantValuesOutcome "const S: &[i32] = &[1, 2, 3][1..]; const N: &[i32] = &S[..3];"
      `shouldBe` Left (show (IndexOutOfBounds 3 2 (spanAt 1 55)))

  test "a mutable reference to an array or a slice in a constant's value is NotAConstantExpression at its borrow" $
    ( constantValuesOutcome "const R: &mut [i32; 1] = &mut [5];"
    , constantValuesOutcome "const S: &mut [i32] = &mut [1, 2];"
    ) `shouldBe` (Left (show (NotAConstantExpression (spanAt 1 26))), Left (show (NotAConstantExpression (spanAt 1 23))))

  test "a mutable reference nested in a constant's value is NotAConstantExpression at its borrow" $
    constantValuesOutcome "const R: (i32, & &mut i32) = (1, & &mut 5);"
      `shouldBe` Left (show (NotAConstantExpression (spanAt 1 36)))

  test "a mutable reference made through another one is NotAConstantExpression at its own borrow" $
    ( constantValuesOutcome "const R: &mut i32 = { let r = &mut 1; &mut *r };"
    , constantValuesOutcome "const R: &mut i32 = { let r = &mut (1, 2); &mut r.1 };"
    ) `shouldBe` (Left (show (NotAConstantExpression (spanAt 1 39))), Left (show (NotAConstantExpression (spanAt 1 44))))

  test "a constant holding a reference to a finished block's local is EscapingReference at the borrow" $
    constantValuesOutcome "const T: (i32, &i32) = { let x = 5; (1, &x) };"
      `shouldBe` Left (show (EscapingReference (spanAt 1 41)))

  -- A function's symbol number depends on how many symbols come before it, so
  -- the constants are compared with each other.
  test "a function value is published as the function it names" $
    let functionsNamed = constantValuesOutcome "classical fn inc(x: u32) -> u32 { x + 1 } classical fn dec(x: u32) -> u32 { x - 1 } const INC: classical fn(x: u32) -> u32 = inc; const DEC: classical fn(x: u32) -> u32 = dec; const LOCAL: classical fn(x: u32) -> u32 = { let mut f = INC; f = dec; f }; const REFERRED: classical fn(x: u32) -> u32 = *&inc;"
    in case functionsNamed of
         Right [("INC", inc), ("DEC", dec), ("LOCAL", local), ("REFERRED", referred)] => (inc == dec, local == dec, referred == inc)
         _ => (True, False, False)
      `shouldBe` (False, True, True)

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
  let checkerState =
        MkTypeCheckerState
          {typeTables = emptyTypeTables}
          {inferenceState = emptyInferenceState}
          {topLevelItems = empty}
          {checkedBodies = empty}
          {constExprs = empty}
          {evaluatedConstants = empty}
          {turnsDenominators = []}
  in case evaluateConstantExpression checkerState expression of
       Left (Failed typeError) => Left (show typeError)
       Left (Blocked (MkSymbolId symbolNumber)) => Left ("blocked on symbol " ++ show symbolNumber)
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

-- Entering the block is one step, and each `();` takes two, one to request the
-- value of `()` and one to answer. The block's value takes three more: to release
-- the block's storage, to answer the request that entered it, and to finish. A
-- final `{ }` takes five: one to request its value, one to enter it, and three to
-- hand its value on. Publishing the unit value takes one. So 499995 statements and
-- a final `{ }` take 1 + 2 * 499995 + 5 + 3 + 1 = 1000000 steps, the whole budget;
-- 499998 statements alone take 1 + 2 * 499998 + 3 = 1000000 and leave no step for
-- publishing; and 499996 statements and a final `{ }` take one step too many before
-- the evaluation finishes.
stepBudgetTests : List TestResult
stepBudgetTests = Test.do
  test "an evaluation and its publishing that take the whole step budget finish" $
    handBuiltExpressionOutcome (blockOfUnitStatements 499995 (Just (blockOfUnitStatements 0 Nothing)))
      `shouldBe` Right (MkTestConstValue ConstUnit)

  test "publishing past the budget is ConstEvaluationLimitExceeded at the evaluated expression" $
    handBuiltExpressionOutcome (blockOfUnitStatements 499998 Nothing)
      `shouldBe` Left (show (ConstEvaluationLimitExceeded (spanAt 1 15)))

  test "one step past the budget in the machine is ConstEvaluationLimitExceeded at the evaluated expression" $
    handBuiltExpressionOutcome (blockOfUnitStatements 499996 (Just (blockOfUnitStatements 0 Nothing)))
      `shouldBe` Left (show (ConstEvaluationLimitExceeded (spanAt 1 15)))

  test "publishing takes a step for each copy of an element that arrays share, so 30 doublings run out of budget" $
    constantValuesOutcome "const A: \{doubledArrayType 30} =\n{ let x0 = [1u8, 2u8];\{doublingLets 30} x30 };"
      `shouldBe` Left (show (ConstEvaluationLimitExceeded (spanAt 2 1)))

  test "publishing an empty repeat takes no step for its element, however large" $
    constantValuesOutcome "const A: [\{doubledArrayType 30}; 0] = { let x0 = [1u8, 2u8];\{doublingLets 30} [x30; 0] };"
      `shouldBe` Right (expectedConstantValues [("A", ConstArray (arrayValueOfElements []))])

  -- A, 17 doublings, holds 2^19 - 1 = 524287 values, so publishing it twice
  -- takes more steps than the budget has.
  test "publishing a value that holds a constant twice takes the constant's steps twice" $
    constantValuesOutcome "const A: \{doubledArrayType 17} = { let x0 = [1u8, 2u8];\{doublingLets 17} x17 }; const B: [\{doubledArrayType 17}; 2] =\n[A, A];"
      `shouldBe` Left (show (ConstEvaluationLimitExceeded (spanAt 2 1)))

  -- The same constant, held twice through references: by B, which borrows it
  -- twice, and by D, which copies a published tuple that refers to it.
  test "publishing a reference takes the steps of its referent, even when the referent is already published" $
    ( constantValuesOutcome "const A: \{doubledArrayType 17} = { let x0 = [1u8, 2u8];\{doublingLets 17} x17 }; const B: [&\{doubledArrayType 17}; 2] =\n[&A, &A];"
    , constantValuesOutcome "const C: (&\{doubledArrayType 17}, u8) = (&{ let x0 = [1u8, 2u8];\{doublingLets 17} x17 }, 0); const D: [(&\{doubledArrayType 17}, u8); 2] =\n[C, C];"
    ) `shouldBe` (Left (show (ConstEvaluationLimitExceeded (spanAt 2 1))), Left (show (ConstEvaluationLimitExceeded (spanAt 2 1))))

  test "unbounded recursion exhausts the budget at the top-level call" $
    constantValuesOutcome "const fn recurse(n: u32) -> u32 { recurse(n) } const A: u32 =\nrecurse(1);"
      `shouldBe` Left (show (ConstEvaluationLimitExceeded (spanAt 2 1)))

  test "each top-level initializer gets its own step budget" $
    constantValuesOutcome "const fn spin(n: u32) -> u32 { let mut i = 0; while i < n { i += 1; } i } const A: u32 = spin(60000); const B: u32 = spin(60000);"
      `shouldBe` Right (expectedConstantValues [("A", ConstInteger 60000), ("B", ConstInteger 60000)])

  test "the same two calls inside one outer call share its budget" $
    constantValuesOutcome "const fn spin(n: u32) -> u32 { let mut i = 0; while i < n { i += 1; } i } const fn twice() -> u32 { spin(60000) + spin(60000) } const A: u32 =\ntwice();"
      `shouldBe` Left (show (ConstEvaluationLimitExceeded (spanAt 2 1)))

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
    , angleTests
    , constantMathTests
    , mutableLocalTests
    , controlFlowTests
    , aggregateTests
    , constantDependencyTests
    , constFunctionTests
    , referenceTests
    , sliceAndRangeTests
    , lengthTests
    , referenceReadOrderTests
    , publishedReferenceTests
    , stepBudgetTests
    ]
