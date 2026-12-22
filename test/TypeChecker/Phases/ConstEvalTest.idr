module TypeChecker.Phases.ConstEvalTest

import TestFramework

import Compiler.Frontend.TypeChecker.Data
import TypeChecker.Helper

%default total

--------------------------------------------------------------------------------
-- Constant evaluation
--------------------------------------------------------------------------------
-- ConstEval interprets checked constant initializers, array lengths, repeat
-- counts and qalloc counts, including calls to const fns, after the shared
-- ConstRules have checked const eligibility. A computed value is
-- observed through a length: `let a: [i32; N] = [0; 4];` type-checks exactly
-- when N evaluates to 4. An evaluation error points at the operation that
-- fails; an eligibility error at the offending call, loop or operation; the
-- step limit at the expression whose evaluation exhausted it.
--------------------------------------------------------------------------------

-- Constant values
constantValueTests : List TestResult
constantValueTests = Test.do
  test "a constant's value is its initializer's value" $
    signaturesAndBodiesOutcome "const N: u32 = 2 + 2; fn f() { let a: [i32; N as usize] = [0; 4]; }" `shouldBe` accepted

  test "a length mismatch shows the evaluated length" $
    signaturesAndBodiesOutcome "const N: u32 = 2 + 2; fn f() { let a: [i32; N as usize] = [0; 5]; }"
      `shouldBe` rejectedWith (TypeMismatch (array i32 4) (array i32 5) (spanAt 1 59))

  test "a constant may use a constant declared later" $
    signaturesAndBodiesOutcome "const A: u32 = B * 2; const B: u32 = 3; fn f() { let a: [i32; A as usize] = [0; 6]; }"
      `shouldBe` accepted

  test "a const fn call is evaluated" $
    signaturesAndBodiesOutcome "const fn square(x: u32) -> u32 { x * x } const N: u32 = square(3); fn f() { let a: [i32; N as usize] = [0; 9]; }"
      `shouldBe` accepted

  test "nested const fn calls are evaluated" $
    signaturesAndBodiesOutcome "const fn double(x: u32) -> u32 { x * 2 } const fn quad(x: u32) -> u32 { double(double(x)) } fn f() { let a: [i32; quad(2) as usize] = [0; 8]; }"
      `shouldBe` accepted

  test "a recursive const fn is evaluated" $
    signaturesAndBodiesOutcome "const fn fact(n: u32) -> u32 { if n == 0 { 1 } else { n * fact(n - 1) } } fn f() { let a: [i32; fact(3) as usize] = [0; 6]; }"
      `shouldBe` accepted

  test "a const fn can also be called at runtime" $
    signaturesAndBodiesOutcome "const fn square(x: i32) -> i32 { x * x } fn f(y: i32) -> i32 { square(y) }"
      `shouldBe` accepted

  test "tuples, arrays and indexing are evaluated" $
    signaturesAndBodiesOutcome "const T: (u32, u32) = (2, 3); const A: [u32; 3] = [4, 5, 6]; fn f() { let a: [i32; (T.1 + A[2]) as usize] = [0; 9]; }"
      `shouldBe` accepted

  test "a repeat expression is evaluated" $
    signaturesAndBodiesOutcome "const A: [u32; 3] = [2; 3]; fn f() { let a: [i32; (A[0] + A[2]) as usize] = [0; 4]; }"
      `shouldBe` accepted

  test "a slice of a constant array can be passed to a const fn" $
    signaturesAndBodiesOutcome "const fn second(xs: &[u32]) -> u32 { xs[1] } const A: [u32; 3] = [4, 5, 6]; fn f() { let a: [i32; second(&A) as usize] = [0; 5]; }"
      `shouldBe` accepted

  -- Waits for step 11 (qalloc and discard).
  -- test "a qalloc count is evaluated" $
  --   signaturesAndBodiesOutcome "const N: u32 = 1 + 1; fn f() { let qs: [qbit; 2] = qalloc(N as usize); discard(qs); }"
  --     `shouldBe` accepted

-- Statements and control flow in constants
constantControlFlowTests : List TestResult
constantControlFlowTests = Test.do
  test "blocks and lets are evaluated" $
    signaturesAndBodiesOutcome "const N: u32 = { let a = 2; let b = 3; a * b }; fn f() { let a: [i32; N as usize] = [0; 6]; }"
      `shouldBe` accepted

  test "mutable locals, assignment and compound assignment are evaluated" $
    signaturesAndBodiesOutcome "const fn f() -> u32 { let mut x = 1; x = x + 2; x *= 3; x } fn g() { let a: [i32; f() as usize] = [0; 9]; }"
      `shouldBe` accepted

  test "if takes the executed branch" $
    signaturesAndBodiesOutcome "const N: u32 = if 3 > 2 { 5 } else { 7 }; fn f() { let a: [i32; N as usize] = [0; 5]; }"
      `shouldBe` accepted

  test "while loops are evaluated" $
    signaturesAndBodiesOutcome "const fn sum_to(n: u32) -> u32 { let mut s = 0; let mut i = 0; while i < n { i += 1; s += i; } s } fn f() { let a: [i32; sum_to(4) as usize] = [0; 10]; }"
      `shouldBe` accepted

  test "a loop's break value is evaluated" $
    signaturesAndBodiesOutcome "const N: u32 = { let mut k = 0; loop { k += 1; if k == 3 { break k * 2; } } }; fn f() { let a: [i32; N as usize] = [0; 6]; }"
      `shouldBe` accepted

  test "continue skips the rest of a loop body" $
    signaturesAndBodiesOutcome "const fn odd_sum(n: u32) -> u32 { let mut s = 0; let mut i = 0; while i < n { i += 1; if i % 2 == 0 { continue; } s += i; } s } fn f() { let a: [i32; odd_sum(5) as usize] = [0; 9]; }"
      `shouldBe` accepted

  test "an early return leaves a const fn" $
    signaturesAndBodiesOutcome "const fn early(n: u32) -> u32 { if n > 2 { return 7; } n } fn f() { let a: [i32; early(5) as usize] = [0; 7]; }"
      `shouldBe` accepted

  test "a mutable borrow in a const fn writes the borrowed local" $
    signaturesAndBodiesOutcome "const fn f() -> u32 { let mut a = [1, 2, 3]; let r = &mut a; r[0] = 10; a[0] } fn g() { let x: [i32; f() as usize] = [0; 10]; }"
      `shouldBe` accepted

  test "a compound assignment evaluates its target once" $
    signaturesAndBodiesOutcome "const fn bump(c: &mut [usize; 1]) -> usize { c[0] += 1; c[0] - 1 } const fn count() -> usize { let mut a = [0, 0, 0]; let mut c = [0]; a[bump(&mut c)] += 5; c[0] } fn f() { let x: [i32; count()] = [0; 1]; }"
      `shouldBe` accepted

  test "a length may be a block with a loop" $
    signaturesAndBodiesOutcome "fn f() { let a: [i32; { let mut k = 0; while k < 3 { k += 1; } k }] = [0; 3]; }"
      `shouldBe` accepted

  test "a loop inside a length may break out of itself" $
    signaturesAndBodiesOutcome "fn f() { let a: [i32; 3] = [0; { let mut k = 0; loop { k += 1; if k == 3 { break; } } k }]; }"
      `shouldBe` accepted

-- Interpreter storage, frames and exported constants (spec §9 slices, §34
-- tuple projection, §46 const functions and §51 references).
constantStorageTests : List TestResult
constantStorageTests = Test.do
  test "each const function call gets fresh parameter and local storage" $
    signaturesAndBodiesOutcome "const fn bump(n: u32) -> u32 { let mut x = n; x += 1; x } const N: u32 = bump(1) + bump(4); fn f() { let a: [i32; N as usize] = [0; 7]; }"
      `shouldBe` accepted

  test "a const callee mutates its caller's array through a mutable reference" $
    signaturesAndBodiesOutcome "const fn bump(xs: &mut [u32; 1]) { xs[0] += 1; } const fn count() -> u32 { let mut a = [1]; bump(&mut a); bump(&mut a); a[0] } fn f() { let a: [i32; count() as usize] = [0; 3]; }"
      `shouldBe` accepted

  -- Waits for step 11 (len).
  -- test "constant slicing uses a range value stored in a local" $
  --   signaturesAndBodiesOutcome "const fn select() -> usize { let a = [1, 4, 8, 16]; let range = 1usize..3usize; let s = &a[range]; s[0] + len(s) } fn f() { let a: [i32; select()] = [0; 6]; }"
  --     `shouldBe` accepted

  -- Waits for step 11 (len).
  -- test "an exported constant slice retains its storage and extent" $
  --   signaturesAndBodiesOutcome "const A: [usize; 3] = [2, 3, 4]; const S: &[usize] = &A[1..]; const N: usize = S[0] + len(S); fn f() { let a: [i32; N] = [0; 5]; }"
  --     `shouldBe` accepted

  test "a reference nested in an exported constant tuple remains usable" $
    signaturesAndBodiesOutcome "const A: [u32; 3] = [2, 3, 4]; const T: (&[u32], usize) = (&A, 1); const N: u32 = T.0[T.1]; fn f() { let a: [i32; N as usize] = [0; 3]; }"
      `shouldBe` accepted

  -- Waits for step 11 (len).
  -- test "a const function can return a slice borrowed from its argument" $
  --   signaturesAndBodiesOutcome "const fn tail(xs: &[usize]) -> &[usize] { &xs[1..] } const A: [usize; 3] = [2, 3, 4]; const S: &[usize] = tail(&A); fn f() { let a: [i32; S[0] + len(S)] = [0; 5]; }"
  --     `shouldBe` accepted

  test "a constant can publish a function identity for a runtime call" $
    signaturesAndBodiesOutcome "classical fn inc(x: u32) -> u32 { x + 1 } const F: classical fn(x: u32) -> u32 = inc; fn f(x: u32) -> u32 { F(x) }"
      `shouldBe` accepted

  test "a constant cannot hold a mutable reference" $
    signaturesAndBodiesOutcome "const R: &mut [i32; 1] = &mut [5];"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 26))

  test "a constant reference to a literal is promoted" $
    signaturesAndBodiesOutcome "const R: &i32 = &5; fn f() -> i32 { R + 1 }" `shouldBe` accepted

  test "mutating a copied array does not change the original constant value" $
    signaturesAndBodiesOutcome "const fn count() -> u32 { let a = [1u32]; let mut b = a; b[0] = 7; a[0] } fn f() { let a: [i32; count() as usize] = [0; 1]; }"
      `shouldBe` accepted

  test "copying a tuple also copies its nested array storage" $
    signaturesAndBodiesOutcome "const fn count() -> u32 { let a = ([1u32, 2], 3u32); let mut b = a; b.0[0] = 7; b.1 = 9; a.0[0] + a.1 } fn f() { let a: [i32; count() as usize] = [0; 4]; }"
      `shouldBe` accepted

  test "a const function's by-value array parameter has independent storage" $
    signaturesAndBodiesOutcome "const fn replace(mut a: [u32; 1]) -> u32 { a[0] = 7; a[0] } const fn count() -> u32 { let a = [1u32]; let changed = replace(a); changed + a[0] } fn f() { let a: [i32; count() as usize] = [0; 8]; }"
      `shouldBe` accepted

  test "copying an exported array into a mutable local preserves the constant" $
    signaturesAndBodiesOutcome "const A: [u32; 1] = [2]; const fn count() -> u32 { let mut a = A; a[0] = 9; A[0] } fn f() { let a: [i32; count() as usize] = [0; 2]; }"
      `shouldBe` accepted

-- Sequencing is observable through mutations.
-- The Rust convention evaluates ordinary operands left-to-right, but an
-- assignment's value before its target; primitive compound assignments do too.
constantEvaluationOrderTests : List TestResult
constantEvaluationOrderTests = Test.do
  test "const call arguments are evaluated left-to-right" $
    signaturesAndBodiesOutcome "const fn bump(c: &mut [u32; 1]) -> u32 { c[0] += 1; c[0] } const fn pair(a: u32, b: u32) -> u32 { a * 10 + b } const fn count() -> u32 { let mut c = [0]; pair(bump(&mut c), bump(&mut c)) } fn f() { let a: [i32; count() as usize] = [0; 12]; }"
      `shouldBe` accepted

  test "const binary operands are evaluated left-to-right" $
    signaturesAndBodiesOutcome "const fn bump(c: &mut [u32; 1]) -> u32 { c[0] += 1; c[0] } const fn count() -> u32 { let mut c = [0]; bump(&mut c) * 10 + bump(&mut c) } fn f() { let a: [i32; count() as usize] = [0; 12]; }"
      `shouldBe` accepted

  test "assignment evaluates its value before its indexed target" $
    signaturesAndBodiesOutcome "const fn count() -> u32 { let mut a = [0u32, 0]; let mut i = 0; a[i] = { i = 1; 7 }; a[0] * 10 + a[1] } fn f() { let a: [i32; count() as usize] = [0; 7]; }"
      `shouldBe` accepted

  test "primitive compound assignment evaluates its value before its target" $
    signaturesAndBodiesOutcome "const fn count() -> u32 { let mut a = [0u32, 0]; let mut i = 0; a[i] += { i = 1; 7 }; a[0] * 10 + a[1] } fn f() { let a: [i32; count() as usize] = [0; 7]; }"
      `shouldBe` accepted

-- Integer arithmetic follows each operation's checked type
constantArithmeticTests : List TestResult
constantArithmeticTests = Test.do
  test "integer division truncates toward zero" $
    signaturesAndBodiesOutcome "const N: u32 = (-7 / 2 + 5) as u32; fn f() { let a: [i32; N as usize] = [0; 2]; }"
      `shouldBe` accepted

  test "a remainder takes the dividend's sign" $
    signaturesAndBodiesOutcome "const N: u32 = (-7 % 3 + 5) as u32; fn f() { let a: [i32; N as usize] = [0; 4]; }"
      `shouldBe` accepted

  test "division follows its operands' checked type" $
    signaturesAndBodiesOutcome "const N: u32 = (7.0 / 2.0) as u32 + (7 / 2) as u32; fn f() { let a: [i32; N as usize] = [0; 6]; }"
      `shouldBe` accepted

  test "an unsigned overflow is rejected" $
    signaturesAndBodiesOutcome "const X: u8 = 255 + 1;"
      `shouldBe` rejectedWith (ArithmeticOverflow u8 (spanAt 1 15))

  test "a signed overflow is rejected" $
    signaturesAndBodiesOutcome "const X: i32 = 2147483647 + 1;"
      `shouldBe` rejectedWith (ArithmeticOverflow i32 (spanAt 1 16))

  test "an unsigned subtraction below zero is rejected" $
    signaturesAndBodiesOutcome "const X: u32 = 1 - 2;"
      `shouldBe` rejectedWith (ArithmeticOverflow u32 (spanAt 1 16))

  test "a multiplication overflow is rejected" $
    signaturesAndBodiesOutcome "const X: i16 = 300 * 300;"
      `shouldBe` rejectedWith (ArithmeticOverflow i16 (spanAt 1 16))

  test "the signed minimum divided by -1 overflows" $
    signaturesAndBodiesOutcome "const X: i32 = -2147483648 / -1;"
      `shouldBe` rejectedWith (ArithmeticOverflow i32 (spanAt 1 16))

  test "the signed minimum remainder by -1 overflows" $
    signaturesAndBodiesOutcome "const X: i32 = -2147483648 % -1;"
      `shouldBe` rejectedWith (ArithmeticOverflow i32 (spanAt 1 16))

  test "division by zero is rejected" $
    signaturesAndBodiesOutcome "const X: i32 = 1 / 0;"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 16))

  test "a remainder by zero is rejected" $
    signaturesAndBodiesOutcome "const X: i32 = 1 % 0;"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 16))

  test "a left shift drops bits beyond the operand's width" $
    signaturesAndBodiesOutcome "const N: u32 = (255u8 << 1) as u32; fn f() { let a: [i32; N as usize] = [0; 254]; }"
      `shouldBe` accepted

  test "a shift by the operand's width overflows" $
    signaturesAndBodiesOutcome "const X: u8 = 1u8 << 8;"
      `shouldBe` rejectedWith (ArithmeticOverflow u8 (spanAt 1 15))

  test "a negative shift amount is rejected" $
    signaturesAndBodiesOutcome "const X: u32 = 1u32 << -1;"
      `shouldBe` rejectedWith (ArithmeticOverflow u32 (spanAt 1 16))

  test "a signed right shift is arithmetic" $
    signaturesAndBodiesOutcome "const N: u32 = ((-8 >> 1) + 10) as u32; fn f() { let a: [i32; N as usize] = [0; 6]; }"
      `shouldBe` accepted

  test "bitwise operations use fixed-width bit patterns" $
    signaturesAndBodiesOutcome "const N: u32 = (0b1100 & 0b1010) | (0b0001 ^ 0b0011); fn f() { let a: [i32; N as usize] = [0; 10]; }"
      `shouldBe` accepted

  test "a negated literal is one signed number" $
    signaturesAndBodiesOutcome "const X: i8 = -128;" `shouldBe` accepted

  test "&& does not evaluate its right side when the left is false" $
    signaturesAndBodiesOutcome "const B: bool = false && 1 / 0 == 0;" `shouldBe` accepted

  test "|| does not evaluate its right side when the left is true" $
    signaturesAndBodiesOutcome "const B: bool = true || 1 / 0 == 0;" `shouldBe` accepted

  test "an error on a branch that is not executed is not raised" $
    signaturesAndBodiesOutcome "const X: i32 = if true { 1 } else { 1 / 0 };" `shouldBe` accepted

  test "f32 arithmetic rounds at each checked operation" $
    signaturesAndBodiesOutcome "const X: f32 = 16777216.0 + 1.0; const N: u32 = (X - 16777216.0) as u32 + 1; fn f() { let a: [i32; N as usize] = [0; 1]; }"
      `shouldBe` accepted

  test "constant conditions apply bit-to-bool coercion" $
    signaturesAndBodiesOutcome "const B: bit = 1; const N: u32 = if (B) { 3 } else { 4 }; fn f() { let a: [i32; N as usize] = [0; 3]; }"
      `shouldBe` accepted

  test "bit operators in a constant stay 0 or 1" $
    signaturesAndBodiesOutcome "const B: bit = 1; const C: bit = B ^ 1; const D: bit = C | B; const N: u32 = C as u32 + D as u32 * 2; fn f() { let a: [i32; N as usize] = [0; 2]; }"
      `shouldBe` accepted

-- Casts in constants
constantCastTests : List TestResult
constantCastTests = Test.do
  test "an integer narrowing cast truncates" $
    signaturesAndBodiesOutcome "const N: u32 = 300i32 as u8 as u32; fn f() { let a: [i32; N as usize] = [0; 44]; }"
      `shouldBe` accepted

  test "a negative integer cast to unsigned wraps" $
    signaturesAndBodiesOutcome "const N: u32 = (-1i32 as u8) as u32; fn f() { let a: [i32; N as usize] = [0; 255]; }"
      `shouldBe` accepted

  test "a float-to-integer cast truncates toward zero" $
    signaturesAndBodiesOutcome "const N: u32 = 3.9 as u32 + (-3.9 as i32 + 5) as u32; fn f() { let a: [i32; N as usize] = [0; 5]; }"
      `shouldBe` accepted

  test "a float-to-integer cast saturates" $
    signaturesAndBodiesOutcome "const N: u32 = (1.0e10 as u8) as u32; fn f() { let a: [i32; N as usize] = [0; 255]; }"
      `shouldBe` accepted

  test "NaN casts to zero" $
    signaturesAndBodiesOutcome "const N: u32 = (0.0 / 0.0) as u32 + 1; fn f() { let a: [i32; N as usize] = [0; 1]; }"
      `shouldBe` accepted

  test "bool casts to 0 or 1" $
    signaturesAndBodiesOutcome "const N: u32 = true as u32 + true as u32 + false as u32; fn f() { let a: [i32; N as usize] = [0; 2]; }"
      `shouldBe` accepted

  test "bit casts to an integer" $
    signaturesAndBodiesOutcome "const B: bit = 1; const N: u32 = B as u32 + 1; fn f() { let a: [i32; N as usize] = [0; 2]; }"
      `shouldBe` accepted

  -- The bounds in the next three tests are angle literals, so a wrong reduction
  -- can change them in the same way as the value. It cannot change 0.0, so the
  -- comparison with 0.0 detects it.
  test "an angle cast reduces radians above two pi modulo two full turns" $
    signaturesAndBodiesOutcome "const A: angle64 = 7.0 as angle64; const N: u32 = if A < 0.0 && A > -5.57 && A < -5.56 { 1 } else { 2 }; fn f() { let a: [i32; N as usize] = [0; 1]; }"
      `shouldBe` accepted

  test "an angle cast keeps negative radians between minus two pi and zero" $
    signaturesAndBodiesOutcome "const A: angle64 = -1.0 as angle64; const N: u32 = if A < 0.0 && A > -1.01 && A < -0.99 { 1 } else { 2 }; fn f() { let a: [i32; N as usize] = [0; 1]; }"
      `shouldBe` accepted

  test "an angle literal above two pi is reduced modulo two full turns" $
    signaturesAndBodiesOutcome "const A: angle64 = 7.0; const N: u32 = if A < 0.0 && A > -5.57 && A < -5.56 { 1 } else { 2 }; fn f() { let a: [i32; N as usize] = [0; 1]; }"
      `shouldBe` accepted

-- Observe each prelude result, not only that the call is const-eligible
-- (spec §3, §14).
constantMathValueTests : List TestResult
constantMathValueTests = Test.do
  test "integer abs computes negative, positive and zero magnitudes" $
    signaturesAndBodiesOutcome "const N: u32 = if abs(-7i16) == 7i16 && abs(7i16) == 7i16 && abs(0i16) == 0i16 { 1 } else { 0 }; fn f() { let a: [i32; N as usize] = [0; 1]; }"
      `shouldBe` accepted

  test "floating abs preserves the fractional magnitude" $
    signaturesAndBodiesOutcome "const N: u32 = if abs(-1.75) == 1.75 && abs(0.25) == 0.25 && abs(0.0) == 0.0 { 1 } else { 0 }; fn f() { let a: [i32; N as usize] = [0; 1]; }"
      `shouldBe` accepted

  test "floor rounds negative and positive fractions down and preserves integers" $
    signaturesAndBodiesOutcome "const N: u32 = if floor(1.75) == 1.0 && floor(-1.25) == -2.0 && floor(2.0) == 2.0 { 1 } else { 0 }; fn f() { let a: [i32; N as usize] = [0; 1]; }"
      `shouldBe` accepted

  test "ceil rounds negative and positive fractions up and preserves integers" $
    signaturesAndBodiesOutcome "const N: u32 = if ceil(1.25) == 2.0 && ceil(-1.75) == -1.0 && ceil(2.0) == 2.0 { 1 } else { 0 }; fn f() { let a: [i32; N as usize] = [0; 1]; }"
      `shouldBe` accepted

  test "round selects the nearest integer on both sides of a half" $
    signaturesAndBodiesOutcome "const N: u32 = if round(1.25) == 1.0 && round(1.75) == 2.0 && round(-1.25) == -1.0 && round(-1.75) == -2.0 { 1 } else { 0 }; fn f() { let a: [i32; N as usize] = [0; 1]; }"
      `shouldBe` accepted

  test "round resolves positive and negative halfway ties away from zero" $
    signaturesAndBodiesOutcome "const N: u32 = if round(2.5) == 3.0 && round(-2.5) == -3.0 && round(0.5) == 1.0 && round(-0.5) == -1.0 { 1 } else { 0 }; fn f() { let a: [i32; N as usize] = [0; 1]; }"
      `shouldBe` accepted

  test "turns converts a quarter turn to radians" $
    signaturesAndBodiesOutcome "const A: angle64 = turns(1, 4); const N: u32 = if A > 1.57 && A < 1.58 { 1 } else { 0 }; fn f() { let a: [i32; N as usize] = [0; 1]; }"
      `shouldBe` accepted

  -- A and B are compared with 0.0 for the same reason as in constantCastTests.
  test "turns reduces modulo two full turns into [-2π, 2π)" $
    signaturesAndBodiesOutcome "const A: angle64 = turns(-1, 4); const B: angle64 = turns(5, 4); const N: u32 = if A < 0.0 && A > -1.58 && A < -1.57 && B < 0.0 && B > -4.72 && B < -4.71 { 1 } else { 0 }; fn f() { let a: [i32; N as usize] = [0; 1]; }"
      `shouldBe` accepted

  test "min and max select the smaller and larger operand" $
    signaturesAndBodiesOutcome "const N: u32 = if min(-2i32, 1i32) == -2i32 && max(-1.5, 2.0) == 2.0 { min(3u32, 5u32) + max(3u32, 5u32) } else { 0 }; fn f() { let a: [i32; N as usize] = [0; 8]; }"
      `shouldBe` accepted

-- Static const eligibility
constEligibilityTests : List TestResult
constEligibilityTests = Test.do
  test "a non-const function cannot be called in a constant" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 3 } const N: u32 = g();"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 36))

  test "a non-const call in a branch that is not executed is still rejected" $
    signaturesAndBodiesOutcome "fn g() -> i32 { 1 } const X: i32 = if false { g() } else { 1 };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 47))

  test "a non-const call behind short-circuiting is still rejected" $
    signaturesAndBodiesOutcome "fn g() -> bool { true } const B: bool = false && g();"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 50))

  test "a for loop is not allowed in a const fn that is never called" $
    signaturesAndBodiesOutcome "const fn f() -> u32 { let mut s = 0; for i in 0..3 { s += i; } s }"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 38))

  test "a call through a function value is not const" $
    signaturesAndBodiesOutcome "const fn run(g: classical fn(x: u32) -> u32) -> u32 { g(2) }"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 55))

  -- Waits for step 11 (qalloc).
  -- test "a quantum operation is not allowed in a constant" $
  --   signaturesAndBodiesOutcome "const N: u32 = { let q = qalloc(); 1 };"
  --     `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 26))

  -- Waits for step 11 (qalloc and discard).
  -- test "a quantum operation is not allowed in a const fn" $
  --   signaturesAndBodiesOutcome "const fn f() -> u32 { let q = qalloc(); discard(q); 1 }"
  --     `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 31))

  -- Waits for step 11 (prelude functions).
  -- test "abs, min, max, floor, ceil and round are const" $
  --   signaturesAndBodiesOutcome "const A: f64 = abs(-2.0) + min(1.0, 2.0) + max(1.0, 2.0) + floor(1.5) + ceil(1.5) + round(1.5); const N: u32 = max(3, 4) + min(5, 6); fn f() { let a: [i32; N as usize] = [0; 9]; }"
  --     `shouldBe` accepted

  -- Waits for step 11 (prelude functions).
  -- test "sin is not const" $
  --   signaturesAndBodiesOutcome "const S: f64 = sin(1.0);"
  --     `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 16))

  -- Waits for step 11 (prelude functions).
  -- test "sqrt is not const" $
  --   signaturesAndBodiesOutcome "const S: f64 = sqrt(4.0);"
  --     `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 16))

  -- Waits for step 11 (prelude functions).
  -- test "turns is const" $
  --   signaturesAndBodiesOutcome "const QUARTER: angle64 = turns(1, 4);" `shouldBe` accepted

  -- Waits for step 11 (len).
  -- test "len is const" $
  --   signaturesAndBodiesOutcome "const N: usize = len([1, 2, 3]); fn f() { let a: [i32; N] = [0; 3]; }" `shouldBe` accepted

  test "Param is not const" $
    signaturesAndBodiesOutcome "const P: param = Param(\"p\");"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 18))

  -- Waits for step 11 (rev).
  -- test "rev is excluded from constant evaluation even when its result is unused" $
  --   signaturesAndBodiesOutcome "const fn f() -> u32 { let r = rev(0..3); 1 }"
  --     `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 31))

  test "a locally aliased const function is still an indirect const call" $
    signaturesAndBodiesOutcome "const fn inc(x: u32) -> u32 { x + 1 } const N: u32 = { let f = inc; f(2) };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 69))

  test "a non-const user function shadowing abs does not inherit prelude constness" $
    signaturesAndBodiesOutcome "fn abs(x: u32) -> u32 { x } const N: u32 = abs(3);"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 44))

  test "a const user function shadowing sin uses its own const eligibility" $
    signaturesAndBodiesOutcome "const fn sin(x: u32) -> u32 { x + 1 } const N: u32 = sin(2); fn f() { let a: [i32; N as usize] = [0; 3]; }"
      `shouldBe` accepted

  test "a for loop is not allowed in a constant initializer" $
    signaturesAndBodiesOutcome "const N: u32 = { let mut s = 0; for i in 0..3 { s += i; } s };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 33))

-- Evaluation limits and runtime errors
constantLimitTests : List TestResult
constantLimitTests = Test.do
  test "a nonterminating loop exhausts the evaluation budget" $
    signaturesAndBodiesOutcome "const fn spin() -> u32 { loop { } } const N: u32 = spin();"
      `shouldBe` rejectedWith (ConstEvaluationLimitExceeded (spanAt 1 52))

  test "unbounded recursion exhausts the evaluation budget" $
    signaturesAndBodiesOutcome "const fn down(n: u32) -> u32 { down(n) } const N: u32 = down(1);"
      `shouldBe` rejectedWith (ConstEvaluationLimitExceeded (spanAt 1 57))

  test "an index past an array's end is rejected during evaluation" $
    signaturesAndBodiesOutcome "const fn get(i: usize) -> u32 { let a = [1, 2, 3]; a[i] } const N: u32 = get(5);"
      `shouldBe` rejectedWith (IndexOutOfBounds 5 3 (spanAt 1 52))

  test "a local array length with type u128 is rejected before conversion" $
    signaturesAndBodiesOutcome "const N: u128 = 18446744073709551616; fn f() { let a: [i32; N]; }"
      `shouldBe` rejectedWith (IncorrectArrayLengthType u128 (spanAt 1 61))

  test "a slice index past its end is rejected during evaluation" $
    signaturesAndBodiesOutcome "const fn get(xs: &[u32]) -> u32 { xs[3] } const N: u32 = get(&[1, 2]);"
      `shouldBe` rejectedWith (IndexOutOfBounds 3 2 (spanAt 1 35))

  test "the evaluation budget is shared across nested const fn calls" $
    signaturesAndBodiesOutcome "const fn spin(n: u32) -> u32 { let mut i = 0; while i < n { i += 1; } i } const fn many() -> u32 { let mut k = 0; while k < 2000 { spin(1000); k += 1; } k } const N: u32 = many();"
      `shouldBe` rejectedWith (ConstEvaluationLimitExceeded (spanAt 1 173))

-- usize constant operations and casts use the target width, never host Int.
usizeConstantTests : List TestResult
usizeConstantTests = Test.do
  test "usize addition at the upper bound overflows" $
    signaturesAndBodiesOutcome "const N: usize = 18446744073709551615usize + 1;"
      `shouldBe` rejectedWith (ArithmeticOverflow usize (spanAt 1 18))

  test "usize subtraction below zero overflows" $
    signaturesAndBodiesOutcome "const N: usize = 0usize - 1;"
      `shouldBe` rejectedWith (ArithmeticOverflow usize (spanAt 1 18))

  test "usize multiplication at the upper bound overflows" $
    signaturesAndBodiesOutcome "const N: usize = 18446744073709551615usize * 2;"
      `shouldBe` rejectedWith (ArithmeticOverflow usize (spanAt 1 18))

  test "a usize shift by 64 overflows" $
    signaturesAndBodiesOutcome "const N: usize = 1usize << 64;"
      `shouldBe` rejectedWith (ArithmeticOverflow usize (spanAt 1 18))

  test "a usize shift by a negative count overflows" $
    signaturesAndBodiesOutcome "const N: usize = 1usize >> -1;"
      `shouldBe` rejectedWith (ArithmeticOverflow usize (spanAt 1 18))

  test "usize division by zero is rejected in a constant" $
    signaturesAndBodiesOutcome "const N: usize = 1usize / 0;"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 18))

  test "usize remainder by zero is rejected in a constant" $
    signaturesAndBodiesOutcome "const N: usize = 1usize % 0;"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 18))

  test "usize complement uses exactly 64 bits" $
    signaturesAndBodiesOutcome "const N: usize = if (!0usize) == 18446744073709551615usize { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

  test "usize right shift is logical" $
    signaturesAndBodiesOutcome "const N: usize = if (18446744073709551615usize >> 63) == 1usize { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

  test "usize left shift discards bits beyond bit 63" $
    signaturesAndBodiesOutcome "const N: usize = if (18446744073709551615usize << 1) == 18446744073709551614usize { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

  test "usize bitwise operations preserve unsigned bit patterns" $
    signaturesAndBodiesOutcome "const N: usize = if ((0b1100usize & 0b1010usize) | (0b0001usize ^ 0b0011usize)) == 10usize { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

  test "usize division and remainder retain integer semantics" $
    signaturesAndBodiesOutcome "const N: usize = if (7usize / 2 + 7usize % 2) == 4usize { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

  test "negative signed integer casts wrap into usize" $
    signaturesAndBodiesOutcome "const N: usize = if ((-1i32) as usize) == 18446744073709551615usize { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

  test "u128 to usize casts discard bits beyond 64" $
    signaturesAndBodiesOutcome "const N: usize = if (18446744073709551619u128 as usize) == 3usize { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

  test "usize to u8 casts truncate rather than saturate" $
    signaturesAndBodiesOutcome "const N: usize = if (300usize as u8) == 44u8 { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

  test "usize to u128 casts zero extend" $
    signaturesAndBodiesOutcome "const N: usize = if (18446744073709551615usize as u128) == 18446744073709551615u128 { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

  test "usize to i64 casts reinterpret the sign bit" $
    signaturesAndBodiesOutcome "const N: usize = if (18446744073709551615usize as i64) == -1i64 { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

  test "float to usize casts truncate positive fractions" $
    signaturesAndBodiesOutcome "const N: usize = if (3.9 as usize) == 3usize { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

  test "negative floats saturate to usize zero" $
    signaturesAndBodiesOutcome "const N: usize = if ((-3.9) as usize) == 0usize { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

  test "NaN casts to usize zero" $
    signaturesAndBodiesOutcome "const N: usize = if ((0.0 / 0.0) as usize) == 0usize { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

  test "positive infinity saturates to usize maximum" $
    signaturesAndBodiesOutcome "const N: usize = if ((1.0 / 0.0) as usize) == 18446744073709551615usize { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

  test "a float at two to the 64 saturates to usize maximum" $
    signaturesAndBodiesOutcome "const N: usize = if (18446744073709551616.0 as usize) == 18446744073709551615usize { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

  test "a representable float below usize maximum converts exactly" $
    signaturesAndBodiesOutcome "const N: usize = if (18446744073709549568.0 as usize) == 18446744073709549568usize { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

  test "bool casts to zero or one usize" $
    signaturesAndBodiesOutcome "const N: usize = if (true as usize + false as usize) == 1usize { 1 } else { 0 }; fn f() { let a: [i32; N] = [0; 1]; }"
      `shouldBe` accepted

export
runConstEvalTests : IO Bool
runConstEvalTests =
  runTests $ concat
    [ constantValueTests
    , constantControlFlowTests
    , constantStorageTests
    , constantEvaluationOrderTests
    , constantArithmeticTests
    , constantCastTests
    -- , constantMathValueTests  -- waits for step 11 (prelude functions)
    , constEligibilityTests
    , constantLimitTests
    , usizeConstantTests
    ]
