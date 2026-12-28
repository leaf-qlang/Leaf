module TypeChecker.Phases.KnownValuesCheckTest

import TestFramework

import Compiler.Frontend.TypeChecker.TypeError
import TypeChecker.Helper

%default total

--------------------------------------------------------------------------------
-- Phase K: operations that known values make fail
--------------------------------------------------------------------------------
-- An operation in a function's body that fails whenever it runs is reported at
-- the operation, or at the whole statement for a compound assignment. Every test
-- runs phases A, B, T and K, without effect or ownership checking.
--------------------------------------------------------------------------------

-- Indexing
indexTests : List TestResult
indexTests = Test.do
  test "a constant index past the array's end is rejected" $
    knownValuesOutcome "const I: usize = 5; fn f(a: [i32; 3]) { a[I]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 5 3 (spanAt 1 41))

  test "a computed index past the array's end is rejected" $
    knownValuesOutcome "fn f(a: [i32; 3]) { a[2 + 1]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 3 3 (spanAt 1 21))

  test "a computed index inside the array is accepted" $
    knownValuesOutcome "const I: usize = 5; fn f(a: [i32; 3]) { a[I - 3]; }" `shouldBe` accepted

  test "an index held by a local is known" $
    knownValuesOutcome "fn f(a: [i32; 3]) { let i = 5; a[i]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 5 3 (spanAt 1 32))

  test "an index made by a cast is known" $
    knownValuesOutcome "fn f(a: [i32; 3]) { a[-1i8 as u8 as usize]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 255 3 (spanAt 1 21))

  test "an index given by a block is known" $
    knownValuesOutcome "fn f(a: [i32; 3]) { a[{ let i = 1; i + 2 }]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 3 3 (spanAt 1 21))

  test "a component of a constant tuple is known" $
    knownValuesOutcome "const SHAPE: (i32, usize) = (0, 4); fn f(a: [i32; 3]) { a[SHAPE.1]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 4 3 (spanAt 1 57))

  test "an element of a constant array is known" $
    knownValuesOutcome "const LAST: [usize; 2] = [2, 4]; fn f(a: [i32; 3]) { a[LAST[0]]; a[LAST[1]]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 4 3 (spanAt 1 66))

  test "an element that is written is checked" $
    knownValuesOutcome "const I: usize = 5; fn f(mut a: [i32; 3]) { a[I] = 1; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 5 3 (spanAt 1 45))

  test "an element that is borrowed is checked" $
    knownValuesOutcome "const I: usize = 5; fn f(a: [i32; 3]) { let r = &a[I]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 5 3 (spanAt 1 50))

  test "an array behind references is checked" $
    knownValuesOutcome "const I: usize = 5; fn f(a: & &[i32; 3]) { a[I]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 5 3 (spanAt 1 44))

  test "an array element that is dereferenced is checked" $
    knownValuesOutcome "const I: usize = 5; fn f(a: [&i32; 3]) { *a[I]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 5 3 (spanAt 1 43))

  test "an array inside an array is checked" $
    knownValuesOutcome "const I: usize = 5; fn f(a: [[i32; 3]; 2], k: usize) { a[k][I]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 5 3 (spanAt 1 56))

  test "an array inside a tuple is checked" $
    knownValuesOutcome "const I: usize = 5; fn f(t: (i32, [i32; 3])) { t.1[I]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 5 3 (spanAt 1 48))

  test "an array of length zero has no element" $
    knownValuesOutcome "const N: usize = 0; fn f(a: [i32; N]) { a[N]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 0 0 (spanAt 1 41))

  test "an unknown index is left to the running program" $
    knownValuesOutcome "fn f(a: [i32; 3], k: usize) { a[k]; a[k + 5]; }" `shouldBe` accepted

  test "a slice's length is unknown" $
    knownValuesOutcome "const I: usize = 5; fn f(a: [i32; 3], s: &[i32]) { let r: &[i32] = &a; r[I]; s[I]; }"
      `shouldBe` accepted

  test "a range with a computed endpoint is left to the running program" $
    knownValuesOutcome "const I: usize = 5; fn f(a: [i32; 3]) { let s = &a[1..I]; }" `shouldBe` accepted

-- Arithmetic
arithmeticTests : List TestResult
arithmeticTests = Test.do
  test "a division by zero is rejected" $
    knownValuesOutcome "fn f() { 1 / 0; }" `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 10))

  test "a remainder by a zero constant is rejected" $
    knownValuesOutcome "const Z: i32 = 0; fn f() { 1 % Z; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 28))

  test "a division by zero is rejected whatever it divides" $
    knownValuesOutcome "fn f(n: i32) { n / 0; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 16))

  test "a remainder by zero is rejected whatever it divides" $
    knownValuesOutcome "fn f(n: i32) { n % (2 - 2); }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 16))

  test "an unknown divisor is accepted" $
    knownValuesOutcome "fn f(n: i32) { 1 / n; 1 / (n - n); }" `shouldBe` accepted

  test "a float division by zero is accepted" $
    knownValuesOutcome "fn f(x: f64) { 1.0 / 0.0; x / 0.0; }" `shouldBe` accepted

  test "a sum past the type's maximum is rejected" $
    knownValuesOutcome "fn f() { 2147483647 + 1; }"
      `shouldBe` rejectedWith (ArithmeticOverflow i32 (spanAt 1 10))

  test "a difference below the type's minimum is rejected" $
    knownValuesOutcome "fn f() { 0u8 - 1; }" `shouldBe` rejectedWith (ArithmeticOverflow u8 (spanAt 1 10))

  test "a product past the type's maximum is rejected" $
    knownValuesOutcome "fn f() { 200u8 * 2; }" `shouldBe` rejectedWith (ArithmeticOverflow u8 (spanAt 1 10))

  test "the negation of a type's minimum is rejected" $
    knownValuesOutcome "fn f() { -(-128i8); }" `shouldBe` rejectedWith (ArithmeticOverflow i8 (spanAt 1 10))

  test "the division of a type's minimum by -1 is rejected" $
    knownValuesOutcome "fn f() { -128i8 / -1; }" `shouldBe` rejectedWith (ArithmeticOverflow i8 (spanAt 1 10))

  test "a sum with an unknown value is accepted" $
    knownValuesOutcome "fn f(n: i32) { 2147483647 + n; }" `shouldBe` accepted

  test "a shift by the type's width is rejected" $
    knownValuesOutcome "fn f() { 1 << 32; }" `shouldBe` rejectedWith (ArithmeticOverflow i32 (spanAt 1 10))

  test "a shift by the type's width is rejected whatever it shifts" $
    knownValuesOutcome "fn f(n: u8) { n >> 8; }" `shouldBe` rejectedWith (ArithmeticOverflow u8 (spanAt 1 15))

  test "a shift by a negative count is rejected whatever it shifts" $
    knownValuesOutcome "fn f(n: i64) { n << -1; }"
      `shouldBe` rejectedWith (ArithmeticOverflow i64 (spanAt 1 16))

  test "a shift is checked against the type it is used at" $
    knownValuesOutcome "fn f(n: i64) { let x: i64 = 1 << 40; n << 63; }" `shouldBe` accepted

  test "an operand behind a reference has the type of its referent" $
    knownValuesOutcome "fn f(r: &u8) { r << 8; }"
      `shouldBe` rejectedWith (ArithmeticOverflow u8 (spanAt 1 16))

  test "a compound assignment that divides by zero is rejected" $
    knownValuesOutcome "fn f(mut x: i32) { x /= 0; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 20))

  test "a compound assignment that shifts by the target's width is rejected" $
    knownValuesOutcome "fn f(mut a: [u8; 2], k: usize) { a[k] <<= 8; }"
      `shouldBe` rejectedWith (ArithmeticOverflow u8 (spanAt 1 34))

  test "a compound assignment checks the type of a tuple component" $
    knownValuesOutcome "fn f(mut t: (i32, u8)) { t.0 <<= 8; t.1 <<= 8; }"
      `shouldBe` rejectedWith (ArithmeticOverflow u8 (spanAt 1 37))

  test "a compound assignment checks the type behind a reference" $
    knownValuesOutcome "fn f(r: &mut u8) { *r >>= 9; }"
      `shouldBe` rejectedWith (ArithmeticOverflow u8 (spanAt 1 20))

  test "a compound assignment by an unknown value is accepted" $
    knownValuesOutcome "fn f(mut x: i32, n: i32) { x /= n; x <<= n; }" `shouldBe` accepted

-- Locals
knownLocalTests : List TestResult
knownLocalTests = Test.do
  test "a local without mut holds the value it is given" $
    knownValuesOutcome "fn f(n: i32) { let z = 0; let y = z * 2; n / y; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 42))

  test "the names of a tuple pattern hold its components" $
    knownValuesOutcome "fn f(c: bool, n: i32) { let (x, (y, z)) = (c, (1, 0)); n / y; n / z; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 63))

  test "the names of an array pattern hold its elements" $
    knownValuesOutcome "fn f(n: i32) { let [x, y] = [n, 0]; n / x; n / y; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 44))

  test "a component of a partly known tuple is known" $
    knownValuesOutcome "fn f(n: i32) { let t = (n, 0); n / t.0; n / t.1; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 41))

  test "an element of a repeated array is known" $
    knownValuesOutcome "fn f(n: i32, k: usize) { let a = [0; 3]; n / a[k]; n / a[1]; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 52))

  test "a local that is given its value later holds it" $
    knownValuesOutcome "fn f(n: i32) { let z; z = 0; n / z; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 30))

  test "a local that two branches give different values is unknown" $
    knownValuesOutcome "fn f(c: bool, n: i32) { let z; if c { z = 0; } else { z = 1; } n / z; }"
      `shouldBe` accepted

  test "a local is known inside the branch that gives it its value" $
    knownValuesOutcome "fn f(c: bool, n: i32) { let z; if c { z = 0; n / z; } else { z = 1; } }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 46))

  test "a mut local is unknown" $
    knownValuesOutcome "fn f(a: [i32; 3]) { let mut i = 5; i = 1; a[i]; }" `shouldBe` accepted

  test "a mut name of a pattern is unknown" $
    knownValuesOutcome "fn f(n: i32) { let (mut x, y) = (0, 1); x = 2; n / x; }" `shouldBe` accepted

  test "a parameter is unknown" $
    knownValuesOutcome "fn f(n: i32, a: [i32; 3], i: usize) { 1 / n; a[i]; }" `shouldBe` accepted

  test "a name shadowed by an unknown value is unknown" $
    knownValuesOutcome "fn f(n: i32) { let z = 0; let z = n; 1 / z; }" `shouldBe` accepted

  test "a for loop's name is unknown" $
    knownValuesOutcome "fn f(a: [i32; 3]) { for i in 0..5 { a[i]; } }" `shouldBe` accepted

-- Values that are not followed
unknownValueTests : List TestResult
unknownValueTests = Test.do
  test "the result of a call is unknown" $
    knownValuesOutcome "const fn z() -> i32 { 0 } fn f() { 1 / z(); }" `shouldBe` accepted

  test "the value of a loop is unknown" $
    knownValuesOutcome "fn f(n: i32) { n / loop { break 0; }; }" `shouldBe` accepted

  test "a value read through a reference is unknown" $
    knownValuesOutcome "const R: &i32 = &0; fn f(n: i32) { let z = 0; let r = &z; n / *r; n / *R; n / r; }"
      `shouldBe` accepted

  test "the names of a pattern that looks through a reference are unknown" $
    knownValuesOutcome "fn f(n: i32) { let (x, y) = &(0, 1); n / *x; }" `shouldBe` accepted

  test "an if whose condition is unknown has an unknown value" $
    knownValuesOutcome "fn f(c: bool, n: i32) { let z = if c { 0 } else { 0 }; n / z; }" `shouldBe` accepted

  test "an if whose condition is known has the value of its branch" $
    knownValuesOutcome "const WIDE: bool = true; fn f(a: [i32; 3]) { let i = if WIDE { 8 } else { 2 }; a[i]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 8 3 (spanAt 1 80))

  test "the result of comparing two unit values or two tuples is unknown" $
    ( knownValuesOutcome "fn f(a: [i32; 3]) { let i = if () == () { 2 } else { 8 }; a[i]; }"
    , knownValuesOutcome "fn f(a: [i32; 3]) { let i = if (1, 2) == (1, 2) { 2 } else { 8 }; a[i]; }"
    ) `shouldBe` (accepted, accepted)

  test "an infinity cast to an angle is no error in a body" $
    knownValuesOutcome "fn f() { let x = 1.0 / 0.0; let y = x as angle64; }" `shouldBe` accepted

-- Code that known values keep from running
codeThatDoesNotRunTests : List TestResult
codeThatDoesNotRunTests = Test.do
  test "the branch of a false condition is not checked" $
    knownValuesOutcome "const Z: i32 = 0; fn f() { if Z != 0 { 1 / Z; } }" `shouldBe` accepted

  test "the else branch of a true condition is not checked" $
    knownValuesOutcome "const Z: i32 = 0; fn f() { if Z == 0 { } else { 1 / Z; } }" `shouldBe` accepted

  test "an else if after a true condition is not checked" $
    knownValuesOutcome "const Z: i32 = 0; fn f(c: bool) { if c { } else if Z == 0 { } else { 1 / Z; } }"
      `shouldBe` accepted

  test "a bit condition is known when its bit is" $
    knownValuesOutcome "fn f() { let b: bit = 0; if b { 1 / 0; } }" `shouldBe` accepted

  test "a condition held by a local is known" $
    knownValuesOutcome "const I: usize = 5; fn f(a: [i32; 3]) { let fits = I < 3; if fits { a[I]; } }"
      `shouldBe` accepted

  test "the right operand of a decided && is not checked" $
    knownValuesOutcome "const Z: i32 = 0; fn f() -> bool { Z != 0 && 1 / Z == 1 }" `shouldBe` accepted

  test "the right operand of a decided || is not checked" $
    knownValuesOutcome "const Z: i32 = 0; fn f() -> bool { Z == 0 || 1 / Z == 1 }" `shouldBe` accepted

  test "an && with a false right operand is false" $
    knownValuesOutcome "fn f(c: bool) { if c && false { 1 / 0; } }" `shouldBe` accepted

  test "an || with a true right operand is true" $
    knownValuesOutcome "fn f(c: bool) { if c || true { } else { 1 / 0; } }" `shouldBe` accepted

  test "the body of a while that never runs is not checked" $
    knownValuesOutcome "const Z: i32 = 0; fn f() { while Z != 0 { 1 / Z; } }" `shouldBe` accepted

  test "code after a return is not checked" $
    knownValuesOutcome "fn f() { return; 1 / 0; }" `shouldBe` accepted

  test "code after a return on every path is not checked" $
    knownValuesOutcome "fn f(c: bool) { if c { return; } else { return; } 1 / 0; }" `shouldBe` accepted

  test "code after a return under a true condition is not checked" $
    knownValuesOutcome "const Z: i32 = 0; fn f() { if Z == 0 { return; } 1 / Z; }" `shouldBe` accepted

  test "code after a break or a continue is not checked" $
    knownValuesOutcome "fn f(c: bool) { loop { if c { continue; 1 / 0; } break; 1 / 0; } }"
      `shouldBe` accepted

  test "code after a loop without a break is not checked" $
    knownValuesOutcome "fn f(c: bool) { loop { if c { return; } } 1 / 0; }" `shouldBe` accepted

  test "code after a loop whose break never runs is not checked" $
    knownValuesOutcome "fn f() { loop { if false { break; } } 1 / 0; }" `shouldBe` accepted

  test "a break of an inner loop does not end the outer one" $
    knownValuesOutcome "fn f(c: bool) { loop { loop { break; } while c { break; } for i in 0..3 { break; } } 1 / 0; }"
      `shouldBe` accepted

  test "code after while true without a break is not checked" $
    knownValuesOutcome "fn f() { while true { } 1 / 0; }" `shouldBe` accepted

  test "an operator whose operand returns does not run" $
    knownValuesOutcome "fn f(n: i32) { n / (0, { return; 1 }).0; }" `shouldBe` accepted

  test "a compound assignment whose target returns does not run" $
    knownValuesOutcome "fn f(mut a: [i32; 3]) { a[{ return; 1 }] /= 0; }" `shouldBe` accepted

  test "an assignment's target does not run when its value returns" $
    knownValuesOutcome "const I: usize = 5; fn f(mut a: [i32; 3]) { a[I] = { return; 1 }; }"
      `shouldBe` accepted

-- Code that may run
codeThatMayRunTests : List TestResult
codeThatMayRunTests = Test.do
  test "both branches of an unknown condition are checked" $
    knownValuesOutcome "fn f(c: bool) { if c { } else { 1 / 0; } }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 33))

  test "the code after a branch that returns is checked" $
    knownValuesOutcome "fn f(c: bool) { if c { return; } 1 / 0; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 34))

  test "the right operand of an undecided && is checked" $
    knownValuesOutcome "fn f(c: bool) -> bool { c && 1 / 0 == 1 }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 30))

  test "code after a right operand that returns is checked" $
    knownValuesOutcome "fn f(c: bool) { c || return; 1 / 0; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 30))

  test "the body of a while is checked" $
    knownValuesOutcome "fn f(c: bool) { while c { 1 / 0; } }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 27))

  test "the body of a for is checked" $
    knownValuesOutcome "fn f() { for i in 0..3 { 1 / 0; } }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 26))

  test "code after a while whose body returns is checked" $
    knownValuesOutcome "fn f(c: bool) { while c { return; } 1 / 0; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 37))

  test "code after a loop with a break is checked" $
    knownValuesOutcome "fn f(c: bool) { loop { if c { break; } } 1 / 0; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 42))

  test "code after while true with a break is checked" $
    knownValuesOutcome "fn f(c: bool) { while true { if c { break; } } 1 / 0; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 48))

  test "a call's arguments are checked" $
    knownValuesOutcome "fn g(x: i32) { } fn f() { g(1 / 0); }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 29))

  test "a returned value is checked" $
    knownValuesOutcome "fn f() -> i32 { return 1 / 0; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 24))

  test "the value of a repeated array is checked" $
    knownValuesOutcome "fn f() { [1 / 0; 3]; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 11))

  test "a range's endpoints are checked" $
    knownValuesOutcome "fn f() { let r = 0..1 / 0; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 21))

  test "a compound assignment by a reference evaluates its target first" $
    knownValuesOutcome "const I: usize = 5; fn f(mut a: [i32; 3]) { a[I] += &{ return; 1 }; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 5 3 (spanAt 1 45))

  test "the first error in the order the program runs is reported" $
    knownValuesOutcome "const I: usize = 5; fn f(mut a: [i32; 3]) { a[I] = 1 / 0; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 52))

  test "the controls, the callable and the arguments of a controlled call are checked" $
    map knownValuesOutcome
      [ "const I: usize = 5; fn f(qs: [qbit; 2], t: &qbit) { ctrl(&qs[I]).apply(X)(t); }"
      , "const I: usize = 5; fn f(qs: [qbit; 2], t: &qbit) { ctrl(t, &qs[I]).apply(X)(t); }"
      , "const I: usize = 5; fn f(c: &qbit, t: &qbit) { ctrl(c).apply([X, X][I])(t); }"
      , "const I: usize = 5; fn f(qs: [qbit; 2], c: &qbit) { ctrl(c).apply(X)(&qs[I]); }" ]
      `shouldBe`
      [ rejectedWith (IndexOutOfBounds 5 2 (spanAt 1 59)), rejectedWith (IndexOutOfBounds 5 2 (spanAt 1 62))
      , rejectedWith (IndexOutOfBounds 5 2 (spanAt 1 62)), rejectedWith (IndexOutOfBounds 5 2 (spanAt 1 71)) ]

  test "the first error in a controlled call is that of the controls, then the callable, then the arguments" $
    map knownValuesOutcome
      [ "const I: usize = 5; fn f(qs: [qbit; 2]) { ctrl(&qs[I], &qs[I + 1]).apply([X, X][I + 2])(&qs[I + 3]); }"
      , "const I: usize = 5; fn f(qs: [qbit; 2], c: &qbit) { ctrl(c, &qs[I + 1]).apply([X, X][I + 2])(&qs[I + 3]); }"
      , "const I: usize = 5; fn f(qs: [qbit; 2], c: &qbit) { ctrl(c).apply([X, X][I + 2])(&qs[I + 3]); }" ]
      `shouldBe`
      [ rejectedWith (IndexOutOfBounds 5 2 (spanAt 1 49)), rejectedWith (IndexOutOfBounds 6 2 (spanAt 1 62)), rejectedWith (IndexOutOfBounds 7 2 (spanAt 1 67)) ]

  test "nothing after a control that returns is checked" $
    knownValuesOutcome "const I: usize = 5; fn f(qs: [qbit; 2]) { ctrl(return, &qs[I]).apply([X, X][I])(&qs[I]); }"
      `shouldBe` accepted

  test "the arguments of a builtin's call are checked" $
    map knownValuesOutcome
      [ "const I: usize = 5; fn f(qs: [qbit; 2]) { measr(&qs[I]); }"
      , "const I: usize = 5; fn f(qs: [qbit; 2]) { barrier(&qs[0], &qs[I]); }"
      , "const I: usize = 5; fn f(a: [[i32; 3]; 2]) -> usize { len(a[I]) }"
      , "fn f() { let r = rev(0..1 / 0); }" ]
      `shouldBe`
      [ rejectedWith (IndexOutOfBounds 5 2 (spanAt 1 50))
      , rejectedWith (IndexOutOfBounds 5 2 (spanAt 1 60))
      , rejectedWith (IndexOutOfBounds 5 2 (spanAt 1 59))
      , rejectedWith (DivisionByZeroInConstant (spanAt 1 25)) ]

  test "the body of a const fn is checked" $
    knownValuesOutcome "const fn f(n: i32) -> i32 { n / 0 }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 29))

  test "every function is checked, called or not" $
    knownValuesOutcome "fn f() { } fn g() { 1 / 0; }"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 21))

  test "a literal index is an error also where it does not run" $
    knownValuesOutcome "fn f(a: [i32; 3]) { if false { a[5]; } }"
      `shouldBe` rejectedWith (IndexOutOfBounds 5 3 (spanAt 1 32))

export
runKnownValuesCheckTests : IO Bool
runKnownValuesCheckTests =
  runTests $ concat
    [ indexTests
    , arithmeticTests
    , knownLocalTests
    , unknownValueTests
    , codeThatDoesNotRunTests
    , codeThatMayRunTests
    ]
