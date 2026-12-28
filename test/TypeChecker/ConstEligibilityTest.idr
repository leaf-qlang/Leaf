module TypeChecker.ConstEligibilityTest

import Data.List
import TestFramework

import Compiler.Frontend.TypeChecker.TypeError
import TypeChecker.Helper

%default total

--------------------------------------------------------------------------------
-- Static const eligibility
--------------------------------------------------------------------------------
-- Each program runs passes A and B, in which the eligibility walk visits every
-- constant initializer and every const fn body.
--------------------------------------------------------------------------------

eligibleFormTests : List TestResult
eligibleFormTests = Test.do
  test "literals, names, operators and casts are const" $
    signaturesAndBodiesOutcome "const A: u32 = 2; const B: i64 = -((A + 3) as i64) * 2;" `shouldBe` accepted

  test "blocks, lets, assignments, if, loop and while are const" $
    signaturesAndBodiesOutcome "const N: u32 = { let mut s = 0; let mut i = 0; while i < 3 { s += i; i = i + 1; } loop { break; } if s > 2 { s } else { 0 } };"
      `shouldBe` accepted

  test "tuples, arrays, repetition, ranges, indexing and slicing are const" $
    signaturesAndBodiesOutcome "const T: (u32, u32) = (2, 3); const A: [u32; 3] = [4, 5, 6]; const S: u32 = { let r = &A[0..2]; T.1 + A[2] + [1u32; 2][0] + r[1] };"
      `shouldBe` accepted

  test "borrows and dereferences are const" $
    signaturesAndBodiesOutcome "const fn bump(x: &mut u32) { *x += 1; } const fn f() -> u32 { let mut y = 1; let r = &y; let z = *r; bump(&mut y); y + z }"
      `shouldBe` accepted

  test "a mutable borrow in a constant initializer passes the walk" $
    signaturesAndBodiesOutcome "const fn f() -> u32 { let mut y = 1; let r = &mut y; *r += 1; y } const N: u32 = { let mut x = 1; let r = &mut x; *r += 1; x };"
      `shouldBe` accepted

  test "break, continue and return are const" $
    signaturesAndBodiesOutcome "const fn f() -> u32 { let mut i = 0; loop { i += 1; if i < 2 { continue; } break; } return i; }" `shouldBe` accepted

  test "a function identity is a const value" $
    signaturesAndBodiesOutcome "classical fn inc(x: u32) -> u32 { x + 1 } const F: classical fn(x: u32) -> u32 = inc;" `shouldBe` accepted

eligibleCallTests : List TestResult
eligibleCallTests = Test.do
  test "a call to a const fn is const" $
    signaturesAndBodiesOutcome "const fn square(x: u32) -> u32 { x * x } const N: u32 = square(3);" `shouldBe` accepted

  test "a const user function shadowing sin is const" $
    signaturesAndBodiesOutcome "const fn sin(x: u32) -> u32 { x + 1 } const N: u32 = sin(2);" `shouldBe` accepted

  test "min, abs and turns are const, whichever overload the call selects" $
    map signaturesAndBodiesOutcome
      [ "const A: i32 = min(3, 4);"
      , "const A: f32 = min(1.5, 2.5);"
      , "const A: i64 = abs(-3);"
      , "const A: f64 = abs(-2.5);"
      , "const A: angle32 = turns(1, 4);"
      , "const A: angle64 = turns(1u8, 4u8);" ]
      `shouldBe` replicate 6 accepted

  test "len is const, for an array, a slice and a parameter" $
    map signaturesAndBodiesOutcome
      [ "const N: usize = len([1, 2, 3]);"
      , "const A: [i32; 3] = [1, 2, 3]; const N: usize = len(A[1..]);"
      , "const fn f(xs: &[i32]) -> usize { len(xs) }"
      , "const A: [i32; 3] = [1, 2, 3]; fn f() { let b = [0; len(A)]; }" ]
      `shouldBe` replicate 4 accepted

  -- Whether the call is const depends on the prelude function, not on the types of the arguments.
  test "a const call of a prelude function with an argument that never finishes is const" $
    map signaturesAndBodiesOutcome
      [ "const fn f() -> i32 { min(1i32, return 7) }"
      , "const fn f() -> i32 { max(return 7, 1i32) }"
      , "const fn f() -> i32 { abs(return 7) }"
      , "const fn f() -> angle32 { turns(1, return turns(1, 8)) }"
      , "const fn f() -> angle32 { turns(return turns(1, 8), 4) }"
      , "const fn f() -> angle32 { turns(1, loop { }) }" ]
      `shouldBe` replicate 6 accepted

  test "a non-const function that no constant uses is not walked" $
    signaturesAndBodiesOutcome "fn g() -> u32 { let mut s = 0; for i in 0..3 { s += i; } s }" `shouldBe` accepted

ineligibleTests : List TestResult
ineligibleTests = Test.do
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

  test "a for loop is not allowed in a constant initializer" $
    signaturesAndBodiesOutcome "const N: u32 = { let mut s = 0; for i in 0..3 { s += i; } s };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 33))

  test "a call through a function value is not const" $
    signaturesAndBodiesOutcome "const fn run(g: classical fn(x: u32) -> u32) -> u32 { g(2) }"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 55))

  test "a locally aliased const function is still an indirect call" $
    signaturesAndBodiesOutcome "const fn inc(x: u32) -> u32 { x + 1 } const N: u32 = { let f = inc; f(2) };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 69))

  test "a non-const user function shadowing abs does not inherit prelude constness" $
    signaturesAndBodiesOutcome "fn abs(x: u32) -> u32 { x } const N: u32 = abs(3);"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 44))

  test "Param is not const" $
    signaturesAndBodiesOutcome "const P: param = Param(\"p\");"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 18))

  test "sqrt, exp, the logarithms and the trigonometric functions are not const" $
    map (\mathFunction => signaturesAndBodiesOutcome "const S: f64 = \{mathFunction}(1.0);")
      ["sin", "cos", "tan", "asin", "acos", "atan", "exp", "ln", "log2", "log10", "sqrt"]
      `shouldBe` replicate 11 (rejectedWith (NotAConstantExpression (spanAt 1 16)))

  test "rev is not const, even when its result is unused, and is reported before its argument" $
    map signaturesAndBodiesOutcome
      [ "const fn f() -> u32 { let r = rev(0..3); 1 }"
      , "const N: u32 = { rev(0..3); 1 };"
      , "fn g() -> i32 { 1 } const fn f() -> u32 { rev(0..g()); 1 }" ]
      `shouldBe`
      [ rejectedWith (NotAConstantExpression (spanAt 1 31))
      , rejectedWith (NotAConstantExpression (spanAt 1 18))
      , rejectedWith (NotAConstantExpression (spanAt 1 43)) ]

  test "measr, reset, discard and barrier are not const" $
    map signaturesAndBodiesOutcome
      [ "const fn f(q: &qbit) { measr(q); }"
      , "const fn f(q: &qbit) { reset(q); }"
      , "const fn f(q: qbit) { discard(q); }"
      , "const fn f() { barrier(); }" ]
      `shouldBe`
      [ rejectedWith (NotAConstantExpression (spanAt 1 24))
      , rejectedWith (NotAConstantExpression (spanAt 1 24))
      , rejectedWith (NotAConstantExpression (spanAt 1 23))
      , rejectedWith (NotAConstantExpression (spanAt 1 16)) ]

  test "a gate call is not const, whether the gate is named, held by a value or controlled" $
    map signaturesAndBodiesOutcome
      [ "const fn f(q: &qbit) { H(q); }"
      , "const fn f(q: &qbit) { let h = H; h(q); }"
      , "const U: () = GPHASE(1.0);"
      , "const fn f(c: &qbit, q: &qbit) { ctrl(c).apply(H)(q); }" ]
      `shouldBe`
      [ rejectedWith (NotAConstantExpression (spanAt 1 24))
      , rejectedWith (NotAConstantExpression (spanAt 1 35))
      , rejectedWith (NotAConstantExpression (spanAt 1 15))
      , rejectedWith (NotAConstantExpression (spanAt 1 34)) ]

  test "a non-const call is reported before a non-const argument" $
    signaturesAndBodiesOutcome "fn g(x: u32) -> u32 { x } fn h() -> u32 { 1 } const N: u32 = g(h());"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 62))

  test "a non-const argument of a const call is rejected" $
    signaturesAndBodiesOutcome "const fn g(x: u32) -> u32 { x } fn h() -> u32 { 1 } const N: u32 = g(h());"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 70))

  test "a non-const argument of a const prelude function or of len is rejected" $
    map signaturesAndBodiesOutcome
      [ "fn g() -> i32 { 1 } const N: i32 = min(1, g());"
      , "const A: f64 = abs(sin(1.0));"
      , "fn g() -> i64 { 1 } const A: angle64 = turns(g(), 4);"
      , "fn g() -> [i32; 3] { [1, 2, 3] } const N: usize = len(g());" ]
      `shouldBe`
      [ rejectedWith (NotAConstantExpression (spanAt 1 43))
      , rejectedWith (NotAConstantExpression (spanAt 1 20))
      , rejectedWith (NotAConstantExpression (spanAt 1 46))
      , rejectedWith (NotAConstantExpression (spanAt 1 55)) ]

  test "a non-const call in an argument that never finishes is rejected" $
    map signaturesAndBodiesOutcome
      [ "fn g() -> i32 { 1 } const fn f() -> i32 { min(1i32, return g()) }"
      , "fn g() -> i64 { 1 } const fn f() -> angle32 { turns(1, return turns(g(), 4)) }" ]
      `shouldBe`
      [ rejectedWith (NotAConstantExpression (spanAt 1 60))
      , rejectedWith (NotAConstantExpression (spanAt 1 69)) ]

  test "of two non-const sibling calls the first in source order is reported" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } fn h() -> u32 { 2 } const N: u32 = g() + h();"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 56))

  test "a non-const call in an assignment target is rejected" $
    signaturesAndBodiesOutcome "fn g() -> usize { 0 } const fn f() -> u32 { let mut a = [1u32, 2]; a[g()] = 3; a[0] }"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 70))

  -- As in Rust, only the comparisons of primitives are const.
  test "a comparison of two tuples, arrays or unit values is not const" $
    ( signaturesAndBodiesOutcome "const A: (i32, i32) = (1, 2); const B: bool = A == A;"
    , signaturesAndBodiesOutcome "const B: bool = () == ();"
    , signaturesAndBodiesOutcome "const B: bool = &(1, 2) == &(1, 2);"
    , signaturesAndBodiesOutcome "const fn f(a: [i32; 2]) -> bool { a < a }"
    , signaturesAndBodiesOutcome "fn f() { let a = [0; if () == () { 1 } else { 2 }]; }"
    ) `shouldBe`
      ( rejectedWith (NotAConstantExpression (spanAt 1 47))
      , rejectedWith (NotAConstantExpression (spanAt 1 17))
      , rejectedWith (NotAConstantExpression (spanAt 1 17))
      , rejectedWith (NotAConstantExpression (spanAt 1 35))
      , rejectedWith (NotAConstantExpression (spanAt 1 25))
      )

-- Each test puts a non-const call in one child position the walk visits, so a walk
-- that skipped that subtree would accept the program.
ineligibleChildPositionTests : List TestResult
ineligibleChildPositionTests = Test.do
  test "a non-const call in a tuple element is rejected" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } const T: (u32, u32) = (0, g());"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 47))

  test "a non-const call in an array element is rejected" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } const A: [u32; 2] = [0, g()];"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 45))

  test "a non-const call in a repeated array element is rejected" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } const A: [u32; 2] = [g(); 2];"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 42))

  test "a non-const call in a left operand is rejected" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } const X: u32 = g() + 1;"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 36))

  test "a non-const call in an else if condition is rejected" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } const X: u32 = if false { 0 } else if g() == 0 { 1 } else { 2 };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 59))

  test "a non-const call in an else block is rejected" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } const X: u32 = if false { 0 } else { g() };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 58))

  test "a non-const call in a while condition is rejected" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } const X: u32 = { while g() == 0 { } 1 };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 44))

  test "a non-const call in the body of while false is rejected" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } const X: u32 = { while false { g(); } 1 };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 52))

  test "a non-const call in a loop body is rejected" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } const X: u32 = { loop { g(); break; } 1 };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 45))

  test "a non-const call in an indexed expression is rejected" $
    signaturesAndBodiesOutcome "fn g() -> [u32; 2] { [1, 2] } const X: u32 = g()[0];"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 46))

  test "a non-const call in an index is rejected" $
    signaturesAndBodiesOutcome "fn g() -> usize { 0 } const X: u32 = [1u32, 2][g()];"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 48))

  test "a non-const call in a range start is rejected" $
    signaturesAndBodiesOutcome "fn g() -> usize { 0 } const X: u32 = { let a = [1u32, 2]; let s = &a[g()..2]; s[0] };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 70))

  test "a non-const call in a range end is rejected" $
    signaturesAndBodiesOutcome "fn g() -> usize { 1 } const X: u32 = { let a = [1u32, 2]; let s = &a[0..g()]; s[0] };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 73))

  test "a non-const call in a cast operand is rejected" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } const X: u64 = g() as u64;"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 36))

  test "a non-const call in a unary operand is rejected" $
    signaturesAndBodiesOutcome "fn g() -> i32 { 1 } const X: i32 = -g();"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 37))

  test "a non-const call in a tuple index object is rejected" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } const X: u32 = (g(), 2).1;"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 37))

  test "a non-const call in a dereferenced reference is rejected" $
    signaturesAndBodiesOutcome "fn g() -> i32 { 1 } const X: i32 = *&g();"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 38))

  test "a non-const call in a let initializer is rejected" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } const X: u32 = { let y = g(); y };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 46))

  test "a non-const call in an assigned value is rejected" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } const X: u32 = { let mut y = 0; y = g(); y };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 57))

  test "a non-const call in a break value is rejected" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } const X: u32 = loop { break g(); };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 49))

  test "a non-const call in a return value is rejected" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } const fn f() -> u32 { return g(); }"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 50))

  test "a non-const call in a statement expression is rejected" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 1 } const X: u32 = { g(); 1 };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 38))

export
runConstEligibilityTests : IO Bool
runConstEligibilityTests =
  runTests $ concat
    [ eligibleFormTests
    , eligibleCallTests
    , ineligibleTests
    , ineligibleChildPositionTests
    ]
