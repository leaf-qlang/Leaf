module TypeChecker.ConstRulesTest

import TestFramework

import Compiler.Frontend.TypeChecker.Data
import TypeChecker.Helper

%default total

--------------------------------------------------------------------------------
-- Static const eligibility
--------------------------------------------------------------------------------
-- Each program runs passes A and B, then the eligibility walk over every
-- constant initializer and every const fn body. Prelude functions other than
-- Param, builtins and quantum operations cannot be checked by pass B yet, so
-- their eligibility is not tested here.
--------------------------------------------------------------------------------

eligibleFormTests : List TestResult
eligibleFormTests = Test.do
  test "literals, names, operators and casts are const" $
    constEligibilityOutcome "const A: u32 = 2; const B: i64 = -((A + 3) as i64) * 2;" `shouldBe` accepted

  test "blocks, lets, assignments, if, loop and while are const" $
    constEligibilityOutcome "const N: u32 = { let mut s = 0; let mut i = 0; while i < 3 { s += i; i = i + 1; } loop { break; } if s > 2 { s } else { 0 } };"
      `shouldBe` accepted

  test "tuples, arrays, repetition, ranges, indexing and slicing are const" $
    constEligibilityOutcome "const T: (u32, u32) = (2, 3); const A: [u32; 3] = [4, 5, 6]; const S: u32 = { let r = &A[0..2]; T.1 + A[2] + [1u32; 2][0] + r[1] };"
      `shouldBe` accepted

  test "borrows and dereferences are const" $
    constEligibilityOutcome "const fn bump(x: &mut u32) { *x += 1; } const fn f() -> u32 { let mut y = 1; let r = &y; let z = *r; bump(&mut y); y + z }"
      `shouldBe` accepted

  test "a mutable borrow in a constant initializer passes the walk" $
    constEligibilityOutcome "const fn f() -> u32 { let mut y = 1; let r = &mut y; *r += 1; y } const N: u32 = { let mut x = 1; let r = &mut x; *r += 1; x };"
      `shouldBe` accepted

  -- A mutable reference that would end up in a constant's value is rejected when the
  -- interpreter publishes the value, not by the walk.
  test "a mutable reference in a constant's value passes the walk" $
    constEligibilityOutcome "const R: &mut [i32; 1] = &mut [5];" `shouldBe` accepted

  test "break, continue and return are const" $
    constEligibilityOutcome "const fn f() -> u32 { let mut i = 0; loop { i += 1; if i < 2 { continue; } break; } return i; }" `shouldBe` accepted

  test "a function identity is a const value" $
    constEligibilityOutcome "classical fn inc(x: u32) -> u32 { x + 1 } const F: classical fn(x: u32) -> u32 = inc;" `shouldBe` accepted

eligibleCallTests : List TestResult
eligibleCallTests = Test.do
  test "a call to a const fn is const" $
    constEligibilityOutcome "const fn square(x: u32) -> u32 { x * x } const N: u32 = square(3);" `shouldBe` accepted

  test "a const user function shadowing sin is const" $
    constEligibilityOutcome "const fn sin(x: u32) -> u32 { x + 1 } const N: u32 = sin(2);" `shouldBe` accepted

  test "a non-const function that no constant uses is not walked" $
    constEligibilityOutcome "fn g() -> u32 { let mut s = 0; for i in 0..3 { s += i; } s }" `shouldBe` accepted

ineligibleTests : List TestResult
ineligibleTests = Test.do
  test "a non-const function cannot be called in a constant" $
    constEligibilityOutcome "fn g() -> u32 { 3 } const N: u32 = g();"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 36))

  test "a non-const call in a branch that is not executed is still rejected" $
    constEligibilityOutcome "fn g() -> i32 { 1 } const X: i32 = if false { g() } else { 1 };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 47))

  test "a non-const call behind short-circuiting is still rejected" $
    constEligibilityOutcome "fn g() -> bool { true } const B: bool = false && g();"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 50))

  test "a for loop is not allowed in a const fn that is never called" $
    constEligibilityOutcome "const fn f() -> u32 { let mut s = 0; for i in 0..3 { s += i; } s }"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 38))

  test "a for loop is not allowed in a constant initializer" $
    constEligibilityOutcome "const N: u32 = { let mut s = 0; for i in 0..3 { s += i; } s };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 33))

  test "a call through a function value is not const" $
    constEligibilityOutcome "const fn run(g: classical fn(x: u32) -> u32) -> u32 { g(2) }"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 55))

  test "a locally aliased const function is still an indirect call" $
    constEligibilityOutcome "const fn inc(x: u32) -> u32 { x + 1 } const N: u32 = { let f = inc; f(2) };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 69))

  test "a non-const user function shadowing abs does not inherit prelude constness" $
    constEligibilityOutcome "fn abs(x: u32) -> u32 { x } const N: u32 = abs(3);"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 44))

  test "Param is not const" $
    constEligibilityOutcome "const P: param = Param(\"p\");"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 18))

  test "a non-const call is reported before a non-const argument" $
    constEligibilityOutcome "fn g(x: u32) -> u32 { x } fn h() -> u32 { 1 } const N: u32 = g(h());"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 62))

  test "a non-const argument of a const call is rejected" $
    constEligibilityOutcome "const fn g(x: u32) -> u32 { x } fn h() -> u32 { 1 } const N: u32 = g(h());"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 70))

  test "of two non-const sibling calls the first in source order is reported" $
    constEligibilityOutcome "fn g() -> u32 { 1 } fn h() -> u32 { 2 } const N: u32 = g() + h();"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 56))

  test "a non-const call in an assignment target is rejected" $
    constEligibilityOutcome "fn g() -> usize { 0 } const fn f() -> u32 { let mut a = [1u32, 2]; a[g()] = 3; a[0] }"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 70))

-- Each test puts a non-const call in one child position the walk visits, so a walk
-- that skipped that subtree would accept the program.
ineligibleChildPositionTests : List TestResult
ineligibleChildPositionTests = Test.do
  test "a non-const call in a tuple element is rejected" $
    constEligibilityOutcome "fn g() -> u32 { 1 } const T: (u32, u32) = (0, g());"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 47))

  test "a non-const call in an array element is rejected" $
    constEligibilityOutcome "fn g() -> u32 { 1 } const A: [u32; 2] = [0, g()];"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 45))

  test "a non-const call in a repeated array element is rejected" $
    constEligibilityOutcome "fn g() -> u32 { 1 } const A: [u32; 2] = [g(); 2];"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 42))

  test "a non-const call in a left operand is rejected" $
    constEligibilityOutcome "fn g() -> u32 { 1 } const X: u32 = g() + 1;"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 36))

  test "a non-const call in an else if condition is rejected" $
    constEligibilityOutcome "fn g() -> u32 { 1 } const X: u32 = if false { 0 } else if g() == 0 { 1 } else { 2 };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 59))

  test "a non-const call in an else block is rejected" $
    constEligibilityOutcome "fn g() -> u32 { 1 } const X: u32 = if false { 0 } else { g() };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 58))

  test "a non-const call in a while condition is rejected" $
    constEligibilityOutcome "fn g() -> u32 { 1 } const X: u32 = { while g() == 0 { } 1 };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 44))

  test "a non-const call in the body of while false is rejected" $
    constEligibilityOutcome "fn g() -> u32 { 1 } const X: u32 = { while false { g(); } 1 };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 52))

  test "a non-const call in a loop body is rejected" $
    constEligibilityOutcome "fn g() -> u32 { 1 } const X: u32 = { loop { g(); break; } 1 };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 45))

  test "a non-const call in an indexed expression is rejected" $
    constEligibilityOutcome "fn g() -> [u32; 2] { [1, 2] } const X: u32 = g()[0];"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 46))

  test "a non-const call in an index is rejected" $
    constEligibilityOutcome "fn g() -> usize { 0 } const X: u32 = [1u32, 2][g()];"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 48))

  test "a non-const call in a range start is rejected" $
    constEligibilityOutcome "fn g() -> usize { 0 } const X: u32 = { let a = [1u32, 2]; let s = &a[g()..2]; s[0] };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 70))

  test "a non-const call in a range end is rejected" $
    constEligibilityOutcome "fn g() -> usize { 1 } const X: u32 = { let a = [1u32, 2]; let s = &a[0..g()]; s[0] };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 73))

  test "a non-const call in a cast operand is rejected" $
    constEligibilityOutcome "fn g() -> u32 { 1 } const X: u64 = g() as u64;"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 36))

  test "a non-const call in a unary operand is rejected" $
    constEligibilityOutcome "fn g() -> i32 { 1 } const X: i32 = -g();"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 37))

  test "a non-const call in a tuple index object is rejected" $
    constEligibilityOutcome "fn g() -> u32 { 1 } const X: u32 = (g(), 2).1;"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 37))

  test "a non-const call in a let initializer is rejected" $
    constEligibilityOutcome "fn g() -> u32 { 1 } const X: u32 = { let y = g(); y };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 46))

  test "a non-const call in an assigned value is rejected" $
    constEligibilityOutcome "fn g() -> u32 { 1 } const X: u32 = { let mut y = 0; y = g(); y };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 57))

  test "a non-const call in a break value is rejected" $
    constEligibilityOutcome "fn g() -> u32 { 1 } const X: u32 = loop { break g(); };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 49))

  test "a non-const call in a return value is rejected" $
    constEligibilityOutcome "fn g() -> u32 { 1 } const fn f() -> u32 { return g(); }"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 50))

  test "a non-const call in a statement expression is rejected" $
    constEligibilityOutcome "fn g() -> u32 { 1 } const X: u32 = { g(); 1 };"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 38))

export
runConstRulesTests : IO Bool
runConstRulesTests =
  runTests $ concat
    [ eligibleFormTests
    , eligibleCallTests
    , ineligibleTests
    , ineligibleChildPositionTests
    ]
