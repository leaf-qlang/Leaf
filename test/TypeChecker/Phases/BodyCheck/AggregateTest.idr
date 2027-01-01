module TypeChecker.Phases.BodyCheck.AggregateTest

import Data.SortedMap
import Data.String

import TestFramework

import Compiler.Frontend.ASTData
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator
import TypeChecker.Helper

%default total

--------------------------------------------------------------------------------
-- Pass B: tuples, arrays, slices, ranges and array lengths
--------------------------------------------------------------------------------

-- Tuples
tupleTests : List TestResult
tupleTests = Test.do
  test "tuple types and positional indexing" $
    signaturesAndBodiesOutcome "fn f() -> bool { let t: (i32, f64, bool) = (1, 3.14, true); let x = t.0; let y: f64 = t.1; t.2 }"
      `shouldBe` accepted

  test "a tuple must have its annotation's arity" $
    signaturesAndBodiesOutcome "fn f(a: i32) { let t: (i32, i32) = (a, a, a); }"
      `shouldBe` rejectedWith (TypeMismatch (tuple [i32, i32]) (tuple [i32, i32, i32]) (spanAt 1 36))

  test "a tuple index must be within the tuple's arity" $
    signaturesAndBodiesOutcome "fn f() { let t = (1, 2); let x = t.2; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 2 2 (spanAt 1 34))

  test "a tuple index on a non-tuple is rejected" $
    signaturesAndBodiesOutcome "fn f(x: i32) { let y = x.0; }"
      `shouldBe` rejectedWith (NotIndexable i32 (spanAt 1 24))

  test "an expected tuple type reaches each element literal" $
    signaturesAndBodiesOutcome "fn f() { let t: (u8, i8) = (255, -128); }" `shouldBe` accepted

  test "an element literal out of range for its expected component is rejected at the literal" $
    signaturesAndBodiesOutcome "fn f() -> (u8, i8) { (256, 1) }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 256 u8 (spanAt 1 23))

  test "a later annotation fixes the component types of an inferred tuple" $
    signaturesAndBodiesOutcome "fn f() { let t = (1, 300); let a: (u8, u8) = t; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 300 u8 (spanAt 1 22))

  test "a tuple does not satisfy a non-tuple expected type" $
    signaturesAndBodiesOutcome "fn f() { let x: i32 = (1, 2); }"
      `shouldBe` rejectedWith (TypeMismatch i32 (tuple [i32, i32]) (spanAt 1 23))

  test "a tuple literal is a coercion site for its function components" $
    signaturesAndBodiesOutcome "classical fn inc(x: i32) -> i32 { x } fn f() { let t: (fn(x: i32) -> i32, i32) = (inc, 1); }"
      `shouldBe` accepted

  test "a stored tuple keeps its function component types" $
    signaturesAndBodiesOutcome "classical fn inc(x: i32) -> i32 { x } fn f() { let t = (inc, 1); let u: (fn(x: i32) -> i32, i32) = t; }"
      `shouldBe` rejectedWith (TypeMismatch (tuple [fnType EffectGeneral [i32] i32, i32]) (tuple [fnType EffectClassical [i32] i32, i32]) (spanAt 1 100))

  test "a tuple index sees through a reference" $
    signaturesAndBodiesOutcome "fn f(r: &(i32, bool)) -> bool { r.1 }" `shouldBe` accepted

  test "a tuple index on a reference to a non-tuple is rejected" $
    signaturesAndBodiesOutcome "fn f(r: &i32) { let x = r.0; }"
      `shouldBe` rejectedWith (NotIndexable (ref i32) (spanAt 1 25))

  test "tuple indexes nest" $
    signaturesAndBodiesOutcome "fn f(t: ((i32, bool), f64)) -> bool { (t.0).1 }" `shouldBe` accepted

  test "a hexadecimal tuple index is rejected" $
    signaturesAndBodiesOutcome "fn f(t: (i32, i32)) { let x = t.0x1; }"
      `shouldBe` rejectedWith (DecimalLiteralExpected "0x1" (spanAt 1 31))

  test "a tuple index with a leading zero is rejected" $
    signaturesAndBodiesOutcome "fn f(t: (i32, i32)) { let x = t.01; }"
      `shouldBe` rejectedWith (DecimalLiteralExpected "01" (spanAt 1 31))

  test "a tuple index on an unconstrained integer is rejected with its default type" $
    signaturesAndBodiesOutcome "fn f() { let x = 5; let y = x.0; }"
      `shouldBe` rejectedWith (NotIndexable i32 (spanAt 1 29))

  test "a tuple index on a value whose type nothing fixes is reported where it was created" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let e = []; let x = e[i]; let y = x.0; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 22))

  test "a tuple pattern splits a tuple" $
    signaturesAndBodiesOutcome "fn f() { let (a, b, c) = (1, 2, 3); let (x, _, z) = (1, 2, 3); }" `shouldBe` accepted

  test "a tuple pattern must have the tuple's arity" $
    signaturesAndBodiesOutcome "fn f() { let (a, b) = (1, 2, 3); }"
      `shouldBe` rejectedWith (WrongPatternArity 3 2 (spanAt 1 14))

-- Arrays, repetition and indexing
arrayTests : List TestResult
arrayTests = Test.do
  test "array literals with annotated and inferred types" $
    signaturesAndBodiesOutcome "fn f() { let bs: [bool; 4] = [true, false, true, false]; let is = [1, 2, 3]; let fs = [1.0, 2.0, 3.0]; let units = [(), ()]; }"
      `shouldBe` accepted

  test "array elements must share one type" $
    signaturesAndBodiesOutcome "fn f(x: i32) { let a = [x, true]; }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 28))

  test "an array literal must have its annotation's length" $
    signaturesAndBodiesOutcome "fn f() { let a: [i32; 2] = [1, 2, 3]; }"
      `shouldBe` rejectedWith (TypeMismatch (array i32 2) (array i32 3) (spanAt 1 28))

  test "a repeat expression has the element type and the count" $
    signaturesAndBodiesOutcome "fn f() { let zeros = [0; 3]; let a: [i32; 3] = zeros; }" `shouldBe` accepted

  test "a repeat count must equal the annotated length" $
    signaturesAndBodiesOutcome "fn f() { let a: [i32; 4] = [0; 3]; }"
      `shouldBe` rejectedWith (TypeMismatch (array i32 4) (array i32 3) (spanAt 1 28))

  test "a repeat count may be zero" $
    signaturesAndBodiesOutcome "fn f() { let a: [i32; 0] = [5; 0]; }" `shouldBe` accepted

  test "a repetition with a zero count keeps its element type" $
    signaturesAndBodiesOutcome "fn f() { let a = [true; 0]; let b: [bool; 0] = a; }" `shouldBe` accepted

  test "a usize-suffixed repeat count is accepted" $
    signaturesAndBodiesOutcome "fn f() { let a: [i32; 3] = [0; 3usize]; }" `shouldBe` accepted

  test "a repeat count is recorded as usize" $
    bimap show (\typeTables => length (filter (== usize) (values typeTables.expressionTypes)))
      (signaturesAndBodiesTables "fn f() { let a = [true; 3]; }")
      `shouldBe` Right 1

  test "a repeat count may be computed" $
    signaturesAndBodiesOutcome "fn f() { let a = [0; 1 + 2]; let b: [u8; 3] = a; }" `shouldBe` accepted

  test "a repeat count checked against an annotated array may be computed" $
    signaturesAndBodiesOutcome "fn f() { let a: [i32; 4] = [0; 1 + 2]; }"
      `shouldBe` rejectedWith (TypeMismatch (array i32 4) (array i32 3) (spanAt 1 28))

  test "a let annotation's length may be computed" $
    signaturesAndBodiesOutcome "fn f() { let a: [i32; 2 * 2] = [1, 2, 3]; }"
      `shouldBe` rejectedWith (TypeMismatch (array i32 4) (array i32 3) (spanAt 1 32))

  test "a length in a cast's target type is evaluated" $
    signaturesAndBodiesOutcome "fn f() { let a = 5 as [i32; 1 + 1]; }"
      `shouldBe` rejectedWith (InvalidCast i32 (array i32 2) (spanAt 1 18))

  test "a qubit may fill a repeat expression whose count evaluates to one" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> [qbit; 1] { [q; 3 - 2] }" `shouldBe` accepted

  test "a computed repeat count keeps the loop and the open types of the body around it" $
    signaturesAndBodiesOutcome "fn f() -> i8 { let result = 7; loop { let a = [0; { let result = 2; loop { break result; } }]; let b: [u8; 2] = a; break; } result }"
      `shouldBe` accepted

  test "every node of a computed repeat count is recorded as usize" $
    bimap show (\typeTables => length (filter (== usize) (values typeTables.expressionTypes)))
      (signaturesAndBodiesTables "fn f() { let a = [true; 1 + 2]; }")
      `shouldBe` Right 3

  test "a non-const call cannot be a repeat count" $
    signaturesAndBodiesOutcome "fn g() -> usize { 3 } fn f() { let a = [0; g()]; }"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 44))

  test "an evaluation error in a repeat count is reported" $
    signaturesAndBodiesOutcome "fn f() { let a = [0; 18446744073709551615 + 1]; }"
      `shouldBe` rejectedWith (ArithmeticOverflow usize (spanAt 1 22))

  test "a bool repeat count is rejected" $
    signaturesAndBodiesOutcome "fn f() { let a = [0; true]; }"
      `shouldBe` rejectedWith (IncorrectArrayLengthType bool (spanAt 1 22))

  test "a float repeat count is rejected" $
    signaturesAndBodiesOutcome "fn f() { let a = [0; 2.0]; }"
      `shouldBe` rejectedWith (IncorrectArrayLengthType f64 (spanAt 1 22))

  test "a repeat count literal must fit usize" $
    signaturesAndBodiesOutcome "fn f() { let a = [0; 18446744073709551616]; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 18446744073709551616 usize (spanAt 1 22))

  test "a builtin repeat count is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let a = [1; measr]; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 22))

  test "a builtin length in a let annotation is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let a: [i32; qalloc] = []; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "qalloc" (spanAt 1 23))

  test "a repeated element must have the expected element type" $
    signaturesAndBodiesOutcome "fn f(x: i32) { let a: [bool; 2] = [x; 2]; }"
      `shouldBe` rejectedWith (TypeMismatch bool i32 (spanAt 1 36))

  test "a later use fixes a repeated element's type" $
    signaturesAndBodiesOutcome "fn f() { let a = [1; 2]; let b: [u8; 2] = a; }" `shouldBe` accepted

  test "a repeated element is range-checked against the type a later use fixes" $
    signaturesAndBodiesOutcome "fn f() { let a = [300; 2]; let b: [u8; 2] = a; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 300 u8 (spanAt 1 19))

  test "an expected element type solves a repeated empty array" $
    signaturesAndBodiesOutcome "fn f() { let a: [[i32; 0]; 2] = [[]; 2]; }" `shouldBe` accepted

  test "a qubit cannot be copied into a repeat expression" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> [qbit; 3] { [q; 3] }"
      `shouldBe` rejectedWith (RepeatedElementNotCopyable linearQbit (spanAt 1 31))

  test "a qubit cannot be copied into a repeat expression without an expected type" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let a = [q; 3]; }"
      `shouldBe` rejectedWith (RepeatedElementNotCopyable linearQbit (spanAt 1 26))

  test "a repeated element holding a qubit cannot be copied" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> [(qbit, i32); 2] { [(q, 1); 2] }"
      `shouldBe` rejectedWith (RepeatedElementNotCopyable (tuple [linearQbit, i32]) (spanAt 1 38))

  test "a qubit may fill a single repeated element" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> [qbit; 1] { [q; 1] }" `shouldBe` accepted

  test "a repeated element that a later use makes a qubit cannot be copied" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let e = []; let a = [e[i]; 3]; let b: [qbit; 0] = e; }"
      `shouldBe` rejectedWith (RepeatedElementNotCopyable linearQbit (spanAt 1 39))

  test "a repeated element that a later use makes classical can be copied" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let e = []; let a = [e[i]; 3]; let b: [i32; 0] = e; }" `shouldBe` accepted

  test "a repeated element holding a qubit is rejected once its other types are known" $
    signaturesAndBodiesOutcome "fn f(q: qbit, i: usize) { let e = []; let a = [(e[i], q); 3]; let b: [i32; 0] = e; }"
      `shouldBe` rejectedWith (RepeatedElementNotCopyable (tuple [i32, linearQbit]) (spanAt 1 48))

  test "a qubit reference cannot be copied into a repeat expression" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let rs = [q; 3]; }"
      `shouldBe` rejectedWith (RepeatedElementNotCopyable qbitRef (spanAt 1 28))

  test "a mutable reference cannot be copied into a repeat expression" $
    signaturesAndBodiesOutcome "fn f(r: &mut i32) { let rs = [r; 2]; }"
      `shouldBe` rejectedWith (RepeatedElementNotCopyable (refMut i32) (spanAt 1 31))

  test "a repeated element holding a reference to a value with a qubit cannot be copied" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, i32)) { let rs = [(p, 1); 2]; }"
      `shouldBe` rejectedWith (RepeatedElementNotCopyable (tuple [ref (tuple [bareQbit, i32]), i32]) (spanAt 1 35))

  test "a shared classical reference can be copied into a repeat expression" $
    signaturesAndBodiesOutcome "fn f(x: i32) { let rs = [&x; 3]; }" `shouldBe` accepted

  test "a shared reference to a mutable reference can be copied into a repeat expression" $
    signaturesAndBodiesOutcome "fn f(r: &mut i32) { let rs = [&r; 2]; }" `shouldBe` accepted

  -- A reference to qbit references is a qbit reference, so it is exclusive.
  test "a reference to qubit references cannot be copied into a repeat expression" $
    signaturesAndBodiesOutcome "fn f(rs: &[&qbit]) { let a = [rs; 2]; }"
      `shouldBe` rejectedWith (RepeatedElementNotCopyable (ref (slice qbitRef)) (spanAt 1 31))

  test "a repeated reference that a later use makes a qubit reference cannot be copied" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let e = []; let a = [&e[i]; 3]; let b: [qbit; 0] = e; }"
      `shouldBe` rejectedWith (RepeatedElementNotCopyable qbitRef (spanAt 1 39))

  test "a type mismatch after a repeated element that cannot be copied is reported first" $
    signaturesAndBodiesOutcome "fn f(r: &mut i32) { let rs = [r; 2]; let c: i32 = true; }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 51))

  test "a constant may be a repeat count" $
    signaturesAndBodiesOutcome "const N: u32 = 3; fn f() { let a: [i32; 3] = [0; N as usize]; }" `shouldBe` accepted

  test "a repeat count must have type usize" $
    signaturesAndBodiesOutcome "const N: i32 = 3; fn f() { let a = [0; N]; }"
      `shouldBe` rejectedWith (IncorrectArrayLengthType i32 (spanAt 1 40))

  test "a constant may size a local array annotation" $
    signaturesAndBodiesOutcome "const N: u64 = 4; fn f() { let c: [i32; N as usize] = [0; 4]; }" `shouldBe` accepted

  test "an empty array takes its element type from the annotation" $
    signaturesAndBodiesOutcome "fn f() { let a: [i32; 0] = []; }" `shouldBe` accepted

  test "a later use can fix an empty array's element type" $
    signaturesAndBodiesOutcome "fn f() { let a = []; let b: [i32; 0] = a; }" `shouldBe` accepted

  test "an empty array nothing constrains cannot be inferred" $
    signaturesAndBodiesOutcome "fn f() { let a = []; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 14))

  test "an unconstrained empty array outside a let is reported where it is written" $
    signaturesAndBodiesOutcome "fn f() { []; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 10))

  test "an unconstrained empty array is reported at the first let that binds it" $
    signaturesAndBodiesOutcome "fn f() { let a = []; let b = a; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 14))

  test "of two unconstrained empty arrays the first is reported" $
    signaturesAndBodiesOutcome "fn f() { let a = []; let b = []; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 14))

  test "two unconstrained empty arrays merged in either order are reported at the first" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let a = []; let b = []; let c = [a, b]; }"
      , "fn f() { let a = []; let b = []; let c = [b, a]; }" ]
      `shouldBe` [rejectedWith (CannotInferType (spanAt 1 14)), rejectedWith (CannotInferType (spanAt 1 14))]

  test "of several unconstrained groups the one holding the first empty array is reported" $
    signaturesAndBodiesOutcome "fn f() { let a = []; let b = []; let c = []; let d = [c, a]; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 14))

  test "an unconstrained empty array is reported at the first let whose type holds it, even when an assignment put it there" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let x; x = []; }"
      , "fn f() { let x; if true { x = []; } else { x = []; } let w = x; }"
      , "fn f() { let x; let y = []; x = y; }"
      , "fn f() { let x; let y = []; let c = [x, y]; }"
      , "fn f() { let x; x = ([], 5); let (a, b) = x; }" ]
      `shouldBe` replicate 5 (rejectedWith (CannotInferType (spanAt 1 14)))

  test "an operand whose type cannot be inferred is reported at the let that an assignment gave its type" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let x; x = []; let y = x[i].0; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 22))

  test "an invalid cast or a repeated element that cannot be copied is reported before a type that cannot be inferred" $
    ( signaturesAndBodiesOutcome "fn f(b: bool) { let x = b as f64; let v = []; }"
    , signaturesAndBodiesOutcome "fn f(b: bool) { let v = []; let x = b as f64; }"
    , signaturesAndBodiesOutcome "fn f(m: &mut i32) { let x = [m; 2]; let v = []; }"
    , signaturesAndBodiesOutcome "const C: f64 = { let w = []; true as f64 };"
    ) `shouldBe`
      ( rejectedWith (InvalidCast bool f64 (spanAt 1 25))
      , rejectedWith (InvalidCast bool f64 (spanAt 1 37))
      , rejectedWith (RepeatedElementNotCopyable (refMut i32) (spanAt 1 30))
      , rejectedWith (InvalidCast bool f64 (spanAt 1 30))
      )

  test "the first of two invalid casts is reported, also when a type cannot be inferred" $
    ( signaturesAndBodiesOutcome "fn f(b: bool) { let x = b as f64; let y = b as f32; }"
    , signaturesAndBodiesOutcome "fn f(b: bool) { let v = []; let x = b as f64; let y = b as f32; }"
    ) `shouldBe`
      ( rejectedWith (InvalidCast bool f64 (spanAt 1 25))
      , rejectedWith (InvalidCast bool f64 (spanAt 1 37))
      )

  test "a cast whose own source type cannot be inferred is reported as such" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let x = v[i] as f64; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 22))

  test "a value that would be a slice is reported at the let that holds it, not at an earlier one that refers to it" $
    ( signaturesAndBodiesOutcome "fn f() { let p; let x; p = &x; let s: &[i32] = p; }"
    , signaturesAndBodiesOutcome "fn f() { let p; let x; p = &mut x; let s: &mut [i32] = p; }"
    , signaturesAndBodiesOutcome "fn f() { let p; let x; p = (&x, 1); let s: &[i32] = p.0; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let p = []; let x; let q = [p, [&x; 0]]; let s: &[i32] = p[i]; }"
    ) `shouldBe`
      ( rejectedWith (UnsizedValue (slice i32) (spanAt 1 21))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 21))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 21))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 34))
      )

  test "a value that would be a slice is reported at the first of the lets that hold it" $
    signaturesAndBodiesOutcome "fn f() { let x; let y = (x, 1); let s: &[i32] = &x; }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 14))

  test "a local whose type becomes a tuple that holds a slice is reported at its let" $
    signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let x; let t = (y[a], 1); a = 0..2; x = t; }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 45))

  test "a type that cannot be inferred is reported at the let with a simpler type than a reference or a tuple" $
    ( signaturesAndBodiesOutcome "fn f() { let p; let x; p = &x; }"
    , signaturesAndBodiesOutcome "fn f() { let p; let x = []; p = &x; }"
    , signaturesAndBodiesOutcome "fn f() { let y = ([], 1); let x; x = y.0; }"
    ) `shouldBe`
      ( rejectedWith (CannotInferType (spanAt 1 21))
      , rejectedWith (CannotInferType (spanAt 1 21))
      , rejectedWith (CannotInferType (spanAt 1 31))
      )

  test "a type that cannot be inferred is reported at the first let when no later one has a simpler type" $
    ( signaturesAndBodiesOutcome "fn f() { let r = &[]; let q = &r; }"
    , signaturesAndBodiesOutcome "fn f() { let y = &[]; let z = (*y, 1); }"
    ) `shouldBe`
      ( rejectedWith (CannotInferType (spanAt 1 14))
      , rejectedWith (CannotInferType (spanAt 1 14))
      )

  test "an element that would be a slice is reported at the let that an assignment gave its array" $
    signaturesAndBodiesOutcome "fn f() { let x; x = []; for z in x { let r: &[i32] = &z; } }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 14))

  test "an expected array type reaches each element literal" $
    signaturesAndBodiesOutcome "fn f() { let a: [u8; 2] = [1, 255]; }" `shouldBe` accepted

  test "an element literal out of range for the expected element type is rejected at the literal" $
    signaturesAndBodiesOutcome "fn f() { let a: [u8; 2] = [1, 256]; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 256 u8 (spanAt 1 31))

  test "a repeated element out of range for the expected element type is rejected at the literal" $
    signaturesAndBodiesOutcome "fn f() { let a: [u8; 3] = [256; 3]; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 256 u8 (spanAt 1 28))

  test "integer and float elements do not join" $
    signaturesAndBodiesOutcome "fn f() { let a = [1, 2.0]; }"
      `shouldBe` rejectedWith (TypeMismatch i32 f64 (spanAt 1 22))

  test "an array literal is a coercion site for its function elements" $
    signaturesAndBodiesOutcome "classical fn inc(x: i32) -> i32 { x } fn f() { let fs: [fn(x: i32) -> i32; 2] = [inc, inc]; }"
      `shouldBe` accepted

  test "a stored array keeps its function element type" $
    signaturesAndBodiesOutcome "classical fn inc(x: i32) -> i32 { x } fn f() { let fs = [inc, inc]; let gs: [fn(x: i32) -> i32; 2] = fs; }"
      `shouldBe` rejectedWith (TypeMismatch (array (fnType EffectGeneral [i32] i32) 2) (array (fnType EffectClassical [i32] i32) 2) (spanAt 1 102))

  test "an inferred array joins the effects of its function elements" $
    signaturesAndBodiesOutcome "classical fn inc(x: i32) -> i32 { x } fn dec(x: i32) -> i32 { x } fn f() { let fs = [inc, dec]; let gs: [fn(x: i32) -> i32; 2] = fs; }"
      `shouldBe` accepted

  test "nested arrays share their element types" $
    signaturesAndBodiesOutcome "fn f() { let a = [1, 2]; let b = [a, [3, 4]]; let c: [[u8; 2]; 2] = b; }" `shouldBe` accepted

  test "an empty array does not satisfy a non-empty annotation" $
    signaturesAndBodiesOutcome "fn f() { let a: [i32; 2] = []; }"
      `shouldBe` rejectedWith (TypeMismatch (array i32 2) (array i32 0) (spanAt 1 28))

  test "a stored empty array does not satisfy a non-empty annotation" $
    signaturesAndBodiesOutcome "fn f() { let a = []; let b: [i32; 2] = a; }"
      `shouldBe` rejectedWith (TypeMismatch (array i32 2) (array i32 0) (spanAt 1 40))

  test "an array index has type usize" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3], i: usize) -> i32 { a[i] }" `shouldBe` accepted

  test "an index position fixes a loop variable to usize" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 4]) -> i32 { let mut s = 0; for i in 0..4 { s += a[i]; } s }"
      `shouldBe` accepted

  test "an index must be usize" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3], i: i32) -> i32 { a[i] }"
      `shouldBe` rejectedWith (TypeMismatch usize i32 (spanAt 1 38))

  test "a u32 value is not an index" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3], i: u32) -> i32 { a[i] }"
      `shouldBe` rejectedWith (TypeMismatch usize u32 (spanAt 1 38))

  test "an index that never finishes is rejected" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) -> i32 { a[return 1] }"
      `shouldBe` rejectedWith (TypeMismatch usize never (spanAt 1 30))

  test "an index of a slice that never finishes is rejected" $
    signaturesAndBodiesOutcome "fn f(s: &[i32]) -> i32 { s[loop { }] }"
      `shouldBe` rejectedWith (TypeMismatch usize never (spanAt 1 28))

  test "an index that is a local holding a value that never finishes is rejected unless other code decides its type" $
    ( signaturesAndBodiesOutcome "fn f(a: [i32; 3]) -> i32 { let i = return 1; a[i] }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 3]) -> i32 { let i = return 1; let j: usize = i; a[i] }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch usize never (spanAt 1 48))
      , accepted
      )

  test "an index of an assignment's target that never finishes is rejected" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let mut a = [0]; a[return 1] = 2; 3 }"
      `shouldBe` rejectedWith (TypeMismatch usize never (spanAt 1 36))

  test "an index of a compound assignment's target that never finishes is rejected" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let mut a = [0]; loop { a[break 2] += 2; } }"
      `shouldBe` rejectedWith (TypeMismatch usize never (spanAt 1 43))

  test "an index that returns before its value is accepted" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) -> i32 { a[{ return 1; 0 }] }" `shouldBe` accepted

  test "a range whose start never finishes selects a slice" $
    signaturesAndBodiesOutcome "fn f(a: &[i32]) -> i32 { let s: &[i32] = &a[(return 1)..]; 2 }" `shouldBe` accepted

  test "a range whose end never finishes selects a slice" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) -> i32 { let s: &[i32] = &a[..(return 1)]; 2 }" `shouldBe` accepted

  test "a range whose endpoints both never finish selects a slice, also when stored in a local" $
    signaturesAndBodiesOutcome "fn f(a: &mut [i32]) -> i32 { let r = (return 1)..=(return 2); let s: &mut [i32] = &mut a[r]; 2 }" `shouldBe` accepted

  test "a slice selected by a range that never finishes must still be used through a reference" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) -> i32 { let s = a[(return 1)..]; 2 }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 36))

  test "a usize local that never gets a value is an index" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) -> i32 { let i: usize = return 1; a[i] }" `shouldBe` accepted

  test "a constant index past the end is rejected" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) -> i32 { a[3] }"
      `shouldBe` rejectedWith (IndexOutOfBounds 3 3 (spanAt 1 28))

  test "only arrays and slices can be indexed" $
    signaturesAndBodiesOutcome "fn f(x: i32) -> i32 { x[0] }"
      `shouldBe` rejectedWith (NotIndexable i32 (spanAt 1 23))

  test "an index on an unconstrained integer is rejected with its default type" $
    signaturesAndBodiesOutcome "fn f() { let x = 5; let y = x[0]; }"
      `shouldBe` rejectedWith (NotIndexable i32 (spanAt 1 29))

  test "an index on a value whose type nothing fixes is reported where it was created" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let e = []; let x = e[i]; let y = x[0]; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 22))

  test "an array reference can be indexed" $
    signaturesAndBodiesOutcome "fn f(a: &[i32; 3]) -> i32 { a[0] }" `shouldBe` accepted

  test "an index fixes an unsuffixed literal local to usize" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) { let i = 1; let x = a[i]; let j: u8 = i; }"
      `shouldBe` rejectedWith (TypeMismatch u8 usize (spanAt 1 58))

  test "nested arrays can be indexed and sliced" $
    signaturesAndBodiesOutcome "fn f(a: [[i32; 2]; 3]) -> i32 { a[2][1] + a[1..][0][0] }" `shouldBe` accepted

  test "an element can be written through a mutable array reference" $
    signaturesAndBodiesOutcome "fn f(a: &mut [i32; 3]) { a[0] = 1; }" `shouldBe` accepted

  test "an unsuffixed length literal is inferred as usize" $
    signaturesAndBodiesOutcome "fn f() { let a: [bool; 3000000000]; }" `shouldBe` accepted

  test "an unsuffixed length literal may exceed u32" $
    signaturesAndBodiesOutcome "fn f() { let a: [bool; 4294967296]; }" `shouldBe` accepted

  test "an unsuffixed length literal must fit usize" $
    signaturesAndBodiesOutcome "fn f() { let a: [bool; 18446744073709551616]; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 18446744073709551616 usize (spanAt 1 24))

-- Slices (spec section 9)
sliceTests : List TestResult
sliceTests = Test.do
  test "an array can be sliced with every range form" $
    signaturesAndBodiesOutcome "fn f() { let a: [i32; 5] = [10, 20, 30, 40, 50]; let s1: &[i32] = &a[..]; let s2: &[i32] = &a[1..4]; let s3: &[i32] = &a[1..=3]; let s4: &[i32] = &a[2..]; let s5: &[i32] = &a[..3]; let s6: &[i32] = &a[..=3]; let s7 = &a[1..4]; }"
      `shouldBe` accepted

  test "a slice can be indexed and sliced again" $
    signaturesAndBodiesOutcome "fn f(s: &[i32]) -> i32 { let x = s[0]; let mid: &[i32] = &s[1..3]; x + mid[0] }"
      `shouldBe` accepted

  test "a mutable slice of a mutable array can be written" $
    signaturesAndBodiesOutcome "fn f() { let mut m: [i32; 5] = [10, 20, 30, 40, 50]; let w: &mut [i32] = &mut m[1..4]; w[0] = 99; }"
      `shouldBe` accepted

  test "a write through a shared slice is rejected" $
    signaturesAndBodiesOutcome "fn f() { let mut m: [i32; 5] = [10, 20, 30, 40, 50]; let r: &[i32] = &m[..]; r[0] = 0; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 78))

  test "an unsized slice place cannot be assigned" $
    signaturesAndBodiesOutcome "fn f(a: &mut [i32], s: &[i32]) { a[0..2] = *s; }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 34))

  test "a range index must be used through a reference" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { let s = a[1..3]; }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 29))

  test "a local cannot hold a slice inside a tuple" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) { let t = (a[0..1], 1); }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 30))

  test "a statement cannot discard a slice by value" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { a[1..3]; }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 21))

  -- `_` stores nothing, so the slice is never held by value.
  test "a wildcard let accepts a slice by value" $
    ( signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { let _ = a[1..3]; }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { let (_) = a[1..3]; }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { let _ = a[..][1..3]; }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { let r = 1..3; let _ = a[r]; }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32]) { let _ = *s; }"
    , signaturesAndBodiesOutcome "fn f(ms: &[&mut [i32]]) { let _ = *ms[0]; }"
    , signaturesAndBodiesOutcome "fn f(qs: [qbit; 3]) { let _ = qs[0..2]; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted, accepted, accepted, accepted)

  test "a wildcard let accepts a slice that only later code finds" $
    ( signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let _ = y[a]; a = 0..2; }"
    , signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let b = &y[a]; let _ = *b; a = 0..2; }"
    , signaturesAndBodiesOutcome "fn f() { let v = []; let _ = v[..]; let d: [i32; 0] = v; }"
    ) `shouldBe` (accepted, accepted, accepted)

  -- The value moves through the block, the branch, the break, the tuple or the array first.
  test "a wildcard let does not accept a slice that a part of its initializer holds by value" $
    ( signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { let _ = { a[1..3] }; }"
    , signaturesAndBodiesOutcome "fn f(c: bool, s: &[i32]) { let _ = if c { *s } else { *s }; }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32]) { let _ = loop { break *s; }; }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32]) { let _ = (*s, 1); }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32]) { let _ = [*s]; }"
    ) `shouldBe`
      ( rejectedWith (UnsizedValue (slice i32) (spanAt 1 31))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 43))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 40))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 28))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 28))
      )

  test "a pattern around a wildcard does not accept a slice by value" $
    ( signaturesAndBodiesOutcome "fn f(s: &[i32]) { let (_, _) = (*s, 1); }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32]) { let [_] = *s; }"
    ) `shouldBe`
      ( rejectedWith (UnsizedValue (slice i32) (spanAt 1 33))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 29))
      )

  test "the other rules still apply to the initializer of a wildcard let" $
    ( signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { let _ = a[2..6]; }"
    , signaturesAndBodiesOutcome "fn f() { let e = []; let _ = e[..]; }"
    , signaturesAndBodiesOutcome "fn f(r: &i32) { let _ = -{ r }; }"
    ) `shouldBe`
      ( rejectedWith (IndexOutOfBounds 6 5 (spanAt 1 29))
      , rejectedWith (CannotInferType (spanAt 1 14))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 25))
      )

  test "a wildcard let may be annotated with a slice type" $
    ( signaturesAndBodiesOutcome "fn f() { let _: [i32]; }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { let _: [i32] = a[1..3]; }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { let (_): ([i32]) = a[1..3]; }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32]) { let _: [i32] = *s; }"
    , signaturesAndBodiesOutcome "fn f(n: [[i32; 2]; 3]) { let _: [[i32; 2]] = n[1..]; }"
    , signaturesAndBodiesOutcome "fn f(ms: &[&mut [i32]]) { let _: [&mut [i32]] = ms[..]; }"
    , signaturesAndBodiesOutcome "fn f(qs: [qbit; 3]) { let _: [qbit] = qs[0..2]; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted, accepted, accepted, accepted)

  test "the slice type of a wildcard let decides the open parts of its initializer's type" $
    ( signaturesAndBodiesOutcome "fn f() { let _: [u8] = [1, 2][..]; }"
    , signaturesAndBodiesOutcome "fn f() { let _: [u8] = [1, 300][..]; }"
    , signaturesAndBodiesOutcome "fn f() { let v = []; let _: [i32] = v[..]; let x: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f() { let v = []; let _: [i32] = v[..]; let x: [bool; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let _: [i32] = y[a]; a = 0..2; }"
    , signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let _: [i32] = y[a]; a = 0; }"
    ) `shouldBe`
      ( accepted
      , rejectedWith (IntegerLiteralOutOfRange 300 u8 (spanAt 1 28))
      , accepted
      , rejectedWith (TypeMismatch (array bool 0) (array i32 0) (spanAt 1 63))
      , accepted
      , rejectedWith (TypeMismatch (slice i32) i32 (spanAt 1 56))
      )

  test "a slice type annotates only a wildcard, and its element type must be sized" $
    ( signaturesAndBodiesOutcome "fn f(s: &[i32]) { let x: [i32] = *s; }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32]) { let [_]: [i32] = *s; }"
    , signaturesAndBodiesOutcome "fn f() { let _: ([i32], i32); }"
    , signaturesAndBodiesOutcome "fn f() { let _: [[i32]]; }"
    , signaturesAndBodiesOutcome "fn f() { let _: [affine qbit]; }"
    ) `shouldBe`
      ( rejectedWith (UnsizedValue (slice i32) (spanAt 1 26))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 28))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 18))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 18))
      , rejectedWith (UnsupportedFeature "affine" (spanAt 1 18))
      )

  test "the initializer of a wildcard let with a slice type must have that type, without a coercion" $
    ( signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { let _: [i32] = a; }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32]) { let _: [i32] = s; }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32]) { let _: [i64] = *s; }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { let _: [i32] = a[0]; }"
    , signaturesAndBodiesOutcome "fn f(rs: &[&[i32; 2]]) { let _: [&[i32]] = rs[..]; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch (slice i32) (array i32 5) (spanAt 1 36))
      , rejectedWith (TypeMismatch (slice i32) (ref (slice i32)) (spanAt 1 34))
      , rejectedWith (TypeMismatch (slice i64) (slice i32) (spanAt 1 34))
      , rejectedWith (TypeMismatch (slice i32) i32 (spanAt 1 36))
      , rejectedWith (TypeMismatch (slice (ref (slice i32))) (slice (ref (array i32 2))) (spanAt 1 44))
      )

  -- A slice type expected of a block, a branch or a break must not let it hold a slice.
  test "a wildcard let with a slice type does not accept a slice that is held by value" $
    ( signaturesAndBodiesOutcome "fn f(s: &[i32]) { let _: [i32] = { *s }; }"
    , signaturesAndBodiesOutcome "fn f(c: bool, s: &[i32]) { let _: [i32] = if c { *s } else { *s }; }"
    , signaturesAndBodiesOutcome "fn f(c: bool, s: &[i32]) { let _: [i32] = if c { return } else { *s }; }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32]) { let _: [i32] = loop { break *s; }; }"
    , signaturesAndBodiesOutcome "fn f() { let _: [i32] = return; }"
    , signaturesAndBodiesOutcome "fn f() { let _: [i32] = { return; }; }"
    , signaturesAndBodiesOutcome "fn f() { let x; let _: [i32] = x; }"
    ) `shouldBe`
      ( rejectedWith (UnsizedValue (slice i32) (spanAt 1 36))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 50))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 66))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 47))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 25))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 25))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 14))
      )

  test "a temporary tuple cannot hold a slice" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) -> i32 { (a[1..3], 1).1 }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 29))

  test "an array cannot hold a slice" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) -> i32 { [a[1..3]][0][0] }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 29))

  test "a repeated element cannot be a slice" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) -> i32 { [a[1..3]; 2][0][0] }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 29))

  test "a range start cannot be a slice" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { let r = a[0..1]..a[1..2]; }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 29))

  test "a range end cannot be a slice" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { let r = ..a[1..2]; }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 31))

  test "a slice by value whose element type nothing fixes is reported where that type was created" $
    signaturesAndBodiesOutcome "fn f() { let e = []; e[..]; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 14))

  test "a range end cannot make an open start's type a slice" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5], i: usize) { let e = []; let r = e[i]..a[1..2]; }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 35))

  test "a reference annotation cannot make a local without a type a slice" $
    signaturesAndBodiesOutcome "fn f() { let x; let r: &[i32] = &x; }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 14))

  test "a reference annotation cannot make an empty array's element a slice" $
    signaturesAndBodiesOutcome "fn f() { let a = []; for x in a { let r: &[i32] = &x; } }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 14))

  test "an empty array's element may become a reference to a slice" $
    signaturesAndBodiesOutcome "fn f() { let e = []; let r: [&[i32]; 0] = e; }" `shouldBe` accepted

  test "an element of a slice is an ordinary value" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { a[1..3][0]; let t = (a[0], a[1..3][0]); }" `shouldBe` accepted

  test "an if branch cannot produce a slice by value" $
    signaturesAndBodiesOutcome "fn f(c: bool, a: [i32; 5]) -> i32 { (if c { a[0..2] } else { a[1..3] })[0] }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 45))

  test "a block cannot produce a slice by value" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) -> i32 { ({ a[0..2] })[0] }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 31))

  test "a slice held by value is reported where it is, not where an earlier value of open type is" $
    ( signaturesAndBodiesOutcome "fn f(s: &[i32]) { let a = [loop { }, *s]; }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32], y: [i32; 3]) { let mut i = return; let a = [y[i], *s]; i = 0..2; }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32], y: [i32; 3]) { let mut i = return; let r = y[i]..*s; i = 0..2; }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32]) { let a = [return, loop { break *s; }]; }"
    ) `shouldBe`
      ( rejectedWith (UnsizedValue (slice i32) (spanAt 1 38))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 67))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 66))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 49))
      )

  test "a loop cannot break with a slice by value" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) -> i32 { (loop { break a[0..2]; })[0] }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 42))

  test "branches and breaks may produce slice elements" $
    signaturesAndBodiesOutcome "fn f(c: bool, a: [i32; 5]) -> i32 { let x = if c { a[0..2][0] } else { a[1] }; loop { break a[0..2][1] + x; } }"
      `shouldBe` accepted

  test "a literal slice end past the array's length is rejected" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) -> i32 { a[2..6][0] }"
      `shouldBe` rejectedWith (IndexOutOfBounds 6 5 (spanAt 1 28))

  test "an inclusive literal slice end at the array's length is rejected" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) -> i32 { a[..=5][0] }"
      `shouldBe` rejectedWith (IndexOutOfBounds 5 5 (spanAt 1 28))

  test "a literal slice start past the array's length is rejected" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) -> i32 { a[4..][0] }"
      `shouldBe` rejectedWith (IndexOutOfBounds 4 3 (spanAt 1 28))

  test "a dynamic start still allows checking a literal inclusive end" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3], i: usize) { let s = &a[i..=3]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 3 3 (spanAt 1 40))

  test "a dynamic end still allows checking a literal start" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3], i: usize) { let s = &a[4..i]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 4 3 (spanAt 1 40))

  test "a literal slice range running backwards is rejected" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) -> i32 { a[3..1][0] }"
      `shouldBe` rejectedWith (BackwardsRange 3 RangeExclusive 1 (spanAt 1 30))

  test "an inclusive slice range ending just before its start is empty" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) -> i32 { a[3..=2][0] }" `shouldBe` accepted

  test "an inclusive slice range ending further before its start runs backwards" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) -> i32 { a[3..=1][0] }"
      `shouldBe` rejectedWith (BackwardsRange 3 RangeInclusive 1 (spanAt 1 30))

  test "literal slice bounds may reach the array's length" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) -> i32 { a[3..][0] + a[0..3][0] + a[..=2][0] }" `shouldBe` accepted

  test "slice indexes are checked at run time" $
    signaturesAndBodiesOutcome "fn f(s: &[i32]) -> i32 { s[7] + s[1..9][0] }" `shouldBe` accepted

  test "a slice range past the array's end is rejected" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { let s = &a[2..6]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 6 5 (spanAt 1 30))

  test "an inclusive slice end at the length is out of bounds" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { let s = &a[..=5]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 5 5 (spanAt 1 30))

  test "a slice range must not run backwards" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) { let s = &a[3..1]; }"
      `shouldBe` rejectedWith (BackwardsRange 3 RangeExclusive 1 (spanAt 1 32))

  test "a literal slice start past the length is reported before an end past it and before a backwards range" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) { let s = &a[5..4]; }"
      `shouldBe` rejectedWith (IndexOutOfBounds 5 3 (spanAt 1 30))

  test "an index or slice endpoint beyond the usize range is reported at the literal, not as out of bounds" $
    [ signaturesAndBodiesOutcome "fn f(a: [i32; 3]) -> i32 { a[18446744073709551616] }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 3]) -> i32 { a[18446744073709551616usize] }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 3]) { let s = &a[18446744073709551616..2]; }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 3]) { let s = &a[1..=18446744073709551616usize]; }" ]
      `shouldBe`
      [ rejectedWith (IntegerLiteralOutOfRange 18446744073709551616 usize (spanAt 1 30))
      , rejectedWith (IntegerLiteralOutOfRange 18446744073709551616 usize (spanAt 1 30))
      , rejectedWith (IntegerLiteralOutOfRange 18446744073709551616 usize (spanAt 1 32))
      , rejectedWith (IntegerLiteralOutOfRange 18446744073709551616 usize (spanAt 1 36)) ]

  test "a qubit slice lends its qubits in place" $
    signaturesAndBodiesOutcome "fn f() { let qs: [qbit; 4] = qalloc(4); let qv: &[qbit] = &qs[..]; H(&qv[0]); CX(&qv[1], &qv[2]); discard(qs); }"
      `shouldBe` accepted

  test "an array reference coerces to a slice at a call" $
    signaturesAndBodiesOutcome "classical fn first(xs: &[i32]) -> i32 { xs[0] } fn f() -> i32 { let a = [1, 2, 3]; first(&a) }"
      `shouldBe` accepted

  test "an owned array does not coerce to a slice reference" $
    signaturesAndBodiesOutcome "classical fn first(xs: &[i32]) -> i32 { xs[0] } fn f() -> i32 { let a = [1, 2, 3]; first(a) }"
      `shouldBe` rejectedWith (TypeMismatch (ref (slice i32)) (array i32 3) (spanAt 1 90))

-- Ranges (spec section 31)
rangeTests : List TestResult
rangeTests = Test.do
  test "ranges are values" $
    signaturesAndBodiesOutcome "fn f(a: i32, b: i32) { let r1 = a..b; let r2 = a..=b; let r3 = 1..; let r4 = ..5; let r5 = ..=5; }"
      `shouldBe` accepted

  test "each range form records its shape" $
    bimap show (\typeTables => map (\bindingName => localBindingTypes bindingName typeTables) ["r1", "r2", "r3", "r4", "r5"])
      (signaturesAndBodiesTables "fn f(a: i32, b: i32) { let r1 = a..b; let r2 = a..=b; let r3 = 1..; let r4 = ..5; let r5 = ..=5; }")
      `shouldBe` Right
        [ [range (BoundedRange RangeExclusive) i32]
        , [range (BoundedRange RangeInclusive) i32]
        , [range FromRange i32]
        , [range (ToRange RangeExclusive) i32]
        , [range (ToRange RangeInclusive) i32]
        ]

  test "range endpoints must have one type" $
    signaturesAndBodiesOutcome "fn f(a: i32, b: i64) { let r = a..b; }"
      `shouldBe` rejectedWith (TypeMismatch i32 i64 (spanAt 1 35))

  test "range endpoints with different suffixes are rejected at the end" $
    signaturesAndBodiesOutcome "fn f() { let r = 0u8..2i32; }"
      `shouldBe` rejectedWith (TypeMismatch u8 i32 (spanAt 1 23))

  -- The two u8 expressions are the start `a` and the literal end `3`.
  test "a range's literal end takes the start's type" $
    bimap show (\typeTables => length (filter (== u8) (values typeTables.expressionTypes)))
      (signaturesAndBodiesTables "fn f(a: u8) { let r = a..3; }")
      `shouldBe` Right 2

  test "a range's literal end must fit the start's type" $
    signaturesAndBodiesOutcome "fn f(a: u8) { let r = a..300; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 300 u8 (spanAt 1 26))

  test "a range's literal start takes the end's type" $
    bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(a: u8) { let r = 0..a; }")
      `shouldBe` Right [range (BoundedRange RangeExclusive) u8]

  test "range endpoints need not be integers" $
    signaturesAndBodiesOutcome "fn f(b: bit) { let r1 = true..false; let r2 = 1.0..2.5; let r3 = ..b; }"
      `shouldBe` accepted

  test "a full range is a usize range" $
    bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f() { let r = ..; }")
      `shouldBe` Right [range FullRange usize]

  test "ranges of the same shape join" $
    bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(c: bool) { let r = if c { 0..2 } else { 1..3 }; }")
      `shouldBe` Right [range (BoundedRange RangeExclusive) i32]

  test "ranges of different shapes do not join" $
    signaturesAndBodiesOutcome "fn f(c: bool) { let r = if c { 0..2 } else { 1..=3 }; }"
      `shouldBe` rejectedWith (TypeMismatch (range (BoundedRange RangeExclusive) i32) (range (BoundedRange RangeInclusive) i32) (spanAt 1 46))

  test "a range is not its element type" $
    signaturesAndBodiesOutcome "fn f() { let x = 0..2; let y: i32 = x; }"
      `shouldBe` rejectedWith (TypeMismatch i32 (range (BoundedRange RangeExclusive) i32) (spanAt 1 37))

  test "a range whose start is ! takes the end's type" $
    bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f() -> i32 { let r = (return 1)..5u8; }")
      `shouldBe` Right [range (BoundedRange RangeExclusive) u8]

  test "a range end of type ! fits the start's type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let r = 0..(return 1); }" `shouldBe` accepted

  test "a range whose start is ! still cannot hold a slice" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 5]) -> i32 { let r = (return 1)..a[1..2]; }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 48))

  test "rev reverses a range with both endpoints" $
    signaturesAndBodiesOutcome "fn f(n: u32) { let r = rev(0..n); }" `shouldBe` accepted

  test "rev requires a range with both endpoints" $
    signaturesAndBodiesOutcome "fn f() { let r = rev(1..); }"
      `shouldBe` rejectedWith (MissingRangeEndpoint "rev" (spanAt 1 22))

inferenceOccursCheckTests : List TestResult
inferenceOccursCheckTests = Test.do
  -- `x` has the type [e; 0] for an open element type e, so checking the element
  -- `x` against e would make e contain itself.
  test "an inferred array element type cannot contain itself" $
    signaturesAndBodiesOutcome "fn f() { let mut x = []; x = [x; 0]; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 31))

  -- `e[i]` has e's open element type, and `e` has the type [that element; 0], so the
  -- element type would contain itself. The occurs check reports it where the two
  -- element types meet, at the second element, not at a let as writeback would.
  test "an array element type cannot contain itself" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let e = []; let x = [e[i], e]; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 45))

-- Indexing uses a range value, not only the range expression's syntax, and
-- an exclusive slice endpoint may equal the array length (spec section 9).
storedRangeIndexTests : List TestResult
storedRangeIndexTests = Test.do
  test "indexing constrains a stored range's open integer endpoints to usize" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) { let r = 0..2; let s: &[i32] = &a[r]; }"
      `shouldBe` accepted

  test "an open range stored in a local can slice an array" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) { let r = 1..; let s: &[i32] = &a[r]; }"
      `shouldBe` accepted

  test "a reversed range stored in a local cannot index an array" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) { let r = rev(0usize..2usize); let s = &a[r]; }"
      `shouldBe` rejectedWith (TypeMismatch usize (range (ReversedRange RangeExclusive) usize) (spanAt 1 61))

  test "empty slices may start at the array's end" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) { let s: &[i32] = &a[3..3]; let t: &[i32] = &a[3..]; }"
      `shouldBe` accepted

  test "an empty array can be borrowed as an empty slice" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 0]) { let s: &[i32] = &a[0..0]; let t: &[i32] = &a[..]; }"
      `shouldBe` accepted

  test "indexing makes a stored open range a usize range" $
    bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(a: [i32; 3]) -> i32 { let r = 1..; a[r][0] }")
      `shouldBe` Right [range FromRange usize]

  test "a stored range with non-usize endpoints cannot index an array" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) -> i32 { let r = 0u64..2u64; a[r][0] }"
      `shouldBe` rejectedWith (TypeMismatch (range (BoundedRange RangeExclusive) usize) (range (BoundedRange RangeExclusive) u64) (spanAt 1 50))

-- The fixed 64-bit target still gives usize its own type and inference rules.
usizeTests : List TestResult
usizeTests = Test.do
  test "usize literals span the full 64-bit range outside length positions" $
    signaturesAndBodiesOutcome "fn f() { let zeroCount: usize = 0; let high: usize = 18446744073709551615; let suffixed = 18446744073709551615usize; }"
      `shouldBe` accepted

  test "an oversized usize suffix is rejected outside a length position" $
    signaturesAndBodiesOutcome "fn f() { let n = 18446744073709551616usize; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 18446744073709551616 usize (spanAt 1 18))

  test "an oversized unsuffixed value cannot take a usize annotation" $
    signaturesAndBodiesOutcome "fn f() { let n: usize = 18446744073709551616; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 18446744073709551616 usize (spanAt 1 25))

  test "usize context does not change an unrelated integer literal default" $
    signaturesAndBodiesOutcome "fn f() { let huge = 3000000000; let a = [0; 2]; let x = a[0]; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 3000000000 i32 (spanAt 1 21))

  test "usize is distinct from u64 when returning a value" $
    signaturesAndBodiesOutcome "fn f(n: usize) -> u64 { n }"
      `shouldBe` rejectedWith (TypeMismatch u64 usize (spanAt 1 25))

  test "u64 is distinct from usize when returning a value" $
    signaturesAndBodiesOutcome "fn f(n: u64) -> usize { n }"
      `shouldBe` rejectedWith (TypeMismatch usize u64 (spanAt 1 25))

  test "arithmetic does not mix usize and u64 implicitly" $
    signaturesAndBodiesOutcome "fn f(a: usize, b: u64) { let n = a + b; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" usize u64 (spanAt 1 34))

  test "usize values cannot be negated" $
    signaturesAndBodiesOutcome "fn f(n: usize) { let x = -n; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "-" usize (spanAt 1 26))

  test "usize has integer arithmetic comparisons and bitwise operators" $
    signaturesAndBodiesOutcome "fn f(a: usize, b: usize, shift: i32) -> usize { let sum = a + b; let diff = a - b; let productValue = a * b; let quotient = a / b; let rest = a % b; let bits = (a & b) | (a ^ b); let inverse = !a; let left = a << shift; let right = a >> shift; let comparison: bool = a < b && a != b; sum + diff + productValue + quotient + rest + bits + inverse + left + right }"
      `shouldBe` accepted

  test "usize compound assignments retain their type" $
    signaturesAndBodiesOutcome "fn f(n: usize, shift: i32) -> usize { let mut x: usize = 8; x += n; x -= n; x *= n; x /= n; x %= n; x &= n; x |= n; x ^= n; x <<= shift; x >>= shift; x }"
      `shouldBe` accepted

  test "usize conversions require explicit casts in both directions" $
    signaturesAndBodiesOutcome "fn f(n: usize, m: u64) { let a: u64 = n as u64; let b: usize = m as usize; let c: usize = 5u8 as usize; let d: u8 = n as u8; let e: f64 = n as f64; let g: usize = e as usize; }"
      `shouldBe` accepted

  test "u64 is not an array index on a 64-bit target" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3], i: u64) -> i32 { a[i] }"
      `shouldBe` rejectedWith (TypeMismatch usize u64 (spanAt 1 38))

  test "a u32 constant is not implicitly converted to a repeat count" $
    signaturesAndBodiesOutcome "const N: u32 = 3; fn f() { let a = [0; N]; }"
      `shouldBe` rejectedWith (IncorrectArrayLengthType u32 (spanAt 1 40))

  test "a u64 constant is not implicitly converted to a local array length" $
    signaturesAndBodiesOutcome "const N: u64 = 3; fn f() { let a: [i32; N]; }"
      `shouldBe` rejectedWith (IncorrectArrayLengthType u64 (spanAt 1 41))

  test "qalloc counts require usize even when u64 has the same width" $
    signaturesAndBodiesOutcome "const N: u64 = 2; fn f() { let qs = qalloc(N); discard(qs); }"
      `shouldBe` rejectedWith (IncorrectArrayLengthType u64 (spanAt 1 44))

  test "usize constants size annotations repeat expressions and qalloc" $
    signaturesAndBodiesOutcome "const N: usize = 2; fn f() { let a: [i32; N] = [0; N]; let qs: [qbit; N] = qalloc(N); discard(qs); }"
      `shouldBe` accepted

  test "len returns usize rather than the equally wide u64" $
    signaturesAndBodiesOutcome "fn f(a: &[i32]) -> u64 { len(a) }"
      `shouldBe` rejectedWith (TypeMismatch u64 usize (spanAt 1 26))

  test "a stored u64 range cannot index an array" $
    rejected (signaturesAndBodiesOutcome "fn f(a: [i32; 3]) { let r = 0u64..2u64; let s = &a[r]; }")
      `shouldBe` True

  test "an explicitly typed u32 slice endpoint is not usize" $
    rejected (signaturesAndBodiesOutcome "fn f(a: [i32; 3], end: u32) { let s = &a[..end]; }")
      `shouldBe` True

  test "explicit usize endpoints support each slice range form" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) { let s: &[i32] = &a[0usize..2usize]; let t: &[i32] = &a[1usize..=2usize]; let u: &[i32] = &a[..2usize]; let v: &[i32] = &a[1usize..]; }"
      `shouldBe` accepted

  test "an inclusive usize maximum endpoint cannot wrap to an empty slice" $
    rejected (signaturesAndBodiesOutcome "fn f(a: [i32; 0]) { let s = &a[..=18446744073709551615usize]; }")
      `shouldBe` True

-- The type of an array length, repeat count or qubit count. Each test checks the
-- count of `qalloc` as pass B checks any length; see checkQallocCountInsideLoopInFunctionBody.
arrayLengthTypeTests : List TestResult
arrayLengthTypeTests = Test.do
  test "an unsuffixed literal length has type usize" $
    committedArrayLengthType "fn f() -> i32 { loop { qalloc(3); } }" `shouldBe` Right (Just usize)

  test "arithmetic on unsuffixed literals has type usize as a length" $
    committedArrayLengthType "fn f() -> i32 { loop { qalloc(2 + 2); } }" `shouldBe` Right (Just usize)

  test "a usize constant can be a length" $
    arrayLengthOutcome "const N: usize = 3; fn f() -> i32 { loop { qalloc(N); } }" `shouldBe` accepted

  test "a u64 length is not converted to usize" $
    arrayLengthOutcome "const N: u64 = 3; fn f() -> i32 { loop { qalloc(N); } }"
      `shouldBe` rejectedWith (IncorrectArrayLengthType u64 (spanAt 1 49))

  test "a suffixed literal length must have the suffix usize" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc(3u8); } }"
      `shouldBe` rejectedWith (IncorrectArrayLengthType u8 (spanAt 1 31))

  test "a bool is not a length" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc(true); } }"
      `shouldBe` rejectedWith (IncorrectArrayLengthType bool (spanAt 1 31))

  test "an unsuffixed float literal is not a length" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc(2.0); } }"
      `shouldBe` rejectedWith (IncorrectArrayLengthType f64 (spanAt 1 31))

  test "the unit value is not a length" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc(()); } }"
      `shouldBe` rejectedWith (IncorrectArrayLengthType unit (spanAt 1 31))

  test "an array length whose type has an open part is not a usize" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc([]); } }"
      `shouldBe` rejectedWith (IncorrectArrayLengthType (array unknown 0) (spanAt 1 31))

  test "an unsuffixed literal length must fit usize" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc(18446744073709551616); } }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 18446744073709551616 usize (spanAt 1 31))

  test "a suffixed literal length's wrong type is reported before its range" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc(256u8); } }"
      `shouldBe` rejectedWith (IncorrectArrayLengthType u8 (spanAt 1 31))

  test "a suffixed literal inside a length must fit its own type" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc(256u8 as usize); } }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 256 u8 (spanAt 1 31))

  test "a negated literal is not a length" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc(-1); } }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "-" usize (spanAt 1 31))

  test "a mismatch inside a length keeps its own diagnostic" $
    arrayLengthOutcome "const fn size(x: u32) -> usize { 3 } fn f() -> i32 { loop { qalloc(size(true)); } }"
      `shouldBe` rejectedWith (TypeMismatch u32 bool (spanAt 1 73))

  test "a reference to a usize is a mismatch inside the operand of a ! or - in a length" $
    map arrayLengthOutcome
      [ "const N: usize = !3; fn f() -> i32 { loop { qalloc(!{ &N }); } }"
      , "const N: usize = !3; fn f() -> i32 { loop { qalloc(!!{ &N }); } }"
      , "const N: usize = !3; fn f() -> i32 { loop { qalloc(!{ !{ &N } }); } }"
      , "const N: usize = !3; fn f() -> i32 { loop { qalloc(!if true { &N } else { &N }); } }"
      , "const N: usize = !3; fn f() -> i32 { loop { qalloc(!loop { break &N; }); } }"
      , "const I: i32 = 3; fn f() -> i32 { loop { qalloc(-{ &I }); } }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch usize (ref usize) (spanAt 1 55))
      , rejectedWith (TypeMismatch usize (ref usize) (spanAt 1 56))
      , rejectedWith (TypeMismatch usize (ref usize) (spanAt 1 58))
      , rejectedWith (TypeMismatch usize (ref usize) (spanAt 1 63))
      , rejectedWith (TypeMismatch usize (ref usize) (spanAt 1 66))
      , rejectedWith (TypeMismatch usize (ref i32) (spanAt 1 52)) ]

  test "the operand of a ! in a length must be a usize wherever the length is written" $
    map signaturesAndBodiesOutcome
      [ "const N: usize = !3; fn f(a: [i32; !{ &N }]) {}"
      , "const N: usize = !3; fn f() { let a: [i32; !{ &N }]; }"
      , "const N: usize = !3; fn f() { let a = [0; !{ &N }]; }"
      , "const N: usize = !3; fn f() { let qs = qalloc(!{ &N }); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch usize (ref usize) (spanAt 1 39))
      , rejectedWith (TypeMismatch usize (ref usize) (spanAt 1 47))
      , rejectedWith (TypeMismatch usize (ref usize) (spanAt 1 46))
      , rejectedWith (TypeMismatch usize (ref usize) (spanAt 1 50)) ]

  test "a ! in a length reads a usize, also through a reference that is no block" $
    map signaturesAndBodiesOutcome
      [ "const N: usize = !3; fn f() { let qs: [qbit; 3] = qalloc(!N); }"
      , "const N: usize = !3; fn f() { let qs: [qbit; 3] = qalloc(!{ N }); }"
      , "const N: usize = !3; fn f() { let qs: [qbit; 3] = qalloc(!&N); }"
      , "fn f() { let qs: [qbit; 3] = qalloc(!{ 18446744073709551612 }); }" ]
      `shouldBe` replicate 4 accepted

  test "a ! of another type is still no usize length" $
    map arrayLengthOutcome
      [ "fn f() -> i32 { loop { qalloc(!3u8); } }"
      , "fn f() -> i32 { loop { qalloc(!{ 3u8 }); } }"
      , "fn f() -> i32 { loop { qalloc(!true); } }" ]
      `shouldBe`
      [ rejectedWith (IncorrectArrayLengthType u8 (spanAt 1 31))
      , rejectedWith (TypeMismatch usize u8 (spanAt 1 34))
      , rejectedWith (IncorrectArrayLengthType bool (spanAt 1 31)) ]

  test "a block's tail of another type is a mismatch at the tail" $
    arrayLengthOutcome "const N: u64 = 3; fn f() -> i32 { loop { qalloc({ N }); } }"
      `shouldBe` rejectedWith (TypeMismatch usize u64 (spanAt 1 51))

  test "an if branch of another type is a mismatch at the branch's value" $
    arrayLengthOutcome "const N: u8 = 3; fn f() -> i32 { loop { qalloc(if true { 4 } else { N }); } }"
      `shouldBe` rejectedWith (TypeMismatch usize u8 (spanAt 1 69))

  test "a break value of another type is a mismatch at the value" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc(loop { break 3u8; }); } }"
      `shouldBe` rejectedWith (TypeMismatch usize u8 (spanAt 1 44))

  test "a block, an if or a loop that gives a length no value is a mismatch with ()" $
    map arrayLengthOutcome
      [ "fn f() -> i32 { loop { qalloc({ 3; }); } }"
      , "fn f() -> i32 { loop { qalloc(if true { }); } }"
      , "fn f() -> i32 { loop { qalloc(loop { break; }); } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch usize unit (spanAt 1 31))
      , rejectedWith (TypeMismatch usize unit (spanAt 1 31))
      , rejectedWith (TypeMismatch usize unit (spanAt 1 38))
      ]

  test "a length that never produces a value has no wrong type" $
    map arrayLengthOutcome
      [ "fn f() -> i32 { loop { qalloc((loop {}, 1).0); } }"
      , "fn f() -> i32 { loop { qalloc(!loop {}); } }"
      , "fn f() -> i32 { loop { qalloc(!{ loop {} }); } }"
      , "fn f() -> i32 { loop { qalloc(loop {}); } }"
      , "fn f() -> i32 { loop { qalloc({ loop {} }); } }"
      , "fn f() -> i32 { loop { qalloc(if true { loop {} } else { 2 }); } }"
      ] `shouldBe` replicate 6 accepted

-- A length is checked apart from the body it is written in. Post-parse validation rejects a
-- jump out of an array length or a repeat count, so only a `qalloc` count can hold one here.
isolatedConstContextTests : List TestResult
isolatedConstContextTests = Test.do
  test "a loop inside a constant expression keeps its own break and continue" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc({ let mut k = 0; while k < 3 { k += 1; if k == 2 { continue; } } loop { break; } k }); } }" `shouldBe` accepted

  test "break cannot leave a constant expression for the body around it" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc({ break; 3 }); } }"
      `shouldBe` rejectedWith (InvalidConstantControlFlow "break" (spanAt 1 33))

  test "continue cannot leave a constant expression for the body around it" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc({ continue; 3 }); } }"
      `shouldBe` rejectedWith (InvalidConstantControlFlow "continue" (spanAt 1 33))

  test "return cannot leave a constant expression for the body around it" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc({ return 1; 3 }); } }"
      `shouldBe` rejectedWith (InvalidConstantControlFlow "return" (spanAt 1 33))

  test "a break after an inner loop cannot leave a constant expression" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc({ while true { break; } break 3; }); } }"
      `shouldBe` rejectedWith (InvalidConstantControlFlow "break" (spanAt 1 55))

  test "a return inside an inner loop cannot leave a constant expression" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc({ loop { return 1; } }); } }"
      `shouldBe` rejectedWith (InvalidConstantControlFlow "return" (spanAt 1 40))

  test "a constant expression defaults its own open variables" $
    bimap show (localBindingTypes "x") (arrayLengthTables "fn f() -> i32 { loop { qalloc({ let x = 7; 3 }); } }")
      `shouldBe` Right [i32]

  test "a constant expression must infer its own types" $
    arrayLengthOutcome "fn f() -> i32 { loop { qalloc({ let x = []; 3 }); } }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 37))

  test "a const fn checked before the body may compute a length in it" $
    arrayLengthAndMemoizedLengths Nothing "const fn size() -> usize { 3 } fn f() -> i32 { loop { qalloc(size()); } }"
      `shouldBe` Right (3, [3])

  test "a length can read a previously evaluated constant" $
    arrayLengthAndMemoizedLengths Nothing "const N: usize = 3; fn f() -> i32 { loop { qalloc(N); } }"
      `shouldBe` Right (3, [3])

  test "a length keeps the memoized lengths from earlier declarations" $
    arrayLengthAndMemoizedLengths Nothing "const A: [usize; 2] = [3, 4]; const fn size() -> usize { A[1] } fn f() -> i32 { loop { qalloc(size()); } }"
      `shouldBe` Right (4, [2, 4])

  test "a length and the lengths inside it are memoized" $
    arrayLengthAndMemoizedLengths Nothing "fn f() -> i32 { loop { qalloc({ let x = [0; 2]; 2 + 3 }); } }"
      `shouldBe` Right (5, [5, 2])

  test "a memoized length is not evaluated again" $
    arrayLengthAndMemoizedLengths (Just 7) "fn f() -> i32 { loop { qalloc(2 + 3); } }"
      `shouldBe` Right (7, [7])

  test "the body around a constant expression keeps its inference state and return type" $
    enclosingBodyStateAfterArrayLengthCheck "fn f() -> i32 { loop { qalloc({ let x = 7; 3 }); } }"
      `shouldBe` Right ["return type i32", "enclosing loops 1", "path diverges True", "variables 0 open"]

export
runAggregateTests : IO Bool
runAggregateTests =
  runTests $ concat
    [ tupleTests
    , arrayTests
    , sliceTests
    , rangeTests
    , inferenceOccursCheckTests
    , storedRangeIndexTests
    , usizeTests
    , arrayLengthTypeTests
    , isolatedConstContextTests
    ]
