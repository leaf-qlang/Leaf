module TypeChecker.Phases.SignatureCheckTest

import Data.SortedMap
import Compiler.Frontend.ASTData
import TestFramework

import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Syntax.Common
import TypeChecker.Helper

%default total

--------------------------------------------------------------------------------
-- Pass A: signatures
--------------------------------------------------------------------------------
-- Pass A records the type of every function and constant without entering
-- bodies. Signatures and bodies are checked in rounds: a
-- signature can need a constant's value, a constant's value needs its checked
-- initializer, and a constant initializer can call a const fn whose body must
-- be checked first. Every test runs only phases A and B on a program that
-- passes the frontend; the expected result is acceptance or the first error
-- reported, compared through `show`. A signature diagnostic points at the
-- function's name, its effect keyword or the offending type or length.
--------------------------------------------------------------------------------

-- Function signatures
functionSignatureTests : List TestResult
functionSignatureTests = Test.do
  test "a function with primitive parameters and result type-checks" $
    signaturesAndBodiesOutcome "fn add(x: i32, y: i32) -> i32 { x + y }" `shouldBe` accepted

  test "an omitted return type is unit" $
    signaturesAndBodiesOutcome "fn f() {} fn g() { let u: () = f(); }" `shouldBe` accepted

  test "a call has the callee's declared result type" $
    signaturesAndBodiesOutcome "fn f(x: i32) -> i32 { x } fn g() -> i32 { f(1) }" `shouldBe` accepted

  test "a call's argument is checked against the declared parameter type" $
    signaturesAndBodiesOutcome "fn f(x: i32) -> i32 { x } fn g() -> i32 { f(true) }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 45))

  test "a call's declared result type must fit its use" $
    signaturesAndBodiesOutcome "fn f() -> bool { true } fn g() -> i32 { f() }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 41))

  test "parameters may be shared and mutable references to values and slices" $
    signaturesAndBodiesOutcome "fn f(a: &i32, b: &mut i32, c: &[i32], d: &mut [i32]) {}" `shouldBe` accepted

  test "a parameter may be a qubit reference or a qubit slice" $
    signaturesAndBodiesOutcome "fn f(q: &qbit, qs: &[qbit]) {}" `shouldBe` accepted

  test "a mut parameter has its declared type" $
    signaturesAndBodiesOutcome "fn f(mut x: i32) -> i32 { x += 1; x }" `shouldBe` accepted

  test "a function-typed parameter records its effect, parameters and result" $
    signaturesAndBodiesOutcome "general fn phase_kickback(qs: [qbit; 4], oracle: unitary fn(qs: [qbit; 4], target: qbit) -> ([qbit; 4], qbit)) -> [qbit; 4] { let ancilla = qalloc(); let (qs, ancilla) = oracle(qs, ancilla); discard(ancilla); qs }"
      `shouldBe` accepted

  test "a function type without an effect or result is general and returns unit" $
    signaturesAndBodiesOutcome "fn run(g: fn(value: i32)) { g(1); }" `shouldBe` accepted

  test "a declared function is a value of its function type" $
    signaturesAndBodiesOutcome "classical fn inc(x: i32) -> i32 { x + 1 } fn run(g: classical fn(x: i32) -> i32) -> i32 { g(1) } fn main() -> i32 { run(inc) }"
      `shouldBe` accepted

  test "parameter names do not take part in function type equality" $
    signaturesAndBodiesOutcome "classical fn inc(y: i32) -> i32 { y + 1 } fn run(g: classical fn(x: i32) -> i32) -> i32 { g(1) } fn main() -> i32 { run(inc) }"
      `shouldBe` accepted

  test "pub items type-check like private ones" $
    signaturesAndBodiesOutcome "pub const N: u32 = 2; pub fn f(a: [i32; N as usize]) -> [i32; N as usize] { a }" `shouldBe` accepted

  test "an owned slice parameter is unsized" $
    signaturesAndBodiesOutcome "fn f(xs: [i32]) {}"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 10))

  test "an owned slice result is unsized" $
    signaturesAndBodiesOutcome "fn f() -> [i32] {}"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 11))

  test "an owned slice inside a tuple parameter is unsized" $
    signaturesAndBodiesOutcome "fn f(p: ([i32], i32)) {}"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 10))

  test "the element slice of a referenced slice of slices is unsized" $
    signaturesAndBodiesOutcome "fn f(r: &[[i32]]) {}"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 11))

  test "an owned slice constant type is unsized" $
    signaturesAndBodiesOutcome "const S: [i32] = [1];"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 10))

  test "an owned slice parameter of a function-typed parameter is unsized" $
    signaturesAndBodiesOutcome "fn run(g: fn(xs: [i32])) {}"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 18))

  -- Returned references: as in Rust's lifetime elision, a result holding a reference
  -- borrows from the only reference in the parameter types, and is rejected when there
  -- are two or more. Pass C checks a result with no reference parameter (step 15).
  test "a return lifetime cannot be elided between two reference parameters" $
    signaturesAndBodiesOutcome "fn choose(c: bool, a: &i32, b: &i32) -> &i32 { if c { a } else { b } }"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 41))

  test "a returned reference borrows from the only reference parameter" $
    signaturesAndBodiesOutcome "fn first(xs: &[i32], i: usize) -> &i32 { &xs[i] }" `shouldBe` accepted

  test "a function type cannot elide its returned reference between two reference parameters" $
    signaturesAndBodiesOutcome "fn run(g: fn(a: &i32, b: &i32) -> &i32) {}"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 35))

  test "a reference to a reference counts as two references" $
    signaturesAndBodiesOutcome "fn f(r: & &i32) -> &i32 { *r }"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 20))

  test "a tuple of two references counts as two references" $
    signaturesAndBodiesOutcome "fn f(p: (&i32, &i32)) -> &i32 { p.0 }"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 26))

  test "a reference inside a returned tuple needs an elided origin too" $
    signaturesAndBodiesOutcome "fn f(a: &i32, b: &i32) -> (&i32, i32) { (a, 1) }"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 27))

  test "the references of a function-typed parameter are not counted" $
    signaturesAndBodiesOutcome "fn f(x: &i32, g: fn(a: &i32) -> i32) -> &i32 { x }" `shouldBe` accepted

  test "a returned function type's own references do not need an elided origin" $
    signaturesAndBodiesOutcome "fn id(x: &i32) -> &i32 { x } fn f(a: &i32, b: &i32) -> fn(x: &i32) -> &i32 { id }" `shouldBe` accepted
  -- Elision depends only on the written shapes, so it never evaluates an array
  -- length: a later unsized parameter is still reported, whether the function
  -- type writes its unit result or leaves it implicit.
  test "a function type with a written unit result does not evaluate its array lengths for elision" $
    signaturesAndBodiesOutcome "fn f(cb: fn(x: [i32; 1 + 1]) -> (), bad: [i32]) {}"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 42))
  test "a function type with an implicit unit result does not evaluate its array lengths for elision" $
    signaturesAndBodiesOutcome "fn f(cb: fn(x: [i32; 1 + 1]), bad: [i32]) {}"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 36))
  test "an ambiguous returned reference is reported before any parameter's array length is evaluated" $
    signaturesAndBodiesOutcome "fn f(a: &i32, b: &i32, c: [i32; 1 + 1]) -> &i32 { a }"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 44))

  test "a slice of references behind a reference counts as two references" $
    signaturesAndBodiesOutcome "fn f(r: &[&i32]) -> &i32 { r[0] }"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 21))

  test "an array of references counts as one reference, as in Rust" $
    signaturesAndBodiesOutcome "fn f(a: [&i32; 2]) -> &i32 { a[0] }" `shouldBe` accepted

  test "a mutable reference parameter counts as a reference" $
    signaturesAndBodiesOutcome "fn f(a: &mut i32, b: &i32) -> &i32 { b }"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 31))

  test "qbit reference parameters count as references" $
    signaturesAndBodiesOutcome "fn f(a: &qbit, b: &qbit) -> &qbit { a }"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 29))

  test "references are counted across parameters, inside tuples too" $
    signaturesAndBodiesOutcome "fn f(a: &i32, p: (i32, &i32)) -> &i32 { a }"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 34))

  test "a returned mutable reference needs an elided origin" $
    signaturesAndBodiesOutcome "fn f(a: &i32, b: &i32) -> &mut i32 { a }"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 27))

  test "an array of references in the result needs an elided origin" $
    signaturesAndBodiesOutcome "fn f(a: &i32, b: &i32) -> [&i32; 1] { [a] }"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 27))

  test "several returned references can all borrow from the only reference parameter" $
    signaturesAndBodiesOutcome "fn f(a: &i32) -> (&i32, &i32) { (a, a) }" `shouldBe` accepted

  test "a returned reference with no reference parameter is left to pass C" $
    signaturesAndBodiesOutcome "const C: i32 = 5; fn f() -> &i32 { &C }" `shouldBe` accepted

  test "two reference parameters are accepted when the result holds no reference" $
    signaturesAndBodiesOutcome "fn f(a: &i32, b: &i32) -> i32 { *a }" `shouldBe` accepted

  test "two reference parameters are accepted with an implicit unit result" $
    signaturesAndBodiesOutcome "fn f(a: &i32, b: &i32) {}" `shouldBe` accepted

  test "a function type with two reference parameters and no result is accepted" $
    signaturesAndBodiesOutcome "fn run(g: fn(a: &i32, b: &i32)) {}" `shouldBe` accepted

  test "a returned function type cannot elide its own returned reference" $
    signaturesAndBodiesOutcome "fn f() -> fn(a: &i32, b: &i32) -> &i32 { f }"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 35))

  test "a function type nested in a function-typed parameter is checked" $
    signaturesAndBodiesOutcome "fn run(g: fn(h: fn(a: &i32, b: &i32) -> &i32)) {}"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 41))

  test "a function type does not count the references of its own function-typed parameter" $
    signaturesAndBodiesOutcome "fn run(g: fn(a: &i32, h: fn(b: &i32) -> i32) -> &i32) {}" `shouldBe` accepted

  test "a function type inside a tuple parameter is checked" $
    signaturesAndBodiesOutcome "fn run(p: (i32, fn(a: &i32, b: &i32) -> &i32)) {}"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 41))

  test "a constant's function type is checked" $
    signaturesAndBodiesOutcome "fn g(x: &i32) -> i32 { *x } const G: fn(a: &i32, b: &i32) -> &i32 = g;"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 62))

  test "an unsized parameter is reported before an ambiguous returned reference" $
    signaturesAndBodiesOutcome "fn f(a: &i32, b: &i32, c: [i32]) -> &i32 { a }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 27))

  test "an ambiguous returned reference is reported before the body is checked" $
    signaturesAndBodiesOutcome "fn f(a: &i32, b: &i32) -> &i32 { true }"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 27))

-- `affine` qualifiers in written signature types are not supported yet. Pass A
-- reports `UnsupportedFeature "affine"` at the qualifier before any body is
-- visited.
affineQualifierTests : List TestResult
affineQualifierTests = Test.do
  test "an affine qualifier in a parameter type is unsupported" $
    signaturesAndBodiesOutcome "fn f(q: affine qbit) {}"
      `shouldBe` rejectedWith (UnsupportedFeature "affine" (spanAt 1 9))

  test "an affine qualifier in a result type is unsupported" $
    signaturesAndBodiesOutcome "fn f() -> affine qbit { qalloc() }"
      `shouldBe` rejectedWith (UnsupportedFeature "affine" (spanAt 1 11))

  test "an affine qualifier in a constant type is unsupported" $
    signaturesAndBodiesOutcome "const Q: affine qbit = qalloc();"
      `shouldBe` rejectedWith (UnsupportedFeature "affine" (spanAt 1 10))

  test "an affine qualifier inside a function-typed parameter is unsupported" $
    signaturesAndBodiesOutcome "fn run(oracle: unitary fn(q: affine qbit) -> qbit) {}"
      `shouldBe` rejectedWith (UnsupportedFeature "affine" (spanAt 1 30))

  test "an affine qualifier inside an array parameter type is unsupported" $
    signaturesAndBodiesOutcome "fn f(qs: [affine qbit; 2]) {}"
      `shouldBe` rejectedWith (UnsupportedFeature "affine" (spanAt 1 11))

-- Forward references and recursion
forwardReferenceTests : List TestResult
forwardReferenceTests = Test.do
  test "a function may call a function declared later" $
    signaturesAndBodiesOutcome "fn f() -> i32 { g() } fn g() -> i32 { 1 }" `shouldBe` accepted

  test "a recursive function needs only its own signature" $
    signaturesAndBodiesOutcome "classical fn fact(n: u32) -> u32 { if n == 0 { 1 } else { n * fact(n - 1) } }"
      `shouldBe` accepted

  test "mutually recursive functions are not a declaration cycle" $
    signaturesAndBodiesOutcome "fn even(n: u32) -> bool { if n == 0 { true } else { odd(n - 1) } } fn odd(n: u32) -> bool { if n == 0 { false } else { even(n - 1) } }"
      `shouldBe` accepted

  test "a function may read a constant declared later" $
    signaturesAndBodiesOutcome "fn f() -> i32 { FIVE } const FIVE: i32 = 5;" `shouldBe` accepted

  test "a signature length may use a constant declared later" $
    signaturesAndBodiesOutcome "fn f(a: [i32; N as usize]) -> i32 { a[0] } const N: u32 = 4;" `shouldBe` accepted

  test "a signature length may call a const fn declared later" $
    signaturesAndBodiesOutcome "fn f(a: [i32; square(2) as usize]) {} const fn square(x: u32) -> u32 { x * x }"
      `shouldBe` accepted

  test "a signature length that needs several rounds is evaluated" $
    signaturesAndBodiesOutcome "fn f(a: [i32; LEN as usize]) {} const LEN: u32 = double(HALF); const HALF: u32 = 2; const fn double(x: u32) -> u32 { x * 2 } fn g() { let a: [i32; 4] = [0; 4]; f(a); }"
      `shouldBe` accepted

  test "a constant's own type may use the value of a constant declared later" $
    signaturesAndBodiesOutcome "const A: [i32; N] = [1, 2]; const N: usize = 1 + 1; fn f() -> [i32; 2] { A }" `shouldBe` accepted

  test "elements of tuple and array constants may size a signature" $
    signaturesAndBodiesOutcome "fn f(a: [[i32; T.0]; A[1]]) -> [[i32; 2]; 5] { a } const T: (usize, bool) = (2, true); const A: [usize; 2] = [3, 5];"
      `shouldBe` accepted

  test "a recursive const fn may size a signature" $
    signaturesAndBodiesOutcome "const fn fact(n: u32) -> u32 { if n == 0 { 1 } else { n * fact(n - 1) } } fn f(a: [i32; fact(3) as usize]) {} fn g() { let a: [i32; 6] = [0; 6]; f(a); }"
      `shouldBe` accepted

-- Retry boundaries and independently checked lengths.
-- Each fixture makes a demand whose producer occurs later in source order.
signatureRetryTests : List TestResult
signatureRetryTests = Test.do
  test "mutually recursive const functions can produce a finite signature length" $
    signaturesAndBodiesOutcome "fn f(a: [i32; even(4) as usize]) {} const fn even(n: u32) -> u32 { if n == 0 { 1 } else { odd(n - 1) } } const fn odd(n: u32) -> u32 { if n == 0 { 0 } else { even(n - 1) } } fn g() { f([0; 1]); }"
      `shouldBe` accepted

  test "nested function types evaluate both parameter and return array lengths" $
    signaturesAndBodiesOutcome "fn run(g: fn(a: [i32; N as usize]) -> [i32; N as usize], a: [i32; N as usize]) -> [i32; N as usize] { g(a) } const N: u32 = 2; fn identity(a: [i32; 2]) -> [i32; 2] { a } fn f() { let a: [i32; 2] = run(identity, [1, 2]); }"
      `shouldBe` accepted

  test "the same dependent length can occur in several parameter and result types" $
    signaturesAndBodiesOutcome "fn f(a: [i32; size() as usize], b: [bool; size() as usize]) -> ([i32; size() as usize], [bool; size() as usize]) { (a, b) } const fn size() -> u32 { COUNT } const COUNT: u32 = 2; fn g() { let pair: ([i32; 2], [bool; 2]) = f([1, 2], [true, false]); }"
      `shouldBe` accepted

  test "a blocked body retries with its return context and earlier local inference intact" $
    signaturesAndBodiesOutcome "fn f() -> i16 { let result = 7; let a: [i32; N as usize] = [0; N as usize]; result } const N: u32 = size(); const fn size() -> u32 { 2 }"
      `shouldBe` accepted

  test "a constant waits for a const fn whose own body waits for another constant" $
    signaturesAndBodiesOutcome "fn f(a: [i32; M]) -> [i32; 7] { a } const M: usize = g(); const fn g() -> usize { let a = [7; N]; a[2] } const N: usize = 3;"
      `shouldBe` accepted

  test "an isolated length does not default unrelated local inference variables" $
    signaturesAndBodiesOutcome "fn f() -> i8 { let result = 7; let a: [u32; { let result = 2; result }] = [0; 2]; result }"
      `shouldBe` accepted

  test "several blocked constants and signatures settle without a false cycle" $
    signaturesAndBodiesOutcome "fn f(a: [i32; FIRST as usize]) -> [i32; SECOND as usize] { a } const FIRST: u32 = next(); const SECOND: u32 = LAST; const fn next() -> u32 { SECOND } const LAST: u32 = 3; fn g() { let a: [i32; 3] = f([0; 3]); }"
      `shouldBe` accepted

-- Array lengths in signatures
signatureLengthTests : List TestResult
signatureLengthTests = Test.do
  test "a literal length in a signature type-checks" $
    signaturesAndBodiesOutcome "fn f(qs: [qbit; 2]) -> [qbit; 2] { qs }" `shouldBe` accepted

  test "a literal length above the largest usize is out of range" $
    signaturesAndBodiesOutcome "fn f(xs: [(); 18446744073709551616]) {}"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 18446744073709551616 usize (spanAt 1 15))

  test "a constant-expression length is evaluated" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 2 + 2]) {} fn g() { let a: [i32; 4] = [0; 4]; f(a); }" `shouldBe` accepted

  test "an explicit usize cast lets a u64 constant size an array" $
    signaturesAndBodiesOutcome "const N: u64 = 4; fn f(a: [i32; N as usize]) {} fn g() { let a: [i32; 4] = [0; 4]; f(a); }"
      `shouldBe` accepted

  test "a signed constant cannot size an array" $
    signaturesAndBodiesOutcome "const N: i32 = 4; fn f(a: [i32; N]) {}"
      `shouldBe` rejectedWith (IncorrectArrayLengthType i32 (spanAt 1 33))

  test "a bool constant cannot size an array" $
    signaturesAndBodiesOutcome "const FLAG: bool = true; fn f(a: [i32; FLAG]) {}"
      `shouldBe` rejectedWith (IncorrectArrayLengthType bool (spanAt 1 40))

  test "a u128 length is rejected even when its value is known" $
    signaturesAndBodiesOutcome "const N: u128 = 18446744073709551616; fn f(a: [i32; N]) {}"
      `shouldBe` rejectedWith (IncorrectArrayLengthType u128 (spanAt 1 53))

  test "a non-const call cannot size a signature" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 3 } fn f(a: [i32; g() as usize]) {}"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 35))

  test "an argument's array length must equal the parameter's" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 3]) {} fn g() { f([1, 2]); }"
      `shouldBe` rejectedWith (TypeMismatch (array i32 3) (array i32 2) (spanAt 1 33))

  test "a cast in a length truncates to its target type" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 300u16 as u8 as usize]) -> [i32; 44] { a }" `shouldBe` accepted

  test "a negative literal cast to usize is not a length" $
    signaturesAndBodiesOutcome "fn f(a: [i32; (-1) as usize]) {}"
      `shouldBe` rejectedWith (InvalidUnaryOperand "-" usize (spanAt 1 15))

  test "a length may be computed by a loop over its own locals" $
    signaturesAndBodiesOutcome "fn f(a: [i32; { let mut k = 0; while k < 3 { k += 1; } k }]) -> [i32; 3] { a }" `shouldBe` accepted

  test "each length of a nested array type is evaluated" $
    signaturesAndBodiesOutcome "fn f(a: [[i32; 1 + 1]; 2 * 3]) -> [[i32; 2]; 6] { a }" `shouldBe` accepted

  test "lengths in a function type are evaluated in its parameters and result" $
    signaturesAndBodiesOutcome "fn run(g: fn(a: [i32; 1 + 1]) -> [i32; 4 - 1]) -> [i32; 3] { g([1, 2]) }" `shouldBe` accepted

  test "a length in a constant's type is evaluated" $
    signaturesAndBodiesOutcome "const A: [i32; 1 + 1] = [1, 2]; fn f() -> [i32; 2] { A }" `shouldBe` accepted

  test "a length may use arrays with lengths of their own" $
    signaturesAndBodiesOutcome "fn f(a: [i32; { let b: [u8; 1 + 1] = [3; 4 / 2]; b[1] as usize }]) -> [i32; 3] { a }" `shouldBe` accepted

  test "a literal length records its own type" $
    bimap show (\typeTables => length (filter (== usize) (values typeTables.expressionTypes)))
      (signaturesAndBodiesTables "fn f(a: [i32; 3]) {}")
      `shouldBe` Right 1

  test "a length below zero overflows usize" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 2 - 3]) {}"
      `shouldBe` rejectedWith (ArithmeticOverflow usize (spanAt 1 15))

  test "an evaluation error in a length nested in another length is reported there" $
    signaturesAndBodiesOutcome "fn f(a: [i32; { let b = [0; 4 / 0]; 3 }]) {}"
      `shouldBe` rejectedWith (DivisionByZeroInConstant (spanAt 1 29))

  test "a length that never finishes exceeds the step limit" $
    signaturesAndBodiesOutcome "fn f(a: [i32; loop {}]) {}"
      `shouldBe` rejectedWith (ConstEvaluationLimitExceeded (spanAt 1 15))

  test "a for loop cannot compute a length" $
    signaturesAndBodiesOutcome "fn f(a: [i32; { for i in 0..3 {} 3 }]) {}"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 17))

  test "an unsized type is reported with the lengths inside it evaluated, wherever it is written" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: [[i32; 1 + 1]]) {}"
      , "fn f() -> [[i32; 1 + 1]] { loop {} }"
      , "const A: [[i32; 1 + 1]] = [];"
      , "fn f() { let x: [[i32; 1 + 1]]; }"
      , "fn f() { let _: [[[i32; 1 + 1]]]; }"
      , "fn f() { 0 as [[i32; 1 + 1]]; }" ]
      `shouldBe`
      [ rejectedWith (UnsizedValue (slice (array i32 2)) (spanAt 1 9))
      , rejectedWith (UnsizedValue (slice (array i32 2)) (spanAt 1 11))
      , rejectedWith (UnsizedValue (slice (array i32 2)) (spanAt 1 10))
      , rejectedWith (UnsizedValue (slice (array i32 2)) (spanAt 1 17))
      , rejectedWith (UnsizedValue (slice (array i32 2)) (spanAt 1 18))
      , rejectedWith (UnsizedValue (slice (array i32 2)) (spanAt 1 15)) ]

  test "a returned array's length must equal the declared result's" $
    signaturesAndBodiesOutcome "fn f() -> [i32; 2] { [1, 2, 3] }"
      `shouldBe` rejectedWith (TypeMismatch (array i32 2) (array i32 3) (spanAt 1 22))

  test "an unsupported builtin as a parameter's length is unsupported" $
    signaturesAndBodiesOutcome "fn f(a: [i32; tensor]) {}"
      `shouldBe` rejectedWith (UnsupportedFeature "tensor" (spanAt 1 15))

  test "an unsupported builtin as a result's length is unsupported" $
    signaturesAndBodiesOutcome "fn f() -> [i32; weaken] { [] }"
      `shouldBe` rejectedWith (UnsupportedFeature "weaken" (spanAt 1 17))

  test "a builtin as a constant type's length is an invalid builtin context" $
    signaturesAndBodiesOutcome "const N: [i32; len] = [];"
      `shouldBe` rejectedWith (InvalidBuiltinContext "len" (spanAt 1 16))

  test "a builtin as a constant's value is an invalid builtin context" $
    signaturesAndBodiesOutcome "const N: i32 = measr;"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 16))

  test "a builtin length inside a function-typed parameter is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f(g: fn(a: [i32; measr])) {}"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 21))

  test "a builtin as an outer array length is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f(a: [[i32; 2]; measr]) {}"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 20))

  test "a builtin length behind a reference is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f(a: &[i32; measr]) {}"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 16))

  test "a later unsized parameter is reported before an earlier builtin length" $
    signaturesAndBodiesOutcome "fn f(a: [i32; measr], b: [i32]) {}"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 26))

  test "an unsupported builtin call as a parameter's length is unsupported" $
    signaturesAndBodiesOutcome "fn f(a: [i32; tensor()]) {}"
      `shouldBe` rejectedWith (UnsupportedFeature "tensor" (spanAt 1 15))

  test "a parenthesized builtin call as a parameter's length is reported at the builtin" $
    signaturesAndBodiesOutcome "fn f(a: [i32; (\n    tensor\n)()]) {}"
      `shouldBe` rejectedWith (UnsupportedFeature "tensor" (spanAt 2 5))

  test "the first of two builtin lengths is reported" $
    signaturesAndBodiesOutcome "fn f(a: [i32; measr], b: [i32; tensor]) {}"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 15))

-- Constant items
constantItemTests : List TestResult
constantItemTests = Test.do
  test "a constant has its written type" $
    signaturesAndBodiesOutcome "const FIVE: i32 = 5; fn f() -> i32 { FIVE }" `shouldBe` accepted

  test "a constant's written type is used where it is read" $
    signaturesAndBodiesOutcome "const FLAG: bool = true; fn f() -> i32 { FLAG }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 42))

  test "an array constant has its written type" $
    signaturesAndBodiesOutcome "const A: [i32; 3] = [1, 2, 3]; fn f() -> i32 { A[0] }" `shouldBe` accepted

  test "a tuple constant has its written type" $
    signaturesAndBodiesOutcome "const T: (u32, bool) = (3, true); fn f() -> bool { T.1 }" `shouldBe` accepted

-- Parameter names that resolve to constants
constantParameterTests : List TestResult
constantParameterTests = Test.do
  test "a parameter named like a unit constant is an irrefutable pattern" $
    signaturesAndBodiesOutcome "const UNIT: () = (); fn f(UNIT: ()) {} fn g() { f(()); }" `shouldBe` accepted

  test "a parameter named like a constant whose type has only one value is an irrefutable pattern" $
    ( signaturesAndBodiesOutcome "const UNITS: ((), ()) = ((), ()); fn f(UNITS: ((), ())) {} fn g() { f(((), ())); }"
    , signaturesAndBodiesOutcome "const NONE: [i32; 0] = []; fn f(NONE: [i32; 0]) {} fn g() { f([]); }"
    ) `shouldBe` (accepted, accepted)

  test "a constant-name parameter keeps the constant's own type" $
    signaturesAndBodiesOutcome "const UNIT: () = (); fn f(UNIT: ()) {} fn g() -> () { UNIT }" `shouldBe` accepted

  test "a parameter named like a non-unit constant is a refutable pattern" $
    signaturesAndBodiesOutcome "const ZERO: i32 = 0; fn f(ZERO: i32) {}"
      `shouldBe` rejectedWith (RefutableBindingPattern (spanAt 1 27))

  test "a constant-name parameter must have the constant's type" $
    signaturesAndBodiesOutcome "const UNIT: () = (); fn f(UNIT: i32) {}"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 27))

-- Const functions are classical
constFunctionTests : List TestResult
constFunctionTests = Test.do
  test "a const fn may be written classical" $
    signaturesAndBodiesOutcome "const classical fn square(x: i32) -> i32 { x * x } classical fn f() -> i32 { square(3) }"
      `shouldBe` accepted

  test "a const fn cannot be written unitary" $
    signaturesAndBodiesOutcome "const unitary fn f() {}"
      `shouldBe` rejectedWith (EffectViolation EffectClassical EffectUnitary (spanAt 1 7))

  test "a const fn cannot be written general" $
    signaturesAndBodiesOutcome "const general fn f() {}"
      `shouldBe` rejectedWith (EffectViolation EffectClassical EffectGeneral (spanAt 1 7))

  test "a const fn cannot be written uncompsafe" $
    signaturesAndBodiesOutcome "const uncompsafe fn f() {}"
      `shouldBe` rejectedWith (EffectViolation EffectClassical EffectUncompsafe (spanAt 1 7))

  test "a const fn cannot be written isometry" $
    signaturesAndBodiesOutcome "const isometry fn f() {}"
      `shouldBe` rejectedWith (EffectViolation EffectClassical EffectIsometry (spanAt 1 7))

  test "a const fn cannot be written coisometry" $
    signaturesAndBodiesOutcome "const coisometry fn f() {}"
      `shouldBe` rejectedWith (EffectViolation EffectClassical EffectCoisometry (spanAt 1 7))

  test "a const fn written classical or without an effect is accepted" $
    signaturesAndBodiesOutcome "const classical fn square(x: i32) -> i32 { x * x } const fn cube(x: i32) -> i32 { x * x * x }"
      `shouldBe` accepted

  test "a const fn that is never called cannot call a non-const function" $
    signaturesAndBodiesOutcome "fn g() -> u32 { 3 } const fn f() -> u32 { g() }"
      `shouldBe` rejectedWith (NotAConstantExpression (spanAt 1 43))

-- Declaration cycles: the error names the symbols on the cycle and
-- points at the name of the first item that is still waiting
declarationCycleTests : List TestResult
declarationCycleTests = Test.do
  test "a constant defined by itself is a cycle" $
    signaturesAndBodiesOutcome "const A: i32 = A;"
      `shouldBe` rejectedWith (CyclicDeclaration ["A"] (spanAt 1 7))

  test "two constants defined by each other are a cycle" $
    signaturesAndBodiesOutcome "const A: i32 = B; const B: i32 = A;"
      `shouldBe` rejectedWith (CyclicDeclaration ["B", "A"] (spanAt 1 7))

  test "a signature length and a const fn call that need each other are a cycle" $
    signaturesAndBodiesOutcome "const fn f(a: [i32; N as usize]) -> u32 { 3 } const N: u32 = f([0; 3]);"
      `shouldBe` rejectedWith (CyclicDeclaration ["N", "f"] (spanAt 1 10))

  test "a constant and a length in the const fn it calls that need each other are a cycle" $
    signaturesAndBodiesOutcome "const N: usize = f(); const fn f() -> usize { let a = [0; N]; 3 }"
      `shouldBe` rejectedWith (CyclicDeclaration ["f", "N"] (spanAt 1 7))

  test "a constant that sizes its own type is a cycle" $
    signaturesAndBodiesOutcome "const N: [usize; N[0]] = [1];"
      `shouldBe` rejectedWith (CyclicDeclaration ["N"] (spanAt 1 7))

  test "an item waiting on a cycle is not listed in it" $
    signaturesAndBodiesOutcome "const N: u32 = M; const M: u32 = N; fn f(a: [i32; N as usize]) {}"
      `shouldBe` rejectedWith (CyclicDeclaration ["N", "M"] (spanAt 1 40))

  test "a three-constant dependency cycle reports every cycle member once" $
    signaturesAndBodiesOutcome "const A: u32 = B; const B: u32 = C; const C: u32 = A;"
      `shouldBe` rejectedWith (CyclicDeclaration ["B", "C", "A"] (spanAt 1 7))

  test "a constant evaluated through a const fn that reads it is a cycle" $
    signaturesAndBodiesOutcome "const fn f() -> u32 { N } const N: u32 = f();"
      `shouldBe` rejectedWith (CyclicDeclaration ["N"] (spanAt 1 33))

-- Only evaluated constant reads create value dependencies.
-- The references still have to be resolved and type-checked in every branch.
lazyDependencyTests : List TestResult
lazyDependencyTests = Test.do
  test "a constant reference in an unselected else branch does not create a cycle" $
    signaturesAndBodiesOutcome "const A: u32 = if true { 1 } else { B }; const B: u32 = A; fn f() { let a: [i32; B as usize] = [0; 1]; }"
      `shouldBe` accepted

  test "a constant reference in an unselected then branch does not create a cycle" $
    signaturesAndBodiesOutcome "const A: u32 = if false { B } else { 2 }; const B: u32 = A; fn f() { let a: [i32; B as usize] = [0; 2]; }"
      `shouldBe` accepted

  test "short-circuiting and avoids a cyclic constant value dependency" $
    signaturesAndBodiesOutcome "const A: bool = false && B; const B: bool = A; const N: u32 = if (B) { 0 } else { 1 }; fn f() { let a: [i32; N as usize] = [0; 1]; }"
      `shouldBe` accepted

  test "short-circuiting or avoids a cyclic constant value dependency" $
    signaturesAndBodiesOutcome "const A: bool = true || B; const B: bool = A; const N: u32 = if (B) { 1 } else { 0 }; fn f() { let a: [i32; N as usize] = [0; 1]; }"
      `shouldBe` accepted

  test "an unselected const function branch does not wait on its caller's constant" $
    signaturesAndBodiesOutcome "const fn size() -> u32 { if true { 2 } else { N } } const N: u32 = size(); fn f() { let a: [i32; N as usize] = [0; 2]; }"
      `shouldBe` accepted

  test "a constant reference in the selected branch is a cycle" $
    signaturesAndBodiesOutcome "const A: u32 = if false { 1 } else { B }; const B: u32 = A;"
      `shouldBe` rejectedWith (CyclicDeclaration ["B", "A"] (spanAt 1 7))

-- Prelude functions used as values
preludeValueTests : List TestResult
preludeValueTests = Test.do
  test "a gate can be passed where a unitary function type is expected" $
    signaturesAndBodiesOutcome "fn run(g: unitary fn(q: qbit) -> qbit, q: qbit) -> qbit { g(q) } fn f(q: qbit) -> qbit { run(H, q) }"
      `shouldBe` accepted

  test "a basis-permuting gate satisfies an uncompsafe function type" $
    signaturesAndBodiesOutcome "fn run(g: uncompsafe fn(q: qbit) -> qbit, q: qbit) -> qbit { g(q) } fn f(q: qbit) -> qbit { run(X, q) }"
      `shouldBe` accepted

  test "a non-permuting gate does not satisfy an uncompsafe function type" $
    signaturesAndBodiesOutcome "fn run(g: uncompsafe fn(q: qbit) -> qbit, q: qbit) -> qbit { g(q) } fn f(q: qbit) -> qbit { run(H, q) }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectUncompsafe [linearQbit] linearQbit) (gateType 0 1 EffectUnitary) (spanAt 1 97))

  test "a rotation gate value takes an angle64 and a qubit" $
    signaturesAndBodiesOutcome "fn run(g: unitary fn(theta: angle64, q: qbit) -> qbit, q: qbit) -> qbit { g(0.5, q) } fn f(q: qbit) -> qbit { run(RX, q) }"
      `shouldBe` accepted

  test "a user function may shadow a prelude gate" $
    signaturesAndBodiesOutcome "fn H(x: i32) -> i32 { x } fn main() -> i32 { H(1) }" `shouldBe` accepted

  test "a user function may shadow a prelude math function" $
    signaturesAndBodiesOutcome "fn sin(x: bool) -> bool { x } fn main() -> bool { sin(true) }" `shouldBe` accepted

  test "a constant may shadow a prelude gate name" $
    signaturesAndBodiesOutcome "const I: i32 = 1; fn main() -> i32 { I + 1 }" `shouldBe` accepted

  test "a rotation gate value specializes to an angle32 function type" $
    signaturesAndBodiesOutcome "fn run(g: unitary fn(theta: angle32, q: qbit) -> qbit, q: qbit) -> qbit { g(0.5, q) } fn f(q: qbit) -> qbit { run(RX, q) }"
      `shouldBe` accepted

  test "a two-qubit gate value has a tuple-returning function type" $
    signaturesAndBodiesOutcome "fn run(g: unitary fn(a: qbit, b: qbit) -> (qbit, qbit), a: qbit, b: qbit) -> (qbit, qbit) { g(a, b) } fn f(a: qbit, b: qbit) -> (qbit, qbit) { run(CX, a, b) }"
      `shouldBe` accepted

  test "a math function value has its f64 signature" $
    signaturesAndBodiesOutcome "fn run(g: fn(x: f64) -> f64) -> f64 { g(1.0) } fn main() -> f64 { run(sin) }"
      `shouldBe` accepted

-- Length typing precedes value conversion; usize is distinct from every uN.
usizeSignatureTests : List TestResult
usizeSignatureTests = Test.do
  test "a u8 constant cannot size a signature without a cast" $
    signaturesAndBodiesOutcome "const N: u8 = 3; fn f(a: [i32; N]) {}"
      `shouldBe` rejectedWith (IncorrectArrayLengthType u8 (spanAt 1 32))

  test "a u32 constant cannot size a signature without a cast" $
    signaturesAndBodiesOutcome "const N: u32 = 3; fn f(a: [i32; N]) {}"
      `shouldBe` rejectedWith (IncorrectArrayLengthType u32 (spanAt 1 33))

  test "a u64 constant cannot size a signature without a cast" $
    signaturesAndBodiesOutcome "const N: u64 = 3; fn f(a: [i32; N]) {}"
      `shouldBe` rejectedWith (IncorrectArrayLengthType u64 (spanAt 1 33))

  test "a u128 constant cannot size a signature without a cast" $
    signaturesAndBodiesOutcome "const N: u128 = 3; fn f(a: [i32; N]) {}"
      `shouldBe` rejectedWith (IncorrectArrayLengthType u128 (spanAt 1 34))

  test "even a zero-valued u64 length has the wrong type" $
    signaturesAndBodiesOutcome "const N: u64 = 0; fn f(a: [i32; N]) {}"
      `shouldBe` rejectedWith (IncorrectArrayLengthType u64 (spanAt 1 33))

  test "a usize-returning const function can size a signature directly" $
    signaturesAndBodiesOutcome "const fn size() -> usize { 3 } fn f(a: [i32; size()]) -> [i32; 3] { a }"
      `shouldBe` accepted

  test "a fixed u64 return type is not inferred as usize in a length" $
    signaturesAndBodiesOutcome "const fn size() -> u64 { 3 } fn f(a: [i32; size()]) {}"
      `shouldBe` rejectedWith (IncorrectArrayLengthType u64 (spanAt 1 44))

  test "a u128 length cast truncates to the 64-bit usize target" $
    signaturesAndBodiesOutcome "const N: u128 = 18446744073709551617; fn f(a: [i32; N as usize]) -> [i32; 1] { a }"
      `shouldBe` accepted

export
runSignatureCheckTests : IO Bool
runSignatureCheckTests =
  runTests $ concat
    [ functionSignatureTests
    , affineQualifierTests
    , forwardReferenceTests
    , signatureRetryTests
    , signatureLengthTests
    , constantItemTests
    , constantParameterTests
    , constFunctionTests
    , declarationCycleTests
    , lazyDependencyTests
    , preludeValueTests
    , usizeSignatureTests
    ]
