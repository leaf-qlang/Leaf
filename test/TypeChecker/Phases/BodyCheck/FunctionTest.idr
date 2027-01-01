module TypeChecker.Phases.BodyCheck.FunctionTest

import Data.SortedMap
import Data.String

import TestFramework

import Compiler.Frontend.ASTData
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Syntax.Common
import TypeChecker.Helper
import TypeChecker.Phases.BodyCheck.Helper

%default total

--------------------------------------------------------------------------------
-- Pass B: functions, calls and math functions
--------------------------------------------------------------------------------

-- Type comparisons: function effects and capabilities, borrow kinds, and branch joins
typeComparisonTests : List TestResult
typeComparisonTests = Test.do
  test "a function with a stronger effect satisfies a weaker function type" $
    signaturesAndBodiesOutcome "classical fn inc(x: i32) -> i32 { x } fn f() { let g: fn(x: i32) -> i32 = inc; }"
      `shouldBe` accepted

  test "a function with a weaker effect does not satisfy a stronger function type" $
    signaturesAndBodiesOutcome "fn gen(x: i32) -> i32 { x } fn f() { let g: classical fn(x: i32) -> i32 = gen; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectClassical [i32] i32) (fnType EffectGeneral [i32] i32) (spanAt 1 75))

  test "a shared reference does not satisfy a mutable reference type" $
    signaturesAndBodiesOutcome "fn f(r: &i32) { let s: &mut i32 = r; }"
      `shouldBe` rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 35))

  test "a gate value satisfies a function type that requires no capability" $
    signaturesAndBodiesOutcome "fn f() { let g: unitary fn(q: qbit) -> qbit = H; }" `shouldBe` accepted

  test "a gate inside a tuple that is already built does not become a function" $
    signaturesAndBodiesOutcome "fn f() { let t = (H, 1); let u: (unitary fn(q: qbit) -> qbit, i32) = t; }"
      `shouldBe` rejectedWith (TypeMismatch (tuple [fnType EffectUnitary [linearQbit] linearQbit, i32]) (tuple [gateType 0 1 EffectUnitary, i32]) (spanAt 1 70))

  test "a branch join drops a capability that one branch lacks" $
    signaturesAndBodiesOutcome "fn f(c: bool, g: unitary fn(q: qbit) -> qbit) { let h = if c { H } else { g }; let t = (h,); let u: (unitary fn(q: qbit) -> qbit,) = t; }"
      `shouldBe` accepted

  test "a branch join of two gates is a gate" $
    signaturesAndBodiesOutcome "fn f(c: bool) { let h = if c { H } else { Y }; let t = (h,); let u: (unitary fn(q: qbit) -> qbit,) = t; }"
      `shouldBe` rejectedWith (TypeMismatch (tuple [fnType EffectUnitary [linearQbit] linearQbit]) (tuple [gateType 0 1 EffectUnitary]) (spanAt 1 102))

  test "a tuple branch join joins the effects of its function components" $
    signaturesAndBodiesOutcome "classical fn inc(x: i32) -> i32 { x } fn gen(x: i32) -> i32 { x } fn f(flag: bool) { let pair = if flag { (inc, 1) } else { (gen, 2) }; let p: (fn(x: i32) -> i32, i32) = pair; }"
      `shouldBe` accepted

  test "a tuple branch join gives its function component the weaker effect" $
    signaturesAndBodiesOutcome "classical fn inc(x: i32) -> i32 { x } fn gen(x: i32) -> i32 { x } fn f(flag: bool) { let pair = if flag { (inc, 1) } else { (gen, 2) }; let p: (classical fn(x: i32) -> i32, i32) = pair; }"
      `shouldBe` rejectedWith (TypeMismatch (tuple [fnType EffectClassical [i32] i32, i32]) (tuple [fnType EffectGeneral [i32] i32, i32]) (spanAt 1 181))

-- Calls
sliceArgumentRecordsOnlyItsArrayToSliceCoercion : TypeTables -> Bool
sliceArgumentRecordsOnlyItsArrayToSliceCoercion typeTables =
  case Data.SortedMap.toList typeTables.coercions of
    [(coercedNodeId, [ArrayToSlice 2])] =>
      lookup coercedNodeId typeTables.expressionTypes == Just (ref (array i32 2))
    _ => False

callTests : List TestResult
callTests = Test.do
  test "a call must supply every parameter and no more" $
    signaturesAndBodiesOutcome "fn g(x: i32) -> i32 { x } fn f() -> i32 { g(1, 2) }"
      `shouldBe` rejectedWith (WrongArgumentCount 1 2 (spanAt 1 43))

  test "only functions can be called" $
    signaturesAndBodiesOutcome "fn f(x: i32) -> i32 { x(1) }"
      `shouldBe` rejectedWith (NotCallable i32 (spanAt 1 23))

  test "a function-typed parameter is called with its declared signature" $
    signaturesAndBodiesOutcome "fn f(g: classical fn(x: i32) -> bool) -> bool { g(1) }" `shouldBe` accepted

  test "a call through a function-typed parameter checks its arguments" $
    signaturesAndBodiesOutcome "fn f(g: classical fn(x: i32) -> bool) -> bool { g(true) }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 51))

  test "a user function has no automatic borrowed form" $
    signaturesAndBodiesOutcome "fn g(q: qbit) -> qbit { q } fn f(q: qbit) { g(&q); }"
      `shouldBe` rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 47))

  test "a user function has no automatic borrowed form for an allocated qubit" $
    signaturesAndBodiesOutcome "fn g(q: qbit) -> qbit { q } fn f() { let q = qalloc(); g(&q); discard(q); }"
      `shouldBe` rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 58))

  test "a call must supply every parameter" $
    signaturesAndBodiesOutcome "fn g(x: i32, y: i32) -> i32 { x } fn f() -> i32 { g(1) }"
      `shouldBe` rejectedWith (WrongArgumentCount 2 1 (spanAt 1 51))

  test "a call's callee is checked before its argument count" $
    signaturesAndBodiesOutcome "fn f(x: i32) { x(1, 2); }"
      `shouldBe` rejectedWith (NotCallable i32 (spanAt 1 16))

  test "a call's argument count is checked before its arguments" $
    signaturesAndBodiesOutcome "fn g(x: i32) {} fn f() { g(true + 1, 2); }"
      `shouldBe` rejectedWith (WrongArgumentCount 1 2 (spanAt 1 26))

  test "a callee whose type cannot be inferred is reported at its binding" $
    signaturesAndBodiesOutcome "fn f() { let g; g(1); }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 14))

  test "a call has the type of the function value's result" $
    signaturesAndBodiesOutcome "fn f(g: fn(x: i32) -> bool) { let b: i32 = g(1); }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 44))

  test "a declared function's call passes owned values and shared classical references by value and threads mutable and qbit references" $
    bimap show describeCallResolutions
      (signaturesAndBodiesTables "fn g(x: i32, r: &[i32], m: &mut i32, q: &qbit, qs: &[qbit]) {} fn f(r: &[i32], q: &qbit, qs: &[qbit]) { let mut v = 1; g(1, r, &mut v, q, qs); }")
      `shouldBe` Right ["function g, arguments [\"by value\", \"by value\", \"threaded\", \"threaded\", \"threaded\"]"]

  test "a call through a function-typed parameter is a function value call" $
    bimap show describeCallResolutions
      (signaturesAndBodiesTables "fn f(g: fn(x: i32, m: &mut i32) -> i32) -> i32 { let mut v = 1; g(1, &mut v) }")
      `shouldBe` Right ["function value, arguments [\"by value\", \"threaded\"]"]

  test "a reference to a function can be called, as in Rust" $
    signaturesAndBodiesOutcome "fn g(x: i32) -> bool { x == 0 } fn f() -> bool { let r = &g; let rr = &r; r(1) && rr(2) }" `shouldBe` accepted

  test "a call through a reference to a function checks its arguments against the function's parameters" $
    signaturesAndBodiesOutcome "fn f(g: fn(x: i32) -> bool) -> bool { let r = &g; r(true) }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 53))

  test "a call through a reference to a function is a function value call" $
    bimap show describeCallResolutions
      (signaturesAndBodiesTables "fn g(x: i32) -> i32 { x } fn f() -> i32 { let r = &g; r(1) }")
      `shouldBe` Right ["function value, arguments [\"by value\"]"]

  test "a reference to a value that is not a function cannot be called" $
    signaturesAndBodiesOutcome "fn f(x: i32) { let r = &x; r(1); }"
      `shouldBe` rejectedWith (NotCallable (ref i32) (spanAt 1 28))

  test "a callee behind a reference whose type cannot be inferred is reported at its binding" $
    signaturesAndBodiesOutcome "fn f() { let g; let r = &g; r(1); }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 14))

  test "a call through a local bound to a declared function is a function value call" $
    bimap show describeCallResolutions
      (signaturesAndBodiesTables "fn g(x: i32) -> i32 { x } fn f() -> i32 { let h = g; h(1) }")
      `shouldBe` Right ["function value, arguments [\"by value\"]"]

  test "a callee that never finishes cannot be called" $
    signaturesAndBodiesOutcome "fn f() -> i32 { (return 1)(2) }"
      `shouldBe` rejectedWith (NotCallable never (spanAt 1 17))

  test "an integer literal cannot be called, and is shown with its default type" $
    signaturesAndBodiesOutcome "fn f() { 5(1); }"
      `shouldBe` rejectedWith (NotCallable i32 (spanAt 1 10))

  test "a call through a function value must supply every parameter and no more" $
    signaturesAndBodiesOutcome "fn f(g: fn(x: i32) -> i32) -> i32 { g(1, 2) }"
      `shouldBe` rejectedWith (WrongArgumentCount 1 2 (spanAt 1 37))

  test "an argument literal takes its parameter's type" $
    signaturesAndBodiesOutcome "fn g(x: u8) {} fn f() { g(256); }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 256 u8 (spanAt 1 27))

  test "an argument fixes an open literal type to its parameter's type" $
    signaturesAndBodiesOutcome "fn g(x: u8) {} fn f() { let x = 5; g(x); let y: i32 = x; }"
      `shouldBe` rejectedWith (TypeMismatch i32 u8 (spanAt 1 55))

  -- Without the divergence, the `return ();` desugaring appends would be a mismatch with i32.
  test "an argument that never finishes ends the path at the call" $
    signaturesAndBodiesOutcome "fn g(x: i32) -> bool { true } fn f() -> i32 { let b = g(return 1); }" `shouldBe` accepted

  test "a general function does not satisfy a classical function-typed parameter" $
    signaturesAndBodiesOutcome "fn general_value(x: i32) -> i32 { x } fn run(g: classical fn(x: i32) -> i32) -> i32 { g(1) } fn f() -> i32 { run(general_value) }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectClassical [i32] i32) (fnType EffectGeneral [i32] i32) (spanAt 1 114))

  test "the result of a call can be called" $
    signaturesAndBodiesOutcome "fn is_zero(x: i32) -> bool { x == 0 } fn make() -> fn(x: i32) -> bool { is_zero } fn f() -> bool { make()(0) }"
      `shouldBe` accepted

  test "a nested call records a resolution for each call" $
    bimap show describeCallResolutions
      (signaturesAndBodiesTables "fn g(x: i32) -> i32 { x } fn f() -> i32 { g(g(1)) }")
      `shouldBe` Right ["function g, arguments [\"by value\"]", "function g, arguments [\"by value\"]"]

  test "a call records the callee's function type and its own result type" $
    bimap show (\typeTables => (elem (fnType EffectGeneral [i32] bool) (values typeTables.expressionTypes), elem bool (values typeTables.expressionTypes)))
      (signaturesAndBodiesTables "fn g(x: i32) -> bool { true } fn f() { let b = g(1); }")
      `shouldBe` Right (True, True)

  test "an array reference argument records its coercion to a slice reference" $
    bimap show sliceArgumentRecordsOnlyItsArrayToSliceCoercion
      (signaturesAndBodiesTables "fn first(xs: &[i32]) -> i32 { xs[0] } fn f() -> i32 { let a = [1, 2]; first(&a) }")
      `shouldBe` Right True

  test "an owned qbit argument is passed by value and a reference to a tuple holding a qbit is threaded" $
    bimap show describeCallResolutions
      (signaturesAndBodiesTables "fn g(q: qbit, p: &(qbit, i32)) -> qbit { q } fn f(q: qbit, p: &(qbit, i32)) -> qbit { g(q, p) }")
      `shouldBe` Right ["function g, arguments [\"by value\", \"threaded\"]"]

  -- A reference to qbit references is a qbit reference, so the callee may apply quantum
  -- operations to their qubits.
  test "a shared reference to qbit references is threaded" $
    bimap show describeCallResolutions
      (signaturesAndBodiesTables "fn g(rs: &[&qbit]) {} fn f(rs: &[&qbit]) { g(rs); }")
      `shouldBe` Right ["function g, arguments [\"threaded\"]"]

  -- The value is moved into the callee, as in Rust; lowering finds the referents the callee
  -- may update from the parameter type.
  test "an owned tuple holding a mutable reference is passed by value" $
    bimap show describeCallResolutions
      (signaturesAndBodiesTables "fn g(p: (&mut i32, i32)) { *p.0 += p.1; } fn f() { let mut v = 1; g((&mut v, 2)); }")
      `shouldBe` Right ["function g, arguments [\"by value\"]"]

  test "an owned array of qbit references is passed by value" $
    bimap show describeCallResolutions
      (signaturesAndBodiesTables "fn g(rs: [&qbit; 2]) {} fn f(a: &qbit, b: &qbit) { g([a, b]); }")
      `shouldBe` Right ["function g, arguments [\"by value\"]"]

-- Function values: directional assignability
functionValueTests : List TestResult
functionValueTests = Test.do
  test "a function type in a let annotation cannot elide its returned reference between two reference parameters" $
    signaturesAndBodiesOutcome "fn f() { let g: fn(a: &i32, b: &i32) -> &i32; }"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 41))

  test "an uncompsafe function satisfies a unitary function type" $
    signaturesAndBodiesOutcome "uncompsafe fn flip(q: qbit) -> qbit { X(q) } fn run(g: unitary fn(q: qbit) -> qbit, q: qbit) -> qbit { g(q) } fn f() -> qbit { run(flip, qalloc()) }"
      `shouldBe` accepted

  test "a unitary function does not satisfy an uncompsafe function type" $
    signaturesAndBodiesOutcome "unitary fn had(q: qbit) -> qbit { H(q) } fn run(g: uncompsafe fn(q: qbit) -> qbit, q: qbit) -> qbit { g(q) } fn f() -> qbit { run(had, qalloc()) }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectUncompsafe [linearQbit] linearQbit) (fnType EffectUnitary [linearQbit] linearQbit) (spanAt 1 131))

  test "a classical function satisfies a general function type" $
    signaturesAndBodiesOutcome "classical fn inc(x: i32) -> i32 { x + 1 } fn run(g: fn(x: i32) -> i32) -> i32 { g(1) } fn f() -> i32 { run(inc) }"
      `shouldBe` accepted

  test "an isometry does not satisfy a coisometry function type" $
    signaturesAndBodiesOutcome "isometry fn grow(q: qbit) -> (qbit, qbit) { (q, qalloc()) } fn run(g: coisometry fn(q: qbit) -> (qbit, qbit), q: qbit) -> (qbit, qbit) { g(q) } fn f() -> (qbit, qbit) { run(grow, qalloc()) }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectCoisometry [linearQbit] (tuple [linearQbit, linearQbit])) (fnType EffectIsometry [linearQbit] (tuple [linearQbit, linearQbit])) (spanAt 1 174))

  test "a function value's result type must match" $
    signaturesAndBodiesOutcome "classical fn inc(x: i32) -> i32 { x + 1 } fn run(g: classical fn(x: i32) -> bool) -> bool { g(1) } fn f() -> bool { run(inc) }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectClassical [i32] bool) (fnType EffectClassical [i32] i32) (spanAt 1 121))

  test "a function type that is expected of a block, an if or a loop is expected of each function in it, whose effect must fit" $
    map signaturesAndBodiesOutcome
      [ "fn f(h: fn()) { let g: classical fn() = { h }; }"
      , "fn f(h: fn()) -> classical fn() { { h } }"
      , "fn a(p: classical fn()) { } fn f(h: fn()) { a({ h }); }"
      , "fn f(k: classical fn(), h: fn()) { let mut g = k; g = { h }; }"
      , "fn f(h: fn()) { let g: (classical fn(), i32) = { (h, 1) }; }"
      , "fn f(h: fn()) { let g: [classical fn(); 1] = { [h] }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let g: classical fn() = if c { k } else { h }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let g: classical fn() = if c { h } else { k }; }"
      , "fn f(h: fn()) { let g: classical fn() = loop { break { h }; }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let g: classical fn() = loop { if c { break k; } break h; }; }"
      , "fn f(k: classical fn()) { let g: fn() = { k }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let g: fn() = if c { k } else { h }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 43))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 37))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 49))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 57))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 51))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 49))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 87))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 76))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 56))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 100))
      , accepted
      , accepted
      ]

  test "a function type that is expected of a block or an if is expected of a gate in it" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let g: unitary fn(q: qbit) -> qbit = { X }; }"
      , "fn f() { let g: unitary fn(q: qbit) -> qbit = { CX }; }"
      , "fn f(c: bool) { let g: unitary fn(q: qbit) -> qbit = if c { X } else { CX }; }"
      ] `shouldBe`
      [ accepted
      , rejectedWith (TypeMismatch (fnType EffectUnitary [linearQbit] linearQbit) (gateType 0 2 EffectUncompsafe) (spanAt 1 49))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [linearQbit] linearQbit) (gateType 0 2 EffectUncompsafe) (spanAt 1 72))
      ]

  test "a tuple type with a function in it that is expected of a block coerces the other parts of the tuple in the block" $
    describeCoercedExpressions "fn f(k: classical fn(), a: &[i32; 2]) { let t: (fn(), &[i32]) = { (k, a) }; }"
      `shouldBe` Right ["&[i32; 2] (ArrayToSlice 2)"]

-- Runtime prelude overloads (spec sections 6, 14, 65)
mathPreludeTests : List TestResult
mathPreludeTests = Test.do
  test "abs, min and max preserve the selected integer type" $
    signaturesAndBodiesOutcome "fn f(x: i16, y: i16, a: u8, b: u8) { let magnitude: i16 = abs(x); let lower: i16 = min(x, y); let upper: u8 = max(a, b); }"
      `shouldBe` accepted

  test "numeric math overloads preserve f32 instead of defaulting to f64" $
    signaturesAndBodiesOutcome "fn f(x: f32, y: f32) -> f32 { max(abs(x), min(x, y)) }"
      `shouldBe` accepted

  test "transcendental math functions take an f64" $
    signaturesAndBodiesOutcome "fn f(x: f64) { let a: f64 = sin(x); let b: f64 = cos(x); let c: f64 = tan(x); let d: f64 = asin(x); let e: f64 = acos(x); let f: f64 = atan(x); let g: f64 = exp(x); let h: f64 = ln(x); let i: f64 = log2(x); let j: f64 = log10(x); let k: f64 = sqrt(x); }"
      `shouldBe` accepted

  test "a transcendental call on an f32 gives an f32" $
    bimap show (localBindingTypes "y") (signaturesAndBodiesTables "fn f(x: f32) { let y = sin(x); }")
      `shouldBe` Right [f32]

  test "min checks both arguments against the same overload" $
    signaturesAndBodiesOutcome "fn f(x: i32, y: i64) { let z = min(x, y); }"
      `shouldBe` rejectedWith (TypeMismatch i32 i64 (spanAt 1 39))

  test "a math call rejects missing arguments before selecting an overload" $
    signaturesAndBodiesOutcome "fn f() { let x = max(1); }"
      `shouldBe` rejectedWith (WrongArgumentCount 2 1 (spanAt 1 18))

  test "turns takes the angle width from the expected type" $
    signaturesAndBodiesOutcome "fn f() -> angle64 { turns(1, 4) }"
      `shouldBe` accepted

  test "turns does not return an ordinary float, and defaults to angle32" $
    signaturesAndBodiesOutcome "fn f() -> f64 { turns(1, 4) }"
      `shouldBe` rejectedWith (TypeMismatch f64 angle32 (spanAt 1 17))

  test "turns rejects a float numerator or denominator" $
    ( rejected (signaturesAndBodiesOutcome "fn f() -> angle64 { turns(1.5, 4) }")
    , rejected (signaturesAndBodiesOutcome "fn f(d: f32) -> angle64 { turns(1, d) }")
    ) `shouldBe`
      ( True
      , True
      )

  test "abs takes the signed integer types and the float types" $
    map (\typeName => signaturesAndBodiesOutcome "fn f(x: \{typeName}) -> \{typeName} { abs(x) }")
      [ "i8", "i16", "i32", "i64", "i128", "f32", "f64" ]
      `shouldBe` replicate 7 accepted

  test "abs takes no unsigned integer type" $
    map signaturesAndBodiesOutcome
      [ "fn f(x: u8) { abs(x); }"
      , "fn f(x: u16) { abs(x); }"
      , "fn f(x: u32) { abs(x); }"
      , "fn f(x: u64) { abs(x); }"
      , "fn f(x: u128) { abs(x); }"
      , "fn f(x: usize) { abs(x); }" ]
      `shouldBe`
      [ rejectedWith (InvalidMathArgument "abs" u8 (spanAt 1 19))
      , rejectedWith (InvalidMathArgument "abs" u16 (spanAt 1 20))
      , rejectedWith (InvalidMathArgument "abs" u32 (spanAt 1 20))
      , rejectedWith (InvalidMathArgument "abs" u64 (spanAt 1 20))
      , rejectedWith (InvalidMathArgument "abs" u128 (spanAt 1 21))
      , rejectedWith (InvalidMathArgument "abs" usize (spanAt 1 22)) ]

  test "min and max take every numeric type" $
    map (\typeName => signaturesAndBodiesOutcome "fn f(x: \{typeName}, y: \{typeName}) -> \{typeName} { min(max(x, y), y) }")
      [ "i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32", "u64", "u128", "usize", "f32", "f64" ]
      `shouldBe` replicate 13 accepted

  test "min and max take only numbers" $
    map signaturesAndBodiesOutcome
      [ "fn f(x: bit) { min(x, x); }"
      , "fn f(x: bool) { max(x, x); }"
      , "fn f(x: angle32) { min(x, x); }"
      , "fn f(x: angle64) { max(x, x); }" ]
      `shouldBe`
      [ rejectedWith (InvalidMathArgument "min" bit (spanAt 1 20))
      , rejectedWith (InvalidMathArgument "max" bool (spanAt 1 21))
      , rejectedWith (InvalidMathArgument "min" angle32 (spanAt 1 24))
      , rejectedWith (InvalidMathArgument "max" angle64 (spanAt 1 24)) ]

  test "every other math function takes an f32 or an f64 and returns the same type" $
    map (\functionName => bimap show (\typeTables => (localBindingTypes "a" typeTables, localBindingTypes "b" typeTables)) (signaturesAndBodiesTables "fn f(x: f32, y: f64) { let a = \{functionName}(x); let b = \{functionName}(y); }"))
      [ "acos", "asin", "atan", "ceil", "cos", "exp", "floor", "ln", "log2", "log10", "round", "sin", "sqrt", "tan" ]
      `shouldBe` replicate 14 (Right ([f32], [f64]))

  test "every other math function takes no integer" $
    let floatFunctionNames = [ "acos", "asin", "atan", "ceil", "cos", "exp", "floor", "ln", "log2", "log10", "round", "sin", "sqrt", "tan" ]
    in map (\functionName => signaturesAndBodiesOutcome "fn f(x: i32) { \{functionName}(x); }") floatFunctionNames
         `shouldBe` map (\functionName => rejectedWith (InvalidMathArgument functionName i32 (spanAt 1 (length functionName + 17)))) floatFunctionNames

  test "a math function rejects an argument that is not a number, at the argument" $
    map signaturesAndBodiesOutcome
      [ "fn f(x: i32) { sin(x); }"
      , "fn f() { sqrt(2); }"
      , "fn f() { abs(true); }"
      , "fn f(x: &f64) { sin(x); }"
      , "fn f(x: &i32) { min(x, 1); }"
      , "fn f(x: (f64, f64)) { cos(x); }"
      , "fn f() { exp(0.5 as angle64); }"
      , "fn f(q: &qbit) { sin(q); }"
      , "fn f(p: param) { max(p, p); }"
      , "fn f(xs: &[f64]) { sin(xs[0..1]); }" ]
      `shouldBe`
      [ rejectedWith (InvalidMathArgument "sin" i32 (spanAt 1 20))
      , rejectedWith (InvalidMathArgument "sqrt" i32 (spanAt 1 15))
      , rejectedWith (InvalidMathArgument "abs" bool (spanAt 1 14))
      , rejectedWith (InvalidMathArgument "sin" (ref f64) (spanAt 1 21))
      , rejectedWith (InvalidMathArgument "min" (ref i32) (spanAt 1 21))
      , rejectedWith (InvalidMathArgument "cos" (tuple [f64, f64]) (spanAt 1 27))
      , rejectedWith (InvalidMathArgument "exp" angle64 (spanAt 1 14))
      , rejectedWith (InvalidMathArgument "sin" qbitRef (spanAt 1 22))
      , rejectedWith (InvalidMathArgument "max" param (spanAt 1 22))
      , rejectedWith (UnsizedValue (slice f64) (spanAt 1 24)) ]

  test "a literal that no overload can take is reported before a later error" $
    signaturesAndBodiesOutcome "fn f() { sqrt(2); let y: bool = 1; }"
      `shouldBe` rejectedWith (InvalidMathArgument "sqrt" i32 (spanAt 1 15))

  test "an unsuffixed literal takes the type that the other argument or the expected type decides" $
    map (\program => bimap show (localBindingTypes "y") (signaturesAndBodiesTables program))
      [ "fn f(x: u8) { let y = min(1, x); }"
      , "fn f(x: f32) { let y = max(x, 0.5); }"
      , "fn f() { let y: u8 = min(1, 2); }"
      , "fn f() { let y: f32 = sin(0.5); }"
      , "fn f() { let y: i64 = abs(-5); }"
      , "fn f() { let y = max(1, 2); }"
      , "fn f() { let y = sin(0.5); }" ]
      `shouldBe`
      [ Right [u8]
      , Right [f32]
      , Right [u8]
      , Right [f32]
      , Right [i64]
      , Right [i32]
      , Right [f64] ]

  test "the literal arguments of a math function must fit the selected type" $
    map signaturesAndBodiesOutcome
      [ "fn f(x: u8) { min(x, 256); }"
      , "fn f() { let y: u8 = max(256, 1); }"
      , "fn f() { let y: f32 = sin(1e39); }" ]
      `shouldBe`
      [ rejectedWith (IntegerLiteralOutOfRange 256 u8 (spanAt 1 22))
      , rejectedWith (IntegerLiteralOutOfRange 256 u8 (spanAt 1 26))
      , rejectedWith (FloatLiteralOutOfRange "1e39" f32 (spanAt 1 27)) ]

  test "an overload that later code selects must exist" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let x = 1; let y = abs(x); let z: u8 = x; }"
      , "fn f() { let x = 1; let y = abs(x); let z: i8 = x; }"
      , "fn f() { let y: bit = min(0, 1); }"
      , "fn f() { let y: angle32 = sin(0.5); }"
      , "fn f() { let y: angle64 = max(0.5, 1.0); }" ]
      `shouldBe`
      [ rejectedWith (InvalidMathArgument "abs" u8 (spanAt 1 33))
      , accepted
      , rejectedWith (InvalidMathArgument "min" bit (spanAt 1 27))
      , rejectedWith (InvalidMathArgument "sin" angle32 (spanAt 1 31))
      , rejectedWith (InvalidMathArgument "max" angle64 (spanAt 1 31)) ]

  test "a math function takes an argument whose type is still open, which later code must decide" $
    map signaturesAndBodiesOutcome
      [ "fn f(i: usize) { let v = []; let y = abs(v[i]); let w: [i32; 0] = v; }"
      , "fn f(i: usize) { let v = []; let y: i64 = abs(v[i]); }"
      , "fn f(i: usize, x: u8) { let v = []; let y = min(v[i], x); let w: [u8; 0] = v; }"
      , "fn f(i: usize) { let v = []; let y = abs(v[i]); let w: [u8; 0] = v; }"
      , "fn f(i: usize) { let v = []; min(v[i], true); }"
      , "fn f(i: usize) { let v = []; let y = abs(v[i]); }" ]
      `shouldBe`
      [ accepted
      , accepted
      , accepted
      , rejectedWith (InvalidMathArgument "abs" u8 (spanAt 1 42))
      , rejectedWith (InvalidMathArgument "min" bool (spanAt 1 40))
      , rejectedWith (CannotInferType (spanAt 1 22)) ]

  test "an argument of type ! leaves the overload to the other argument or the expected type" $
    map (\program => bimap show (localBindingTypes "y") (signaturesAndBodiesTables program))
      [ "fn f() { let y = min(return, 1u8); }"
      , "fn f() { let y = max(1i64, return); }"
      , "fn f() { let y: i16 = abs(return); }"
      , "fn f() { let y: f32 = sin(return); }" ]
      `shouldBe`
      [ Right [u8]
      , Right [i64]
      , Right [i16]
      , Right [f32] ]

  test "a call of a math function whose arguments never finish is accepted when its overload exists" $
    map signaturesAndBodiesOutcome
      [ "fn f() -> i32 { min(1i32, return 7) }"
      , "fn f() { min(return, true); }"
      , "fn f() { let y: bool = abs(return); }"
      , "fn f() { let y = abs(return); }"
      , "fn f() { sin(loop { }); }" ]
      `shouldBe`
      [ accepted
      , rejectedWith (InvalidMathArgument "min" bool (spanAt 1 22))
      , rejectedWith (InvalidMathArgument "abs" bool (spanAt 1 28))
      , rejectedWith (CannotInferType (spanAt 1 22))
      , rejectedWith (CannotInferType (spanAt 1 14)) ]

  test "a missing overload is reported at a first argument of type ! only when the other argument has that type too" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let x: bit = 1; let y = min(return, x); }"
      , "fn f() { let x = 1; let y = min(return, x); let b: bit = x; }"
      , "fn f() { let x = 1; let y = max({ return; }, x); let b: bit = x; }"
      , "fn f() { let x = 1; let y = min(loop { }, x); let b: bit = x; }"
      , "fn f() { let y: bit = min(return, 1); }"
      , "fn f() { let x = 1; let y = min(x, return); let b: bit = x; }"
      , "fn f() { let x = 1; let z = 2; let y = min(z, x); let b: bit = x; }"
      , "fn f() { let x = 1; let y = min(return, x); let b: i8 = x; }"
      , "fn f() { let y: bit = min(return, return); }"
      , "fn f() { let y = min(return, return); }" ]
      `shouldBe`
      [ rejectedWith (InvalidMathArgument "min" bit (spanAt 1 46))
      , rejectedWith (InvalidMathArgument "min" bit (spanAt 1 41))
      , rejectedWith (InvalidMathArgument "max" bit (spanAt 1 46))
      , rejectedWith (InvalidMathArgument "min" bit (spanAt 1 43))
      , rejectedWith (InvalidMathArgument "min" bit (spanAt 1 35))
      , rejectedWith (InvalidMathArgument "min" bit (spanAt 1 33))
      , rejectedWith (InvalidMathArgument "min" bit (spanAt 1 44))
      , accepted
      , rejectedWith (InvalidMathArgument "min" bit (spanAt 1 35))
      , rejectedWith (CannotInferType (spanAt 1 30)) ]

  test "the error for an argument that a math function does not take names the function and the type" $
    ( signaturesAndBodiesOutcome "fn f(x: u8) { abs(x); }"
    , signaturesAndBodiesOutcome "fn f() { sqrt(2); }"
    ) `shouldBe`
      ( Left "Type error at test-fixture.rs:1:19: The function 'abs' cannot be applied to a value of type 'u8'."
      , Left "Type error at test-fixture.rs:1:15: The function 'sqrt' cannot be applied to a value of type 'i32'."
      )

  test "the first argument of a math function decides the type of the second" $
    map signaturesAndBodiesOutcome
      [ "fn f() { min(1, 2.0); }"
      , "fn f() { min(true, 1); }"
      , "fn f(x: f32, y: f64) { max(x, y); }"
      , "fn f(x: i32, y: &i32) { min(x, y); }"
      , "fn f(x: i32, ys: &[i32]) { min(x, ys[0..1]); }"
      , "fn f(c: bool, x: f32) { let y: f32 = min(if c { 1.0 } else { x }, loop { break 2.0; }); }"
      , "fn f(c: bool, x: f32) { min(x, if c { 1.0 } else { 2 }); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch i32 f64 (spanAt 1 17))
      , rejectedWith (InvalidMathArgument "min" bool (spanAt 1 14))
      , rejectedWith (TypeMismatch f32 f64 (spanAt 1 31))
      , rejectedWith (TypeMismatch i32 (ref i32) (spanAt 1 32))
      , rejectedWith (TypeMismatch i32 (slice i32) (spanAt 1 35))
      , accepted
      , rejectedWith (TypeMismatch f32 i32 (spanAt 1 52)) ]

  test "the arguments and the result of a math function share one type, so any of them decides the others" $
    map (\program => bimap show (\typeTables => (localBindingTypes "x" typeTables, localBindingTypes "y" typeTables)) (signaturesAndBodiesTables program))
      [ "fn f() { let x = 1; let y: i64 = abs(x); }"
      , "fn f() { let x = 1; let y = abs(x) + 1i64; }"
      , "fn f() { let x = 1; let y = 2; min(x, y); let z: u8 = y; }"
      , "fn f() { let x = 0.5; let y = 0.25; let z: f32 = max(x, y); }" ]
      `shouldBe`
      [ Right ([i64], [i64])
      , Right ([i64], [i64])
      , Right ([u8], [u8])
      , Right ([f32], [f32]) ]

  test "a math function that has joined two open types makes a later difference between them a mismatch" $
    signaturesAndBodiesOutcome "fn f() { let x = 1; let y = 2; min(x, y); let z: u8 = y; let w: u16 = x; }"
      `shouldBe` rejectedWith (TypeMismatch u16 u8 (spanAt 1 71))

  test "a math function does not convert its result" $
    signaturesAndBodiesOutcome "fn f(x: f32) { let y: f64 = sin(x); }"
      `shouldBe` rejectedWith (TypeMismatch f64 f32 (spanAt 1 29))

  test "a type is expected of an argument of a math function or of turns, so a negated block may not hold a reference" $
    map signaturesAndBodiesOutcome
      [ "fn f(r: &f64) { sin(-{ r }); }"
      , "fn f(r: &i32) { min(1i32, -{ r }); }"
      , "fn f(r: &i32) { turns(-{ r }, 4); }"
      , "fn f(r: &i32) { turns(1, -{ r }); }"
      , "fn f(r: &i32, s: &f64) { sin(-s); min(-r, 1); turns(-r, -{ *r }); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (ref f64) f64 (spanAt 1 21))
      , rejectedWith (TypeMismatch i32 (ref i32) (spanAt 1 30))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 23))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 26))
      , accepted ]

  test "a call of a math function or of turns has its number of arguments checked before their types" $
    map signaturesAndBodiesOutcome
      [ "fn f() { sin(); }"
      , "fn f() { abs(true, 1); }"
      , "fn f() { min(true); }"
      , "fn f() { max(1, 2, 3); }"
      , "fn f() { turns(); }"
      , "fn f() { turns(true); }"
      , "fn f() { turns(1, 2, 3); }" ]
      `shouldBe`
      [ rejectedWith (WrongArgumentCount 1 0 (spanAt 1 10))
      , rejectedWith (WrongArgumentCount 1 2 (spanAt 1 10))
      , rejectedWith (WrongArgumentCount 2 1 (spanAt 1 10))
      , rejectedWith (WrongArgumentCount 2 3 (spanAt 1 10))
      , rejectedWith (WrongArgumentCount 2 0 (spanAt 1 10))
      , rejectedWith (WrongArgumentCount 2 1 (spanAt 1 10))
      , rejectedWith (WrongArgumentCount 2 3 (spanAt 1 10)) ]

  test "a call of a math function records the type of the selected overload at its callee, and its call resolution" $
    map (\program => bimap show (\typeTables => (callableTypesOfExpressions typeTables, describeCallResolutions typeTables)) (signaturesAndBodiesTables program))
      [ "fn f(x: i16) { abs(x); }"
      , "fn f() { let y: u8 = min(1, 2); }"
      , "fn f(x: f32) { sqrt(x); }" ]
      `shouldBe`
      [ Right ([fnType EffectClassical [i16] i16], ["function abs, arguments [\"by value\"]"])
      , Right ([fnType EffectClassical [u8, u8] u8], ["function min, arguments [\"by value\", \"by value\"]"])
      , Right ([fnType EffectClassical [f32] f32], ["function sqrt, arguments [\"by value\"]"]) ]

  test "a declared function or a local that shadows a math function or turns is called as any other" $
    map signaturesAndBodiesOutcome
      [ "fn sin(x: bool) -> bool { x } fn f() { sin(true); }"
      , "fn f(min: fn(x: bool) -> bool) { min(true); }"
      , "fn turns(x: bool) -> angle32 { 0.5 } fn f() { let a: angle32 = turns(true); }"
      , "fn turns(x: bool) -> angle32 { 0.5 } fn f() { let a: angle64 = turns(true); }" ]
      `shouldBe`
      [ accepted
      , accepted
      , accepted
      , rejectedWith (TypeMismatch angle64 angle32 (spanAt 1 64)) ]

  test "a math function or turns held by a value has the types of one overload" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let g = min; let y: f64 = g(1.0, 2.0); }"
      , "fn f() { let g = min; g(1, 2); }"
      , "fn f(x: f32) { let g = sin; g(x); }"
      , "fn f() { let g = turns; let a: angle32 = g(1, 4); }"
      , "fn f() { let g = turns; let a: angle64 = g(1, 4); }" ]
      `shouldBe`
      [ accepted
      , rejectedWith (TypeMismatch f64 i32 (spanAt 1 25))
      , rejectedWith (TypeMismatch f64 f32 (spanAt 1 31))
      , accepted
      , rejectedWith (TypeMismatch angle64 angle32 (spanAt 1 42)) ]

  test "a math function or turns can be called through a reference, a tuple, a join and a parameter" $
    map signaturesAndBodiesOutcome
      [ "fn f(x: f64) { let y: f64 = (&sin)(x); let a: angle32 = (&turns)(1, 4); }"
      , "fn f(x: f64) { let g = (sin, turns); let y: f64 = g.0(x); let a: angle32 = g.1(1, 4); }"
      , "fn f(c: bool, x: f64) { let g = if c { sin } else { cos }; let y: f64 = g(x); }"
      , "fn run(g: classical fn(x: f64) -> f64) {} fn f() { run(sin); run(abs); }"
      , "fn run(g: classical fn(n: i64, d: i64) -> angle32) {} fn f() { run(turns); }"
      , "fn run(g: classical fn(x: f32) -> f32) {} fn f() { run(sin); }" ]
      `shouldBe`
      [ accepted
      , accepted
      , accepted
      , accepted
      , accepted
      , rejectedWith (TypeMismatch (fnType EffectClassical [f32] f32) (fnType EffectClassical [f64] f64) (spanAt 1 56)) ]

  test "the arguments of turns may each have any integer type" $
    map (\typeName => signaturesAndBodiesOutcome "fn f(n: \{typeName}, d: \{typeName}, k: i32) { turns(n, d); turns(n, k); turns(k, d); }")
      [ "i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32", "u64", "u128", "usize" ]
      `shouldBe` replicate 11 accepted

  test "turns takes only integers, and reports any other argument where it is written" $
    map signaturesAndBodiesOutcome
      [ "fn f() { turns(1.5, 4); }"
      , "fn f(d: f32) { turns(1, d); }"
      , "fn f(b: bit) { turns(b, 4); }"
      , "fn f() { turns(1, true); }"
      , "fn f(n: &i32) { turns(n, 4); }"
      , "fn f(a: angle32) { turns(1, a); }"
      , "fn f(ns: &[i32]) { turns(ns[0..1], 4); }"
      , "fn f() { turns(1.5, true); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch i64 f64 (spanAt 1 16))
      , rejectedWith (TypeMismatch i64 f32 (spanAt 1 25))
      , rejectedWith (TypeMismatch i64 bit (spanAt 1 22))
      , rejectedWith (TypeMismatch i64 bool (spanAt 1 19))
      , rejectedWith (TypeMismatch i64 (ref i32) (spanAt 1 23))
      , rejectedWith (TypeMismatch i64 angle32 (spanAt 1 29))
      , rejectedWith (TypeMismatch i64 (slice i32) (spanAt 1 26))
      , rejectedWith (TypeMismatch i64 f64 (spanAt 1 16)) ]

  test "an unsuffixed literal argument of turns is an i64, and so is a local that holds one" $
    map (\program => bimap show (localBindingTypes "n") (signaturesAndBodiesTables program))
      [ "fn f() { let n = 1; turns(n, 4); }"
      , "fn f() { let n = 4; turns(1u8, n); }"
      , "fn f() { let n = 1; turns(1, 4); }" ]
      `shouldBe`
      [ Right [i64]
      , Right [i64]
      , Right [i32] ]

  test "an operation on literals in an argument of turns has the type of a suffixed one, or else is an i64" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f() { turns(1 + 2, 2 * 4); }"
      , "fn f() { turns(1u8 + 2, 2 * 4u16); }" ]
      `shouldBe`
      [ Right [fnType EffectClassical [i64, i64] angle32]
      , Right [fnType EffectClassical [u8, u16] angle32] ]

  test "an unsuffixed denominator of turns may be as large as 2^62" $
    map signaturesAndBodiesOutcome
      [ "fn f() { turns(1, 4611686018427387904); }"
      , "fn f() { turns(1, 4611686018427387905); }"
      , "fn f() { turns(1, 9223372036854775808); }"
      , "fn f() { let n = 1; turns(n, 4); let m: u8 = n; }" ]
      `shouldBe`
      [ accepted
      , rejectedWith (TurnsDenominatorOutOfRange 4611686018427387905 (spanAt 1 19))
      , rejectedWith (IntegerLiteralOutOfRange 9223372036854775808 i64 (spanAt 1 19))
      , rejectedWith (TypeMismatch u8 i64 (spanAt 1 46)) ]

  test "an argument of turns whose type is open waits for it, and one of type ! is an i64" $
    map (\program => bimap show (\typeTables => (callableTypesOfExpressions typeTables, describeCallResolutions typeTables)) (signaturesAndBodiesTables program))
      [ "fn f(i: usize) { let v = []; turns(v[i], 4); let w: [u8; 0] = v; }"
      , "fn f(i: usize) { let v = []; turns(1, v[i]); let w: [u16; 0] = v; }"
      , "fn f() { turns(return, 4u8); }"
      , "fn f() { let n = return; turns(n, 4); }" ]
      `shouldBe`
      [ Right ([fnType EffectClassical [u8, i64] angle32], ["function turns, arguments [\"by value\", \"by value\"]"])
      , Right ([fnType EffectClassical [i64, u16] angle32], ["function turns, arguments [\"by value\", \"by value\"]"])
      , Right ([fnType EffectClassical [i64, u8] angle32], ["function turns, arguments [\"by value\", \"by value\"]"])
      , Right ([fnType EffectClassical [i64, i64] angle32], ["function turns, arguments [\"by value\", \"by value\"]"]) ]

  test "an open argument of turns must become an integer" $
    map signaturesAndBodiesOutcome
      [ "fn f(i: usize) { let v = []; turns(v[i], 4); let w: [f32; 0] = v; }"
      , "fn f(i: usize) { let v = []; turns(1, v[i]); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch i64 f32 (spanAt 1 36))
      , rejectedWith (CannotInferType (spanAt 1 22)) ]

  test "a call of turns records the angle type that is expected of it, also at its callee" $
    map (\program => bimap show (\typeTables => (callableTypesOfExpressions typeTables, describeCallResolutions typeTables)) (signaturesAndBodiesTables program))
      [ "fn f() { let a = turns(1, 4); }"
      , "fn f() { let a: angle32 = turns(1, 4); }"
      , "fn f(n: u8) { let a: angle64 = turns(n, 4); }" ]
      `shouldBe`
      [ Right ([fnType EffectClassical [i64, i64] angle32], ["function turns, arguments [\"by value\", \"by value\"]"])
      , Right ([fnType EffectClassical [i64, i64] angle32], ["function turns, arguments [\"by value\", \"by value\"]"])
      , Right ([fnType EffectClassical [u8, i64] angle64], ["function turns, arguments [\"by value\", \"by value\"]"]) ]

  -- The ! and () come from the `return ();` that desugaring appends to the body.
  test "a turns call has the angle type that is expected of it recorded as its own type" $
    map (\program => bimap show (\typeTables => values typeTables.expressionTypes) (signaturesAndBodiesTables program))
      [ "fn f() { let a = turns(1, 4); }"
      , "fn f() { let a: angle64 = turns(1, 4); }" ]
      `shouldBe`
      [ Right [never, unit, fnType EffectClassical [i64, i64] angle32, angle32, i64, i64]
      , Right [never, unit, fnType EffectClassical [i64, i64] angle64, angle64, i64, i64] ]

  test "an angle64 that is expected of a value reaches the turns call that produces it" $
    map signaturesAndBodiesOutcome
      [ "const A: angle64 = turns(1, 4);"
      , "fn f() -> angle64 { return turns(1, 4); }"
      , "fn g(a: angle64) {} fn f() { g(turns(1, 4)); }"
      , "fn f() { let mut a: angle64 = 0.5; a = turns(1, 4); }"
      , "fn f(x: angle64) { let mut a; a = x; a = turns(1, 4); }"
      , "fn f(c: bool) -> angle64 { if c { return turns(1, 4); } turns(1, 8) }"
      , "fn f() { let a: angle64 = { turns(1, 4) }; }"
      , "fn f(c: bool) { let a: angle64 = if c { turns(1, 4) } else { turns(1, 8) }; }"
      , "fn f() { let a: angle64 = loop { break turns(1, 4); }; }"
      , "fn f() { let a: (angle64, angle32) = (turns(1, 4), turns(1, 4)); }"
      , "fn f() { let a: [angle64; 2] = [turns(1, 4), turns(1, 8)]; let b: [angle64; 2] = [turns(1, 4); 2]; }" ]
      `shouldBe` replicate 11 accepted

  test "where no angle64 is expected of the turns call itself, it is an angle32" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let a = turns(1, 4); let b: angle64 = a; }"
      , "fn f() { let a; a = turns(1, 4); let b: angle64 = a; }"
      , "fn f() { let a: angle64 = { let b = turns(1, 4); b }; }"
      , "fn f() { let p: param = turns(1, 4); }"
      , "fn f() { let a: angle64 = -turns(1, 4); }"
      , "fn f() { let a: angle64 = turns(1, 4) + turns(1, 8); }"
      , "fn f() { let a: &angle64 = &turns(1, 4); }"
      , "fn f(a: angle64) { a == turns(1, 4); }"
      , "fn f() { let a = turns(1, 4); let b: angle32 = -turns(1, 4) + a; }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch angle64 angle32 (spanAt 1 48))
      , rejectedWith (TypeMismatch angle64 angle32 (spanAt 1 51))
      , rejectedWith (TypeMismatch angle64 angle32 (spanAt 1 50))
      , rejectedWith (TypeMismatch param angle32 (spanAt 1 25))
      , rejectedWith (TypeMismatch angle64 angle32 (spanAt 1 27))
      , rejectedWith (TypeMismatch angle64 angle32 (spanAt 1 27))
      , rejectedWith (TypeMismatch (ref angle64) (ref angle32) (spanAt 1 28))
      , rejectedWith (InvalidBinaryOperands "==" angle64 angle32 (spanAt 1 20))
      , accepted ]

-- Function values and the effect order: a provided effect
-- satisfies a required one when classical <= uncompsafe <= unitary <=
-- {isometry, coisometry} <= general, and a join takes the least common effect.
-- Only declared functions make width claims, so written i32 -> i32
-- function types can carry every effect.
effectOrderTests : List TestResult
effectOrderTests = Test.do
  test "a classical function value satisfies classical, uncompsafe, unitary, isometry, coisometry and general function types" $
    signaturesAndBodiesOutcome "fn f(h: classical fn(x: i32) -> i32) { let v0: classical fn(x: i32) -> i32 = h; let v1: uncompsafe fn(x: i32) -> i32 = h; let v2: unitary fn(x: i32) -> i32 = h; let v3: isometry fn(x: i32) -> i32 = h; let v4: coisometry fn(x: i32) -> i32 = h; let v5: general fn(x: i32) -> i32 = h; }"
      `shouldBe` accepted

  test "an uncompsafe function value satisfies uncompsafe, unitary, isometry, coisometry and general function types" $
    signaturesAndBodiesOutcome "fn f(h: uncompsafe fn(x: i32) -> i32) { let v0: uncompsafe fn(x: i32) -> i32 = h; let v1: unitary fn(x: i32) -> i32 = h; let v2: isometry fn(x: i32) -> i32 = h; let v3: coisometry fn(x: i32) -> i32 = h; let v4: general fn(x: i32) -> i32 = h; }"
      `shouldBe` accepted

  test "a unitary function value satisfies unitary, isometry, coisometry and general function types" $
    signaturesAndBodiesOutcome "fn f(h: unitary fn(x: i32) -> i32) { let v0: unitary fn(x: i32) -> i32 = h; let v1: isometry fn(x: i32) -> i32 = h; let v2: coisometry fn(x: i32) -> i32 = h; let v3: general fn(x: i32) -> i32 = h; }"
      `shouldBe` accepted

  test "an isometry function value satisfies isometry and general function types" $
    signaturesAndBodiesOutcome "fn f(h: isometry fn(x: i32) -> i32) { let v0: isometry fn(x: i32) -> i32 = h; let v1: general fn(x: i32) -> i32 = h; }"
      `shouldBe` accepted

  test "a coisometry function value satisfies coisometry and general function types" $
    signaturesAndBodiesOutcome "fn f(h: coisometry fn(x: i32) -> i32) { let v0: coisometry fn(x: i32) -> i32 = h; let v1: general fn(x: i32) -> i32 = h; }"
      `shouldBe` accepted

  test "a general function value satisfies general function types" $
    signaturesAndBodiesOutcome "fn f(h: general fn(x: i32) -> i32) { let v0: general fn(x: i32) -> i32 = h; }"
      `shouldBe` accepted

  test "an uncompsafe function value does not satisfy a classical function type" $
    signaturesAndBodiesOutcome "fn f(h: uncompsafe fn(x: i32) -> i32) { let g: classical fn(x: i32) -> i32 = h; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectClassical [i32] i32) (fnType EffectUncompsafe [i32] i32) (spanAt 1 78))

  test "a unitary function value does not satisfy a classical function type" $
    signaturesAndBodiesOutcome "fn f(h: unitary fn(x: i32) -> i32) { let g: classical fn(x: i32) -> i32 = h; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectClassical [i32] i32) (fnType EffectUnitary [i32] i32) (spanAt 1 75))

  test "a unitary function value does not satisfy an uncompsafe function type" $
    signaturesAndBodiesOutcome "fn f(h: unitary fn(x: i32) -> i32) { let g: uncompsafe fn(x: i32) -> i32 = h; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectUncompsafe [i32] i32) (fnType EffectUnitary [i32] i32) (spanAt 1 76))

  test "an isometry function value does not satisfy a classical function type" $
    signaturesAndBodiesOutcome "fn f(h: isometry fn(x: i32) -> i32) { let g: classical fn(x: i32) -> i32 = h; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectClassical [i32] i32) (fnType EffectIsometry [i32] i32) (spanAt 1 76))

  test "an isometry function value does not satisfy an uncompsafe function type" $
    signaturesAndBodiesOutcome "fn f(h: isometry fn(x: i32) -> i32) { let g: uncompsafe fn(x: i32) -> i32 = h; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectUncompsafe [i32] i32) (fnType EffectIsometry [i32] i32) (spanAt 1 77))

  test "an isometry function value does not satisfy a unitary function type" $
    signaturesAndBodiesOutcome "fn f(h: isometry fn(x: i32) -> i32) { let g: unitary fn(x: i32) -> i32 = h; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectUnitary [i32] i32) (fnType EffectIsometry [i32] i32) (spanAt 1 74))

  test "an isometry function value does not satisfy a coisometry function type" $
    signaturesAndBodiesOutcome "fn f(h: isometry fn(x: i32) -> i32) { let g: coisometry fn(x: i32) -> i32 = h; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectCoisometry [i32] i32) (fnType EffectIsometry [i32] i32) (spanAt 1 77))

  test "a coisometry function value does not satisfy a classical function type" $
    signaturesAndBodiesOutcome "fn f(h: coisometry fn(x: i32) -> i32) { let g: classical fn(x: i32) -> i32 = h; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectClassical [i32] i32) (fnType EffectCoisometry [i32] i32) (spanAt 1 78))

  test "a coisometry function value does not satisfy an uncompsafe function type" $
    signaturesAndBodiesOutcome "fn f(h: coisometry fn(x: i32) -> i32) { let g: uncompsafe fn(x: i32) -> i32 = h; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectUncompsafe [i32] i32) (fnType EffectCoisometry [i32] i32) (spanAt 1 79))

  test "a coisometry function value does not satisfy a unitary function type" $
    signaturesAndBodiesOutcome "fn f(h: coisometry fn(x: i32) -> i32) { let g: unitary fn(x: i32) -> i32 = h; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectUnitary [i32] i32) (fnType EffectCoisometry [i32] i32) (spanAt 1 76))

  test "a coisometry function value does not satisfy an isometry function type" $
    signaturesAndBodiesOutcome "fn f(h: coisometry fn(x: i32) -> i32) { let g: isometry fn(x: i32) -> i32 = h; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectIsometry [i32] i32) (fnType EffectCoisometry [i32] i32) (spanAt 1 77))

  test "a general function value does not satisfy a classical function type" $
    signaturesAndBodiesOutcome "fn f(h: general fn(x: i32) -> i32) { let g: classical fn(x: i32) -> i32 = h; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectClassical [i32] i32) (fnType EffectGeneral [i32] i32) (spanAt 1 75))

  test "a general function value does not satisfy an uncompsafe function type" $
    signaturesAndBodiesOutcome "fn f(h: general fn(x: i32) -> i32) { let g: uncompsafe fn(x: i32) -> i32 = h; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectUncompsafe [i32] i32) (fnType EffectGeneral [i32] i32) (spanAt 1 76))

  test "a general function value does not satisfy a unitary function type" $
    signaturesAndBodiesOutcome "fn f(h: general fn(x: i32) -> i32) { let g: unitary fn(x: i32) -> i32 = h; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectUnitary [i32] i32) (fnType EffectGeneral [i32] i32) (spanAt 1 73))

  test "a general function value does not satisfy an isometry function type" $
    signaturesAndBodiesOutcome "fn f(h: general fn(x: i32) -> i32) { let g: isometry fn(x: i32) -> i32 = h; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectIsometry [i32] i32) (fnType EffectGeneral [i32] i32) (spanAt 1 74))

  test "a general function value does not satisfy a coisometry function type" $
    signaturesAndBodiesOutcome "fn f(h: general fn(x: i32) -> i32) { let g: coisometry fn(x: i32) -> i32 = h; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectCoisometry [i32] i32) (fnType EffectGeneral [i32] i32) (spanAt 1 76))

  test "joining isometry and coisometry function values gives general" $
    signaturesAndBodiesOutcome "fn f(c: bool, a: isometry fn(x: i32) -> i32, b: coisometry fn(x: i32) -> i32) { let g = if c { a } else { b }; let h: isometry fn(x: i32) -> i32 = g; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectIsometry [i32] i32) (fnType EffectGeneral [i32] i32) (spanAt 1 148))

  test "joining classical and unitary function values gives unitary" $
    signaturesAndBodiesOutcome "fn f(c: bool, a: classical fn(x: i32) -> i32, b: unitary fn(x: i32) -> i32) { let g = if c { a } else { b }; let h: unitary fn(x: i32) -> i32 = g; }"
      `shouldBe` accepted

  test "joining classical and unitary function values does not give uncompsafe" $
    signaturesAndBodiesOutcome "fn f(c: bool, a: classical fn(x: i32) -> i32, b: unitary fn(x: i32) -> i32) { let g = if c { a } else { b }; let h: uncompsafe fn(x: i32) -> i32 = g; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectUncompsafe [i32] i32) (fnType EffectUnitary [i32] i32) (spanAt 1 148))

-- Function components are invariant even where an ordinary call or return
-- permits a coercion (spec sections 9, 51, 53).
callableComponentTests : List TestResult
callableComponentTests = Test.do
  test "array-to-slice argument coercion does not change a function parameter type" $
    signaturesAndBodiesOutcome "fn f(g: fn(xs: &[i32])) { let h: fn(xs: &[i32; 2]) = g; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectGeneral [ref (array i32 2)] unit) (fnType EffectGeneral [ref (slice i32)] unit) (spanAt 1 54))

  test "mutable-to-shared reborrowing does not change a function parameter type" $
    signaturesAndBodiesOutcome "fn f(g: fn(x: &i32)) { let h: fn(x: &mut i32) = g; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectGeneral [refMut i32] unit) (fnType EffectGeneral [ref i32] unit) (spanAt 1 49))

  test "array-to-slice return coercion does not change a function result type" $
    signaturesAndBodiesOutcome "fn f(g: fn(xs: &[i32; 2]) -> &[i32; 2]) { let h: fn(xs: &[i32; 2]) -> &[i32] = g; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectGeneral [ref (array i32 2)] (ref (slice i32))) (fnType EffectGeneral [ref (array i32 2)] (ref (array i32 2))) (spanAt 1 80))

  test "a branch join cannot weaken a function effect behind a reference" $
    signaturesAndBodiesOutcome "fn f(c: bool, a: classical fn(x: i32) -> i32, b: fn(x: i32) -> i32) { let r = if c { &a } else { &b }; }"
      `shouldBe` rejectedWith (TypeMismatch (ref (fnType EffectClassical [i32] i32)) (ref (fnType EffectGeneral [i32] i32)) (spanAt 1 98))

export
runFunctionTests : IO Bool
runFunctionTests =
  runTests $ concat
    [ typeComparisonTests
    , callTests
    , functionValueTests
    , mathPreludeTests
    , effectOrderTests
    , callableComponentTests
    ]
