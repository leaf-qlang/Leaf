module TypeChecker.Phases.BodyCheck.LiteralAndNameTest

import Data.SortedMap

import TestFramework

import Compiler.Frontend.ASTData
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Syntax.Common
import TypeChecker.Helper
import TypeChecker.Phases.BodyCheck.Helper

%default total

--------------------------------------------------------------------------------
-- Pass B: literals, names and excluded constructs
--------------------------------------------------------------------------------

-- Literals
literalTests : List TestResult
literalTests = Test.do
  test "an unsuffixed integer literal takes the annotated type" $
    signaturesAndBodiesOutcome "fn f() { let x: u8 = 34; }" `shouldBe` accepted

  test "an unconstrained integer literal defaults to i32" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let i = -7; i }" `shouldBe` accepted

  test "a later use fixes an unsuffixed literal's type" $
    signaturesAndBodiesOutcome "fn f() { let x = 5; let y: u8 = x; }" `shouldBe` accepted

  test "a suffixed integer literal has its suffix type" $
    signaturesAndBodiesOutcome "fn f() { let x: i32 = 5u8; }"
      `shouldBe` rejectedWith (TypeMismatch i32 u8 (spanAt 1 23))

  test "a u64 literal is not converted to the usize expected of it" $
    signaturesAndBodiesOutcome "fn f() { let x: usize = 3u64; }"
      `shouldBe` rejectedWith (TypeMismatch usize u64 (spanAt 1 25))

  test "an integer literal is not a bool" $
    signaturesAndBodiesOutcome "fn f() { let x: bool = 1; }"
      `shouldBe` rejectedWith (TypeMismatch bool i32 (spanAt 1 24))

  test "an integer literal binding is recorded with its suffix type, or as i32 without one" $
    bimap show (\typeTables => map (\bindingName => localBindingTypes bindingName typeTables) ["w", "x", "y", "z"])
      (signaturesAndBodiesTables "fn f() { let w = 42; let x = 7u8; let y = 18446744073709551615usize; let z = -128i8; }")
      `shouldBe` Right [[i32], [u8], [usize], [i8]]

  test "an integer literal must fit its type" $
    signaturesAndBodiesOutcome "fn f() { let x: u8 = 256; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 256 u8 (spanAt 1 22))

  test "a negated literal is checked as one signed number" $
    signaturesAndBodiesOutcome "fn f() { let x: i8 = -128; }" `shouldBe` accepted

  test "a negated literal below the signed minimum is rejected" $
    signaturesAndBodiesOutcome "fn f() { let x: i8 = -129; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange (-129) i8 (spanAt 1 22))

  test "a defaulted integer literal must fit i32" $
    signaturesAndBodiesOutcome "fn f() { let x = 3000000000; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 3000000000 i32 (spanAt 1 18))

  test "an integer literal beyond the i32 and u32 ranges fits an expected usize, but not the default i32" $
    (signaturesAndBodiesOutcome "fn f() { let x: usize = 4294967296; }", signaturesAndBodiesOutcome "fn f() { let x = 4294967296; }")
      `shouldBe` (accepted, rejectedWith (IntegerLiteralOutOfRange 4294967296 i32 (spanAt 1 18)))

  test "a usize literal fits up to the largest usize" $
    (signaturesAndBodiesOutcome "fn f() { let x: usize = 18446744073709551615; }", signaturesAndBodiesOutcome "fn f() { let x = 18446744073709551616usize; }")
      `shouldBe` (accepted, rejectedWith (IntegerLiteralOutOfRange 18446744073709551616 usize (spanAt 1 18)))

  test "a bit literal is 0 or 1" $
    signaturesAndBodiesOutcome "fn f() { let b: bit = 1; let c: bit = 0; }" `shouldBe` accepted

  test "a bit literal other than 0 or 1 is rejected" $
    signaturesAndBodiesOutcome "fn f() { let b: bit = 2; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 2 bit (spanAt 1 23))

  test "a u8 literal is not converted to the bit expected of it" $
    signaturesAndBodiesOutcome "fn f() { let b: bit = 1u8; }"
      `shouldBe` rejectedWith (TypeMismatch bit u8 (spanAt 1 23))

  test "hexadecimal, octal and binary literals take their suffix types" $
    signaturesAndBodiesOutcome "fn f() { let h: u8 = 0xff_u8; let o: i16 = 0o70_i16; let b: i64 = 0b1111_1111_1001_0000i64; }"
      `shouldBe` accepted

  test "an unconstrained float literal defaults to f64" $
    signaturesAndBodiesOutcome "fn f() -> f64 { let d = -1000.0; d }" `shouldBe` accepted

  test "an unsuffixed float literal takes the annotated float type" $
    signaturesAndBodiesOutcome "fn f() { let x: f32 = 1.234567; let y: f64 = 1.0e-3; let z = 12E+99_f64; }"
      `shouldBe` accepted

  test "a suffixed float literal has its suffix type" $
    signaturesAndBodiesOutcome "fn f() { let x: f64 = 5f32; }"
      `shouldBe` rejectedWith (TypeMismatch f64 f32 (spanAt 1 23))

  test "a float literal is not an integer" $
    signaturesAndBodiesOutcome "fn f() { let x: i32 = 1.5; }"
      `shouldBe` rejectedWith (TypeMismatch i32 f64 (spanAt 1 23))

  test "boolean and unit literals have bool and unit types" $
    signaturesAndBodiesOutcome "fn f() { let b: bool = true; let u: () = (); }" `shouldBe` accepted

  test "an unsuffixed float literal can be an angle" $
    signaturesAndBodiesOutcome "fn f() { let a: angle64 = 3.141592653589793; let b: angle32 = 34.0; }"
      `shouldBe` accepted

  test "an f64 value is not converted to an angle implicitly" $
    signaturesAndBodiesOutcome "fn f() { let x: f64 = 1.0; let a: angle64 = x; }"
      `shouldBe` rejectedWith (TypeMismatch angle64 f64 (spanAt 1 45))

  test "an integer-looking literal with a float suffix is a float" $
    signaturesAndBodiesOutcome "fn f() -> f32 { 5f32 }" `shouldBe` accepted

  test "a suffixed literal must fit its suffix type" $
    signaturesAndBodiesOutcome "fn f() { let h = 0x1ff_u8; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 511 u8 (spanAt 1 18))

  test "exponent float literals default to f64" $
    signaturesAndBodiesOutcome "fn f() -> f64 { let x = 1.0e-3; let y = 12E+99; let z = 12E+99_f64; x + y + z }"
      `shouldBe` accepted

  test "a float literal must fit its type" $
    signaturesAndBodiesOutcome "fn f() { let x: f32 = 1e39; }"
      `shouldBe` rejectedWith (FloatLiteralOutOfRange "1e39" f32 (spanAt 1 23))

  test "a suffixed float literal must fit its suffix type" $
    signaturesAndBodiesOutcome "fn f() { let x = 1e39f32 as f64; }"
      `shouldBe` rejectedWith (FloatLiteralOutOfRange "1e39f32" f32 (spanAt 1 18))

  test "a defaulted float literal must fit f64" $
    signaturesAndBodiesOutcome "fn f() { let x = 1e400; }"
      `shouldBe` rejectedWith (FloatLiteralOutOfRange "1e400" f64 (spanAt 1 18))

  test "a negated float literal out of range is reported at the literal, not at the minus" $
    (signaturesAndBodiesOutcome "fn f() { let x: f32 = -1e39; }", signaturesAndBodiesOutcome "fn f() { let x = -1e400; }")
      `shouldBe` (rejectedWith (FloatLiteralOutOfRange "1e39" f32 (spanAt 1 24)), rejectedWith (FloatLiteralOutOfRange "1e400" f64 (spanAt 1 19)))

  test "a float literal's range is that of the type a later use fixes" $
    (signaturesAndBodiesOutcome "fn f() { let x = 1e39; let y: f32 = x; }", signaturesAndBodiesOutcome "fn f() { let x = 1e39; let y: f64 = x; }")
      `shouldBe` (rejectedWith (FloatLiteralOutOfRange "1e39" f32 (spanAt 1 18)), accepted)

  test "literals out of range are reported in the order they are written" $
    (signaturesAndBodiesOutcome "fn f() { let a = 3000000000; let b = 1e999; }", signaturesAndBodiesOutcome "fn f() { let a = 1e999; let b = 3000000000; }")
      `shouldBe` (rejectedWith (IntegerLiteralOutOfRange 3000000000 i32 (spanAt 1 18)), rejectedWith (FloatLiteralOutOfRange "1e999" f64 (spanAt 1 18)))

  test "an operator's deferred type rule is reported before the range of an earlier float literal" $
    signaturesAndBodiesOutcome "fn f() { let a = 1e999; let b = 1; let c = b + b; let d: bit = c; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" bit bit (spanAt 1 44))

  test "integer literals out of range are reported in the order they are written, whether or not their types are written" $
    (signaturesAndBodiesOutcome "fn f() { let a = 300u8; let b = 3000000000; }", signaturesAndBodiesOutcome "fn f() { let a = 3000000000; let b = 300u8; }")
      `shouldBe` (rejectedWith (IntegerLiteralOutOfRange 300 u8 (spanAt 1 18)), rejectedWith (IntegerLiteralOutOfRange 3000000000 i32 (spanAt 1 18)))

  test "an integer literal's type mismatch is reported before its range" $
    signaturesAndBodiesOutcome "fn f() { let x: bool = 300u8; }"
      `shouldBe` rejectedWith (TypeMismatch bool u8 (spanAt 1 24))

  test "a type mismatch is reported before the range of an earlier integer literal of a known type" $
    [ signaturesAndBodiesOutcome "fn f() { let a = 300u8; let b: bool = 1.5; }"
    , signaturesAndBodiesOutcome "fn f() { let a: u8 = 300; let b: bool = 1.5; }"
    , signaturesAndBodiesOutcome "fn f() { let a: i8 = -129; let b: bool = 1.5; }"
    , signaturesAndBodiesOutcome "fn g(x: u8) {} fn f() { g(300); let b: bool = 1.5; }"
    , signaturesAndBodiesOutcome "fn f() { let a: (u8, bool) = (300, 1.5); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch bool f64 (spanAt 1 39))
      , rejectedWith (TypeMismatch bool f64 (spanAt 1 41))
      , rejectedWith (TypeMismatch bool f64 (spanAt 1 42))
      , rejectedWith (TypeMismatch bool f64 (spanAt 1 47))
      , rejectedWith (TypeMismatch bool f64 (spanAt 1 36)) ]

  test "an operator's deferred type rule is reported before the range of an earlier integer literal of a known type" $
    signaturesAndBodiesOutcome "fn f() { let a: u8 = 300; let b = 1; let c = b + b; let d: bit = c; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" bit bit (spanAt 1 46))

  test "a type that nothing decides is reported before the range of an earlier integer literal of a known type" $
    signaturesAndBodiesOutcome "fn f() { let a: u8 = 300; let b = []; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 31))

  test "a write through a shared reference is reported before the range of the literal written" $
    signaturesAndBodiesOutcome "fn f(r: &u8) { *r = 300; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 16))

  test "a float literal's type mismatch is reported before its range" $
    signaturesAndBodiesOutcome "fn f() { let x: f64 = 1e39f32; }"
      `shouldBe` rejectedWith (TypeMismatch f64 f32 (spanAt 1 23))

  test "a float literal beyond the f32 range can be an angle" $
    signaturesAndBodiesOutcome "fn f() { let a: angle32 = 1e39; let b: angle64 = 1e39; }" `shouldBe` accepted

  test "an integer literal is not a float" $
    signaturesAndBodiesOutcome "fn f() { let x: f64 = 1; }"
      `shouldBe` rejectedWith (TypeMismatch f64 i32 (spanAt 1 23))

  test "a later use records an unsuffixed literal binding with the type it fixed" $
    bimap show (\typeTables => (localBindingTypes "x" typeTables, localBindingTypes "y" typeTables))
      (signaturesAndBodiesTables "fn f() { let x = 5; let y: u8 = x; }")
      `shouldBe` Right ([u8], [u8])

  test "an unconstrained negated literal binding is recorded as i32" $
    bimap show (localBindingTypes "i") (signaturesAndBodiesTables "fn f() { let i = -7; }")
      `shouldBe` Right [i32]

  test "a literal that becomes out of range only after inference is rejected" $
    signaturesAndBodiesOutcome "fn f() { let x = 300; let y: u8 = x; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 300 u8 (spanAt 1 18))

  test "a negated literal that becomes unsigned only after inference is rejected at the negation" $
    signaturesAndBodiesOutcome "fn f() { let x = -0; let y: u8 = x; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "-" u8 (spanAt 1 18))

  test "a suffixed negated literal is checked as one signed number" $
    signaturesAndBodiesOutcome "fn f() { let x = -128i8; }" `shouldBe` accepted

  test "128i8 without a minus is out of range" $
    signaturesAndBodiesOutcome "fn f() { let x = 128i8; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 128 i8 (spanAt 1 18))

  test "a suffixed negated literal below the signed minimum is rejected" $
    signaturesAndBodiesOutcome "fn f() { let x = -129i8; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange (-129) i8 (spanAt 1 18))

  test "a negated literal typed by a later use is checked as one signed number" $
    signaturesAndBodiesOutcome "fn f() { let x = -128; let y: i8 = x; }" `shouldBe` accepted

  test "a negated literal typed by a later use below the signed minimum is rejected" $
    signaturesAndBodiesOutcome "fn f() { let x = -129; let y: i8 = x; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange (-129) i8 (spanAt 1 18))

  test "a negated literal cannot take an unsigned annotated type" $
    signaturesAndBodiesOutcome "fn f() { let x: u8 = -1; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "-" u8 (spanAt 1 22))

  test "a negated literal that cannot take its annotated type is reported before an error in a later statement" $
    signaturesAndBodiesOutcome "fn f() { let x: u8 = -1; let y: bool = 1; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "-" u8 (spanAt 1 22))

  test "a negated usize or bit literal is rejected, even for zero" $
    (signaturesAndBodiesOutcome "fn f() { let x: usize = -0; }", signaturesAndBodiesOutcome "fn f() { let b: bit = -1; }")
      `shouldBe` (rejectedWith (InvalidUnaryOperand "-" usize (spanAt 1 25)), rejectedWith (InvalidUnaryOperand "-" bit (spanAt 1 23)))

  test "a negated unsigned suffixed literal is rejected before its type is compared with the expected one" $
    signaturesAndBodiesOutcome "fn f() { let a: bool = -1u8; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "-" u8 (spanAt 1 24))

  -- Each minus and its literal are one expression each.
  test "a negated literal and its minus are recorded with one type" $
    ( bimap show (\typeTables => length (filter (== i8) (values typeTables.expressionTypes)))
        (signaturesAndBodiesTables "fn f() { let x = -5i8; let y: i8 = -6; }")
    , bimap show (\typeTables => length (filter (== i32) (values typeTables.expressionTypes)))
        (signaturesAndBodiesTables "fn f() { let x = -7; }") )
      `shouldBe` (Right 4, Right 2)

  test "a negated unsigned suffixed literal is rejected" $
    signaturesAndBodiesOutcome "fn f() { let x = -1u8; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "-" u8 (spanAt 1 18))

  test "an unsuffixed literal takes a constant's declared type" $
    signaturesAndBodiesOutcome "const X: u8 = 255;" `shouldBe` accepted

  test "a constant initializer literal must fit the declared type" $
    signaturesAndBodiesOutcome "const X: u8 = 256;"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 256 u8 (spanAt 1 15))

  test "a function tail literal takes the declared result type" $
    signaturesAndBodiesOutcome "fn f() -> u8 { 255 }" `shouldBe` accepted

  test "a returned literal must fit the declared result type" $
    signaturesAndBodiesOutcome "fn f() -> u8 { return 256; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 256 u8 (spanAt 1 23))

-- Param and string literals
paramAndStringTests : List TestResult
paramAndStringTests = Test.do
  test "Param takes a string literal and returns a param" $
    signaturesAndBodiesOutcome "fn f() { let theta: param = Param(\"theta\"); }" `shouldBe` accepted

  -- The ! and () come from the `return ();` that desugaring appends to the body.
  test "a Param call records its callee type, argument type and call resolution" $
    bimap show (\typeTables => (values typeTables.expressionTypes, describeCallResolutions typeTables))
      (signaturesAndBodiesTables "fn f() { let p = Param(\"theta\"); }")
      `shouldBe` Right
        ( [never, unit, fnType EffectClassical [LeafStringLiteralType] param, param, LeafStringLiteralType]
        , ["function Param, arguments [\"by value\"]"] )

  test "a string literal outside Param is unsupported" $
    signaturesAndBodiesOutcome "fn f() { let name = \"theta\"; }"
      `shouldBe` rejectedWith (UnsupportedFeature "string literal" (spanAt 1 21))

  test "Param takes exactly one argument" $
    signaturesAndBodiesOutcome "fn f() { let t = Param(\"a\", \"b\"); }"
      `shouldBe` rejectedWith (WrongArgumentCount 1 2 (spanAt 1 18))

  test "a param has no arithmetic" $
    signaturesAndBodiesOutcome "fn f() { let t = Param(\"t\"); let u = -t; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "-" param (spanAt 1 38))

  test "a param has no logical not" $
    signaturesAndBodiesOutcome "fn f() { let t = Param(\"t\"); let u = !t; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "!" param (spanAt 1 38))

  test "a string literal inside a tuple is unsupported" $
    signaturesAndBodiesOutcome "fn f() { let t = (\"theta\", 1); }"
      `shouldBe` rejectedWith (UnsupportedFeature "string literal" (spanAt 1 19))

  test "Param's argument must be the string literal itself" $
    signaturesAndBodiesOutcome "fn f(c: bool) { let t = Param(if c { \"a\" } else { \"b\" }); }"
      `shouldBe` rejectedWith (UnsupportedFeature "string literal" (spanAt 1 38))

  test "a user function named Param shadows the prelude Param" $
    signaturesAndBodiesOutcome "fn Param(x: i32) -> i32 { x } fn f() -> i32 { Param(1) }" `shouldBe` accepted

  test "a string literal passed to a user function named Param is unsupported" $
    signaturesAndBodiesOutcome "fn Param(x: i32) -> i32 { x } fn f() -> i32 { Param(\"theta\") }"
      `shouldBe` rejectedWith (UnsupportedFeature "string literal" (spanAt 1 53))

  test "Param's argument must be a string literal" $
    signaturesAndBodiesOutcome "fn f() { let t = Param(5); }"
      `shouldBe` rejectedWith (ParamNameNotStringLiteral (spanAt 1 24))

  -- The name must be static, so an argument whose type would fit the string literal type
  -- is rejected too, and no open type is fixed to that internal type.
  test "Param does not take an element of an empty array as its name" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let names = []; let p = Param(names[i]); }"
      `shouldBe` rejectedWith (ParamNameNotStringLiteral (spanAt 1 48))

  test "Param does not take a local whose type nothing fixes as its name" $
    signaturesAndBodiesOutcome "fn f() { let name; let p = Param(name); }"
      `shouldBe` rejectedWith (ParamNameNotStringLiteral (spanAt 1 34))

  test "Param does not take an argument that never finishes as its name" $
    signaturesAndBodiesOutcome "fn f() { let p = Param(loop {}); }"
      `shouldBe` rejectedWith (ParamNameNotStringLiteral (spanAt 1 24))

  -- Desugaring removes the parentheses, so the argument is the string literal itself.
  test "Param takes a parenthesized string literal" $
    signaturesAndBodiesOutcome "fn f() { let p = Param((\"theta\")); }" `shouldBe` accepted

-- Excluded constructs and misplaced builtins
excludedConstructTests : List TestResult
excludedConstructTests = Test.do
  test "a basis-string value is unsupported" $
    signaturesAndBodiesOutcome "fn f() { let state = bs\"1011\"; }"
      `shouldBe` rejectedWith (UnsupportedFeature "basis-string value" (spanAt 1 22))

  test "a tensor call is unsupported before its arguments are checked" $
    signaturesAndBodiesOutcome "fn f(b: bool) { let t = tensor(b + b); }"
      `shouldBe` rejectedWith (UnsupportedFeature "tensor" (spanAt 1 25))

  test "a weaken call is unsupported" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let c = weaken(q); }"
      `shouldBe` rejectedWith (UnsupportedFeature "weaken" (spanAt 1 26))

  test "an uncompute call is unsupported" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let c = uncompute(q); }"
      `shouldBe` rejectedWith (UnsupportedFeature "uncompute" (spanAt 1 26))

  test "an on call outside a control form is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { on(q); }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "on" (spanAt 1 18))

  test "an apply call outside a control form is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { apply(q); }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "apply" (spanAt 1 18))

  test "a contract predicate call is rejected before its arguments are checked" $
    signaturesAndBodiesOutcome "fn f(b: bool) { let c = clean(b + b); }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "clean" (spanAt 1 25))

  test "a contract predicate call is rejected before its argument count is checked" $
    signaturesAndBodiesOutcome "fn f() { let c = clean(); }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "clean" (spanAt 1 18))

  test "a contract predicate call as a repeat count is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let a = [1; clean(1)]; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "clean" (spanAt 1 22))

  -- A builtin keeps its own position through desugaring, not the parentheses' one.
  test "a parenthesized builtin callee on its own line is reported at the builtin" $
    signaturesAndBodiesOutcome "fn f() { (\n    tensor\n)(); }"
      `shouldBe` rejectedWith (UnsupportedFeature "tensor" (spanAt 2 5))

  test "a builtin callee in nested parentheses is reported at the builtin" $
    signaturesAndBodiesOutcome "fn f() { ((\n    clean\n))(1); }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "clean" (spanAt 2 5))

  test "a parenthesized builtin value on its own line is reported at the builtin" $
    signaturesAndBodiesOutcome "fn f() { let m = (\n    measr\n); }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 2 5))

  test "tensor is unsupported" $
    signaturesAndBodiesOutcome "fn f() { let q = qalloc(); let t = tensor(q); }"
      `shouldBe` rejectedWith (UnsupportedFeature "tensor" (spanAt 1 36))

  test "the prelude phase function is unsupported" $
    signaturesAndBodiesOutcome "fn f() { let p = phase(1.5); }"
      `shouldBe` rejectedWith (UnsupportedFeature "phase" (spanAt 1 18))

  test "a builtin used as a value is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let m = measr; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 18))

  test "a contract predicate in an expression is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let c = clean(q); }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "clean" (spanAt 1 26))

  test "a stray apply is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let a = apply; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "apply" (spanAt 1 18))

  test "a stray on is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let o = on; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "on" (spanAt 1 18))

  test "basis in an expression is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let c = basis(q, X); }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "basis" (spanAt 1 26))

  test "isolated in an expression is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let c = isolated(q); }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "isolated" (spanAt 1 26))

  test "product in an expression is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f(q: &qbit, r: &qbit) { let c = product(q, r); }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "product" (spanAt 1 36))

  test "separable in an expression is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let c = separable(q); }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "separable" (spanAt 1 26))

  test "stabilized in an expression is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let c = stabilized(q); }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "stabilized" (spanAt 1 26))

  test "a contract predicate used as a value is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let c = clean; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "clean" (spanAt 1 18))

  test "qalloc used as a value is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let q = qalloc; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "qalloc" (spanAt 1 18))

  test "a builtin passed as an argument is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn g(x: i32) {} fn f() { g(len); }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "len" (spanAt 1 28))

  test "a builtin inside a tuple is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let t = (1, rev); }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "rev" (spanAt 1 22))

  test "an earlier tuple element's error comes before a builtin's context error" $
    signaturesAndBodiesOutcome "fn f(b: bool) { let t = (b + b, measr); }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" bool bool (spanAt 1 26))

  test "tensor used as a value is unsupported" $
    signaturesAndBodiesOutcome "fn f() { let t = tensor; }"
      `shouldBe` rejectedWith (UnsupportedFeature "tensor" (spanAt 1 18))

  test "weaken used as a value is unsupported" $
    signaturesAndBodiesOutcome "fn f() { let w = weaken; }"
      `shouldBe` rejectedWith (UnsupportedFeature "weaken" (spanAt 1 18))

  test "uncompute used as a value is unsupported" $
    signaturesAndBodiesOutcome "fn f() { let u = uncompute; }"
      `shouldBe` rejectedWith (UnsupportedFeature "uncompute" (spanAt 1 18))

  -- Every builtin outside a callee position is rejected; ctrl alone does not parse.
  test "barrier used as a value is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let x = barrier; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "barrier" (spanAt 1 18))

  test "basis used as a value is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let x = basis; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "basis" (spanAt 1 18))

  test "discard used as a value is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let x = discard; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "discard" (spanAt 1 18))

  test "isolated used as a value is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let x = isolated; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "isolated" (spanAt 1 18))

  test "product used as a value is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let x = product; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "product" (spanAt 1 18))

  test "reset used as a value is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let x = reset; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "reset" (spanAt 1 18))

  test "separable used as a value is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let x = separable; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "separable" (spanAt 1 18))

  test "stabilized used as a value is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let x = stabilized; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "stabilized" (spanAt 1 18))

  -- The diagnostic does not depend on the position.
  test "a builtin as a returned tail is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() -> i32 { measr }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 17))

  test "a builtin as a returned value is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() -> i32 { return measr; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 24))

  test "a builtin as an if condition is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { if measr { } }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 13))

  test "a builtin as a binary operand is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let x = measr + 1; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 18))

  test "a builtin as a unary operand is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let x = -measr; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 19))

  test "a builtin as a cast operand is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let x = measr as i32; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 18))

  test "a borrowed builtin is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let x = &measr; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 19))

  test "a builtin as an array element is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let x = [measr]; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 19))

  test "a builtin as a repeated element is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let x = [measr; 2]; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 19))

  test "a builtin inside an array used as a repeat count is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let x = [0; [1; measr]]; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 26))

  test "a builtin as an index is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let a = [1, 2]; let x = a[len]; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "len" (spanAt 1 36))

  test "a builtin as a range endpoint is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let x = 0..len; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "len" (spanAt 1 21))

  test "a builtin as a field object is reported before its member" $
    signaturesAndBodiesOutcome "fn f() { let x = measr.first; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 18))

  test "a builtin as a method receiver is reported before its member" $
    signaturesAndBodiesOutcome "fn f() { let x = measr.size(); }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 18))

  test "a builtin as an assigned value is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let mut x = 1; x = measr; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 29))

  test "a builtin as a compound-assigned value is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let mut x = 1; x += measr; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 30))

  test "a builtin checked against an annotated type is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() { let m: i32 = measr; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 23))

  test "a builtin is not a value of a function type" $
    signaturesAndBodiesOutcome "fn f() { let m: fn(x: i32) -> i32 = len; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "len" (spanAt 1 37))

  test "a builtin as an if branch value is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f(b: bool) -> i32 { if b { measr } else { 1 } }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 31))

  test "a builtin as a break value is an invalid builtin context" $
    signaturesAndBodiesOutcome "fn f() -> i32 { loop { break measr; } }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 30))

  test "a builtin in a const fn body is an invalid builtin context" $
    signaturesAndBodiesOutcome "const fn g() -> i32 { measr }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 23))

  test "an annotation's builtin length is reported before a builtin initializer" $
    signaturesAndBodiesOutcome "fn f() { let a: [i32; measr] = tensor; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 23))

  -- Control blocks and both adjoint forms are not yet supported. They are reported at
  -- the construct, which starts at its keyword; only the start is compared.
  test "a control block is unsupported" $
    signaturesAndBodiesOutcome "fn f(a: &qbit, b: &qbit) { ctrl(a) { H(b); } }"
      `shouldBe` rejectedWith (UnsupportedFeature "ctrl block" (spanAt 1 28))

  test "a control block with a control basis is unsupported" $
    signaturesAndBodiesOutcome "fn f(a: &qbit, b: &qbit) { ctrl(a).on(bs\"0\") { H(b); } }"
      `shouldBe` rejectedWith (UnsupportedFeature "ctrl block" (spanAt 1 28))

  test "a control block is reported before its controls and its body are checked" $
    signaturesAndBodiesOutcome "fn f(b: bool) { ctrl(b + b) { let x: i32 = true; } }"
      `shouldBe` rejectedWith (UnsupportedFeature "ctrl block" (spanAt 1 17))

  test "an adjoint callable is unsupported" $
    signaturesAndBodiesOutcome "fn g(q: &qbit) {} fn f() { let h = adjoint(g); }"
      `shouldBe` rejectedWith (UnsupportedFeature "adjoint" (spanAt 1 36))

  test "a called adjoint callable is unsupported before its arguments are checked" $
    signaturesAndBodiesOutcome "fn g(q: &qbit) {} fn f(b: bool) { adjoint(g)(b + b); }"
      `shouldBe` rejectedWith (UnsupportedFeature "adjoint" (spanAt 1 35))

  test "an adjoint callable is reported before its operand is checked" $
    signaturesAndBodiesOutcome "fn f(b: bool) { adjoint(b + b); }"
      `shouldBe` rejectedWith (UnsupportedFeature "adjoint" (spanAt 1 17))

  test "an adjoint block is unsupported" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { adjoint { H(q); } }"
      `shouldBe` rejectedWith (UnsupportedFeature "adjoint" (spanAt 1 18))

  test "an adjoint block is reported before its body is checked" $
    signaturesAndBodiesOutcome "fn f() { adjoint { let x: i32 = true; } }"
      `shouldBe` rejectedWith (UnsupportedFeature "adjoint" (spanAt 1 10))

  test "an adjoint block as a repeat count is unsupported" $
    signaturesAndBodiesOutcome "fn f() { let a = [1; adjoint { }]; }"
      `shouldBe` rejectedWith (UnsupportedFeature "adjoint" (spanAt 1 22))

  -- A ctrl or adjoint expression keeps its own position through desugaring.
  test "a parenthesized adjoint block on its own line is reported at its keyword" $
    signaturesAndBodiesOutcome "fn f() { (\n    adjoint { }\n); }"
      `shouldBe` rejectedWith (UnsupportedFeature "adjoint" (spanAt 2 5))

  test "an adjoint callee in nested parentheses is reported at its keyword" $
    signaturesAndBodiesOutcome "fn g(q: &qbit) {} fn f(q: &qbit) { ((\n    adjoint(g)\n))(q); }"
      `shouldBe` rejectedWith (UnsupportedFeature "adjoint" (spanAt 2 5))

  test "a parenthesized control block on its own line is reported at its keyword" $
    signaturesAndBodiesOutcome "fn f(a: &qbit, b: &qbit) { (\n    ctrl(a) { H(b); }\n); }"
      `shouldBe` rejectedWith (UnsupportedFeature "ctrl block" (spanAt 2 5))

  test "a parenthesized adjoint block as a repeat count is reported at its keyword" $
    signaturesAndBodiesOutcome "fn f() { let a = [1; (\n    adjoint { }\n)]; }"
      `shouldBe` rejectedWith (UnsupportedFeature "adjoint" (spanAt 2 5))

  test "Param is not a value" $
    signaturesAndBodiesOutcome "fn f() { let p = Param; }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "Param" (spanAt 1 18))

  test "the prelude phase function is unsupported as a value" $
    signaturesAndBodiesOutcome "fn f() { let p = phase; }"
      `shouldBe` rejectedWith (UnsupportedFeature "phase" (spanAt 1 18))

  -- A name keeps its own position, not the parentheses' one.
  test "a parenthesized phase callee on its own line is reported at the name" $
    signaturesAndBodiesOutcome "fn f() { let p = (\n    phase\n)(1.5); }"
      `shouldBe` rejectedWith (UnsupportedFeature "phase" (spanAt 2 5))

  test "phase in nested parentheses is reported at the name" $
    signaturesAndBodiesOutcome "fn f() { let p = ((\n    phase\n)); }"
      `shouldBe` rejectedWith (UnsupportedFeature "phase" (spanAt 2 5))

  test "a parenthesized Param value on its own line is reported at the name" $
    signaturesAndBodiesOutcome "fn f() { let p = (\n    Param\n); }"
      `shouldBe` rejectedWith (InvalidBuiltinContext "Param" (spanAt 2 5))

  test "a user function named phase shadows the excluded prelude helper" $
    signaturesAndBodiesOutcome "fn phase(x: f64) -> f64 { x } fn f() -> f64 { phase(1.5) }" `shouldBe` accepted

-- Names
nameTests : List TestResult
nameTests = Test.do
  test "a local has the type of its initializer" $
    signaturesAndBodiesOutcome "fn f() -> bool { let b = true; b }" `shouldBe` accepted

  test "a shadowing local has its own type" $
    signaturesAndBodiesOutcome "fn f() -> bool { let x = 1; let x = true; x }" `shouldBe` accepted

  test "GPHASE is a unitary gate that takes one angle and no qubit and returns unit" $
    signaturesAndBodiesOutcome "fn f() { let g: bool = GPHASE; }"
      `shouldBe` rejectedWith (TypeMismatch bool (gateType 1 0 EffectUnitary) (spanAt 1 24))

  test "a math function is a classical function from f64 to f64" $
    ( signaturesAndBodiesOutcome "fn f() { let g: bool = sin; }", signaturesAndBodiesOutcome "fn f() { let g: bool = max; }" )
      `shouldBe`
      ( rejectedWith (TypeMismatch bool (fnType EffectClassical [f64] f64) (spanAt 1 24))
      , rejectedWith (TypeMismatch bool (fnType EffectClassical [f64, f64] f64) (spanAt 1 24))
      )

  test "CU3 is a unitary gate that takes three angles and two qubits and returns both qubits" $
    signaturesAndBodiesOutcome "fn f() { let g: bool = CU3; }"
      `shouldBe` rejectedWith (TypeMismatch bool (gateType 3 2 EffectUnitary) (spanAt 1 24))

  test "U is a unitary gate that takes three angles and one qubit and returns the qubit" $
    signaturesAndBodiesOutcome "fn f() { let g: bool = U; }"
      `shouldBe` rejectedWith (TypeMismatch bool (gateType 3 1 EffectUnitary) (spanAt 1 24))

  test "CU is a unitary gate that takes four angles and two qubits and returns both qubits" $
    signaturesAndBodiesOutcome "fn f() { let g: bool = CU; }"
      `shouldBe` rejectedWith (TypeMismatch bool (gateType 4 2 EffectUnitary) (spanAt 1 24))

  test "P is a unitary gate that takes one angle and one qubit and returns the qubit" $
    signaturesAndBodiesOutcome "fn f() { let g: bool = P; }"
      `shouldBe` rejectedWith (TypeMismatch bool (gateType 1 1 EffectUnitary) (spanAt 1 24))

  test "CP is a unitary gate that takes one angle and two qubits and returns both qubits" $
    signaturesAndBodiesOutcome "fn f() { let g: bool = CP; }"
      `shouldBe` rejectedWith (TypeMismatch bool (gateType 1 2 EffectUnitary) (spanAt 1 24))

  test "CH is a unitary gate that takes two qubits and returns both qubits" $
    signaturesAndBodiesOutcome "fn f() { let g: bool = CH; }"
      `shouldBe` rejectedWith (TypeMismatch bool (gateType 0 2 EffectUnitary) (spanAt 1 24))

  test "RZX is a unitary gate that takes one angle and two qubits and returns both qubits" $
    signaturesAndBodiesOutcome "fn f() { let g: bool = RZX; }"
      `shouldBe` rejectedWith (TypeMismatch bool (gateType 1 2 EffectUnitary) (spanAt 1 24))

  test "a local may shadow a prelude function" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let sin = 3; sin + 1 }" `shouldBe` accepted

  test "a function name used as a value has the function's type" $
    signaturesAndBodiesOutcome "classical fn inc(x: i32) -> i32 { x + 1 } fn f() -> i32 { let g = inc; g(1) }"
      `shouldBe` accepted

  test "a local may shadow a user function" $
    signaturesAndBodiesOutcome "fn g() -> bool { true } fn f() -> i32 { let g = 1; g + 1 }" `shouldBe` accepted

  test "a function name has its declared function type" $
    signaturesAndBodiesOutcome "classical fn inc(x: i32) -> i32 { x } fn f() { let g: classical fn(x: i32) -> i32 = inc; }"
      `shouldBe` accepted

-- Named members
memberTests : List TestResult
memberTests = Test.do
  test "a named field read is an unknown member" $
    signaturesAndBodiesOutcome "fn f() { let t = (1, 2); let x = t.first; }"
      `shouldBe` rejectedWith (UnknownMember "first" (spanAt 1 36))

  test "a method call is an unknown member" $
    signaturesAndBodiesOutcome "fn f() { let a = [1, 2]; let n = a.size(); }"
      `shouldBe` rejectedWith (UnknownMember "size" (spanAt 1 36))

  test "a chain of member reads reports its first member" $
    signaturesAndBodiesOutcome "fn f() { let t = (1, 2); let x = t.first.second; }"
      `shouldBe` rejectedWith (UnknownMember "first" (spanAt 1 36))

  test "a field assignment is an unknown member" $
    signaturesAndBodiesOutcome "fn f() { let mut t = (1, 2); t.first = 3; }"
      `shouldBe` rejectedWith (UnknownMember "first" (spanAt 1 32))

  test "a method call's arguments are checked before its member" $
    signaturesAndBodiesOutcome "fn f(b: bool) { let a = [1, 2]; let n = a.size(b + b); }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" bool bool (spanAt 1 48))

  test "a field read's object is checked before its member" $
    signaturesAndBodiesOutcome "fn f(b: bool) { let x = (b + b).first; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" bool bool (spanAt 1 25))

  test "a method call's receiver is checked before its arguments" $
    signaturesAndBodiesOutcome "fn f(b: bool, c: bool) { let n = (b + b).size(c + c); }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" bool bool (spanAt 1 34))

  test "a field assignment's object is checked before its member" $
    signaturesAndBodiesOutcome "fn f(b: bool) { (b + b).first = 1; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" bool bool (spanAt 1 17))

  test "a field assignment reports its member before the assigned value is checked" $
    signaturesAndBodiesOutcome "fn f(b: bool) { let mut t = (1, 2); t.first = b + b; }"
      `shouldBe` rejectedWith (UnknownMember "first" (spanAt 1 39))

  test "a member of a value whose type is not yet known is an unknown member" $
    signaturesAndBodiesOutcome "fn f() { let x; let n = x.size(); }"
      `shouldBe` rejectedWith (UnknownMember "size" (spanAt 1 27))

export
runLiteralAndNameTests : IO Bool
runLiteralAndNameTests =
  runTests $ concat
    [ literalTests
    , paramAndStringTests
    , excludedConstructTests
    , nameTests
    , memberTests
    ]
