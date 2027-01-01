module TypeChecker.Phases.BodyCheckTest

import Data.List
import Data.SortedMap
import Data.String
import Compiler.Frontend.ASTData
import TestFramework

import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator
import TypeChecker.Helper

%default total

--------------------------------------------------------------------------------
-- Pass B: bodies and inference
--------------------------------------------------------------------------------
-- Pass B gives every expression, pattern and local a type. Every
-- test runs only phases A and B, without translation, effect or ownership
-- checking; a rejected program reports its first signature or body error,
-- compared through `show`. A type error points at the expression with the
-- wrong type; an operator, cast or call error at the start of that
-- expression; a pattern error at the pattern; a qualifier error at the
-- qualifier. An unsuffixed literal whose type is still open when an error is
-- reported is shown with its default type (i32 or f64).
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

||| The call resolutions recorded for a program, in node order and described in words, so
||| that a test can compare them: the called function's name, or the form of a builtin's call,
||| and how each argument is passed.
describeCallResolutions : TypeTables -> List String
describeCallResolutions typeTables = map describeCallResolution (values typeTables.calls)
  where
    describeArgumentPassing : ArgumentPassing -> String
    describeArgumentPassing ByValue = "by value"
    describeArgumentPassing Threaded = "threaded"

    describeCallee : Callee -> String
    describeCallee (FunctionCall symbolId) =
      "function " ++ maybe "with an unknown symbol" (.declaredName) (lookup symbolId typeTables.symbols)
    describeCallee (MethodCall _) = "method"
    describeCallee ValueCall = "function value"
    describeCallee (BuiltinCall _ SingleQbit) = "builtin on one qubit"
    describeCallee (BuiltinCall _ (SelectedQbits qbitCount)) = "builtin on " ++ show qbitCount ++ " selected qubits"
    describeCallee (BuiltinCall _ (QbitArray arrayLength)) = "builtin on an array of " ++ show arrayLength ++ " qubits"
    describeCallee (BuiltinCall _ QbitSlice) = "builtin on a slice of qubits"
    describeCallee (BuiltinCall _ NoOverload) = "builtin without overloads"

    describeCallResolution : CallResolution -> String
    describeCallResolution (MkCallResolution callee argumentPassing) =
      describeCallee callee ++ ", arguments " ++ show (map describeArgumentPassing argumentPassing)

||| The type of an expression, followed by the names of its coercions when it is coerced:
||| `"&[i32; 2] (ArrayToSlice 2)"`.
describeTypeAndCoercions : TypeTables -> (NodeId, LeafType) -> String
describeTypeAndCoercions typeTables (nodeId, expressionType) =
  case lookup nodeId typeTables.coercions of
    Nothing => show expressionType
    Just coercions => show expressionType ++ " (" ++ joinBy ", " (map describeCoercion coercions) ++ ")"
  where
    describeCoercion : Coercion -> String
    describeCoercion (ArrayToSlice arrayLength) = "ArrayToSlice " ++ show arrayLength
    describeCoercion MutableToSharedReference = "MutableToSharedReference"
    describeCoercion ReferenceToInnerReference = "ReferenceToInnerReference"
    describeCoercion BitToBool = "BitToBool"
    describeCoercion Reborrow = "Reborrow"

||| The type recorded for each expression of a body, in node order, so that a test can compare
||| every type and coercion at once. An expression comes before its parts, but after its first
||| part when it starts with that part, as an operation, a cast, a range and a place in a
||| tuple or an array do. An array length is an expression too, also in an annotation. Each
||| expression is described by describeTypeAndCoercions. The program is one function whose body
||| has no final expression, so desugaring appends a `return ();` to it. The nodes of that
||| `return` come before those of the body, and are left out.
describeTypesAndCoercionsInBody : TypeTables -> List String
describeTypesAndCoercionsInBody typeTables =
  map (describeTypeAndCoercions typeTables) (drop 1 (dropWhile (\(_, expressionType) => expressionType /= unit) (Data.SortedMap.toList typeTables.expressionTypes)))

typesAndCoercionsInBody : String -> Either String (List String)
typesAndCoercionsInBody program = bimap show describeTypesAndCoercionsInBody (signaturesAndBodiesTables program)

||| The expressions that are coerced, in the order of the program, each described by
||| describeTypeAndCoercions.
describeCoercedExpressions : String -> Either String (List String)
describeCoercedExpressions program = bimap show describeExpressionsWithCoercions (signaturesAndBodiesTables program)
  where
    describeExpressionsWithCoercions : TypeTables -> List String
    describeExpressionsWithCoercions typeTables =
      map (describeTypeAndCoercions typeTables) (filter (\(nodeId, _) => nodeId `elem` keys typeTables.coercions) (Data.SortedMap.toList typeTables.expressionTypes))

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

-- let bindings with wildcard and mut name patterns, and their written annotations
letBindingTests : List TestResult
letBindingTests = Test.do
  test "a wildcard binding takes its initializer's type" $
    signaturesAndBodiesOutcome "fn f() { let _ = 5; let _: u8 = 255; }" `shouldBe` accepted

  test "a wildcard binding's annotation is checked against its initializer" $
    signaturesAndBodiesOutcome "fn f() { let _: u8 = 256; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 256 u8 (spanAt 1 22))

  test "a later use fixes the type of a mutable binding" $
    signaturesAndBodiesOutcome "fn f() -> u8 { let mut x = 5; x }" `shouldBe` accepted

  test "an owned slice let annotation is unsized" $
    signaturesAndBodiesOutcome "fn f() { let s: [i32]; }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 17))

  test "a let without a type or an initializer that nothing types is rejected at its pattern" $
    signaturesAndBodiesOutcome "fn f() { let x; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 14))

  test "a let without a type or an initializer is typed by a later assignment" $
    bimap show (localBindingTypes "x")
      (signaturesAndBodiesTables "fn f() { let x; x = 5u8; }")
      `shouldBe` Right [u8]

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

-- Operators
operatorTests : List TestResult
operatorTests = Test.do
  test "arithmetic operators on integers" $
    signaturesAndBodiesOutcome "fn f() { let add = 5 + 3; let sub = 10 - 4; let mul = 6 * 2; let div = 12 / 3; let rem = 10 % 3; }"
      `shouldBe` accepted

  test "arithmetic on floats" $
    signaturesAndBodiesOutcome "fn f(x: f32) -> f32 { let y = 2.0; x + y }" `shouldBe` accepted

  test "arithmetic operands must have the same numeric type" $
    signaturesAndBodiesOutcome "fn f(a: i32, b: i64) -> i64 { a + b }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" i32 i64 (spanAt 1 31))

  test "arithmetic is not defined on booleans" $
    signaturesAndBodiesOutcome "fn f(a: bool, b: bool) { let c = a + b; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" bool bool (spanAt 1 34))

  test "arithmetic is not defined on bits" $
    signaturesAndBodiesOutcome "fn f(a: bit, b: bit) { let c = a + b; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" bit bit (spanAt 1 32))

  test "angles of one type can be added and subtracted" $
    signaturesAndBodiesOutcome "fn f(a: angle64, b: angle64) { let s = a + b; let d = a - b; }" `shouldBe` accepted

  test "angles cannot be multiplied" $
    signaturesAndBodiesOutcome "fn f(a: angle64, b: angle64) { let p = a * b; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "*" angle64 angle64 (spanAt 1 40))

  test "arithmetic on an integer that becomes a bit only after inference is rejected" $
    signaturesAndBodiesOutcome "fn f() { let x = 1; let y = x + x; let z: bit = y; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" bit bit (spanAt 1 29))

  test "multiplying a float that becomes an angle only after inference is rejected" $
    signaturesAndBodiesOutcome "fn f() { let x = 1.5; let y = x * x; let a: angle64 = y; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "*" angle64 angle64 (spanAt 1 31))

  test "adding a float that becomes an angle only after inference is accepted" $
    signaturesAndBodiesOutcome "fn f() { let x = 1.5; let y = x + x; let a: angle64 = y; }" `shouldBe` accepted

  test "negation applies to signed integers and floats" $
    signaturesAndBodiesOutcome "fn f(a: i32, b: f64) { let x = -a; let y = -b; }" `shouldBe` accepted

  test "negation does not apply to unsigned integers" $
    signaturesAndBodiesOutcome "fn f(a: u32) { let x = -a; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "-" u32 (spanAt 1 24))

  test "! negates booleans and complements integers" $
    signaturesAndBodiesOutcome "fn f(a: bool, b: u8) { let c = !a; let d: u8 = !b; }" `shouldBe` accepted

  test "! does not apply to floats" $
    signaturesAndBodiesOutcome "fn f(a: f64) { let c = !a; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "!" f64 (spanAt 1 24))

  -- `-` has no such rule, and `!&return 1` has an operand of type `&!`, not `!`.
  test "! accepts an operand that never finishes" $
    ( signaturesAndBodiesOutcome "fn f() -> bool { !return true }"
    , signaturesAndBodiesOutcome "fn f() -> i32 { let b: bool = !return 1; 2 }"
    , signaturesAndBodiesOutcome "fn f() -> i32 { !!loop { } }"
    , signaturesAndBodiesOutcome "fn f() -> i32 { let a = return 1; !{ a } }"
    , signaturesAndBodiesOutcome "fn f() -> i32 { let b = -return 1; }"
    , signaturesAndBodiesOutcome "fn f() -> i32 { let b = !&return 1; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , accepted
      , accepted
      , rejectedWith (InvalidUnaryOperand "-" never (spanAt 1 25))
      , rejectedWith (InvalidUnaryOperand "!" (ref never) (spanAt 1 25))
      )

  test "! does not decide the type of a local, or of a part of one, that holds a value that never finishes" $
    ( signaturesAndBodiesOutcome "fn f() { let a = return; let b = !a; }"
    , signaturesAndBodiesOutcome "fn f() { let a = return; let b: bool = !a; }"
    , signaturesAndBodiesOutcome "fn f() { let a = (return, 1); let b = !a.0; }"
    , signaturesAndBodiesOutcome "fn f() { let a = [return]; let b = !a[0]; }"
    , signaturesAndBodiesOutcome "fn f() { let a = return; let c: bool = a; let b = !a; }"
    ) `shouldBe`
      ( rejectedWith (CannotInferType (spanAt 1 14))
      , rejectedWith (CannotInferType (spanAt 1 14))
      , rejectedWith (CannotInferType (spanAt 1 14))
      , rejectedWith (CannotInferType (spanAt 1 14))
      , accepted
      )

  test "the type expected of a negation or a complement reaches a block, an if or a loop in it that never finishes" $
    ( signaturesAndBodiesOutcome "fn f() -> i32 { let a = return 1; let b: bool = !{ a }; let c: bool = a; 2 }"
    , signaturesAndBodiesOutcome "fn f() -> i32 { let a = return 1; -{ a } }"
    , signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let b: bool = !!if c { return 1 } else { return 2 }; 3 }"
    , signaturesAndBodiesOutcome "fn f() -> i32 { let b: bool = !loop { break (return 1); }; 2 }"
    , signaturesAndBodiesOutcome "fn f() -> i32 { let a = return 1; let b: bool = !{ a }; let c: i32 = a; 2 }"
    , signaturesAndBodiesOutcome "fn f() -> i32 { let a = return 1; let b = !{ a }; 2 }"
    ) `shouldBe`
      ( accepted
      , accepted
      , accepted
      , accepted
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 70))
      , rejectedWith (CannotInferType (spanAt 1 21))
      )

  test "the operand of a - or ! that a type expected of the outermost operator reaches must not be a reference" $
    ( signaturesAndBodiesOutcome "fn f(r: &i32) { let x: i32 = - -{ r }; }"
    , signaturesAndBodiesOutcome "fn f(c: bool, r: &i32) { let x: i32 = -if c { 1 } else { -{ r } }; }"
    , signaturesAndBodiesOutcome "fn f(c: bool, r: &i32) { let x: i32 = -if c { 1 } else if c { -{ r } } else { 2 }; }"
    , signaturesAndBodiesOutcome "fn f(r: &i32) { let x: i32 = - -r; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch i32 (ref i32) (spanAt 1 35))
      , rejectedWith (TypeMismatch i32 (ref i32) (spanAt 1 61))
      , rejectedWith (TypeMismatch i32 (ref i32) (spanAt 1 66))
      , accepted
      )

  test "the type expected of a borrow reaches a block under a - or ! that it borrows" $
    ( signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let r: &bool = &!{ v[i] }; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let r: &i64 = &-{ v[i] }; let d: [i64; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(s: &bool) { let r: &bool = &!{ s }; }"
    , signaturesAndBodiesOutcome "fn f(s: &i32) { let r: &i32 = &-{ s }; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 37))
      , rejectedWith (TypeMismatch i32 (ref i32) (spanAt 1 35))
      )

  test "&& and || expect a bool of a block under a ! on either side" $
    ( signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let b = !{ v[i] } && true; let d: [bool; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let b = true || !{ v[i] }; let d: [bool; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(r: &bool) { let b = !{ r } && true; }"
    , signaturesAndBodiesOutcome "fn f(r: &bool) { let b = true || !{ r }; }"
    , signaturesAndBodiesOutcome "fn f(r: &bool) { let b = !r && !r; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 29))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 37))
      , accepted
      )

  test "&& and || expect a bool of the value of a block, an if or a loop on either side" $
    map signaturesAndBodiesOutcome
      [ "fn f(r: &bool) { let b = { r } && true; }"
      , "fn f(r: &bool) { let b = true || { r }; }"
      , "fn f(c: bool, x: i32) { let b = c && if c { x } else { true }; }"
      , "fn f(c: bool, x: i32) { let b = c || loop { break x; }; }"
      , "fn f(b: bit) { let c = { b } && true; }"
      , "fn f(a: [i32; 5]) { let b = { a[1..3] } && true; }"
      , "fn f() { let b = { 1 } && true; }"
      , "fn f(r: &bool) { let b = r && true; }"
      , "fn f(i: usize) { let v = []; let b = { v[i] } && !{ v[i] }; let d: [bool; 0] = v; }"
      , "fn f(i: usize) { let v = []; let b = v[i] && !v[i]; }"
      , "fn f(c: bool, r: &bool) { let b = if c { r } else { r } && true; }"
      , "fn f(r: &bool) { let b = loop { break r; } && true; }"
      , "fn f(r: &bool) { let b = true && { r }; }"
      , "fn f(r: &bool) { let b = { r } || true; }"
      , "fn f(c: bool, r: &bool) { if { r } && c { } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 28))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 36))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 45))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 51))
      , rejectedWith (TypeMismatch bool bit (spanAt 1 26))
      , rejectedWith (TypeMismatch bool (slice i32) (spanAt 1 31))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 20))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 26))
      , accepted
      , accepted
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 42))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 39))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 36))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 28))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 32))
      ]

  -- As in Rust, the type expected of the operation is also expected of the block or the loop.
  test "- and ! do not read through a reference that a block or a loop yields where a type is expected" $
    map signaturesAndBodiesOutcome
      [ "fn f(r: &i32) { let b = -{ r }; }"
      , "fn f(r: &bool) { let b: bool = !{ r }; }"
      , "fn f(r: &bool) { let b = !loop { break r; }; }"
      , "fn f(r: &bool) { let b = !!{ r }; }"
      , "fn f(r: &i32) -> i32 { -{ r } }"
      , "fn f(r: &bool) { if !{ r } { } }"
      , "fn f(r: &bool) { let b: bool = !loop { break r; }; }"
      , "fn f(r: &bool) { let b: bool = !{ { r } }; }"
      , "fn f(r: &bool) { let b: bool = !!{ r }; }"
      , "fn f(r: &i32) { let b = -loop { break r; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 25))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 35))
      , rejectedWith (TypeMismatch (ref bool) bool (spanAt 1 26))
      , rejectedWith (TypeMismatch (ref bool) bool (spanAt 1 26))
      , rejectedWith (TypeMismatch i32 (ref i32) (spanAt 1 27))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 24))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 46))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 37))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 36))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 25))
      ]

  -- As in Rust. A block hands the expected type on to its value, which is then reported itself.
  test "an operand of - or ! that has a type of its own is not compared with the type expected of the operation" $
    map signaturesAndBodiesOutcome
      [ "fn f(x: i32, b: bool) { let t: bool = !(x, b); }"
      , "fn f(b: bool) { let t: bool = ![b]; }"
      , "fn f(b: bool) { let t: bool = ![b; 1]; }"
      , "fn f(x: i32) { let t: bool = !(x..x); }"
      , "fn f(b: bool) { let t: bool = !(while b { }); }"
      , "fn f(a: [i32; 1]) { let t: bool = !(for i in a { }); }"
      , "fn f(a: [i32; 1]) { let t: i32 = -(for i in a { }); }"
      , "fn f(x: i32) { let t: bool = -(x + x); }"
      , "fn f(x: i32) { let t: bool = -(x as i64); }"
      , "fn h(q: i32) -> i32 { q } fn f(x: i32) { let t: bool = -h(x); }"
      , "fn f(b: bool) { let t: bool = !{ while b { } }; }"
      , "fn f(x: i32) { let t: bool = -{ x + x }; }"
      ] `shouldBe`
      [ rejectedWith (InvalidUnaryOperand "!" (tuple [i32, bool]) (spanAt 1 39))
      , rejectedWith (InvalidUnaryOperand "!" (array bool 1) (spanAt 1 31))
      , rejectedWith (InvalidUnaryOperand "!" (array bool 1) (spanAt 1 31))
      , rejectedWith (InvalidUnaryOperand "!" (range (BoundedRange RangeExclusive) i32) (spanAt 1 30))
      , rejectedWith (InvalidUnaryOperand "!" unit (spanAt 1 31))
      , rejectedWith (InvalidUnaryOperand "!" unit (spanAt 1 35))
      , rejectedWith (InvalidUnaryOperand "-" unit (spanAt 1 34))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 30))
      , rejectedWith (TypeMismatch bool i64 (spanAt 1 30))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 56))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 34))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 33))
      ]

  test "a - or ! of an if whose branches all leave the function fits every type expected of it" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { let x: i32 = -if c { return; } else { return; }; }"
      , "fn f(c: bool) { let b: bool = !if c { return; } else { return; }; }"
      , "fn f(c: bool) { let x: i32 = -if c { return; } else if c { return; } else { return; }; }"
      , "fn f(c: bool) -> i32 { -if c { return 1; } else { return 2; } }"
      ] `shouldBe` replicate 4 accepted

  test "an operand of - or ! that has a type of its own is not compared with the expected type wherever that type comes from" $
    map signaturesAndBodiesOutcome
      [ "fn f(n: i32, b: bool) { let t: &bool = &!(n, b); }"
      , "fn f(b: bool) { let mut z = b; z = ![b]; }"
      , "fn g(p: bool) { } fn f(b: bool) { g(![b; 1]); }"
      , "fn f(b: bool) -> bool { !(b, b) }"
      , "fn f(b: bool) { let t: (i32, bool) = (1, ![b]); }"
      , "fn f(b: bool) { let t: [bool; 2] = [b, ![b; 1]]; }"
      , "fn f(b: bool, c: bool) { let t: bool = if c { !(b, b) } else { b }; }"
      , "fn f(b: bool) { let t: bool = loop { break ![b]; }; }"
      , "fn f(b: bool) { let t = b && ![b; 1]; }"
      , "fn f(x: i32, b: bool) { let mut z = b; z = !(x..x); }"
      , "fn g(p: bool) { } fn f(x: i32) { g(!(x..=x)); }"
      , "fn f(b: bool) { let t: (i32, bool) = (1, !(while b { })); }"
      , "fn f(b: bool) -> bool { !(while b { }) }"
      , "fn g(p: bool) { } fn f(x: i32) { g(-(x + x)); }"
      , "fn f(x: i32, b: bool) { let mut z = b; z = -(x * x); }"
      , "fn f(x: i32) { let t: &bool = &-(x + x); }"
      , "fn f(x: i32) -> bool { -(x as i64) }"
      , "fn f(x: i32) { let t: [bool; 1] = [!(x as i64)]; }"
      , "fn h(q: i32) -> i32 { q } fn f(x: i32) -> bool { -h(x) }"
      ] `shouldBe`
      [ rejectedWith (InvalidUnaryOperand "!" (tuple [i32, bool]) (spanAt 1 41))
      , rejectedWith (InvalidUnaryOperand "!" (array bool 1) (spanAt 1 36))
      , rejectedWith (InvalidUnaryOperand "!" (array bool 1) (spanAt 1 37))
      , rejectedWith (InvalidUnaryOperand "!" (tuple [bool, bool]) (spanAt 1 25))
      , rejectedWith (InvalidUnaryOperand "!" (array bool 1) (spanAt 1 42))
      , rejectedWith (InvalidUnaryOperand "!" (array bool 1) (spanAt 1 40))
      , rejectedWith (InvalidUnaryOperand "!" (tuple [bool, bool]) (spanAt 1 47))
      , rejectedWith (InvalidUnaryOperand "!" (array bool 1) (spanAt 1 44))
      , rejectedWith (InvalidUnaryOperand "!" (array bool 1) (spanAt 1 30))
      , rejectedWith (InvalidUnaryOperand "!" (range (BoundedRange RangeExclusive) i32) (spanAt 1 44))
      , rejectedWith (InvalidUnaryOperand "!" (range (BoundedRange RangeInclusive) i32) (spanAt 1 36))
      , rejectedWith (InvalidUnaryOperand "!" unit (spanAt 1 42))
      , rejectedWith (InvalidUnaryOperand "!" unit (spanAt 1 25))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 36))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 44))
      , rejectedWith (TypeMismatch (ref bool) (ref i32) (spanAt 1 31))
      , rejectedWith (TypeMismatch bool i64 (spanAt 1 24))
      , rejectedWith (TypeMismatch bool i64 (spanAt 1 36))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 50))
      ]

  test "an expected type decides the open element that a block, an if or a loop in a - or ! gives, and not an element without them" $
    map signaturesAndBodiesOutcome
      [ "fn f(i: usize) { let v = []; let b: bool = !v[i]; let d: [bool; 0] = v; }"
      , "fn f(i: usize) { let v = []; let b: bool = !{ v[i] }; let d: [bool; 0] = v; }"
      , "fn f(i: usize) { let v = []; let b: i32 = -{ v[i] }; let d: [i32; 0] = v; }"
      , "fn f(i: usize) { let v = []; let b: i32 = -{ v[i] }; let d: [i64; 0] = v; }"
      , "fn f(i: usize, c: bool) { let v = []; let b: i32 = -if c { v[i] } else { v[i] }; let d: [i32; 0] = v; }"
      , "fn f(i: usize) { let v = []; let b: i32 = -loop { break v[i]; }; let d: [i32; 0] = v; }"
      , "fn f(i: usize) { let v = []; let b: i32 = -loop { break v[i]; }; let d: [i64; 0] = v; }"
      ] `shouldBe`
      [ rejectedWith (CannotInferType (spanAt 1 22))
      , accepted
      , accepted
      , rejectedWith (TypeMismatch (array i64 0) (array i32 0) (spanAt 1 72))
      , accepted
      , accepted
      , rejectedWith (TypeMismatch (array i64 0) (array i32 0) (spanAt 1 84))
      ]

  test "- does not read through a block's reference in an element, an operand, an assigned value or a break value" $
    ( signaturesAndBodiesOutcome "fn f(r: &i32) { let b = (-{ r }, 1); }"
    , signaturesAndBodiesOutcome "fn f(r: &i32) { let b = [1, -{ r }]; }"
    , signaturesAndBodiesOutcome "fn f(r: &i32) { let b = 1 + -{ r }; }"
    , signaturesAndBodiesOutcome "fn f(r: &i32) { let mut c = 1; c += -{ r }; }"
    , signaturesAndBodiesOutcome "fn f(r: &i32) { loop { break -{ r }; }; }"
    , signaturesAndBodiesOutcome "fn f(r: &i32) { let b: &i32 = &-{ r }; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 26))
      , rejectedWith (TypeMismatch i32 (ref i32) (spanAt 1 32))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 29))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 37))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 30))
      , rejectedWith (TypeMismatch i32 (ref i32) (spanAt 1 35))
      )

  test "- and ! read through a block's reference where no type is expected" $
    ( signaturesAndBodiesOutcome "fn f(r: &i32) { -{ r }; let b = -{ r } + 1; let c = -{ r } as i64; let d = &-{ r }; }"
    , signaturesAndBodiesOutcome "fn f(r: &i32) { let b = -r; let c = -{ *r }; let d = --r; }"
    ) `shouldBe` (accepted, accepted)

  test "! reads through the reference that an if yields unless a known type is expected" $
    ( signaturesAndBodiesOutcome "fn f(r: &bool, c: bool) { let b = !if c { r } else { r }; let d = if c { !{ r } } else { true }; }"
    , signaturesAndBodiesOutcome "fn f(r: &bool, c: bool) { let b: bool = !if c { r } else { r }; }"
    , signaturesAndBodiesOutcome "fn f(r: &bool, c: bool) { let b: bool = !if c { !{ r } } else { true }; }"
    , signaturesAndBodiesOutcome "fn f(r: &i32, c: bool) { let b = -if c { r } else { r }; }"
    ) `shouldBe`
      ( accepted
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 49))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 52))
      , accepted
      )

  test "- and ! read through the shared reference that the branches of an if give, also where one branch is mutable" $
    map describeCoercedExpressions
      [ "fn f(c: bool, r: &bool, m: &mut bool) { let t = !if c { r } else { m }; }"
      , "fn f(c: bool, r: &bool, m: &mut bool) { let t = !if c { m } else { r }; }"
      , "fn f(c: bool, r: &i32, m: &mut i32) { let t = [-if c { r } else { m }, 1]; }"
      , "fn f(c: bool, r: &bool) { let mut z; z = !if c { r } else { r }; z = true; }"
      ] `shouldBe`
      [ Right ["&mut bool (MutableToSharedReference)"]
      , Right ["&mut bool (MutableToSharedReference)"]
      , Right ["&mut i32 (MutableToSharedReference)"]
      , Right []
      ]

  test "- and ! do not read through a mutable reference that a block or a loop gives" $
    map signaturesAndBodiesOutcome
      [ "fn f(m: &mut bool) { let t = !{ m }; }"
      , "fn f(m: &mut bool) { let t = !loop { break m; }; }"
      , "fn f(m: &mut i32, r: &i32) { let t = -{ m } + -{ r }; }"
      ] `shouldBe`
      [ rejectedWith (InvalidUnaryOperand "!" (refMut bool) (spanAt 1 30))
      , rejectedWith (InvalidUnaryOperand "!" (refMut bool) (spanAt 1 30))
      , rejectedWith (InvalidUnaryOperand "-" (refMut i32) (spanAt 1 38))
      ]

  test "the type expected of a - or ! must fit the value of a block, an if or a loop in it, and a name must fit it after the operation" $
    map signaturesAndBodiesOutcome
      [ "fn f(x: i32) { let a: i64 = -{ x }; }"
      , "fn f(x: i32) { let a: i64 = -x; }"
      , "fn f(c: bool, x: i32) { let a: i64 = -if c { 1 } else { x }; }"
      , "fn f(x: i32) { let a: i64 = !loop { break x; }; }"
      , "fn f(x: i32) { let a: i64 = -!{ x }; }"
      , "fn g(a: i64) {} fn f(x: i32) { g(-{ x }); }"
      , "fn f(x: i32) -> i64 { -{ x } }"
      , "fn f(r: &i32, x: i32) { let a = [r, -{ x }]; }"
      , "fn f(r: &i32, x: i32) { let a = [r, -x]; }"
      , "fn f(m: &mut i32, x: i32) { let a: i32 = -{ m }; }"
      , "fn f(x: i32) { let mut a = 1i64; a = -loop { break x; }; }"
      , "const R: &bool = &true; const B: bool = !{ R };"
      , "fn f(c: bool, x: i32) { let a: i64 = -if c { x } else { x }; }"
      , "fn f(x: i32) { let a: i64 = -loop { break x; }; }"
      , "fn f(x: i32) { let a: i64 = -{ -{ x } }; }"
      , "fn f(x: i32) { let a: i64 = - -{ x }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i64 i32 (spanAt 1 32))
      , rejectedWith (TypeMismatch i64 i32 (spanAt 1 29))
      , rejectedWith (TypeMismatch i64 i32 (spanAt 1 57))
      , rejectedWith (TypeMismatch i64 i32 (spanAt 1 43))
      , rejectedWith (TypeMismatch i64 i32 (spanAt 1 33))
      , rejectedWith (TypeMismatch i64 i32 (spanAt 1 37))
      , rejectedWith (TypeMismatch i64 i32 (spanAt 1 26))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 40))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 37))
      , rejectedWith (TypeMismatch i32 (refMut i32) (spanAt 1 45))
      , rejectedWith (TypeMismatch i64 i32 (spanAt 1 52))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 44))
      , rejectedWith (TypeMismatch i64 i32 (spanAt 1 46))
      , rejectedWith (TypeMismatch i64 i32 (spanAt 1 43))
      , rejectedWith (TypeMismatch i64 i32 (spanAt 1 35))
      , rejectedWith (TypeMismatch i64 i32 (spanAt 1 34))
      ]

  test "a known type expected of a - or ! is given to an open value of an if or a loop in it, and later code must agree" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { for x in [] { let b: bool = !if c { x } else { let _: &bool = x; return; }; } }"
      , "fn f(c: bool) { for x in [] { let b: bool = !loop { if c { break x; } let _: &bool = x; return; }; } }"
      , "fn f(c: bool) { for x in [] { let b = true && !if c { x } else { let _: &bool = x; return; }; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref bool) bool (spanAt 1 79))
      , rejectedWith (TypeMismatch (ref bool) bool (spanAt 1 86))
      , rejectedWith (TypeMismatch (ref bool) bool (spanAt 1 81))
      ]

  test "where the expected type is open, later code decides the type of an open value of an if or a loop in a - or !, and only the loop must fit" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { for x in [] { let b = !if c { x } else { let _: &bool = x; return; }; } }"
      , "fn f(c: bool) { for x in [] { let b = !loop { if c { break x; } let _: &bool = x; return; }; } }"
      ] `shouldBe`
      [ accepted
      , rejectedWith (TypeMismatch (ref bool) bool (spanAt 1 39))
      ]

  test "where the expected type is open, the value of a block or a loop in a - or ! decides it, and the operation must then fit" $
    map signaturesAndBodiesOutcome
      [ "fn f(r: &i32) { let a = -{ -{ r } }; }"
      , "fn f(r: &bool, c: bool) { let b = !{ if c { r } else { r } }; }"
      , "fn f(r: &bool, c: bool) { let b = !loop { if c { break r; } break r; }; }"
      , "fn f(r: &i32) { let a = [-{ r }; 2]; }"
      , "fn f(r: &i32) { let a = -{ r }..5; }"
      , "fn f(r: &i32) { for i in -{ r } { } }"
      , "fn f(r: &i32) { let mut x; x = -{ r }; }"
      , "fn f(r: &i32) { let mut x; x = -{ x = 5; r }; }"
      , "fn f(i: usize, r: &i32) { let v = []; let a = [r, -{ v[i] }]; }"
      , "fn f(i: usize) { let v = []; let a = -{ &v[i] }; let d: [i32; 0] = v; }"
      , "fn f(r: &bool) { let a = [return, !{ r }]; }"
      , "fn f(c: bool, r: &i32) { let x = loop { if c { break return; } break -{ r }; }; }"
      , "fn f(r: &i32) { let x = [return, loop { break -{ r }; }]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 28))
      , rejectedWith (TypeMismatch (ref bool) bool (spanAt 1 35))
      , rejectedWith (TypeMismatch (ref bool) bool (spanAt 1 35))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 26))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 25))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 26))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 32))
      , rejectedWith (TypeMismatch i32 (ref i32) (spanAt 1 42))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 51))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 38))
      , rejectedWith (TypeMismatch (ref bool) bool (spanAt 1 35))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 70))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 47))
      ]

  test "a type that nothing decides is reported at the let that holds it, and otherwise at the value under the - or !" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: [i32; 5]) { let j; let mut z; z = !{ a[j] }; }"
      , "fn f(a: [i32; 5]) { let j; let z = !{ a[j] }; }"
      , "fn f() { let mut z; z = !loop { break return; }; }"
      , "fn f() { let z = !loop { break return; }; }"
      , "fn f() { let z = !{ return }; }"
      , "fn f() { let mut z; z = !{ z }; }"
      , "fn f() { let mut z; z = !loop { }; z = 1; }"
      , "fn f() { let mut z; z = !{ return; }; z = 1; }"
      , "fn f() { for k in [] { let mut z; z = !{ k }; } }"
      , "fn f() { for k in [] { let mut z; z = -{ let q = k; q }; } }"
      , "fn f() { for k in [] { let mut z; z = !{ k }; z = true; let q: bool = k; } }"
      ] `shouldBe`
      [ rejectedWith (CannotInferType (spanAt 1 32))
      , rejectedWith (CannotInferType (spanAt 1 39))
      , rejectedWith (CannotInferType (spanAt 1 14))
      , rejectedWith (CannotInferType (spanAt 1 18))
      , rejectedWith (CannotInferType (spanAt 1 21))
      , rejectedWith (CannotInferType (spanAt 1 14))
      , accepted
      , accepted
      , rejectedWith (CannotInferType (spanAt 1 28))
      , rejectedWith (CannotInferType (spanAt 1 28))
      , rejectedWith (CannotInferType (spanAt 1 28))
      ]

  test "a type expected of a - or ! reaches the parts of a tuple, an array, a repetition or a borrow in it" $
    map signaturesAndBodiesOutcome
      [ "fn f(x: i64, b: bool) { let t: (i32, bool) = !(x, b); }"
      , "fn f(x: i64) { let t: [i32; 2] = -[1, x]; }"
      , "fn f(x: i64) { let t: [i32; 2] = -[x; 2]; }"
      , "fn f(x: i64) { let t: &i32 = -&{ x }; }"
      , "fn f(x: i64) { let t: &(i32, bool) = !!&(x, true); }"
      , "fn f(x: i64) -> [i32; 2] { -[1, x] }"
      , "fn f(r: &i32, x: i64) { let a = [r, -&{ x }]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 i64 (spanAt 1 48))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 39))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 36))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 34))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 42))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 33))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 41))
      ]

  test "a - or ! on a tuple, an array, a repetition or a borrow whose parts fit, or of which nothing is expected, is reported at the operation" $
    map signaturesAndBodiesOutcome
      [ "fn f(x: i32, b: bool) { let t: (i32, bool) = !(x, b); }"
      , "fn f(x: i32) { let t: [i32; 2] = -[1, x]; }"
      , "fn f(x: i32) { let t: [i32; 2] = -[x; 2]; }"
      , "fn f(x: i32) { let t: &i32 = -&{ x }; }"
      , "fn f(x: i64) { let a: i32 = -&{ x }; }"
      , "fn f(x: i64, b: bool) { let t = !(x, b); }"
      , "fn f(x: i64, b: bool) { if !(x, b) { } }"
      ] `shouldBe`
      [ rejectedWith (InvalidUnaryOperand "!" (tuple [i32, bool]) (spanAt 1 46))
      , rejectedWith (InvalidUnaryOperand "-" (array i32 2) (spanAt 1 34))
      , rejectedWith (InvalidUnaryOperand "-" (array i32 2) (spanAt 1 34))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 30))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 29))
      , rejectedWith (InvalidUnaryOperand "!" (tuple [i64, bool]) (spanAt 1 33))
      , rejectedWith (InvalidUnaryOperand "!" (tuple [i64, bool]) (spanAt 1 28))
      ]

  test "a type expected of nested unary operators reaches a literal in them" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let a: f32 = !1.5; }"
      , "fn f() { let a: f32 = !-1.5; }"
      , "fn f() { let a: u8 = !-5; }"
      , "fn f() { let a: u8 = !5; let b: f32 = - -1.5; let c: bit = !0; }"
      ] `shouldBe`
      [ rejectedWith (InvalidUnaryOperand "!" f32 (spanAt 1 23))
      , rejectedWith (InvalidUnaryOperand "!" f32 (spanAt 1 23))
      , rejectedWith (InvalidUnaryOperand "-" u8 (spanAt 1 23))
      , accepted
      ]

  test "a type expected of an operation in blocks, ifs, loops and other operations reaches a call of turns and an open type in them" $
    map typesAndCoercionsInBody
      [ "fn f() { let a: angle64 = -{ turns(1, 4) }; }"
      , "fn f(c: bool) { let a: angle64 = -if c { turns(1, 4) } else { turns(1, 3) }; }"
      , "fn f() { let a: angle64 = - -loop { break turns(1, 4); }; }"
      , "fn f() { let a = -{ turns(1, 4) }; }"
      , "fn f(i: usize) { let v = []; let a: i64 = -{ -{ v[i] } }; }"
      , "fn f(i: usize) { let v = []; if { !{ v[i] } } { }; }"
      ] `shouldBe`
      [ Right ["angle64", "angle64", "classical fn(i64, i64) -> angle64", "angle64", "i64", "i64"]
      , Right ["angle64", "angle64", "bool", "classical fn(i64, i64) -> angle64", "angle64", "i64", "i64", "classical fn(i64, i64) -> angle64", "angle64", "i64", "i64"]
      , Right ["angle64", "angle64", "angle64", "!", "classical fn(i64, i64) -> angle64", "angle64", "i64", "i64"]
      , Right ["angle32", "angle32", "classical fn(i64, i64) -> angle32", "angle32", "i64", "i64"]
      , Right ["[i64; 0]", "i64", "i64", "i64", "i64", "[i64; 0]", "i64", "usize"]
      , Right ["[bool; 0]", "()", "()", "bool", "bool", "bool", "[bool; 0]", "bool", "usize"]
      ]

  test "the value of a block or a loop is coerced once to a type that code inside it decides" $
    map typesAndCoercionsInBody
      [ "fn f(rs: &mut [&mut i32], s: &i32) { let mut x; x = { rs[{ x = s; 0 }] }; }"
      , "fn f(m: &mut i32, s: &i32) { let mut x; x = loop { x = s; break m; }; }"
      ] `shouldBe`
      [ Right ["&i32", "&i32", "&mut [&mut i32]", "&mut i32 (Reborrow, MutableToSharedReference)", "usize", "&i32", "&i32", "usize"]
      , Right ["&i32", "&i32", "&i32", "&i32", "!", "&mut i32 (Reborrow, MutableToSharedReference)"]
      ]

  test "a local without a written type has the type of a block assigned to it, also when that type is open or the block never finishes" $
    map signaturesAndBodiesOutcome
      [ "fn f(i: usize) { let v = []; let mut z; z = { v[i] }; let d: [i32; 0] = v; }"
      , "fn f(i: usize) { let v = []; let mut z; z = { v[i] }; z = true; let d: [i32; 0] = v; }"
      , "fn f() { let mut z; z = { return }; }"
      ] `shouldBe`
      [ accepted
      , rejectedWith (TypeMismatch (array i32 0) (array bool 0) (spanAt 1 83))
      , accepted
      ]

  test "a bit complemented in a block is still a condition" $
    signaturesAndBodiesOutcome "fn f(b: bit) { if !{ b } { } }" `shouldBe` accepted

  test "- and ! on a reference to an unsuffixed literal wait for the literal's type" $
    ( signaturesAndBodiesOutcome "fn f() { let r = &5; let a = -r; let b: i32 = a; let c = -a; }"
    , signaturesAndBodiesOutcome "fn f() { let r = &5; let b = -r == 1; let c: i32 = -r; }"
    , signaturesAndBodiesOutcome "fn f() { let r = &5; let a = -r; let b = -a; }"
    , signaturesAndBodiesOutcome "fn f() { let r = &5; let a = !r; let b: i64 = a; }"
    , signaturesAndBodiesOutcome "fn f() { let r = &5; let a = -r; let b: u8 = *r; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , rejectedWith (CannotInferType (spanAt 1 26))
      , rejectedWith (TypeMismatch i64 i32 (spanAt 1 30))
      , rejectedWith (InvalidUnaryOperand "-" u8 (spanAt 1 30))
      )

  test "logical operators take booleans" $
    signaturesAndBodiesOutcome "fn f(a: bool, b: bool) -> bool { a && b || !a }" `shouldBe` accepted

  test "logical operators require booleans" $
    signaturesAndBodiesOutcome "fn f(a: i32, b: bool) -> bool { a && b }"
      `shouldBe` rejectedWith (TypeMismatch bool i32 (spanAt 1 33))

  test "bitwise operators accept bits, booleans and integers" $
    signaturesAndBodiesOutcome "fn f(a: bit, b: bit, c: bool, d: u8) { let and_bit: bit = a & b; let or_bit: bit = a | b; let xor_bit: bit = a ^ b; let e = c & c; let g = d ^ d; }"
      `shouldBe` accepted

  test "bitwise operators do not accept floats" $
    signaturesAndBodiesOutcome "fn f(a: f64) { let b = a & a; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "&" f64 f64 (spanAt 1 24))

  test "bitwise operands must have one integer type" $
    signaturesAndBodiesOutcome "fn f(a: u8, b: u32) { let c = a & b; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "&" u8 u32 (spanAt 1 31))

  test "a comparison produces bool" $
    signaturesAndBodiesOutcome "fn f(a: i32) -> bool { a < 5 }" `shouldBe` accepted

  test "a comparison is not an integer" $
    signaturesAndBodiesOutcome "fn f(a: i32) -> i32 { a < 5 }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 23))

  test "owned qubits cannot be compared" $
    signaturesAndBodiesOutcome "fn f(q: qbit, r: qbit) -> bool { q == r }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "==" linearQbit linearQbit (spanAt 1 34))

  test "booleans and bits take every comparison" $
    signaturesAndBodiesOutcome "fn f(a: bool, b: bool, c: bit, d: bit) { let e = a == b; let g = a < b; let h = c != d; let i = c >= d; }"
      `shouldBe` accepted

  test "params cannot be compared" $
    signaturesAndBodiesOutcome "fn f() { let t = Param(\"t\"); let u = Param(\"u\"); let c = t == u; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "==" param param (spanAt 1 58))

  test "arrays and slices take every comparison with their own type, and == and != with each other" $
    ( signaturesAndBodiesOutcome "fn f(a: [i32; 2], b: [i32; 2]) { let c = a == b; let d = a != b; let e = a < b; let g = a >= b; }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32], t: &[i32]) { let c = *s == *t; let d = *s <= *t; let e = s == t; let g = s > t; }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 2], s: &[i32]) { let c = a == *s; let d = *s != a; let e = a == s; let g = s != a; }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 2], s: &mut [i32]) { let c = a == s; let d = s == a; }"
    , signaturesAndBodiesOutcome "fn f(a: [[i32; 2]; 2], s: &[[i32; 2]]) { let c = a == *s; let d = &&a == &s; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted, accepted)

  test "an array compares only with an array of its length and, by <, with its own type" $
    ( signaturesAndBodiesOutcome "fn f(a: [i32; 2], b: [i32; 3]) { let c = a == b; }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 2], b: [i32; 3]) { let c = a < b; }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 2], s: &[i32]) { let c = a < *s; }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 2]) { let c = a == &a; }"
    ) `shouldBe`
      ( rejectedWith (InvalidBinaryOperands "==" (array i32 2) (array i32 3) (spanAt 1 42))
      , rejectedWith (TypeMismatch (array i32 2) (array i32 3) (spanAt 1 46))
      , rejectedWith (TypeMismatch (array i32 2) (slice i32) (spanAt 1 44))
      , rejectedWith (InvalidBinaryOperands "==" (array i32 2) (ref (array i32 2)) (spanAt 1 29))
      )

  test "by <, a slice on the left does not compare with an array" $
    ( signaturesAndBodiesOutcome "fn f(a: [i32; 2], s: &[i32]) { let c = *s < a; }"
    , signaturesAndBodiesOutcome "fn f(s: &[u8]) { let c = *s >= [1, 2]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, s: &[i32]) { let v = []; let c = *s < [v[i]]; }"
    ) `shouldBe`
      ( rejectedWith (InvalidBinaryOperands "<" (slice i32) (array i32 2) (spanAt 1 40))
      , rejectedWith (InvalidBinaryOperands ">=" (slice u8) (array i32 2) (spanAt 1 26))
      , rejectedWith (CannotInferType (spanAt 1 33))
      )

  test "by <, an array and a slice whose types only later code decides do not compare" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, s: &[i32]) { let v = []; let b = v[i] < *s; let d: [[i32; 2]; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, s: &[i32]) { let v = []; let b = v[i] < s; let d: [[i32; 2]; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, a: [i32; 2]) { let v = []; let b = v[i] < a; let d: [&[i32]; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, s: &[i32]) { let v = []; let b = v[i] == s; let d: [[i32; 2]; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, a: [i32; 2]) { let v = []; let b = v[i] == a; let d: [&[i32]; 0] = v; }"
    ) `shouldBe`
      ( rejectedWith (InvalidBinaryOperands "<" (array i32 2) (slice i32) (spanAt 1 49))
      , rejectedWith (InvalidBinaryOperands "<" (array i32 2) (ref (slice i32)) (spanAt 1 49))
      , rejectedWith (InvalidBinaryOperands "<" (ref (slice i32)) (array i32 2) (spanAt 1 51))
      , accepted
      , accepted
      )

  test "by ==, an array or a slice on the left decides the element type of an array, a slice or a slice reference on the right" $
    ( signaturesAndBodiesOutcome "fn f(s: &[u8]) { let v = []; let b = *s == v[..]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, s: &[u8]) { let v = []; let b = *s == [v[i]]; }"
    , signaturesAndBodiesOutcome "fn f(a: [u8; 1]) { let v = []; let b = a == v[..]; }"
    , signaturesAndBodiesOutcome "fn f(a: [u8; 1]) { let v = []; let b = a == &v[..]; }"
    , signaturesAndBodiesOutcome "fn f(s: &[u8]) { let v = []; let b = s == v; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted, accepted)

  test "by ==, a slice or an array on the left leaves the type of a whole right operand, and a reference among its elements, open" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, s: &[i32]) { let v = []; let b = *s == v[i]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32) { let v = []; let b = [&x] == [v[i]]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32) { let v = []; let b = [&x] == [v[i]]; let d: [&i32; 0] = v; }"
    ) `shouldBe`
      ( rejectedWith (CannotInferType (spanAt 1 33))
      , rejectedWith (CannotInferType (spanAt 1 30))
      , accepted
      )

  test "a left operand of type ! makes the type of the right one ! only when nothing else decides it" $
    ( signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let b = (return) == v[i]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let b = (return) == v[i]; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let b = (return) == v[i]; let y = !v[i]; }"
    ) `shouldBe`
      ( accepted
      , rejectedWith (InvalidBinaryOperands "==" never i32 (spanAt 1 38))
      , rejectedWith (CannotInferType (spanAt 1 22))
      )

  test "by <, a range is not expected to compare with its own type" $
    ( signaturesAndBodiesOutcome "fn f(x: i32) { let b = (0..x) < (0..=x); }"
    , signaturesAndBodiesOutcome "fn f(x: i32) { let b = (0..x) < return; }"
    ) `shouldBe`
      ( rejectedWith (InvalidBinaryOperands "<" (range (BoundedRange RangeExclusive) i32) (range (BoundedRange RangeInclusive) i32) (spanAt 1 24))
      , rejectedWith (InvalidBinaryOperands "<" (range (BoundedRange RangeExclusive) i32) never (spanAt 1 24))
      )

  test "a comparison of two ranges is rejected with the endpoint type that does not compare" $
    ( signaturesAndBodiesOutcome "fn f(p: param) { let b = (p..p) == (p..p); }"
    , signaturesAndBodiesOutcome "fn f(g: classical fn()) { let b = (g..) != (g..); }"
    ) `shouldBe`
      ( rejectedWith (InvalidBinaryOperands "==" param param (spanAt 1 26))
      , rejectedWith (InvalidBinaryOperands "!=" (fnType EffectClassical [] unit) (fnType EffectClassical [] unit) (spanAt 1 35))
      )

  test "a comparison of two arrays or tuples is rejected with the part that does not compare" $
    ( signaturesAndBodiesOutcome "fn f(a: [i32; 2], b: [u8; 2]) { let c = a == b; }"
    , signaturesAndBodiesOutcome "fn f(a: [param; 2]) { let c = a == a; }"
    , signaturesAndBodiesOutcome "fn f(a: (i32, param)) { let c = a < a; }"
    , signaturesAndBodiesOutcome "fn f(q: &qbit, r: &qbit) { let c = q == r; }"
    ) `shouldBe`
      ( rejectedWith (InvalidBinaryOperands "==" i32 u8 (spanAt 1 41))
      , rejectedWith (InvalidBinaryOperands "==" param param (spanAt 1 31))
      , rejectedWith (InvalidBinaryOperands "<" param param (spanAt 1 33))
      , rejectedWith (InvalidBinaryOperands "==" bareQbit bareQbit (spanAt 1 36))
      )

  test "function values cannot be compared" $
    signaturesAndBodiesOutcome "fn f(g: fn(a: i32) -> i32) { let c = g == g; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "==" (fnTypeSupporting EffectGeneral [] [i32] i32) (fnTypeSupporting EffectGeneral [] [i32] i32) (spanAt 1 38))

  test "shift operands may have different integer types" $
    signaturesAndBodiesOutcome "fn f(a: u8, s: i32) -> u8 { a << s }" `shouldBe` accepted

  test "a shift with one unsuffixed operand is rejected when later code makes that operand a bit" $
    ( signaturesAndBodiesOutcome "fn f(a: u8) { let x = 1; let y = a << x; let b: bit = x; }"
    , signaturesAndBodiesOutcome "fn f(a: u8) { let x = 1; let y = x >> a; let b: bit = x; }"
    ) `shouldBe`
      ( rejectedWith (InvalidBinaryOperands "<<" u8 bit (spanAt 1 34))
      , rejectedWith (InvalidBinaryOperands ">>" bit u8 (spanAt 1 34))
      )

  test "a shift has its left operand's type" $
    signaturesAndBodiesOutcome "fn f(a: u8, s: i32) -> i32 { a << s }"
      `shouldBe` rejectedWith (TypeMismatch i32 u8 (spanAt 1 30))

  test "a shift requires integer operands" $
    signaturesAndBodiesOutcome "fn f(a: f64, s: u32) -> f64 { a << s }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "<<" f64 u32 (spanAt 1 31))

  test "a bit cannot be shifted" $
    signaturesAndBodiesOutcome "fn f(a: bit) { let b = a << 1; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "<<" bit i32 (spanAt 1 24))

  test "a bit cannot be a shift amount" $
    signaturesAndBodiesOutcome "fn f(a: u8, b: bit) { let c = a << b; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "<<" u8 bit (spanAt 1 31))

  test "shifting an integer that becomes a bit only after inference is rejected" $
    signaturesAndBodiesOutcome "fn f() { let x = 1; let y = x << 2; let z: bit = x; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "<<" bit i32 (spanAt 1 29))

  test "operators accept a shared reference to a primitive" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x = 10; let r = &x; r + 1 }" `shouldBe` accepted

  test "a comparison accepts two references of the same type" $
    signaturesAndBodiesOutcome "fn f(a: &i32, b: &i32) -> bool { a == b }" `shouldBe` accepted

  test "unary, shift, bitwise and arithmetic operators read through shared references to primitives" $
    signaturesAndBodiesOutcome "fn f(a: &i32, b: &bool, s: &u32) { let x: i32 = -a; let y: bool = !b; let z: i32 = a << s; let w: i32 = a & 1; let v: i32 = 2 * a; }"
      `shouldBe` accepted

  test "a negated reference to an integer that becomes unsigned only after inference is rejected at the negation" $
    signaturesAndBodiesOutcome "fn f() { let x = 5; let r = &x; let y = -r; let z: u8 = x; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "-" u8 (spanAt 1 41))

  test "an operator that reads through a reference reports the referenced type" $
    signaturesAndBodiesOutcome "fn f(r: &i32) { let x = r + 1u8; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" i32 u8 (spanAt 1 25))

  test "an operator does not read through a qbit reference" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let x = q + 1; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" qbitRef i32 (spanAt 1 26))

  test "arithmetic on a reference to a type that nothing decides is reported where the type was created" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let a = []; let r = &a[i]; let y = r + 1; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 22))

  test "a comparison of a reference to a type that nothing decides with a value is reported where the type was created" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let a = []; let r = &a[i]; let b = r == 1; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 22))

  test "a comparison of a reference to a type that nothing decides with a mutable reference is reported where the type was created" $
    signaturesAndBodiesOutcome "fn f(i: usize, m: &mut i32) { let a = []; let r = &a[i]; let b = r == m; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 35))

  test "arithmetic on a mutable reference to a type that nothing decides is reported where the type was created" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let mut a = []; let r = &mut a[i]; let y = r + 1; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 22))

  test "a negated mutable reference to a type that nothing decides is reported where the type was created" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let mut a = []; let r = &mut a[i]; let y = -r; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 22))

  test "a comparison accepts two mutable references of the same type" $
    signaturesAndBodiesOutcome "fn f(a: &mut i32, b: &mut i32) -> bool { a == b }" `shouldBe` accepted

  test "a comparison does not read through a reference compared with a value" $
    signaturesAndBodiesOutcome "fn f(a: &i32, b: i32) -> bool { a == b }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "==" (ref i32) i32 (spanAt 1 33))

  test "references compare when what they refer to does" $
    ( signaturesAndBodiesOutcome "fn f(r: &i32, m: &mut i32) { let c = r == m; let d = m != r; }"
    , signaturesAndBodiesOutcome "fn f(r: &i32, m: &mut i32) { let c = &r == &m; let d = &&1 < &r; }"
    , signaturesAndBodiesOutcome "fn f(p: &(i32, bool)) { let c = p == &(1, true); let d = p < &(1, true); let e = p == &mut (1, true); }"
    , signaturesAndBodiesOutcome "fn f(r: &i32) { let c = &r == r; }"
    , signaturesAndBodiesOutcome "fn f(r: &i32, w: &i64) { let c = r == w; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , accepted
      , rejectedWith (InvalidBinaryOperands "==" (ref i32) i32 (spanAt 1 25))
      , rejectedWith (InvalidBinaryOperands "==" i32 i64 (spanAt 1 34))
      )

  -- As in Rust, a `&mut` operand on the right of `<` is reborrowed, so it must be reachable mutably.
  test "the right operand of a comparison is coerced to the type of the left one, never the reverse" $
    ( signaturesAndBodiesOutcome "fn f(r: &i32, m: &mut i32) { let c = r < m; let d = (r, 1) == (m, 1); }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 2], s: &[i32]) { let c = s < &a; let d = (s, 1) == (&a, 1); }"
    , signaturesAndBodiesOutcome "fn f(r: &i32, m: &mut i32) { let c = m < r; }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 2], s: &[i32]) { let c = &a < s; }"
    , signaturesAndBodiesOutcome "fn f(p: (i32, &i32), w: (i32, &mut i32)) { let c = p == w; }"
    , signaturesAndBodiesOutcome "fn f(p: &mut i32, rs: &[&mut i32]) { let c = rs[0] < p; let d = p < rs[0]; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 42))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 45))
      , rejectedWith (TypeMismatch (tuple [i32, ref i32]) (tuple [i32, refMut i32]) (spanAt 1 57))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 69))
      )

  test "by <, <=, > and >=, the right operand does not decide what a reference on the left refers to" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let v = []; let b = &v[i] < &x; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let v = []; let b = &v[i] <= &x; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let v = []; let b = &v[i] > r; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let v = []; let b = &&v[i] >= &&x; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let mut v = []; let b = &mut v[i] < m; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let v = []; let w = []; let b = &v[i] < &w[i]; let d: [i32; 0] = w; }"
    ) `shouldBe`
      ( rejectedWith (CannotInferType (spanAt 1 61))
      , rejectedWith (CannotInferType (spanAt 1 61))
      , rejectedWith (CannotInferType (spanAt 1 61))
      , rejectedWith (CannotInferType (spanAt 1 61))
      , rejectedWith (CannotInferType (spanAt 1 61))
      , rejectedWith (CannotInferType (spanAt 1 61))
      )

  test "a comparison waits until later code decides what a reference on its left refers to" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let v = []; let b = &v[i] < &x; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let v = []; let b = &&v[i] < &&x; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let mut v = []; let b = &mut v[i] < m; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let v = []; let w = []; let b = &v[i] < &w[i]; let d: [i32; 0] = v; let e = -w[i]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let v = []; let b = &v[i] < &x; let d: [i64; 0] = v; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , accepted
      , accepted
      , rejectedWith (InvalidBinaryOperands "<" i64 i32 (spanAt 1 77))
      )

  test "a comparison whose left operand turns out to be a reference leaves open what that refers to" $
    ( signaturesAndBodiesOutcome "fn f(i: usize) { let p = []; let mut v = []; let w = []; let b = p[i] < w[i]; let d = [p[i], &mut v[i]]; let e: [&mut i32; 0] = w; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let p = []; let v = []; let w = []; let b = p[i] < w[i]; let d = [p[i], &&v[i]]; let e: [&&i32; 0] = w; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let p = []; let v = []; let w = []; let b = p[i] < w[i]; let d = [p[i], &&v[i]]; let e: [&&i32; 0] = w; let g: [i32; 0] = v; }"
    ) `shouldBe`
      ( rejectedWith (CannotInferType (spanAt 1 22))
      , rejectedWith (CannotInferType (spanAt 1 22))
      , accepted
      )

  test "by <, the right operand is not coerced while a shared reference on the left refers to an open type" $
    signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let v = []; let b = &v[i] < m; let d: [i32; 0] = v; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "<" (ref i32) (refMut i32) (spanAt 1 77))

  test "by <, any other reference to an open type makes the right operand a reference of the same kind" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let v = []; let mut q = r; let b = &&v[i] < &mut q; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let mut v = []; let w = []; let b = &mut v[i] < w[i]; let e = *w[i]; let d: [i32; 0] = v; }"
    ) `shouldBe`
      ( accepted
      , accepted
      )

  test "by <, the right operand may refer to a slice while the left one refers to an open type" $
    signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let mut v = []; let mut a = [x]; let b = &mut v[i] < &mut a[0..1]; let d: [i32; 0] = v; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "<" i32 (slice i32) (spanAt 1 98))

  test "by <, an array, a slice or a tuple on the left takes the open parts of its type from the right operand" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let v = []; let b = &[v[i]] < &[x]; let e = -v[i]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let v = []; let b = &(&v[i], 1) < &(r, 1); let e = -v[i]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let p = []; let v = []; let b = p[i] < [x]; let d = [p[i], [v[i]]]; let e = -v[i]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let p = []; let v = []; let b = p[i] < &[x]; let d = [p[i], &[v[i]]]; let e = -v[i]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let p = []; let v = []; let b = p[i] == [x]; let d = [p[i], [v[i]]]; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , accepted
      , accepted
      , rejectedWith (CannotInferType (spanAt 1 61))
      )

  test "a reference to an unsuffixed literal compares with a reference to an integer" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let b = &1 < &x; let d = &1 < m; let e = &&1 < &r; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let b = &1 < loop { if c { break m; } break r; }; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let b = &1 < if c { m } else { r }; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let n = 1; let v = []; let b = &n < &v[i]; let d: [u8; 0] = v; let e: u8 = n; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , accepted
      , accepted
      )

  test "a reference to an unsuffixed literal does not compare with a reference to a `bool`" $
    signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32, c: bool) { let b = &1 < &c; }"
      `shouldBe` rejectedWith (TypeMismatch (ref i32) (ref bool) (spanAt 1 70))

  test "negation applies to angles" $
    signaturesAndBodiesOutcome "fn f(a: angle64) { let x = -a; }" `shouldBe` accepted

  test "arithmetic does not read through a mutable reference" $
    signaturesAndBodiesOutcome "fn f(r: &mut i32) { let x = r + 1; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" (refMut i32) i32 (spanAt 1 29))

  test "`&&` before a type or an operand is two borrows" $
    ( signaturesAndBodiesOutcome "fn f(x: &&i32, y: &&mut i32) -> i32 { **x + **y }"
    , signaturesAndBodiesOutcome "fn f(x: i32) { let mut n = 1; let r: & &i32 = &&x; let s: &&mut i32 = & &mut n; }"
    , signaturesAndBodiesOutcome "fn f(a: bool, b: bool) -> bool { a && **&&b }"
    , signaturesAndBodiesOutcome "fn f(x: i32) { let r: &&bool = &&x; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , accepted
      , rejectedWith (TypeMismatch (ref (ref bool)) (ref (ref i32)) (spanAt 1 32))
      )

  test "an error in the second borrow of `&&` is reported at the second `&`" $
    signaturesAndBodiesOutcome "fn f(r: &i32) { let s = &&mut *r; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 26))

  test "logical operators do not accept bits" $
    ( signaturesAndBodiesOutcome "fn f(a: bit, b: bit) { let c = a && b; }"
    , signaturesAndBodiesOutcome "fn f(a: bool, b: bit) { let c = a && b; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch bool bit (spanAt 1 32))
      , rejectedWith (TypeMismatch bool bit (spanAt 1 38))
      )

  -- As in Rust, the left operand must be a `bool` before the right one is typed.
  test "a left operand of && or || that is no bool is reported at that operand, before any error in the right one" $
    map signaturesAndBodiesOutcome
      [ "fn f(x: i32) { let b = x && x; }"
      , "fn f(x: i32) { let b = x || { x }; }"
      , "fn f(c: bool, x: i32) { let b = x && if c { x } else { x }; }"
      , "fn f(x: i32) { let b = !x || !{ x }; }"
      , "fn f(x: i32) { let b = x && { let d: bool = 1; true }; }"
      , "fn f(x: i32, r: &i32) { if (&x) && (loop { break r; }) { } }"
      , "fn f(x: i32) { while x || { x } { } }"
      , "fn f(c: bool, x: i32) { let b = c && { x || { x } }; }"
      , "fn f(c: bool, x: i32) { let b = { x && c } && c; }"
      , "fn f(c: bool) { let b = 1 && c; }"
      , "fn f(c: bool) { let b = (c, c) || c; }"
      , "fn f(m: &mut bool) { let b = m && 1; }"
      , "fn f(a: [i32; 5]) { let b = a[1..3] && 1; }"
      , "const B: bool = 1 && { 1 };"
      , "fn f(x: i32, c: bool) { let b = x + 1 && c; }"
      , "fn f(c: bool) { let x = 1; let b = x && c; let y: u8 = x; }"
      , "fn f(c: bool, h: fn()) { let b = h || c; }"
      , "fn f(c: bool) { let v = []; let b = v && c; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch bool i32 (spanAt 1 24))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 24))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 33))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 24))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 24))
      , rejectedWith (TypeMismatch bool (ref i32) (spanAt 1 28))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 22))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 40))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 35))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 25))
      , rejectedWith (TypeMismatch bool (tuple [bool, bool]) (spanAt 1 25))
      , rejectedWith (TypeMismatch bool (refMut bool) (spanAt 1 30))
      , rejectedWith (TypeMismatch bool (slice i32) (spanAt 1 29))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 17))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 33))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 36))
      , rejectedWith (TypeMismatch bool (fnType EffectGeneral [] unit) (spanAt 1 34))
      , rejectedWith (TypeMismatch bool (array unknown 0) (spanAt 1 37))
      ]

  test "a right operand of && or || that is no bool is reported at that operand, before a mismatch of the whole operation" $
    map signaturesAndBodiesOutcome
      [ "fn f(x: i32) { let b = true && x; }"
      , "fn f(c: bool, r: &bool) { let b = c || r; }"
      , "fn f(c: bool, x: i32) { let b = c && !x; }"
      , "fn f(c: bool, r: &bool) { let b = c && &!r; }"
      , "fn f(c: bool) { let b = c || 1; }"
      , "fn f(c: bool) { let b = c && (c, c); }"
      , "fn f(c: bool, a: [i32; 5]) { let b = c || a[1..3]; }"
      , "fn f(c: bool, g: fn() -> i32) { let b = c && g(); }"
      , "fn f(c: bool, x: i32) { let b = c && x && { x }; }"
      , "fn f(c: bool, x: i32) { let b = c && (c || x); }"
      , "fn f(c: bool, x: i32) { let b: i32 = c && x; }"
      , "fn f(c: bool, x: i32) { if c && x { } }"
      , "fn f(c: bool, x: i32) { while c || x { } }"
      , "const B: bool = true && 1;"
      , "fn f(x: i32, c: bool) { let b = c || x + 1; }"
      , "fn f(c: bool) { let x = 1; let b = c && x; let y: u8 = x; }"
      , "fn f(c: bool, m: &mut bool) { let b = c && m; }"
      , "fn f(c: bool) { let b = c && (); }"
      , "fn f(c: bool, h: fn()) { let b = c || h; }"
      , "fn f(c: bool) { let v = []; let b = c && v; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch bool i32 (spanAt 1 32))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 40))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 38))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 40))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 30))
      , rejectedWith (TypeMismatch bool (tuple [bool, bool]) (spanAt 1 30))
      , rejectedWith (TypeMismatch bool (slice i32) (spanAt 1 43))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 46))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 38))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 44))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 43))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 33))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 36))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 25))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 38))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 41))
      , rejectedWith (TypeMismatch bool (refMut bool) (spanAt 1 44))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 30))
      , rejectedWith (TypeMismatch bool (fnType EffectGeneral [] unit) (spanAt 1 39))
      , rejectedWith (TypeMismatch bool (array unknown 0) (spanAt 1 42))
      ]

  test "a bit, a qubit, an angle, a param, a gate or a gate call is no operand of && or ||" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, b: bit) { let d = !b && c; }"
      , "fn f(c: bool, b: bit) { let d = c || { b }; }"
      , "fn f(c: bool, b: bit) { if b && c { } }"
      , "fn f(c: bool, b: bit) { while c || b { } }"
      , "fn f(c: bool, q: qbit) { let d = q || c; }"
      , "fn f(c: bool, q: qbit) { let d = c && q; }"
      , "fn f(c: bool, q: &qbit) { let d = c && q; }"
      , "fn f(c: bool, q: qbit) { let d = c && measr(q); }"
      , "fn f(c: bool, t: angle64) { let d = t && c; }"
      , "fn f(c: bool) { let d = turns(1, 4) || c; }"
      , "fn f(c: bool) { let d = c && turns(1, 4); }"
      , "fn f(c: bool) { let d = c && Param(\"p\"); }"
      , "fn f(c: bool) { let d = c && X; }"
      , "fn f(c: bool, q: &qbit) { let d = c && X(q); }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch bool bit (spanAt 1 33))
      , rejectedWith (TypeMismatch bool bit (spanAt 1 40))
      , rejectedWith (TypeMismatch bool bit (spanAt 1 28))
      , rejectedWith (TypeMismatch bool bit (spanAt 1 36))
      , rejectedWith (TypeMismatch bool linearQbit (spanAt 1 34))
      , rejectedWith (TypeMismatch bool linearQbit (spanAt 1 39))
      , rejectedWith (TypeMismatch bool qbitRef (spanAt 1 40))
      , rejectedWith (TypeMismatch bool bit (spanAt 1 39))
      , rejectedWith (TypeMismatch bool angle64 (spanAt 1 37))
      , rejectedWith (TypeMismatch bool angle32 (spanAt 1 25))
      , rejectedWith (TypeMismatch bool angle32 (spanAt 1 30))
      , rejectedWith (TypeMismatch bool param (spanAt 1 30))
      , rejectedWith (TypeMismatch bool (gateType 0 1 EffectUncompsafe) (spanAt 1 30))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 40))
      ]

  test "&& and || record bool for the operation and the types of its operands, without a coercion" $
    map typesAndCoercionsInBody
      [ "fn f(x: i32, c: bool) { let b = x == 1 && x < 3 || !c; }"
      , "fn f(r: &bool, c: bool) { let b = *r && !r; }"
      , "fn f(i: usize, c: bool) { let v = []; let b = v[i] && c; }"
      , "fn f(i: usize, c: bool) { let v = []; let b = c || !{ v[i] }; }"
      , "fn f(c: bool) { let b = c || return; }"
      , "fn f(c: bool) { let b = (return) && c; }"
      , "fn f(c: bool) { let b = { return; } || { return; }; }"
      ] `shouldBe`
      [ Right ["i32", "bool", "i32", "bool", "i32", "bool", "i32", "bool", "bool", "bool"]
      , Right ["bool", "&bool", "bool", "bool", "&bool"]
      , Right ["[bool; 0]", "[bool; 0]", "bool", "usize", "bool", "bool"]
      , Right ["[bool; 0]", "bool", "bool", "bool", "bool", "[bool; 0]", "bool", "usize"]
      , Right ["bool", "bool", "!", "()"]
      , Right ["!", "()", "bool", "bool"]
      , Right ["!", "!", "()", "bool", "!", "!", "()"]
      ]

  test "the open type of a left operand of && or || is bool in the right one" $
    map signaturesAndBodiesOutcome
      [ "fn f(i: usize) { let v = []; let b = v[i] && { let d: [bool; 0] = v; true }; }"
      , "fn f(i: usize) { let v = []; let b = v[i] || { let d: [i32; 0] = v; true }; }"
      , "fn f() { let a = return; let b = a && { let d: i32 = a; true }; }"
      ] `shouldBe`
      [ accepted
      , rejectedWith (TypeMismatch (array i32 0) (array bool 0) (spanAt 1 66))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 54))
      ]

  test "a diverging right operand of a logical operator is accepted" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> bool { c || return false }" `shouldBe` accepted

  test "a diverging left operand of a logical operator is accepted, and the right one must still be a bool" $
    ( signaturesAndBodiesOutcome "fn f(c: bool) -> bool { (return true) && c }"
    , signaturesAndBodiesOutcome "fn f(x: i32) { let b = { return; } && x; }"
    , signaturesAndBodiesOutcome "fn f(x: i32) { let b = (return) || { x }; }"
    ) `shouldBe`
      ( accepted
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 39))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 38))
      )

  test "a logical operator with a diverging operand is still bool" $
    ( signaturesAndBodiesOutcome "fn f(c: bool) { let x: i32 = c || return; }"
    , signaturesAndBodiesOutcome "fn f(c: bool) { let x: i32 = (return) && c; }"
    , signaturesAndBodiesOutcome "fn f(c: bool) { let x: i32 = (return) || (return); }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch i32 bool (spanAt 1 30))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 30))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 30))
      )

  test "a condition and an operand of && or || make a local that holds a diverging value a bool" $
    ( signaturesAndBodiesOutcome "fn f() { let a = return; if a { } let b: bool = a; }"
    , signaturesAndBodiesOutcome "fn f() { let a = return; while a { } let b: bool = a; }"
    , signaturesAndBodiesOutcome "fn f(c: bool) { let a = return; let d = c && a; let b: bool = a; }"
    , signaturesAndBodiesOutcome "fn f(c: bool) { let a = return; let d = a || c; let b: bool = a; }"
    , signaturesAndBodiesOutcome "fn f(c: bool) { let a = return; let d = c && a; let b: i32 = a; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , accepted
      , accepted
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 62))
      )

  -- As in Rust, a known primitive type compares only with itself, so `!` coerces to it there.
  test "a diverging right operand of a comparison is accepted when the left one has a known primitive type" $
    ( signaturesAndBodiesOutcome "fn f(c: bool) { let d: bool = c == return; }"
    , signaturesAndBodiesOutcome "fn f(x: i32) { let d = x < return; }"
    , signaturesAndBodiesOutcome "fn f(x: f64) { let d = x >= return; }"
    , signaturesAndBodiesOutcome "fn f(x: usize) { let d = x != loop { }; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted)

  test "a comparison gives a local that holds a diverging value the type of a known left operand" $
    ( signaturesAndBodiesOutcome "fn f(x: i32) { let a = return; let d = x == a; let b: i32 = a; }"
    , signaturesAndBodiesOutcome "fn f(x: i32) { let a = return; let d = x == a; let b: u8 = a; }"
    ) `shouldBe`
      ( accepted
      , rejectedWith (TypeMismatch u8 i32 (spanAt 1 60))
      )

  test "every other comparison with a diverging operand is rejected" $
    ( signaturesAndBodiesOutcome "fn f(x: i32) { let d = (return) == x; }"
    , signaturesAndBodiesOutcome "fn f() { let d = 1 == return; }"
    , signaturesAndBodiesOutcome "fn f(x: &i32) { let d = x == return; }"
    , signaturesAndBodiesOutcome "fn f(p: param) { let d = p == return; }"
    , signaturesAndBodiesOutcome "fn f(x: i32) { let a = return; let d = a == x; }"
    ) `shouldBe`
      ( rejectedWith (InvalidBinaryOperands "==" never i32 (spanAt 1 24))
      , rejectedWith (InvalidBinaryOperands "==" i32 never (spanAt 1 18))
      , rejectedWith (InvalidBinaryOperands "==" (ref i32) never (spanAt 1 25))
      , rejectedWith (InvalidBinaryOperands "==" param param (spanAt 1 26))
      , rejectedWith (InvalidBinaryOperands "==" never i32 (spanAt 1 40))
      )

  test "a diverging right operand is accepted where the left operand compares only with its own type" $
    ( signaturesAndBodiesOutcome "fn f() { let c = (1, 1) == (return, 1); }"
    , signaturesAndBodiesOutcome "fn f() { let c = () == return; }"
    , signaturesAndBodiesOutcome "fn f() { let c = (0..3) == return; }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 2]) { let c = a < return; }"
    , signaturesAndBodiesOutcome "fn f(a: [i32; 2]) { let c = a == return; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , accepted
      , accepted
      , rejectedWith (InvalidBinaryOperands "==" (array i32 2) never (spanAt 1 29))
      )

  test "a compound left operand decides the open parts of the right one" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, x: i32) { let v = []; let c = (x, 1) == v[i]; let d: [(i32, i32); 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, a: [i32; 2]) { let v = []; let c = a < v[i]; let d: [[i32; 2]; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32) { let v = []; let c = [x] == [v[i]]; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32) { let v = []; let c = &&x == &&v[i]; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, a: [i32; 0]) { let v = []; let c = () == v[i]; let d = a == []; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted, accepted)

  test "a comparison does not decide an open left operand, nor a right one that several types fit" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, x: i32) { let v = []; let c = v[i] == (x, 1); }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32) { let v = []; let c = [v[i]] == [x]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, a: [i32; 2]) { let v = []; let c = a == v[i]; }"
    , signaturesAndBodiesOutcome "fn f() { let c = [] == []; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let c = v[i] == [1, 2]; let d: [[i32; 2]; 0] = v; }"
    ) `shouldBe`
      ( rejectedWith (CannotInferType (spanAt 1 30))
      , rejectedWith (CannotInferType (spanAt 1 30))
      , rejectedWith (CannotInferType (spanAt 1 35))
      , rejectedWith (CannotInferType (spanAt 1 18))
      , accepted
      )

  test "comparison operands must have one type" $
    signaturesAndBodiesOutcome "fn f(a: i32, b: i64) -> bool { a < b }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "<" i32 i64 (spanAt 1 32))

  test "! flips a bit and the result is a bit" $
    signaturesAndBodiesOutcome "fn f(b: bit) { let c: bit = !b; let d: bit = !0; }" `shouldBe` accepted

  test "negation does not apply to bits" $
    signaturesAndBodiesOutcome "fn f(b: bit) { let c = -b; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "-" bit (spanAt 1 24))

  test "! does not apply to an unsuffixed float literal's type" $
    signaturesAndBodiesOutcome "fn f() { let x = 1.5; let y = !x; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "!" f64 (spanAt 1 31))

  test "a later use may fix a negated integer to a signed type" $
    signaturesAndBodiesOutcome "fn f() { let x = 5; let y: i64 = -x; }" `shouldBe` accepted

  test "a negated integer that becomes unsigned only after inference is rejected at the negation" $
    signaturesAndBodiesOutcome "fn f() { let x = 5; let y = -x; let z: u8 = y; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "-" u8 (spanAt 1 29))

  test "! applies to an unsuffixed integer literal's type" $
    signaturesAndBodiesOutcome "fn f() { let x = 5; let y = !x; }" `shouldBe` accepted

  test "usize and u64 operands do not mix" $
    signaturesAndBodiesOutcome "fn f(a: usize, b: u64) { let c = a + b; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" usize u64 (spanAt 1 34))

  test "angles of different types cannot be added" $
    signaturesAndBodiesOutcome "fn f(a: angle32, b: angle64) { let c = a + b; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" angle32 angle64 (spanAt 1 40))

  test "floats and angles take comparisons" $
    signaturesAndBodiesOutcome "fn f(a: f64, b: f64, c: angle64, d: angle64) { let x = a < b; let y = c >= d; }" `shouldBe` accepted

  test "an integer and a float literal cannot be compared" $
    signaturesAndBodiesOutcome "fn f() -> bool { 1 < 2.0 }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "<" i32 f64 (spanAt 1 18))

  -- Rust compares tuples of at most 12 components.
  test "tuples of any length take every comparison with their own type" $
    ( signaturesAndBodiesOutcome "fn f(a: (i32, bool), b: (i32, bool)) { let c = a == b; let d = a < b; let e = ((1, 2.0), a) >= ((3, 4.0), b); }"
    , signaturesAndBodiesOutcome "fn f(a: (i32, bool)) { let (x, y) = a; if a != (x, y) { } }"
    , signaturesAndBodiesOutcome "fn f() { let c = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13) == (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13); }"
    ) `shouldBe` (accepted, accepted, accepted)

  test "a tuple does not compare with another type" $
    ( signaturesAndBodiesOutcome "fn f(a: (i32, i32), b: (i32, i32, i32)) { let c = a == b; }"
    , signaturesAndBodiesOutcome "fn f(a: (i32, i32)) { let c = a == (1, true); }"
    , signaturesAndBodiesOutcome "fn f(a: (i32, i32)) { let c = a == 1; }"
    , signaturesAndBodiesOutcome "fn f(a: (i32, i32)) { let c = 1 == a; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch (tuple [i32, i32]) (tuple [i32, i32, i32]) (spanAt 1 56))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 40))
      , rejectedWith (TypeMismatch (tuple [i32, i32]) i32 (spanAt 1 36))
      , rejectedWith (InvalidBinaryOperands "==" i32 (tuple [i32, i32]) (spanAt 1 31))
      )

  test "unit values take every comparison with each other" $
    ( signaturesAndBodiesOutcome "fn f() { let c = () == (); let d = () <= (); while () != () { } }"
    , signaturesAndBodiesOutcome "fn f() { let c = () == 1; }"
    ) `shouldBe`
      ( accepted
      , rejectedWith (TypeMismatch unit i32 (spanAt 1 24))
      )

  test "ranges of one type take == and != only" $
    ( signaturesAndBodiesOutcome "fn f(x: usize) { let c = (0..x) == (1..2); let d = (0..=x) != (1..=2); let e = [0..1] == [1..2]; }"
    , signaturesAndBodiesOutcome "fn f() { let c = (0..1) < (1..2); }"
    , signaturesAndBodiesOutcome "fn f() { let c = (0..1, 1) < (1..2, 1); }"
    , signaturesAndBodiesOutcome "fn f() { let c = (0..1) == (1..=2); }"
    ) `shouldBe`
      ( accepted
      , rejectedWith (InvalidBinaryOperands "<" (range (BoundedRange RangeExclusive) i32) (range (BoundedRange RangeExclusive) i32) (spanAt 1 18))
      , rejectedWith (InvalidBinaryOperands "<" (range (BoundedRange RangeExclusive) i32) (range (BoundedRange RangeExclusive) i32) (spanAt 1 18))
      , rejectedWith (TypeMismatch (range (BoundedRange RangeExclusive) i32) (range (BoundedRange RangeInclusive) i32) (spanAt 1 28))
      )

  test "negation needs its operand's type where it is applied" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let a = []; let y = -a[i]; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 22))

-- Operations whose operand types later code decides: as in Rust, `v[i]` with `let v = [];` has a
-- type that a later use of `v` may decide, and the operation waits for it.
operationWaitingForOperandTypeTests : List TestResult
operationWaitingForOperandTypeTests = Test.do
  test "an arithmetic, bitwise or shift operation waits until later code decides its operands' types" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = v[i] + 1; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = x - v[i]; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = v[i] * v[i]; let g = b == 1.5; let d: [f64; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = v[i] & c; let d: [bool; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = v[i] << 1u8; let g = x >> v[i]; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f() { let a = return; let b = a + 1; let d: i32 = a; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted, accepted, accepted)

  test "an operation that reads through a reference waits until later code decides what it refers to" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let q = &v[i]; let b = q + 1; let e = -q; let g = !q; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = v[i] + 1; let d: [&i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = x + v[i]; let d: [&i32; 0] = v; }"
    ) `shouldBe` (accepted, accepted, accepted)

  test "the result of a waiting operation has a type as soon as its operands' types are decided" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = v[i] + 1; let d: [i32; 0] = v; let e = -b; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = v[i] + 1; let g = b * 2; let d: [i32; 0] = v; let e = -g; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = v[i] + 1; let e = (b, { let d: [i32; 0] = v; 1 }, -b); }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = v[i] + 1; let e = -b; let d: [i32; 0] = v; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , accepted
      , rejectedWith (CannotInferType (spanAt 1 51))
      )

  test "the result of a waiting operation has a type before the next part of the expression that decides its operands' types" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let b = v[i] + 1; let t = ([v, [1; 0]], -b); }" `shouldBe` accepted

  test "a comparison that waits for a type is a bool already" $
    ( signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let b = v[i] == 1; let c = !b; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let c: i32 = v[i] == 1; let d: [i32; 0] = v; }"
    ) `shouldBe`
      ( accepted
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 43))
      )

  test "a waiting operation whose operand becomes an unsuffixed literal is rejected when later code makes that literal a bit" $
    ( signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let n = 1; let x = v[i] + n; let w = [v[i], n]; let b: bit = n; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let n = 1; let x = v[i] << 1; let w = [v[i], n]; let b: bit = n; }"
    ) `shouldBe`
      ( rejectedWith (InvalidBinaryOperands "+" bit bit (spanAt 1 49))
      , rejectedWith (InvalidBinaryOperands "<<" bit i32 (spanAt 1 49))
      )

  test "of two waiting operations that do not accept their operands' type, the first is reported" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let x = v[i] + 1; let y = v[i] + 1; let d: [bool; 0] = v; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" bool i32 (spanAt 1 38))

  test "a waiting operation that a statement makes invalid is reported before an error in the next statement" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let x = v[i] + 1; let d: [bool; 0] = v; let s: [i32]; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" bool i32 (spanAt 1 38))

  test "later code decides the types of both operands and of the result" $
    bimap show (\typeTables => (localBindingTypes "k" typeTables, localBindingTypes "b" typeTables))
      (signaturesAndBodiesTables "fn f(i: usize) { let v = []; let k = 1; let b = k + v[i]; let d: [u8; 0] = v; }")
      `shouldBe` Right ([u8], [u8])

  test "a waiting operation that does not accept the types that later code decides is reported at the operation" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = v[i] + 1; let d: [bool; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = (1, 2) + v[i]; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = v[i] << 1.5; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let q = &v[i]; let b = -q; let d: [bool; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f() { let a = return; let b = a + 1; }"
    ) `shouldBe`
      ( rejectedWith (InvalidBinaryOperands "+" bool i32 (spanAt 1 55))
      , rejectedWith (InvalidBinaryOperands "+" (tuple [i32, i32]) i32 (spanAt 1 55))
      , rejectedWith (InvalidBinaryOperands "<<" i32 f64 (spanAt 1 55))
      , rejectedWith (InvalidUnaryOperand "-" bool (spanAt 1 70))
      , rejectedWith (InvalidBinaryOperands "+" never i32 (spanAt 1 34))
      )

  test "a waiting operation whose result was given another type first is reported at the operation" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b: bool = v[i] + 1; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = v[i] + 1; if b { } let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = v[i] + 1; let d: [i32; 0] = v; let e: bool = b; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch bool i32 (spanAt 1 61))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 55))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 100))
      )

  test "a waiting operation whose operand type nothing decides is reported where that type was created" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, x: i32) { let v = []; let b = v[i] + 1; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32) { let v = []; let b = x + v[i]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32) { let v = []; let b = v[i] == 1; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32) { let v = []; let q = &v[i]; let b = -q; }"
    ) `shouldBe`
      ( rejectedWith (CannotInferType (spanAt 1 30))
      , rejectedWith (CannotInferType (spanAt 1 30))
      , rejectedWith (CannotInferType (spanAt 1 30))
      , rejectedWith (CannotInferType (spanAt 1 30))
      )

  test "a cast, a for loop or indexing whose type nothing decides is reported where that type was created" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, x: i32) { let v = []; let b = v[i] as i32; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32) { let v = []; for j in v[i].. { } }"
    , signaturesAndBodiesOutcome "fn f(i: usize, y: [i32; 3]) { let v = []; let b = y[v[i]]; }"
    ) `shouldBe`
      ( rejectedWith (CannotInferType (spanAt 1 30))
      , rejectedWith (CannotInferType (spanAt 1 30))
      , rejectedWith (CannotInferType (spanAt 1 35))
      )

  test "a waiting operation may decide the operand type of an earlier one" $
    bimap show (localBindingTypes "b")
      (signaturesAndBodiesTables "fn f(i: usize) { let v = []; let b = v[i] + 1; let g = 1 == v[i]; }")
      `shouldBe` Right [i32]

  test "the left operand of a comparison decides an open right operand" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32) { let mut v = []; let b = x == v[i]; let e = -v[i]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32) { let mut v = []; let b = &x == &v[i]; let e = -v[i]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32) { let mut v = []; let b = r < v[i]; let e = -v[i]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32) { let mut v = []; let b = m >= v[i]; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted)

  test "a literal on the left of a comparison decides an open right operand once its own type is known" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32) { let mut v = []; let b = 1 == v[i]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32) { let mut v = []; let b = 1 == v[i]; let d: [u8; 0] = v; }"
    ) `shouldBe` (accepted, accepted)

  test "the type that a comparison decides for its right operand stays" $
    signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32) { let mut v = []; let b = x == v[i]; let d: [u8; 0] = v; }"
      `shouldBe` rejectedWith (TypeMismatch (array u8 0) (array i32 0) (spanAt 1 100))

  test "every other open operand of a comparison waits until later code decides its type" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32) { let mut v = []; let b = v[i] == x; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32) { let mut v = []; let b = r == v[i]; let d: [&i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32, r: &i32, m: &mut i32) { let mut v = []; let b = r == v[i]; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, r: &i32) { let v = []; let b = r == v[i]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let b = v[i] == v[i]; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , rejectedWith (InvalidBinaryOperands "==" (ref i32) i32 (spanAt 1 72))
      , rejectedWith (CannotInferType (spanAt 1 31))
      , rejectedWith (CannotInferType (spanAt 1 22))
      )

  test "a comparison with a left operand of type ! leaves the type of a local on its right to other code" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let x = return; let b = (return) == x; }"
      , "fn f() { let x = return; let b = (return) == x; let y: i32 = x; }"
      , "fn f() { let x = return; let b = (return) < x; let y: i32 = x; }"
      , "fn f() { let x = return; let b = (return) == x; let y = !x; }"
      , "fn f() { let x = return; let b = (return) == x; let r = [&x, &return]; let y = !x; }"
      , "fn f() { let x = return; let r = [&x, &return]; let y = return; let b = x == y; let z: i32 = y; }"
      , "fn f() { let x = return; if (return) == x { } let y: i32 = x; }"
      ] `shouldBe`
      [ accepted
      , rejectedWith (InvalidBinaryOperands "==" never i32 (spanAt 1 34))
      , rejectedWith (InvalidBinaryOperands "<" never i32 (spanAt 1 34))
      , rejectedWith (CannotInferType (spanAt 1 14))
      , accepted
      , rejectedWith (InvalidBinaryOperands "==" never i32 (spanAt 1 73))
      , rejectedWith (InvalidBinaryOperands "==" never i32 (spanAt 1 29))
      ]

  test "a comparison in a tuple with a left operand of type ! leaves the type of an earlier component to other code" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let x = return; let t = (x, (return) == x); let _: (i32, bool) = t; }"
      , "fn f() { let x = return; let t = (x, (return) == x); let y = !t.0; }"
      ] `shouldBe`
      [ rejectedWith (InvalidBinaryOperands "==" never i32 (spanAt 1 38))
      , rejectedWith (CannotInferType (spanAt 1 14))
      ]

  test "a comparison of a ! with a value of another type is reported after an error in later code" $
    map signaturesAndBodiesOutcome
      [ "fn f(n: i32) { let b = (return) == n; }"
      , "fn f(n: i32) { let b = (return) == n; let y: bool = 1u8; }"
      ] `shouldBe`
      [ rejectedWith (InvalidBinaryOperands "==" never i32 (spanAt 1 24))
      , rejectedWith (TypeMismatch bool u8 (spanAt 1 53))
      ]

  test "values that never finish compare with each other" $
    ( signaturesAndBodiesOutcome "fn f() { let b = (return) == return; }"
    , signaturesAndBodiesOutcome "fn f() { let a = return; let b = a == a; let e = a < a; }"
    , signaturesAndBodiesOutcome "fn f() { let a = return; let q = &a; let b = q == q; }"
    , signaturesAndBodiesOutcome "fn f() { let a = return; let b = return; let e = a == b; let g: i32 = a; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted)

  test "a literal compared with a value that never finishes takes a type from later code" $
    ( signaturesAndBodiesOutcome "fn f() { let x = 1; let b = x == return; let y: u8 = x; }"
    , signaturesAndBodiesOutcome "fn f() { let x = 1; let b = x == return; }"
    ) `shouldBe`
      ( accepted
      , rejectedWith (InvalidBinaryOperands "==" i32 never (spanAt 1 29))
      )

  test "a condition and an operand of && or || make an open type bool" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; if v[i] { } let d: [bool; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; while v[i] { } }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = v[i] && c; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = c || v[i]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; if !{ v[i] } { } }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; if v[i] { } let d: [i32; 0] = v; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , accepted
      , accepted
      , accepted
      , rejectedWith (TypeMismatch (array i32 0) (array bool 0) (spanAt 1 77))
      )

  test "a condition and an operand of && or || make the result of a ! that waits for its operand's type bool" $
    ( signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let r = &v[i]; if !r { } let d: [bool; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let r = &v[i]; while !r { } let d: [bool; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let r = &v[i]; let b = !r && true; let d: [bool; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let r = &v[i]; let b = true || !r; let d: [bool; 0] = v; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted)

  test "a - or ! that waits for its operand's type is rejected when a condition or && makes its result bool and the operand is an integer" $
    ( signaturesAndBodiesOutcome "fn f() { let r = &5; if !r { } }"
    , signaturesAndBodiesOutcome "fn f() { let r = &5; if -r { } }"
    , signaturesAndBodiesOutcome "fn f() { let r = &5; let b = !r && true; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch bool i32 (spanAt 1 25))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 25))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 30))
      )

  -- As in Rust, the inner `!` must have a known type before the outer one applies.
  test "a condition does not decide the result of a ! under another !" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let r = &v[i]; if !!r { } let d: [bool; 0] = v; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 49))

  test "a reference to an open type is not a condition or an operand of && or ||, whatever later code decides" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let q = &v[i]; if q { } let d: [bool; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let q = &v[i]; let b = q && c; let d: [bool; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let q = &v[i]; let b = c || q; let d: [bool; 0] = v; }"
    ) `shouldBe`
      ( rejectedWith (InvalidConditionType "if" (ref unknown) (spanAt 1 65))
      , rejectedWith (TypeMismatch bool (ref unknown) (spanAt 1 70))
      , rejectedWith (TypeMismatch bool (ref unknown) (spanAt 1 75))
      )

  test "a reference to an open type is not an index, whether the index has that type at once or later" $
    ( signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let j = &v[i]; let a = [1, 2]; let b = a[j]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let w = []; let a = [1, 2]; let b = a[v[i]]; let r = &w[i]; let c = [v, [r; 0]]; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch usize (ref unknown) (spanAt 1 71))
      , rejectedWith (TypeMismatch usize (ref unknown) (spanAt 1 68))
      )

  test "an error shows the part of a type that nothing has decided as `_`" $
    ( signaturesAndBodiesOutcome "fn f() { let a: i32 = ([], 1); }"
    , signaturesAndBodiesOutcome "fn f() { let v = 5; let e = [[], v]; }"
    , signaturesAndBodiesOutcome "fn f() { let v = []; v(); }"
    , signaturesAndBodiesOutcome "fn f() { let v = []; let b = -v; }"
    , signaturesAndBodiesOutcome "fn f() { let v = []; let b = v + 1; }"
    , signaturesAndBodiesOutcome "fn f() { for x in ([], 1) { } }"
    , signaturesAndBodiesOutcome "fn f() { let v = ([], 1); let b = v[0]; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch i32 (tuple [array unknown 0, i32]) (spanAt 1 23))
      , rejectedWith (TypeMismatch (array unknown 0) i32 (spanAt 1 34))
      , rejectedWith (NotCallable (array unknown 0) (spanAt 1 22))
      , rejectedWith (InvalidUnaryOperand "-" (array unknown 0) (spanAt 1 30))
      , rejectedWith (InvalidBinaryOperands "+" (array unknown 0) i32 (spanAt 1 30))
      , rejectedWith (NotIterable (tuple [array unknown 0, i32]) (spanAt 1 19))
      , rejectedWith (NotIndexable (tuple [array unknown 0, i32]) (spanAt 1 35))
      )

  test "a cast waits until later code decides the type of its source" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = v[i] as i32; let d: [u8; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = -(v[i] as i32); let d: [bool; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let b = v[i] as bool; let d: [u8; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let q = &v[i]; let b = q as i32; let d: [u8; 0] = v; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , rejectedWith (InvalidCast u8 bool (spanAt 1 55))
      , rejectedWith (InvalidCast (ref u8) i32 (spanAt 1 70))
      )

  test "a for loop binds each element with a tuple, array, wildcard or unit pattern" $
    ( signaturesAndBodiesOutcome "fn f(q: (i32, i32)) { for (a, b) in [q, q] { let c = a + b; } for [a, mut b] in [[1, 2]] { b = a; } }"
    , signaturesAndBodiesOutcome "fn f() { for _ in 0..2 { } for () in [()] { } for (a, _) in [(1, true)] { let b: i32 = a; } }"
    , signaturesAndBodiesOutcome "fn f(q: [(i32, bool); 2]) { for (a, b) in &q { let c: &i32 = a; let d: &bool = b; } }"
    , signaturesAndBodiesOutcome "fn f() { for (a, b) in [] { let c: i32 = a; let d: bool = b; } }"
    ) `shouldBe` (accepted, accepted, accepted, accepted)

  test "a for loop's pattern must fit the elements" $
    ( signaturesAndBodiesOutcome "fn f(q: [(i32, bool); 2]) { for (a, b, c) in q { } }"
    , signaturesAndBodiesOutcome "fn f(q: [i32; 2]) { for (a, b) in q { } }"
    ) `shouldBe`
      ( rejectedWith (WrongPatternArity 2 3 (spanAt 1 33))
      , rejectedWith (PatternShapeMismatch "tuple" i32 (spanAt 1 25))
      )

  test "a for loop waits until later code decides the type it iterates" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; for j in v[i] { let e = j + 1; } let d: [[i32; 2]; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; for j in &v[i] { let e: &i32 = j; } let d: [[i32; 2]; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; for j in v[i] { let d: [[i32; 2]; 0] = v; let e = -j; } }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; for j in v[i].. { } let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f() { let a = return; for j in a { } let d: [i32; 2] = a; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted, accepted)

  test "a for loop that does not fit the type that later code decides, or uses an element before, is rejected" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; for j in v[i] { let e = -j; } let d: [[i32; 2]; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; for j in v[i] { let e: bool = j; } let d: [[i32; 2]; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; for j in v[i] { } let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; for j in v[i].. { } let d: [f64; 0] = v; }"
    ) `shouldBe`
      ( rejectedWith (CannotInferType (spanAt 1 56))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 56))
      , rejectedWith (NotIterable i32 (spanAt 1 56))
      , rejectedWith (NotIterable (range FromRange f64) (spanAt 1 56))
      )

  test "indexing waits until later code decides the type of the index" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, y: [i32; 3]) { let v = []; let mut w = y; let b = y[v[i]]; let d: [usize; 0] = v; let e = -b; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, y: [i32; 3]) { let v = []; let mut w = y; w[v[i]] = 5; let d: [usize; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, y: [i32; 3]) { let v = []; let mut w = y; w[v[i]] += 5; let d: [usize; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let b = &y[a]; a = 1; let e = -*b; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted)

  test "a value that decides the type of an index decides the type expected of the next value too" $
    ( signaturesAndBodiesOutcome "fn f(a: [&[i32]; 1], c: bool, u: usize) { for k in [] { let mut t = (k, a[k]); t = (u, if c { &[1] } else { &[1, 2] }); } }"
    , signaturesAndBodiesOutcome "fn f(a: [&[i32]; 1], c: bool) { for k in [] { let mut t = (k, 0i32, a[k]); t = (0usize, 0i32, if c { &[1] } else { &[1, 2] }); } }"
    , signaturesAndBodiesOutcome "fn f(a: [&[i32]; 1], c: bool, u: usize) { for k in [] { let mut t = (k, a[k]); t = (u, loop { if c { break &[1]; } break &[1, 2]; }); } }"
    , signaturesAndBodiesOutcome "fn f(a: [(&[i32], i32); 1], u: usize) { for k in [] { let mut t = (k, a[k]); t = (u, (&[1], 2)); } }"
    , signaturesAndBodiesOutcome "fn g(m: usize, n: i32) { } fn f(a: [&[i32]; 1], c: bool) { for k in [] { let mut t = a[k]; g(k, { t = if c { &[1] } else { &[1, 2] }; 1 }); } }"
    , signaturesAndBodiesOutcome "fn f(a: [&[i32]; 1], c: bool, u: usize) { for k in [] { let mut t = a[k]; let z = [k, u, { t = if c { &[1] } else { &[1, 2] }; 1 }]; } }"
    ) `shouldBe` (accepted, accepted, accepted, accepted, accepted, accepted)

  test "a value that decides the type of an index decides an open part of the type expected of the next value" $
    ( signaturesAndBodiesOutcome "fn f(a: [&[i32]; 1], c: bool, u: usize) { for k in [] { let mut t = (k, [a[k]]); t = (u, if c { [&[1]] } else { [&[1, 2]] }); } }"
    , signaturesAndBodiesOutcome "fn f(a: [&[i32]; 1], c: bool, u: usize) { for k in [] { let mut t = (k, (a[k], 1)); t = (u, if c { (&[1], 1) } else { (&[1, 2], 2) }); } }"
    ) `shouldBe` (accepted, accepted)

  -- As in Rust. The type of an unsuffixed literal counts as known.
  test "where the expected type is known, a block without a value is reported before an earlier operation whose type the value before it decides" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: [i32; 1]) { for k in [] { let x = a[k]; let b = k && {}; } }"
      , "fn f(a: [i32; 1]) { for k in [] { let x = a[k]; let b = k || {}; } }"
      , "fn f(a: [i32; 1]) { for k in [] { let x = a[k]; let b = k && loop { break; }; } }"
      , "fn f() { for k in [] { let x = -&k; let b = k && {}; } }"
      , "fn f() { for k in [] { let x = k + 1; let b = k || {}; } }"
      , "fn f(a: [i32; 1], c: bool) { for k in [] { let x = a[k]; let b = k && ({} || c); } }"
      , "fn g(p: bool, q: bool) { } fn f(a: [i32; 1]) { for k in [] { let x = a[k]; g(k, {}); } }"
      , "fn f(a: [i32; 1]) { for k in [] { let x = a[k]; let t: (bool, bool) = (k, {}); } }"
      , "fn f(a: [i32; 1]) { for k in [] { let x = a[k]; let t: [bool; 2] = [k, {}]; } }"
      , "fn f(a: [i32; 1], c: bool) { for k in [] { let x = a[k]; let t: bool = if c { k } else { {} }; } }"
      , "fn f(a: [i32; 1]) { for k in [] { let x = a[k]; let mut t = (true, 1); t = (k, {}); } }"
      , "fn f(a: [i32; 1]) { for k in [] { let x = a[k]; let mut t = (true, 1.5); t = (k, {}); } }"
      , "fn f(a: [i32; 1], c: bool) { for k in [] { let x = a[k]; let mut t = (c, c); t = (k, {}); } }"
      , "fn f(a: [i32; 1], c: bool) { for k in [] { let x = a[k]; let b = (c, c) == (k, {}); } }"
      , "fn f(a: [i32; 1], c: bool) -> (bool, bool) { for k in [] { let x = a[k]; return (k, {}); } (c, c) }"
      , "fn f(a: [i32; 1], c: bool) -> (bool, bool) { let k = return (c, c); let x = a[k]; (k, {}) }"
      , "fn f(a: [i32; 1]) { for k in [] { let x = a[k]; let t: (bool, bool) = loop { break (k, {}); }; } }"
      , "fn f(a: [i32; 1]) { for k in [] { let x = a[k]; let t: (bool, bool) = (k, { let d: bool = {}; d }); } }"
      , "fn f(a: [i32; 1]) { for k in [] { let x = a[k]; let t: (bool, [bool; 2]) = (k, [{}; 2]); } }"
      , "fn f(a: [i32; 1]) { for k in [] { let x = a[k]; let t: (bool, &bool) = (k, &{}); } }"
      , "fn f(a: [i32; 1]) { for k in [] { let x = a[k]; let t: (bool, bool) = (k, !{}); } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch bool unit (spanAt 1 62))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 62))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 69))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 50))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 52))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 72))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 81))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 75))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 72))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 90))
      , rejectedWith (TypeMismatch i32 unit (spanAt 1 80))
      , rejectedWith (TypeMismatch f64 unit (spanAt 1 82))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 86))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 80))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 85))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 87))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 88))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 91))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 81))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 77))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 76))
      ]

  test "where the expected type is known, a value can use the result of an earlier operation whose type the value before it decides" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: [(bool, i32); 1]) { for k in [] { let x = a[k]; let t: (usize, bool) = (k, x.0); } }"
      , "fn f(a: [[bool; 2]; 1]) { for k in [] { let x = a[k]; let t: (usize, bool) = (k, x[0]); } }"
      , "fn f(a: [fn(p: bool) -> bool; 1], c: bool) { for k in [] { let x = a[k]; let t: (usize, bool) = (k, x(c)); } }"
      , "fn f(a: [&bool; 1]) { for k in [] { let x = a[k]; let t: (usize, bool) = (k, *x); } }"
      , "fn f(a: [i32; 1]) { for k in [] { let x = a[k]; let t: (usize, i32) = (k, -x); } }"
      , "fn f(a: [(bool, i32); 1]) { for k in [] { let x = a[k]; let t: (usize, bool) = (k, { let (p, n) = x; p }); } }"
      , "fn f(a: [[bool; 2]; 1], c: bool) { for k in [] { let x = a[k]; let t: (usize, bool) = (k, { for y in x { } c }); } }"
      , "fn f(a: [[bool; 2]; 1], c: bool) { for k in [] { let mut x = a[k]; let t: (usize, bool) = (k, { x[0] = c; c }); } }"
      , "fn f(a: [bool; 1]) { for k in [] { let x = a[k]; let b = { let t: usize = k; x } && x; } }"
      ] `shouldBe`
      [accepted, accepted, accepted, accepted, accepted, accepted, accepted, accepted, accepted]

  test "an argument is coerced also when the argument before it decides its type" $
    map typesAndCoercionsInBody
      [ "fn f(a: &mut [i32; 1], g: fn(p: usize, n: &i32)) { for k in [] { let x = &mut a[k]; g(k, x); } }"
      , "fn f(a: &mut [i32; 1], g: fn(p: usize, n: &mut i32)) { for k in [] { let x = &mut a[k]; g(k, x); } }"
      , "fn f(a: [&&i32; 1], g: fn(p: usize, n: &i32)) { for k in [] { let x = a[k]; g(k, x); } }"
      , "fn f(a: [[bool; 2]; 1], g: fn(p: usize, s: &[bool])) { for k in [] { let x = a[k]; g(k, &x); } }"
      ] `shouldBe`
      [ Right ["[usize; 0]", "&mut i32", "&mut [i32; 1]", "i32", "usize", "general fn(usize, &i32) -> ()", "()", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["[usize; 0]", "&mut i32", "&mut [i32; 1]", "i32", "usize", "general fn(usize, &mut i32) -> ()", "()", "usize", "&mut i32 (Reborrow)"]
      , Right ["[usize; 0]", "[& &i32; 1]", "& &i32", "usize", "general fn(usize, &i32) -> ()", "()", "usize", "& &i32 (ReferenceToInnerReference)"]
      , Right ["[usize; 0]", "[[bool; 2]; 1]", "[bool; 2]", "usize", "general fn(usize, &[bool]) -> ()", "()", "usize", "&[bool; 2] (ArrayToSlice 2)", "[bool; 2]"]
      ]

  test "an earlier operation whose type an operand of && or an argument decides is reported before the value after it when that is a literal or a bool" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: [i32; 1]) { for k in [] { let x = a[k]; let b = k && 1; } }"
      , "fn f(a: [i32; 1]) { for k in [] { let x = a[k]; let b = k && { 1 }; } }"
      , "fn f(a: [i32; 1]) { for k in [] { let x = a[k]; let b = k && true; } }"
      , "fn g(p: bool, q: bool) { } fn f(a: [i32; 1]) { for k in [] { let x = a[k]; g(k, true); } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch usize bool (spanAt 1 45))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 45))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 45))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 72))
      ]

  -- As in Rust. After a name, the block is reported first instead.
  test "an earlier operation whose type a call, a - or a ! decides is reported before a block without a value after it" $
    map signaturesAndBodiesOutcome
      [ "fn g(p: bool) -> bool { p } fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: (bool, bool) = (g(k), { }); }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: (bool, bool) = (!{ k }, { }); }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: (i32, bool) = (-{ k }, { }); }"
      , "fn g(p: bool) -> bool { p } fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: [bool; 2] = [g(k), { }]; }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: [bool; 2] = [!{ k }, { }]; }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: [i32; 2] = [-{ k }, { }]; }"
      , "fn h(p: bool, q: bool) { } fn g(p: bool) -> bool { p } fn f(a: [i32; 1]) { let k = return; let x = a[k]; h(g(k), { }); }"
      , "fn h(p: bool, q: bool) { } fn f(a: [i32; 1]) { let k = return; let x = a[k]; h(!{ k }, { }); }"
      , "fn h(p: i32, q: bool) { } fn f(a: [i32; 1]) { let k = return; let x = a[k]; h(-{ k }, { }); }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch usize bool (spanAt 1 75))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 47))
      , rejectedWith (TypeMismatch usize i32 (spanAt 1 47))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 75))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 47))
      , rejectedWith (TypeMismatch usize i32 (spanAt 1 47))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 102))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 74))
      , rejectedWith (TypeMismatch usize i32 (spanAt 1 73))
      ]

  test "a block without a value is reported before an earlier operation whose type a name in a larger value before it decides" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: (bool, bool) = ({ k }, { }); }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: ((bool, bool), bool) = ((true, k), { }); }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: ([bool; 1], bool) = ([k], { }); }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: ([bool; 1], bool) = ([k; 1], { }); }"
      , "fn f(a: [i32; 1], c: bool) { let k = return; let x = a[k]; let t: (bool, bool) = (if c { true } else { k }, { }); }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: (&bool, bool) = (&{ k }, { }); }"
      , "fn h(p: bool, q: bool) { } fn f(a: [i32; 1]) { let k = return; let x = a[k]; h({ k }, { }); }"
      , "fn h(p: (bool, bool), q: bool) { } fn f(a: [i32; 1]) { let k = return; let x = a[k]; h((true, k), { }); }"
      , "fn h(p: [bool; 1], q: bool) { } fn f(a: [i32; 1]) { let k = return; let x = a[k]; h([k], { }); }"
      , "fn h(p: [bool; 1], q: bool) { } fn f(a: [i32; 1]) { let k = return; let x = a[k]; h([k; 1], { }); }"
      , "fn h(p: bool, q: bool) { } fn f(a: [i32; 1], c: bool) { let k = return; let x = a[k]; h(if c { true } else { k }, { }); }"
      , "fn h(p: &bool, q: bool) { } fn f(a: [i32; 1]) { let k = return; let x = a[k]; h(&{ k }, { }); }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: [(bool, bool); 2] = [(true, k), { }]; }"
      , "fn f(a: [i32; 1]) -> (bool, bool) { let k = return (true, true); let x = a[k]; ({ k }, { }) }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch bool unit (spanAt 1 81))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 93))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 84))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 87))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 109))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 83))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 87))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 99))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 90))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 93))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 115))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 89))
      , rejectedWith (TypeMismatch (tuple [bool, bool]) unit (spanAt 1 90))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 88))
      ]

  -- As in Rust. After a condition that is a name or a block, the error in the branch is reported first instead.
  test "an earlier operation whose type a call, a - or a ! in a condition decides is reported before an error in the branch or the body" $
    map signaturesAndBodiesOutcome
      [ "fn g(p: bool) -> bool { p } fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: i32 = if g(k) { { } } else { 1 }; }"
      , "fn g(p: bool) -> bool { p } fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: i32 = if !g(k) { { } } else { 1 }; }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: i32 = if !{ k } { { } } else { 1 }; }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: i32 = if !loop { break k; } { { } } else { 1 }; }"
      , "fn f(a: [i32; 1], c: bool) { let k = return; let x = a[k]; let t: i32 = if !if c { k } else { k } { { } } else { 1 }; }"
      , "fn g(p: bool) -> bool { p } fn f(a: [i32; 1]) { let k = return; let x = a[k]; while g(k) { let t: i32 = { }; } }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; while !{ k } { let t: i32 = { }; } }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: i32 = if k { { } } else { 1 }; }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: i32 = if { k } { { } } else { 1 }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch usize bool (spanAt 1 75))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 75))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 47))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 47))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 56))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 75))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 47))
      , rejectedWith (TypeMismatch i32 unit (spanAt 1 71))
      , rejectedWith (TypeMismatch i32 unit (spanAt 1 75))
      ]

  test "an array element that decides the type of an index decides the type expected of the next element too" $
    ( signaturesAndBodiesOutcome "fn f(a: [&[i32]; 1], c: bool, u: usize) { for k in [] { let t = [(k, a[k]), (u, loop { }), (u, if c { &[1] } else { &[1, 2] })]; } }"
    , signaturesAndBodiesOutcome "fn f(a: [&[i32]; 1], c: bool, u: usize) { for k in [] { let t = [(k, a[k]), (u, loop { }), (u, if c { &[1] } else { &[true] })]; } }"
    ) `shouldBe`
      ( accepted
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 119))
      )

  test "a later joined value is checked against a first type whose open part it decides" $
    ( signaturesAndBodiesOutcome "fn f(a: [&[i32]; 1], u: usize) { for k in [] { let t = [(k, a[k]), (u, &[1])]; } }"
    , signaturesAndBodiesOutcome "fn f(a: [&[i32]; 1], c: bool, u: usize) { for k in [] { let t = [(k, a[k]), (u, if c { &[1] } else { &[1, 2] })]; } }"
    , signaturesAndBodiesOutcome "fn f(a: [&[i32]; 1], c: bool, u: usize) { for k in [] { let t = loop { if c { break (k, a[k]); } break (u, if c { &[1] } else { &[1, 2] }); }; } }"
    , signaturesAndBodiesOutcome "fn g(m: usize) { } fn f(a: [&[i32]; 1], c: bool) { for k in [] { let t = [a[k], { g(k); if c { &[1] } else { &[1, 2] } }]; } }"
    ) `shouldBe` (accepted, accepted, accepted, accepted)

  test "a later joined value that does not fit the open part it decides, or that comes before the part is decided, is rejected" $
    ( signaturesAndBodiesOutcome "fn f(a: [&[i32]; 1], c: bool, u: usize) { for k in [] { let t = [(k, a[k]), (u, if c { &[1] } else { &[true] })]; } }"
    , signaturesAndBodiesOutcome "fn f(a: [&[i32]; 1], c: bool, u: usize) { for k in [] { let t = [(a[k], k), (if c { &[1] } else { &[1, 2] }, u)]; } }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch i32 bool (spanAt 1 104))
      , rejectedWith (TypeMismatch (ref (array i32 1)) (ref (array i32 2)) (spanAt 1 99))
      )

  test "the elements of an array join when the element type expected of them is open" $
    ( bimap show (localBindingTypes "t") (signaturesAndBodiesTables "fn f(a: &[i32; 1], s: &[i32]) { for k in [] { let t = [[k; 2], [a, s]]; } }")
    , bimap show (localBindingTypes "t") (signaturesAndBodiesTables "fn f(a: &[i32; 1], s: &[i32]) { for k in [] { let t = [[k; 2], [s, a]]; } }")
    , bimap show (localBindingTypes "t") (signaturesAndBodiesTables "fn f(a: &[i32; 1], s: &[i32]) { for k in [] { let mut t = [k; 2]; t = [a, s]; } }")
    , bimap show (localBindingTypes "t") (signaturesAndBodiesTables "fn f(m: &mut i32, s: &i32) { for k in [] { let t = [[k; 2], [m, s]]; } }")
    , bimap show (localBindingTypes "t") (signaturesAndBodiesTables "const fn g(x: i32) {} fn h(x: i32) {} fn f() { for k in [] { let mut t = [k; 2]; t = [g, h]; } }")
    ) `shouldBe`
      ( Right [array (array (ref (slice i32)) 2) 2]
      , Right [array (array (ref (slice i32)) 2) 2]
      , Right [array (ref (slice i32)) 2]
      , Right [array (array (ref i32) 2) 2]
      , Right [array (fnType EffectGeneral [i32] unit) 2]
      )

  test "the elements of an array are checked against an expected element type that only has an open part" $
    signaturesAndBodiesOutcome "fn f(a: &[i32; 1], s: &[i32]) { for k in [] { let t = [[(s, k)], [(a, k)]]; let z: i32 = k; } }"
      `shouldBe` accepted

  test "elements that join to another type than the one they decide for the expected element type are rejected at the array" $
    signaturesAndBodiesOutcome "fn f(a: &[i32; 1], s: &[i32]) { for k in [] { let t = [[k; 2], [{ let z: &[i32] = k; a }, a]]; } }"
      `shouldBe` rejectedWith (TypeMismatch (array (ref (slice i32)) 2) (array (ref (array i32 1)) 2) (spanAt 1 64))

  test "a function joins the functions before it also when an earlier element decided the type of the first" $
    signaturesAndBodiesOutcome "fn f(a: [classical fn(); 1], h: fn(), u: usize) { for k in [] { let t = [(k, a[k]), (u, loop { }), (u, h)]; } }" `shouldBe` accepted

  test "a function joins the functions before it also when the join of the element before it decided the type of the first" $
    signaturesAndBodiesOutcome "fn f(a: [classical fn(); 1], h: fn(), u: usize) { for k in [] { let p = (u, loop { }); let t = [(k, a[k]), p, (u, h)]; } }" `shouldBe` accepted

  test "a value after an index whose type is still open, or that does not fit the type it decides, is rejected" $
    ( signaturesAndBodiesOutcome "fn f(a: [&[i32]; 1], c: bool, u: usize) { for k in [] { let mut t = a[k]; let z = k + u; t = if c { &[1] } else { &[1, 2] }; } }"
    , signaturesAndBodiesOutcome "fn f(a: [&[i32]; 1], c: bool, u: usize) { for k in [] { let mut t = (k, a[k]); t = (u, if c { &[1] } else { &[true] }); } }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch (ref (array i32 1)) (ref (array i32 2)) (spanAt 1 115))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 111))
      )

  test "indexing that does not fit the type that later code decides, or whose value is used before, is rejected" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, y: [i32; 3]) { let v = []; let mut w = y; let b = y[v[i]]; let e = -b; let d: [usize; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, y: [i32; 3]) { let v = []; let mut w = y; let b = y[v[i]]; let d: [u8; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, y: [i32; 3]) { let v = []; let mut w = y; let b: bool = y[v[i]]; let d: [usize; 0] = v; }"
    ) `shouldBe`
      ( rejectedWith (CannotInferType (spanAt 1 62))
      , rejectedWith (TypeMismatch usize u8 (spanAt 1 68))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 72))
      )

  test "an index that only later code makes a range selects a slice, which stays behind a reference" $
    ( signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let b: &[i32] = &y[a]; a = 0..2; }"
    , signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let b = &y[a]; a = 0..2; let c: &[i32] = b; let d = b[0]; }"
    , signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; for i in &y[a] { } a = 0..2; }"
    , signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let b = [&y[a], &y[0..1]]; a = 0..2; }"
    , signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let b = &y[a]; let c = &*b; let d = *b == y[0..2]; a = 0..2; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted, accepted)

  test "a slice that only later code finds is rejected where it is held by value" $
    ( signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let b = y[a]; a = 0..2; }"
    , signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; y[a]; a = 0..2; }"
    , signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let b = (y[a], 1); a = 0..2; }"
    , signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let b = &y[a]; let c = *b; a = 0..2; }"
    , signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let b = &y[a]; let d; d = *b; a = 0..2; }"
    ) `shouldBe`
      ( rejectedWith (UnsizedValue (slice i32) (spanAt 1 49))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 41))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 50))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 64))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 60))
      )

  test "an indexing whose index has an open type is rejected when the part it yields does not fit" $
    ( signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let b: &[i32] = &y[a]; a = 0; }"
    , signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let b: i32 = y[a]; a = 0..2; }"
    , signaturesAndBodiesOutcome "fn f(y: [i32; 3], x: i32) { let mut a = return; let b = [&y[a], &x]; a = 0..2; }"
    , signaturesAndBodiesOutcome "fn f(y: [i32; 3]) { let mut a = return; let b = &y[a]; let c = b[0]; a = 0..2; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch (slice i32) i32 (spanAt 1 58))
      , rejectedWith (TypeMismatch i32 (slice i32) (spanAt 1 54))
      , rejectedWith (TypeMismatch i32 (slice i32) (spanAt 1 59))
      , rejectedWith (CannotInferType (spanAt 1 45))
      )

  test "a compound assignment waits until later code decides the types of its place and value" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let mut w = x; w += v[i]; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let mut w = x; w += v[i]; let d: [&i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let mut w = v[i]; w += 1; let d: [i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let mut w = v[i]; w &= c; let d: [bool; 0] = v; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted)

  test "a waiting compound assignment is reported at the assignment, or where a type that nothing decides was created" $
    ( signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let mut w = v[i]; w += 1; let d: [&i32; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, c: bool, x: i32) { let v = []; let mut w = x; w += v[i]; let d: [u8; 0] = v; }"
    , signaturesAndBodiesOutcome "fn f(i: usize, x: i32) { let v = []; let mut w = x; w += v[i]; }"
    ) `shouldBe`
      ( rejectedWith (InvalidBinaryOperands "+=" (ref i32) i32 (spanAt 1 65))
      , rejectedWith (InvalidBinaryOperands "+=" i32 u8 (spanAt 1 62))
      , rejectedWith (CannotInferType (spanAt 1 30))
      )

-- Assignment targets: only a local or a parameter, or a part of one, can be assigned
assignmentTargetTests : List TestResult
assignmentTargetTests = Test.do
  test "a constant cannot be assigned" $
    signaturesAndBodiesOutcome "const N: i32 = 1; fn f() { N = 2; }"
      `shouldBe` rejectedWith (InvalidAssignmentTarget "constant" "N" (spanAt 1 28))

  test "a constant cannot be compound-assigned" $
    signaturesAndBodiesOutcome "const N: i32 = 1; fn f() { N += 2; }"
      `shouldBe` rejectedWith (InvalidAssignmentTarget "constant" "N" (spanAt 1 28))

  test "a function cannot be assigned" $
    signaturesAndBodiesOutcome "fn g() {} fn f() { g = g; }"
      `shouldBe` rejectedWith (InvalidAssignmentTarget "function" "g" (spanAt 1 20))

  test "a prelude gate cannot be assigned" $
    signaturesAndBodiesOutcome "fn f() { H = H; }"
      `shouldBe` rejectedWith (InvalidAssignmentTarget "function" "H" (spanAt 1 10))

  test "an element of a constant array cannot be assigned" $
    signaturesAndBodiesOutcome "const A: [i32; 2] = [1, 2]; fn f() { A[0] = 5; }"
      `shouldBe` rejectedWith (InvalidAssignmentTarget "constant" "A" (spanAt 1 38))

  test "a part of a constant tuple cannot be assigned" $
    signaturesAndBodiesOutcome "const P: (i32, [i32; 2]) = (1, [2, 3]); fn f() { P.1[0] = 5; }"
      `shouldBe` rejectedWith (InvalidAssignmentTarget "constant" "P" (spanAt 1 50))

  test "a write through a reference a constant holds is through a shared reference" $
    signaturesAndBodiesOutcome "const R: &[i32; 1] = &[5]; fn f() { R[0] = 1; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 37))

  test "locals, parameters and their parts can be assigned" $
    signaturesAndBodiesOutcome "fn f(mut p: i32, mut a: [i32; 2]) { let mut x = 1; x = 2; p = 3; a[0] = 4; }" `shouldBe` accepted

-- Compound assignment
recordedCoercionsAreOneBitToBool : TypeTables -> Bool
recordedCoercionsAreOneBitToBool typeTables =
  case values typeTables.coercions of
    [[BitToBool]] => True
    _ => False

compoundAssignmentTests : List TestResult
compoundAssignmentTests = Test.do
  test "every compound assignment operator applies its operator's rule" $
    signaturesAndBodiesOutcome "fn f() { let mut x = 0; x += 5; x -= 2; x *= 2; x /= 3; x %= 4; x &= 1; x |= 1; x ^= 1; x <<= 1; x >>= 1; }"
      `shouldBe` accepted

  test "compound addition fixes an unsuffixed target's type" $
    signaturesAndBodiesOutcome "fn f(xs: [i32; 3]) -> i32 { let mut total = 0; for i in 0..3 { total += xs[i]; } total }"
      `shouldBe` accepted

  test "compound assignment operands must be compatible" $
    signaturesAndBodiesOutcome "fn f(b: bool) { let mut x: i32 = 0; x += b; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+=" i32 bool (spanAt 1 37))

  test "compound shifts take any integer amount but compound addition needs one type" $
    signaturesAndBodiesOutcome "fn f(a: i32) { let mut x: u8 = 0; x <<= a; let mut y: i64 = 1; y += a; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+=" i64 i32 (spanAt 1 64))

  test "a compound assignment updates an element through a mutable slice" $
    signaturesAndBodiesOutcome "fn f(xs: &mut [i32]) { xs[0] += 1; }" `shouldBe` accepted

  test "a compound assignment through a shared slice is rejected" $
    signaturesAndBodiesOutcome "fn f(xs: &[i32]) { xs[0] += 1; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 20))

  test "a compound assignment result must fit its place, which is not read through" $
    signaturesAndBodiesOutcome "fn f(a: &i32) { let mut r = a; r += 1; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+=" (ref i32) i32 (spanAt 1 32))

  test "a compound assignment reports a place it would read through as written" $
    signaturesAndBodiesOutcome "fn f(a: &i32) { let mut r = a; r += 1u8; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+=" (ref i32) u8 (spanAt 1 32))

  test "a deferred compound assignment check reports the compound operator" $
    signaturesAndBodiesOutcome "fn f() { let mut x = 0; x += 1; let b: bit = x; }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+=" bit bit (spanAt 1 25))

  -- The u8 is the type of the target; no expression has it, since the literal is an i32.
  test "an assignment target's type is recorded" $
    bimap show (\typeTables => length (filter (== u8) (values typeTables.expressionTypes)))
      (signaturesAndBodiesTables "fn f(mut t: (u8, i32)) { t.0 <<= 1i32; }")
      `shouldBe` Right 1

  -- The bit condition in the index records a BitToBool coercion each time it is
  -- typed, so a single coercion shows that the index, side effect included, is
  -- typed once.
  test "a compound assignment types an index with a side effect once" $
    bimap show recordedCoercionsAreOneBitToBool (signaturesAndBodiesTables "fn f(xs: &mut [i32], b: bit) { let mut i = 0; xs[{ if b { i += 1; } i }] += 1; }")
      `shouldBe` Right True

-- Casts
castTests : List TestResult
castTests = Test.do
  test "integers cast to integers, floats and angles" $
    signaturesAndBodiesOutcome "fn f() { let a = 34 as i8; let b = 34 as u128; let c = 34 as f32; let d = 34 as angle32; let e = 34 as usize; }"
      `shouldBe` accepted

  test "an unsuffixed negative literal does not cast to usize" $
    signaturesAndBodiesOutcome "fn f() { let x = (-5) as usize; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "-" usize (spanAt 1 18))

  test "an unsuffixed negative literal does not cast to a narrower unsigned type" $
    signaturesAndBodiesOutcome "fn f() { let x = -1 as u8; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "-" u8 (spanAt 1 18))

  test "an unsuffixed literal must fit the integer type it is cast to" $
    signaturesAndBodiesOutcome "fn f() { let x = 300 as u8; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 300 u8 (spanAt 1 18))

  test "an unsuffixed literal may use the whole range of the integer type it is cast to" $
    signaturesAndBodiesOutcome "fn f() { let a = 18446744073709551615 as usize; let b = -9223372036854775808 as i64; }"
      `shouldBe` accepted

  test "an unsuffixed literal under a logical not takes the integer type it is cast to" $
    signaturesAndBodiesOutcome "fn f() { let x = !300 as u8; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 300 u8 (spanAt 1 19))

  test "an unsuffixed literal at the end of a block takes the integer type the block is cast to" $
    signaturesAndBodiesOutcome "fn f() { let x = { let y = 2; -1 } as usize; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "-" usize (spanAt 1 31))

  test "an unsuffixed float literal must fit the f32 it is cast to" $
    signaturesAndBodiesOutcome "fn f() { let x = 1e39 as f32; }"
      `shouldBe` rejectedWith (FloatLiteralOutOfRange "1e39" f32 (spanAt 1 18))

  test "an unsuffixed float literal under a minus or at the end of a block takes the f32 it is cast to" $
    (signaturesAndBodiesOutcome "fn f() { let x = -1e39 as f32; }", signaturesAndBodiesOutcome "fn f() { let x = { let y = 2; 1e39 } as f32; }")
      `shouldBe` (rejectedWith (FloatLiteralOutOfRange "1e39" f32 (spanAt 1 19)), rejectedWith (FloatLiteralOutOfRange "1e39" f32 (spanAt 1 31)))

  test "a float with a type of its own casts to f32 whatever its size" $
    signaturesAndBodiesOutcome "fn f(b: bool) { let u = 1e39f64 as f32; let v = (1e39 + 0.0) as f32; let w = 1e39 as f64 as f32; let x = (if b { 1e39 } else { 2.0 }) as f32; let y = 1e39; let z = y as f32; }"
      `shouldBe` accepted

  test "an unsuffixed float literal cast to an integer or an angle is an f64" $
    signaturesAndBodiesOutcome "fn f() { let x = 1e39 as i32; let a = 1e39 as angle32; }" `shouldBe` accepted

  test "a negative value with a type of its own casts to usize" $
    signaturesAndBodiesOutcome "fn f(b: bool, n: i32) { let v = n as usize; let w = -1i32 as usize; let x = (-1 + 0) as usize; let y = (if b { -1 } else { 2 }) as usize; let z = -1; let t = z as usize; }"
      `shouldBe` accepted

  test "floats cast to integers and angles" $
    signaturesAndBodiesOutcome "fn f() { let a = 34.5 as i32; let b = 1.5 as angle64; let c = 2.5 as f32; }"
      `shouldBe` accepted

  test "bool and bit cast to integers" $
    signaturesAndBodiesOutcome "fn f(b: bit, c: bool) { let x = b as i32; let y = c as u8; }" `shouldBe` accepted

  test "an integer does not cast to bool" $
    signaturesAndBodiesOutcome "fn f(x: i32) { let b = x as bool; }"
      `shouldBe` rejectedWith (InvalidCast i32 bool (spanAt 1 24))

  test "an integer does not cast to bit" $
    signaturesAndBodiesOutcome "fn f(x: i32) { let b = x as bit; }"
      `shouldBe` rejectedWith (InvalidCast i32 bit (spanAt 1 24))

  test "an angle does not cast to a float" $
    signaturesAndBodiesOutcome "fn f(a: angle64) { let x = a as f64; }"
      `shouldBe` rejectedWith (InvalidCast angle64 f64 (spanAt 1 28))

  test "a qubit reference does not cast to an integer" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let x = q as i32; }"
      `shouldBe` rejectedWith (InvalidCast qbitRef i32 (spanAt 1 26))

  test "unit does not cast to an integer" $
    signaturesAndBodiesOutcome "fn f() { let x = () as i32; }"
      `shouldBe` rejectedWith (InvalidCast unit i32 (spanAt 1 18))

  test "bool does not cast to a float" $
    signaturesAndBodiesOutcome "fn f(b: bool) { let x = b as f64; }"
      `shouldBe` rejectedWith (InvalidCast bool f64 (spanAt 1 25))

  test "a type mismatch after an invalid cast is reported first" $
    signaturesAndBodiesOutcome "fn f(b: bool) { let x = b as f64; let c: i32 = true; }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 48))

  test "every classical primitive casts to itself" $
    signaturesAndBodiesOutcome "fn f(b: bool, c: bit, a: angle32, d: angle64, p: param) { let v = b as bool; let w = c as bit; let x = a as angle32; let y = d as angle64; let z = p as param; }"
      `shouldBe` accepted

  test "a qubit casts to itself" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> qbit { q as qbit }" `shouldBe` accepted

  test "a param casts only to itself" $
    signaturesAndBodiesOutcome "fn f(p: param) { let x = p as f64; }"
      `shouldBe` rejectedWith (InvalidCast param f64 (spanAt 1 26))

  test "a cast from an unsuffixed integer is checked once its type is known" $
    signaturesAndBodiesOutcome "fn f() { let x = 1; let f = x as f64; let b: bit = x; }"
      `shouldBe` rejectedWith (InvalidCast bit f64 (spanAt 1 29))

  test "an unsuffixed integer that becomes a bit casts to bit" $
    signaturesAndBodiesOutcome "fn f() { let x = 1; let y = x as bit; let z: bit = x; }" `shouldBe` accepted

  test "an unsuffixed integer that defaults to i32 does not cast to bit" $
    signaturesAndBodiesOutcome "fn f() { let x = 1; let y = x as bit; }"
      `shouldBe` rejectedWith (InvalidCast i32 bit (spanAt 1 29))

  test "a cast from an unsuffixed float is checked once its type is known" $
    signaturesAndBodiesOutcome "fn f() { let x = 1.5; let y = x as f32; let a: angle64 = x; }"
      `shouldBe` rejectedWith (InvalidCast angle64 f32 (spanAt 1 31))

  test "an unsuffixed integer does not cast to bool whatever its type" $
    signaturesAndBodiesOutcome "fn f() { let x = 1; let b = x as bool; }"
      `shouldBe` rejectedWith (InvalidCast i32 bool (spanAt 1 29))

  test "a non-primitive type does not cast even to itself" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 2]) { let b = a as [i32; 2]; }"
      `shouldBe` rejectedWith (InvalidCast (array i32 2) (array i32 2) (spanAt 1 29))

  test "a diverging value casts to a classical primitive type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x = (return 1) as i32; let b = (return 2) as bool; }"
      `shouldBe` accepted

  test "a diverging value casts to a qubit" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> qbit { (return q) as qbit }" `shouldBe` accepted

  test "a cast of a local that holds a diverging value waits for the local's type" $
    ( signaturesAndBodiesOutcome "fn f() { let a = return; let b = a as i32; }"
    , signaturesAndBodiesOutcome "fn f() { let a = return; let b = a as i32; let c: u8 = a; }"
    , signaturesAndBodiesOutcome "fn f() { let a = return; let b = a as bool; let c: u8 = a; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , rejectedWith (InvalidCast u8 bool (spanAt 1 34))
      )

  test "a diverging value does not cast to a non-primitive type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let t = (return 1) as [i32; 2]; }"
      `shouldBe` rejectedWith (InvalidCast never (array i32 2) (spanAt 1 25))

  test "an affine qualifier in a cast target is unsupported in stage 1" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let r = q as affine qbit; }"
      `shouldBe` rejectedWith (UnsupportedFeature "affine" (spanAt 1 30))

  test "a cast from a reference to a type that nothing decides is reported where the type was created" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let a = []; let r = &a[i]; let y = r as i32; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 22))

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

-- Slices (spec §9)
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

-- References
referenceTests : List TestResult
referenceTests = Test.do
  test "shared and mutable references to classical values" $
    signaturesAndBodiesOutcome "fn f() { let x = 10; let r: &i32 = &x; let mut y = 10; let s: &mut i32 = &mut y; }"
      `shouldBe` accepted

  test "a mutable reference to a qubit is rejected" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> qbit { let r = &mut q; q }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 33))

  test "a mutable reference to an aggregate holding a qubit is rejected" $
    signaturesAndBodiesOutcome "fn f(p: (i32, qbit)) -> (i32, qbit) { let r = &mut p; p }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 47))

  -- Qbit references are mutable by default, and a reference to a qbit reference is a qbit
  -- reference, so `&mut` is rejected on qubits behind references too.
  test "a mutable borrow of a qbit reference is rejected" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let r = &mut q; }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 26))

  test "a mutable borrow of an array of qbit references is rejected" $
    signaturesAndBodiesOutcome "fn f(a: [&qbit; 2]) { let r = &mut a; }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 31))

  test "a mutable borrow of a tuple holding a qbit reference is rejected" $
    signaturesAndBodiesOutcome "fn f(p: (i32, &qbit)) { let r = &mut p; }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 33))

  test "a mutable borrow of a classical component beside a qbit reference is accepted" $
    signaturesAndBodiesOutcome "fn f(p: (i32, &qbit)) { let r = &mut p.0; }" `shouldBe` accepted

  test "a mutable borrow of a reference to a qbit reference is rejected" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let r = &q; let m = &mut r; }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 38))

  test "a mutable borrow of a reference to a classical reference is accepted" $
    signaturesAndBodiesOutcome "fn f(x: i32) { let r = &x; let s = &r; let m = &mut s; }" `shouldBe` accepted

  test "a mutable borrow of a qbit reference to a qubit returned by a call is rejected" $
    signaturesAndBodiesOutcome "fn g(q: qbit) -> qbit { q } fn f(p: qbit) -> qbit { let q = g(p); let r = &q; let m = &mut r; q }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 87))

  test "a mutable borrow of a qbit reference to a qubit in a tuple field is rejected" $
    signaturesAndBodiesOutcome "fn f(p: (qbit, i32)) -> (qbit, i32) { let t = p; let r = &t.0; let m = &mut r; t }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 72))

  test "a mutable borrow is rejected when an inferred element type becomes a qbit reference" $
    signaturesAndBodiesOutcome "fn f() { let mut e = []; let r = &mut e; let b: [&qbit; 0] = e; }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 34))

  test "a borrow of a linear qubit has the unqualified type &qbit" $
    bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(q: qbit) -> qbit { let r = &q; q }")
      `shouldBe` Right [qbitRef]

  test "a borrow drops a qualifier that inference adds to its referent after the borrow" $
    bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f() { let e = []; let r = &e; let b: [qbit; 0] = e; }")
      `shouldBe` Right [ref (array bareQbit 0)]

  test "a qualifier that inference adds behind a reference does not keep the reference from fitting an unqualified type" $
    ( signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e; let b: [qbit; 0] = e; let rr = &r; let s: & &[qbit; 0] = rr; }"
    , signaturesAndBodiesOutcome "fn f(q: &[qbit; 0]) { let e = []; let mut r = &e; let b: [qbit; 0] = e; r = q; }"
    ) `shouldBe` (accepted, accepted)

  test "a reference annotation leaves the qubits in the borrowed value's tuples, arrays and slices linear" $
    ( bimap show (localBindingTypes "e") (signaturesAndBodiesTables "fn f() { let e = []; let r: &[(qbit, i32); 0] = &e; let b: [(qbit, i32); 0] = e; }")
    , bimap show (localBindingTypes "e") (signaturesAndBodiesTables "fn f() { let e = []; let r: &[[qbit; 2]; 0] = &e; let b: [[qbit; 2]; 0] = e; }")
    , signaturesAndBodiesOutcome "fn f(y: [qbit; 3]) { let mut a = return; let r: &[qbit] = &y[a]; a = 0..2; }"
    ) `shouldBe`
      ( Right [array (tuple [linearQbit, i32]) 0]
      , Right [array (array linearQbit 2) 0]
      , accepted
      )

  -- In the next four tests, moving the qubit out through the reference is MoveOutOfBorrow in pass C.
  test "a component of an element that a for takes from a borrowed array or slice is a linear qubit" $
    ( signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e; let b: [(qbit, i32); 0] = e; for p in r { let u: qbit = p.0; } }"
    , signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e[..]; let b: [(qbit, i32); 0] = e; for p in r { let u: qbit = p.0; } }"
    ) `shouldBe`
      (accepted, accepted)

  test "an index through a reference gives a linear qubit, wherever inference decides the type of the qubits" $
    ( signaturesAndBodiesOutcome "fn f(q: [qbit; 3]) { let x; let r = &x; x = q; let u: qbit = r[0]; }"
    , signaturesAndBodiesOutcome "fn f(q: [qbit; 3]) { let x; let r = &x; let s = &r; x = q; let u: qbit = s[0]; }"
    , signaturesAndBodiesOutcome "fn f(q: [(qbit, i32); 3]) { let x; let r = &x; x = q; let u: qbit = r[0].0; }"
    , signaturesAndBodiesOutcome "fn f(q: [qbit; 3]) { let x; let r = &x; x = q; let u: qbit = r[..][0]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let e = []; let r = &e[..]; let b: [qbit; 0] = e; let u: qbit = r[i]; }"
    , signaturesAndBodiesOutcome "fn f() { let r = &[[]]; let x = r[0]; let s: &[[qbit; 0]; 1] = r; let y = [x, r[0]]; }"
    , signaturesAndBodiesOutcome "fn f() { let r = &[[]]; let s: &[[qbit; 0]; 1] = r; let x = r[0]; let y = [x, r[0]]; }"
    , bimap show (localBindingTypes "u") (signaturesAndBodiesTables "fn f(r: &[qbit; 3]) { let u = r[0]; }")
    ) `shouldBe`
      (accepted, accepted, accepted, accepted, accepted, accepted, accepted, Right [linearQbit])

  test "an index through a reference that waits for the index's type gives a linear qubit too" $
    signaturesAndBodiesOutcome "fn f(q: [qbit; 3]) { let x; let r = &x; x = q; let mut a = return; let u: qbit = r[a]; a = 0; }"
      `shouldBe` accepted

  test "a tuple index through a reference gives a linear qubit, wherever inference decides the type of the qubit" $
    ( signaturesAndBodiesOutcome "fn f(t: (qbit, i32)) { let x; let r = &x; x = t; let u: qbit = r.0; }"
    , signaturesAndBodiesOutcome "fn f(t: (qbit, i32)) { let x; let r = &x; let s = &r; x = t; let u: qbit = s.0; }"
    , signaturesAndBodiesOutcome "fn f(t: ([qbit; 2], i32)) { let x; let r = &x; x = t; let u: qbit = r.0[1]; }"
    , signaturesAndBodiesOutcome "fn f() { let r = &([], 1); let x = r.0; let s: &([qbit; 0], i32) = r; let y = [x, r.0]; }"
    , signaturesAndBodiesOutcome "fn f() { let r = &([], 1); let s: &([qbit; 0], i32) = r; let x = r.0; let y = [x, r.0]; }"
    , bimap show (localBindingTypes "u") (signaturesAndBodiesTables "fn f(r: &(qbit, i32)) { let u = r.0; }")
    ) `shouldBe`
      (accepted, accepted, accepted, accepted, accepted, Right [linearQbit])

  test "a qubit reached through a reference can be borrowed, and a classical component read, when inference makes the qubit linear after the borrow" $
    ( signaturesAndBodiesOutcome "fn f(q: [qbit; 3]) { let x; let r = &x; x = q; let u: &qbit = &r[0]; let v: &[qbit] = &r[1..]; }"
    , signaturesAndBodiesOutcome "fn f(t: (qbit, i32)) { let x; let r = &x; x = t; let u: &qbit = &r.0; let n: i32 = r.1; }"
    ) `shouldBe` (accepted, accepted)

  test "an index or a tuple index of a borrowed array or tuple itself still gives a linear qubit" $
    ( signaturesAndBodiesOutcome "fn f(q: [qbit; 3]) { let x; let r = &x; x = q; let u: qbit = x[0]; }"
    , signaturesAndBodiesOutcome "fn f(t: (qbit, i32)) { let x; let r = &x; x = t; let u: qbit = x.0; }"
    ) `shouldBe` (accepted, accepted)

  test "a reference annotation that types the borrowed array's qubits leaves them linear" $
    signaturesAndBodiesOutcome "fn f() -> [qbit; 0] { let a = []; let r: &[qbit; 0] = &a; a }" `shouldBe` accepted

  test "qubits typed only by a reference annotation default to linear in the borrowed array" $
    bimap show (localBindingTypes "a") (signaturesAndBodiesTables "fn f() { let a = []; let r: &[qbit; 0] = &a; }")
      `shouldBe` Right [array linearQbit 0]

  test "an unqualified reference annotation matches a borrow whose array's qubits became linear" $
    signaturesAndBodiesOutcome "fn f() { let a = []; let r = &a; let b: [qbit; 0] = a; let s: &[qbit; 0] = r; }" `shouldBe` accepted

  test "a type mismatch shows a referenced type without qualifiers" $
    signaturesAndBodiesOutcome "fn f() { let a = []; let r = &a; let b: [qbit; 0] = a; let s: &[i32; 0] = r; }"
      `shouldBe` rejectedWith (TypeMismatch (ref (array i32 0)) (ref (array bareQbit 0)) (spanAt 1 75))

  test "a borrow of a range drops the qualifier of its qubit endpoint" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let a = q..; let r: &i32 = &a; }"
      `shouldBe` rejectedWith (TypeMismatch (ref i32) (ref (range FromRange bareQbit)) (spanAt 1 44))

  test "a mutable borrow is rejected when an inferred element type becomes a qubit" $
    signaturesAndBodiesOutcome "fn f() { let mut e = []; let r = &mut e; let b: [qbit; 0] = e; }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 34))

  test "a mutable borrow is accepted when an inferred element type becomes classical" $
    signaturesAndBodiesOutcome "fn f() { let mut e = []; let r = &mut e; let b: [i32; 0] = e; }" `shouldBe` accepted

  test "a write reached through a tuple component of a shared reference is rejected" $
    signaturesAndBodiesOutcome "fn f(p: &([i32; 2], i32)) { p.0[1] = 5; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 29))

  test "a write through a dereferenced shared reference is rejected" $
    signaturesAndBodiesOutcome "fn f(r: & &mut [i32]) { (*r)[0] = 1; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 25))

  -- A reference to qbit references is a qbit reference: only quantum operations go
  -- through it, so its slots cannot be replaced.
  test "a slot of a shared slice of qubit references cannot be replaced" $
    signaturesAndBodiesOutcome "fn f(a: &[&qbit], q: &qbit) { a[0] = q; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 31))

  test "a classical component behind a qbit reference cannot be assigned" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, i32)) { p.1 = 5; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 25))

  test "a classical component behind a qbit reference cannot be compound-assigned" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, i32)) { p.1 += 1; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 25))

  test "a classical component behind a qbit reference cannot be mutably borrowed" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, i32)) { let m = &mut p.1; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 33))

  test "a component of an element behind a qbit reference cannot be assigned" $
    signaturesAndBodiesOutcome "fn f(ps: &[(qbit, i32)]) { ps[0].1 = 5; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 28))

  test "a qubit component behind a qbit reference cannot be replaced" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, i32), q: qbit) { p.0 = q; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 34))

  test "a qubit element behind a qbit reference cannot be replaced" $
    signaturesAndBodiesOutcome "fn f(qs: &[qbit], q: qbit) { qs[0] = q; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 30))

  test "a classical component behind a qbit reference can be read" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, i32)) -> i32 { let n = p.1; n }" `shouldBe` accepted

  test "a classical component behind a reference to a qbit reference cannot be assigned" $
    signaturesAndBodiesOutcome "fn f(p: &(&qbit, i32)) { p.1 = 5; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 26))

  test "a classical component behind a reference to a qbit reference cannot be mutably borrowed" $
    signaturesAndBodiesOutcome "fn f(p: &(&qbit, i32)) { let m = &mut p.1; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 34))

  test "a classical component behind a reference to a qbit reference can be read" $
    signaturesAndBodiesOutcome "fn f(p: &(&qbit, i32)) -> i32 { p.1 }" `shouldBe` accepted

  test "a write through a reference to a qbit reference is a write through a qbit reference" $
    signaturesAndBodiesOutcome "fn f(rr: & &(qbit, i32)) { rr.1 = 5; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 28))

  -- A shared reference that reaches a qubit is a qbit reference, so a shared reference on
  -- the path can only be one behind the qbit reference.
  test "a write through both a shared and a qbit reference is a write through a qbit reference" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, &i32)) { *p.1 = 5; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 26))

  test "a write is through a qbit reference when an inferred referent type later holds a qubit" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let mut x; let e = (x, 1); let r = &e; r.1 = 2; x = q; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 56))

  test "a write is through a qbit reference when an inferred referent type later holds a qbit reference" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let mut x; let e = (x, 1); let r = &e; r.1 = 2; x = q; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 57))

  test "a mutable borrow is through a qbit reference when an inferred referent type later holds a qubit" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let mut x; let e = (x, 1); let r = &e; let m = &mut r.1; x = q; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 64))

  test "a component behind a shared reference cannot be borrowed mutably" $
    signaturesAndBodiesOutcome "fn f(r: &(i32, i32)) { let m = &mut r.0; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 32))

  test "an element of a shared slice cannot be borrowed mutably" $
    signaturesAndBodiesOutcome "fn f(s: &[i32]) { let m = &mut s[0]; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 27))

  test "a place behind a mutable reference reached through a shared one cannot be borrowed mutably" $
    signaturesAndBodiesOutcome "fn f(rr: & &mut i32) { let m = &mut **rr; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 32))

  test "a type mismatch after a write, a mutable borrow or a reborrow through a shared reference is reported first" $
    ( signaturesAndBodiesOutcome "fn f(r: &(i32, i32)) { r.0 = 5; let c: i32 = true; }"
    , signaturesAndBodiesOutcome "fn f(r: &(i32, i32)) { let m = &mut r.0; let c: i32 = true; }"
    , signaturesAndBodiesOutcome "fn inc(r: &mut i32) {} fn f(rs: &[&mut i32]) { inc(rs[0]); let c: i32 = true; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch i32 bool (spanAt 1 46))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 55))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 73))
      )

  test "a type mismatch after a coercion to a mutable reference that passes a shared one is reported first" $
    ( signaturesAndBodiesOutcome "fn f(x: &mut &i32) { let r: &mut i32 = x; let c: i32 = true; }"
    , signaturesAndBodiesOutcome "fn inc(r: &mut i32) {} fn f(x: &mut &i32) { inc(x); let c: i32 = true; }"
    , signaturesAndBodiesOutcome "fn f(x: &mut &i32, m: &mut i32) { let a: [&mut i32; 2] = [m, x]; let c: i32 = true; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch i32 bool (spanAt 1 56))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 66))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 79))
      )

  test "a write through a shared reference before a coercion to a mutable reference that passes a shared one is reported first" $
    signaturesAndBodiesOutcome "fn f(s: &i32, x: &mut &i32) { *s = 1; let r: &mut i32 = x; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 31))

  test "an invalid cast or a repeated element that cannot be copied is reported before a write or a mutable borrow through a shared reference" $
    ( signaturesAndBodiesOutcome "fn f(r: &(f64, i32), b: bool) { r.0 = b as f64; }"
    , signaturesAndBodiesOutcome "fn f(r: &([&mut i32; 2], i32), m: &mut i32) { r.0 = [m; 2]; }"
    , signaturesAndBodiesOutcome "fn f(r: &i32, b: bool) { *r = 1; let x = b as f64; }"
    , signaturesAndBodiesOutcome "fn f(r: &(f64, i32), b: bool) { let m = &mut r.1; let x = b as f64; }"
    ) `shouldBe`
      ( rejectedWith (InvalidCast bool f64 (spanAt 1 39))
      , rejectedWith (RepeatedElementNotCopyable (refMut i32) (spanAt 1 54))
      , rejectedWith (InvalidCast bool f64 (spanAt 1 42))
      , rejectedWith (InvalidCast bool f64 (spanAt 1 59))
      )

  test "places reached through mutable references can be borrowed mutably" $
    signaturesAndBodiesOutcome "fn f(r: &mut (i32, i32), rr: &mut &mut i32) { let m = &mut r.0; let n = &mut **rr; }" `shouldBe` accepted

  test "a mutable borrow through a shared reference is reported once an inferred referent type becomes classical" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let e = []; let r = &e; let m = &mut r[i]; let b: [i32; 0] = e; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 50))

  test "a mutable reference is accepted where a shared one is expected" $
    signaturesAndBodiesOutcome "classical fn read(x: &i32) -> i32 { x + 0 } fn f() -> i32 { let mut v = 5; let r = &mut v; read(r) }"
      `shouldBe` accepted

  test "a shared reference is not accepted where a mutable one is expected" $
    signaturesAndBodiesOutcome "classical fn bump(x: &mut [i32]) { x[0] = 1; } fn f() { let a = [1, 2]; bump(&a); }"
      `shouldBe` rejectedWith (TypeMismatch (refMut (slice i32)) (ref (array i32 2)) (spanAt 1 78))

  test "of two writes, mutable borrows or reborrows through shared references, the one that is written first is reported" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, r: &i32, rs: &[&mut i32], m: &mut i32) { let a: &mut i32 = loop { if c { break rs[0]; } let z = &mut *r; break m; }; }"
      , "fn f(c: bool, r: &i32, rs: &[&mut i32], m: &mut i32, n: &mut i32) { let a = [n, loop { if c { break rs[0]; } let z = &mut *r; break m; }]; }"
      , "fn f(r: &i32, rs: &[&mut i32], m: &mut i32, n: &mut i32) { let a = [n, rs[0], { let z = &mut *r; m }]; }"
      , "fn f(r: &i32, t: &[i32; 2]) { t[{ let z = &mut *r; 0 }] = 1; }"
      , "fn f(r: &i32, t: &(i32, i32)) { t.0 = { let z = &mut *r; 1 }; }"
      , "fn f(r: &i32, t: &(i32, i32)) {\n  let z = &mut *r;\nt.0 = 1; }"
      ] `shouldBe`
      [ rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 94))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 101))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 72))
      , rejectedWith (AssignmentThroughSharedReference (spanAt 1 31))
      , rejectedWith (AssignmentThroughSharedReference (spanAt 1 33))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 2 11))
      ]

  -- As in Rust, a place checked against an expected `&mut T` at a coercion site is
  -- implicitly reborrowed, `rs[0]` as `&mut *rs[0]`, so the explicit borrow's rule applies
  -- to it at every such site: moving a write into a helper cannot change the outcome.
  test "a mutable reference argument reached through a shared slice cannot be reborrowed" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) { *r += 1; } fn f(rs: &[&mut i32]) { inc(rs[0]); }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 62))

  test "a mutable reference argument of a function value reached through a shared slice cannot be reborrowed" $
    signaturesAndBodiesOutcome "fn f(g: fn(r: &mut i32), rs: &[&mut i32]) { g(rs[0]); }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 47))

  test "an annotated let cannot reborrow a mutable reference reached through a shared slice" $
    signaturesAndBodiesOutcome "fn f(rs: &[&mut i32]) { let r: &mut i32 = rs[0]; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 43))

  test "an assignment cannot reborrow a mutable reference reached through a shared slice" $
    signaturesAndBodiesOutcome "fn f(rs: &[&mut i32], m: &mut i32) { let mut n = m; n = rs[0]; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 57))

  test "a returned value cannot reborrow a mutable reference reached through a shared reference" $
    signaturesAndBodiesOutcome "fn f(m: &mut i32) -> &mut i32 { let ms = [m]; let s = &ms; s[0] }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 60))

  test "a tuple field at a call cannot reborrow a mutable reference reached through a shared slice" $
    signaturesAndBodiesOutcome "fn g(p: (&mut i32, i32)) {} fn f(rs: &[&mut i32]) { g((rs[0], 2)); }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 56))

  test "an array element at an annotated let cannot reborrow a mutable reference reached through a shared slice" $
    signaturesAndBodiesOutcome "fn f(rs: &[&mut i32]) { let a: [&mut i32; 1] = [rs[0]]; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 49))

  test "an if branch at an annotated let cannot reborrow a mutable reference reached through a shared slice" $
    signaturesAndBodiesOutcome "fn f(c: bool, rs: &[&mut i32], m: &mut i32) { let r: &mut i32 = if c { rs[0] } else { m }; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 72))

  -- As in Rust, each branch moves its value out, and a move out of a place behind a reference is reported by pass C.
  test "a mutable reference reached through a shared slice is not reborrowed by an if that joins its branches" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut i32, rs: &[&mut i32]) { let r = if c { m } else { rs[0] }; }"
      , "fn f(c: bool, m: &mut i32, rs: &[&mut i32]) { let r = if c { rs[0] } else { m }; }"
      , "fn f(c: bool, m: &mut i32, rs: &[&mut i32]) { let r = if c { m } else if c { m } else { rs[0] }; }"
      ] `shouldBe` replicate 3 accepted

  test "a block tail at an annotated let cannot reborrow a mutable reference reached through a shared slice" $
    signaturesAndBodiesOutcome "fn f(rs: &[&mut i32]) { let r: &mut i32 = { rs[0] }; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 45))

  test "a break value at an annotated let cannot reborrow a mutable reference reached through a shared slice" $
    signaturesAndBodiesOutcome "fn f(rs: &[&mut i32]) { let r: &mut i32 = loop { break rs[0]; }; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 56))

  test "a mutable reference argument in a tuple behind a shared reference cannot be reborrowed" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) { *r += 1; } fn f(t: &(&mut i32, i32)) { inc(t.0); }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 66))

  test "a dereferenced mutable reference argument behind a shared reference cannot be reborrowed" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) { *r += 1; } fn f(rr: & &mut i32) { inc(*rr); }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 61))

  test "a mutable array reference argument reached through a shared slice cannot be reborrowed as a mutable slice" $
    signaturesAndBodiesOutcome "fn set(xs: &mut [i32]) { xs[0] = 1; } fn f(rs: &[&mut [i32; 2]]) { set(rs[0]); }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 72))

  test "a mutable reference argument behind a qbit reference cannot be reborrowed" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) { *r += 1; } fn f(p: &(qbit, &mut i32)) { inc(p.1); }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 67))

  test "a mutable reference argument behind a reference to a qbit reference cannot be reborrowed" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) { *r += 1; } fn f(p: &(&qbit, &mut i32)) { inc(p.1); }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 68))

  test "a reborrow through a shared reference is reported once an inferred referent type becomes classical" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) {} fn f(m: &mut i32) { let mut x; let e = (m, x); let r = &e; inc(r.0); x = 1; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 87))

  test "a reborrow is through a qbit reference when an inferred referent type later holds a qubit" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) {} fn f(m: &mut i32, q: qbit) { let mut x; let e = (m, x); let r = &e; inc(r.0); x = q; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 96))

  test "a mutable reference parameter can be reborrowed for each call" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) { *r += 1; } fn f(r: &mut i32) { inc(r); inc(r); }" `shouldBe` accepted

  test "a mutable reference reached through mutable references can be reborrowed" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) { *r += 1; } fn f(rs: &mut [&mut i32], rr: &mut &mut i32) { inc(rs[0]); inc(*rr); }" `shouldBe` accepted

  test "of two array elements that cannot be reborrowed mutably, the first is reported" $
    signaturesAndBodiesOutcome "fn f(m: &mut i32, rs: &[&mut i32]) { let a = [m, rs[0], rs[1]]; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 50))

  test "a later break value cannot reach the type of the earlier ones mutably through a shared reference inside it" $
    signaturesAndBodiesOutcome "fn f(c: bool, m: &mut i32, x: &mut &i32) { let a = loop { if c { break m; } break x; }; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 83))

  test "a tuple field at a call can reborrow a mutable reference reached through a mutable slice" $
    signaturesAndBodiesOutcome "fn g(p: (&mut i32, i32)) {} fn f(rs: &mut [&mut i32]) { g((rs[0], 2)); }" `shouldBe` accepted

  test "a returned value can reborrow a mutable reference reached through a mutable reference" $
    signaturesAndBodiesOutcome "fn f(m: &mut i32) -> &mut i32 { let mut ms = [m]; let s = &mut ms; s[0] }" `shouldBe` accepted

  test "a mutable reference reached through a shared slice can be passed where a shared reference is expected" $
    signaturesAndBodiesOutcome "fn read(r: &i32) -> i32 { *r } fn f(rs: &[&mut i32]) -> i32 { read(rs[0]) }" `shouldBe` accepted

  -- A reference to qbit references is a qbit reference, so it is exclusive and the qbit
  -- references it reaches can be reborrowed.
  test "a qbit reference argument reached through a reference to qbit references can be reborrowed" $
    signaturesAndBodiesOutcome "fn h(q: &qbit) {} fn f(rs: &[&qbit]) { h(rs[0]); }" `shouldBe` accepted

  test "an annotated let can reborrow a qbit reference reached through a reference to qbit references" $
    signaturesAndBodiesOutcome "fn f(rs: &[&qbit]) { let r: &qbit = rs[0]; }" `shouldBe` accepted

-- Dereference
dereferenceTests : List TestResult
dereferenceTests = Test.do
  test "a dereference of a shared or mutable reference reads its referent" $
    signaturesAndBodiesOutcome "fn f(r: &i32, m: &mut i32) -> i32 { let x: i32 = *r; let y: i32 = *m; x + y }" `shouldBe` accepted

  test "a dereferenced mutable reference can be assigned" $
    signaturesAndBodiesOutcome "fn f(r: &mut i32) { *r = 5; }" `shouldBe` accepted

  test "a dereferenced mutable reference can be compound-assigned" $
    signaturesAndBodiesOutcome "fn f(r: &mut i32) { *r += 1; }" `shouldBe` accepted

  test "a dereferenced shared reference cannot be assigned" $
    signaturesAndBodiesOutcome "fn f(r: &i32) { *r = 5; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 17))

  test "a dereferenced shared reference cannot be compound-assigned" $
    signaturesAndBodiesOutcome "fn f(r: &i32) { *r += 1; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 17))

  test "a double dereference reads through two references" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x = 5; let r = &x; let rr = &r; **rr }" `shouldBe` accepted

  test "a borrow of a dereference reborrows the referent" $
    signaturesAndBodiesOutcome "fn f(r: &i32, m: &mut i32) { let s: &i32 = &*r; let t: &mut i32 = &mut *m; }" `shouldBe` accepted

  test "a dereferenced shared reference cannot be reborrowed mutably" $
    signaturesAndBodiesOutcome "fn f(r: &i32) { let m = &mut *r; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 25))

  test "a dereferenced slice reference can be indexed and sliced" $
    signaturesAndBodiesOutcome "fn f(s: &[i32]) -> i32 { let t: &[i32] = &(*s)[1..]; (*s)[0] + t[0] }" `shouldBe` accepted

  test "a dereferenced slice reference cannot be used by value" $
    signaturesAndBodiesOutcome "fn f(s: &[i32]) { let t = *s; }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 27))

  test "a value that is not a reference cannot be dereferenced" $
    signaturesAndBodiesOutcome "fn f(x: i32) { let y = *x; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "*" i32 (spanAt 1 24))

  test "an unsuffixed integer literal cannot be dereferenced" $
    signaturesAndBodiesOutcome "fn f() { let y = *5; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "*" i32 (spanAt 1 18))

  test "a dereference of a value whose type nothing fixes is reported where it was created" $
    signaturesAndBodiesOutcome "fn f() { let x; let y = *x; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 14))

  test "a qbit reference cannot be dereferenced" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let x = *q; }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 26))

  test "a dereferenced qbit reference cannot be a gate argument" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { H(*q); }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 20))

  test "a dereferenced qbit reference cannot be assigned" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { *q = qalloc(); }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 18))

  test "a reference to an aggregate holding a qubit cannot be dereferenced" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, i32)) { let n = *p; }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 33))

  test "a reference to a qbit reference cannot be dereferenced" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let r = &q; let s = *r; }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 38))

  test "a dereference is rejected when an inferred referent type becomes a qubit" $
    signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e; let s = &*r; let b: [qbit; 0] = e; }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 43))

  test "a dereference is accepted when an inferred referent type becomes classical" $
    signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e; let s = &*r; let b: [i32; 0] = e; }" `shouldBe` accepted

  test "a dereference target is rejected when an inferred referent type becomes a qubit" $
    signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e; *r = []; let b: [qbit; 0] = e; }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 34))

  test "a write through a dereferenced shared reference is reported once an inferred referent type becomes classical" $
    signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e; *r = []; let b: [i32; 0] = e; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 34))

  test "a dereference target is rejected when the assigned value makes its referent a qubit array" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let xs = []; let r = &xs; *r = [q; 0]; }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 43))

  test "a dereference on a target's path is rejected when the assigned value makes its referent hold a qubit" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let mut x; let e = (x, 1); let r = &e; (*r).0 = q; }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 56))

  test "a dereference target is rejected when the assigned value puts a qubit behind its referent" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let mut x; let e = (&x, 1); let r = &e; *r = (&q, 2); }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 57))

  test "a dereferenced slice used by value is first checked for a qubit once its element type is known" $
    signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e[..]; *r; let b: [qbit; 0] = e; }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 38))

  test "a dereferenced slice used by value is reported as unsized once its element type is known" $
    signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e[..]; *r; let b: [i32; 0] = e; }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 38))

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

-- Conditionals
conditionalTests : List TestResult
conditionalTests = Test.do
  test "an if condition may be a bool" $
    signaturesAndBodiesOutcome "fn f() -> i32 { if 7 > 5 { 1 } else { 2 } }" `shouldBe` accepted

  test "an if condition may be a bit" $
    signaturesAndBodiesOutcome "fn f(b: bit) -> i32 { if b { 1 } else { 0 } }" `shouldBe` accepted

  test "an if condition must be a bool or a bit" $
    signaturesAndBodiesOutcome "fn f(n: i32) -> i32 { if n { 1 } else { 0 } }"
      `shouldBe` rejectedWith (InvalidConditionType "if" i32 (spanAt 1 26))

  test "if branches join to one type" $
    signaturesAndBodiesOutcome "fn f(flag: bool) { let x: i32 = if flag { 1 } else { 2 }; }" `shouldBe` accepted

  test "if branches of different types are rejected" $
    signaturesAndBodiesOutcome "fn f(flag: bool, a: i32) -> i32 { if flag { a } else { true } }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 56))

  test "an else-if chain joins every branch" $
    signaturesAndBodiesOutcome "fn f(x: i32) -> i32 { if x < 0 { -1 } else if x == 0 { 0 } else { 1 } }"
      `shouldBe` accepted

  test "an if without else must have a unit block" $
    signaturesAndBodiesOutcome "fn f(flag: bool, a: i32) { if flag { a }; }"
      `shouldBe` rejectedWith (TypeMismatch unit i32 (spanAt 1 38))

  test "a diverging branch does not constrain the if's type" $
    signaturesAndBodiesOutcome "fn f(flag: bool) -> i32 { let x = if flag { return 0; } else { 5 }; x }"
      `shouldBe` accepted

  test "a diverging else branch does not constrain the if's type" $
    signaturesAndBodiesOutcome "fn f(flag: bool) -> i32 { let x = if flag { 5 } else { return 0; }; x }"
      `shouldBe` accepted

  test "an array reference and a slice reference join to a slice reference, in either order" $
    ( bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let r = if c { a } else { s }; }")
    , bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let r = if c { s } else { a }; }")
    ) `shouldBe` (Right [ref (slice i32)], Right [ref (slice i32)])

  test "a bit condition records a BitToBool coercion" $
    bimap show recordedCoercionsAreOneBitToBool (signaturesAndBodiesTables "fn f(b: bit) { if b { } }")
      `shouldBe` Right True

  -- The coercion belongs to the whole condition, not to the value inside it.
  test "a bit that a block, an if or a loop gives an if condition is coerced at the condition, also under a !" $
    map typesAndCoercionsInBody
      [ "fn f(b: bit) { if { b } { }; }"
      , "fn f(b: bit) { if !{ b } { }; }"
      , "fn f(c: bool, b: bit, d: bit) { if if c { b } else { d } { }; }"
      , "fn f(c: bool, b: bit, d: bit) { if !if c { b } else { d } { }; }"
      , "fn f(b: bit) { if loop { break b; } { }; }"
      , "fn f(b: bit) { if !loop { break b; } { }; }"
      ] `shouldBe`
      [ Right ["()", "()", "bit (BitToBool)", "bit"]
      , Right ["()", "()", "bit (BitToBool)", "bit", "bit"]
      , Right ["()", "()", "bit (BitToBool)", "bool", "bit", "bit"]
      , Right ["()", "()", "bit (BitToBool)", "bit", "bool", "bit", "bit"]
      , Right ["()", "()", "bit (BitToBool)", "!", "bit"]
      , Right ["()", "()", "bit (BitToBool)", "bit", "!", "bit"]
      ]

  test "a bit that a block, an if or a loop gives a while condition is coerced at the condition, also under a !" $
    map typesAndCoercionsInBody
      [ "fn f(b: bit) { while { b } { }; }"
      , "fn f(b: bit) { while !{ b } { }; }"
      , "fn f(c: bool, b: bit, d: bit) { while if c { b } else { d } { }; }"
      , "fn f(c: bool, b: bit, d: bit) { while !if c { b } else { d } { }; }"
      , "fn f(b: bit) { while loop { break b; } { }; }"
      , "fn f(b: bit) { while !loop { break b; } { }; }"
      ] `shouldBe`
      [ Right ["()", "bit (BitToBool)", "bit"]
      , Right ["()", "bit (BitToBool)", "bit", "bit"]
      , Right ["()", "bit (BitToBool)", "bool", "bit", "bit"]
      , Right ["()", "bit (BitToBool)", "bit", "bool", "bit", "bit"]
      , Right ["()", "bit (BitToBool)", "!", "bit"]
      , Right ["()", "bit (BitToBool)", "bit", "!", "bit"]
      ]

  test "a bit that reaches a condition through a block, an if, a loop and a ! inside each other is coerced at the condition" $
    typesAndCoercionsInBody "fn f(c: bool, b: bit, d: bit) { if { if c { !{ b } } else { loop { break d; } } } { }; }"
      `shouldBe` Right ["()", "()", "bit (BitToBool)", "bit", "bool", "bit", "bit", "bit", "bit", "!", "bit"]

  test "a bit is not coerced to the bool that a let expects, or to that of an earlier element" $
    map signaturesAndBodiesOutcome
      [ "fn f(b: bit) { let c: bool = b; }"
      , "fn f(b: bit) { let c: bool = { b }; }"
      , "fn f(b: bit, d: bool) { let c: bool = if d { b } else { b }; }"
      , "fn f(b: bit) { let c: bool = loop { break b; }; }"
      , "fn f(b: bit) { let c = [true, { b }]; }"
      , "fn f(b: bit) { let c = [true, loop { break b; }]; }"
      , "fn f(b: bit) { if { let c: bool = b; c } { }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch bool bit (spanAt 1 30))
      , rejectedWith (TypeMismatch bool bit (spanAt 1 32))
      , rejectedWith (TypeMismatch bool bit (spanAt 1 46))
      , rejectedWith (TypeMismatch bool bit (spanAt 1 43))
      , rejectedWith (TypeMismatch bool bit (spanAt 1 33))
      , rejectedWith (TypeMismatch bool bit (spanAt 1 44))
      , rejectedWith (TypeMismatch bool bit (spanAt 1 35))
      ]

  test "a bit condition is coerced where nothing is expected of the if, where a type is, and where the if joins an earlier value" $
    map typesAndCoercionsInBody
      [ "fn f(b: bit) { let t = if { b } { 1 } else { 2 }; }"
      , "fn f(b: bit) { let t: u8 = if { b } { 1 } else { 2 }; }"
      , "fn f(b: bit, r: &i32) { let t = [r, if { b } { r } else { r }]; }"
      ] `shouldBe`
      [ Right ["i32", "bit (BitToBool)", "bit", "i32", "i32"]
      , Right ["u8", "bit (BitToBool)", "bit", "u8", "u8"]
      , Right ["[&i32; 2]", "&i32", "&i32", "bit (BitToBool)", "bit", "&i32", "&i32"]
      ]

  test "the branches or the break values that give a condition its value may not mix a bool and a bit" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, b: bit) { if if c { true } else { b } { } }"
      , "fn f(c: bool, b: bit) { if if c { b } else { true } { } }"
      , "fn f(c: bool, b: bit) { if loop { if c { break true; } break b; } { } }"
      , "fn f(c: bool, b: bit) { if loop { if c { break b; } break true; } { } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch bool bit (spanAt 1 49))
      , rejectedWith (TypeMismatch bit bool (spanAt 1 46))
      , rejectedWith (TypeMismatch bool bit (spanAt 1 62))
      , rejectedWith (TypeMismatch bit bool (spanAt 1 59))
      ]

  test "an unsuffixed integer that a block, an if or a loop gives a condition may still become a bit" $
    map typesAndCoercionsInBody
      [ "fn f() { let x = 1; if { x } { }; let b: bit = x; }"
      , "fn f() { let x = 1; if !{ x } { }; let b: bit = x; }"
      , "fn f(c: bool) { let x = 1; if if c { x } else { x } { }; let b: bit = x; }"
      , "fn f(c: bool) { let x = 1; if !if c { x } else { x } { }; let b: bit = x; }"
      , "fn f() { let x = 1; if loop { break x; } { }; let b: bit = x; }"
      , "fn f() { let x = 1; if !loop { break x; } { }; let b: bit = x; }"
      ] `shouldBe`
      [ Right ["bit", "()", "()", "bit (BitToBool)", "bit", "bit"]
      , Right ["bit", "()", "()", "bit (BitToBool)", "bit", "bit", "bit"]
      , Right ["bit", "()", "()", "bit (BitToBool)", "bool", "bit", "bit", "bit"]
      , Right ["bit", "()", "()", "bit (BitToBool)", "bit", "bool", "bit", "bit", "bit"]
      , Right ["bit", "()", "()", "bit (BitToBool)", "!", "bit", "bit"]
      , Right ["bit", "()", "()", "bit (BitToBool)", "bit", "!", "bit", "bit"]
      ]

  test "a condition makes the open type of a value that a block, an if or a loop gives it bool" $
    map typesAndCoercionsInBody
      [ "fn f(i: usize) { let v = []; if { v[i] } { }; }"
      , "fn f(i: usize) { let v = []; if !{ v[i] } { }; }"
      , "fn f(i: usize, c: bool) { let v = []; if if c { v[i] } else { v[i] } { }; }"
      , "fn f(i: usize, c: bool) { let v = []; if !if c { v[i] } else { v[i] } { }; }"
      , "fn f(i: usize) { let v = []; if loop { break v[i]; } { }; }"
      , "fn f(i: usize) { let v = []; if !loop { break v[i]; } { }; }"
      ] `shouldBe`
      [ Right ["[bool; 0]", "()", "()", "bool", "[bool; 0]", "bool", "usize"]
      , Right ["[bool; 0]", "()", "()", "bool", "bool", "[bool; 0]", "bool", "usize"]
      , Right ["[bool; 0]", "()", "()", "bool", "bool", "[bool; 0]", "bool", "usize", "[bool; 0]", "bool", "usize"]
      , Right ["[bool; 0]", "()", "()", "bool", "bool", "bool", "[bool; 0]", "bool", "usize", "[bool; 0]", "bool", "usize"]
      , Right ["[bool; 0]", "()", "()", "bool", "!", "[bool; 0]", "bool", "usize"]
      , Right ["[bool; 0]", "()", "()", "bool", "bool", "!", "[bool; 0]", "bool", "usize"]
      ]

  test "a condition gives bool to an open value of a block, an if or a loop in a - or !, and later code must agree" $
    map signaturesAndBodiesOutcome
      [ "fn f() { for k in [] { if !{ k } { } } }"
      , "fn f() { for k in [] { while !{ k } { } } }"
      , "fn f() { for k in [] { if !!{ k } { } } }"
      , "fn f() { for k in [] { let t = if !{ let q = k; q } { 1 } else { 2 }; } }"
      , "fn f() { for k in [] { while !loop { break k; } { } } }"
      , "fn f(c: bool) { for k in [] { while !if c { k } else { k } { } } }"
      , "fn f() { for k in [] { if !{ k } { } let z: i32 = k; } }"
      , "fn f() { for k in [] { while !loop { break k; } { } let z: i32 = k; } }"
      , "fn f(c: bool) { for k in [] { if !if c { k } else { k } { } let z: i32 = k; } }"
      , "fn f() { for k in [] { if -{ k } { } } }"
      , "fn f() { for k in [] { while -loop { break k; } { } } }"
      , "fn f(c: bool) { for k in [] { if -if c { k } else { k } { } } }"
      ] `shouldBe`
      [ accepted
      , accepted
      , accepted
      , accepted
      , accepted
      , accepted
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 51))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 66))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 74))
      , rejectedWith (InvalidUnaryOperand "-" bool (spanAt 1 27))
      , rejectedWith (InvalidUnaryOperand "-" bool (spanAt 1 30))
      , rejectedWith (InvalidUnaryOperand "-" bool (spanAt 1 34))
      ]

  test "a condition whose value never finishes is a bool, a loop without a break is !, and a bit in another branch makes it a bit" $
    map typesAndCoercionsInBody
      [ "fn f() { if { return } { }; }"
      , "fn f(c: bool) { if if c { return } else { return } { }; }"
      , "fn f() { if loop { break return; } { }; }"
      , "fn f() { if loop { return; } { }; }"
      , "fn f(c: bool, b: bit) { if if c { return } else { b } { }; }"
      ] `shouldBe`
      [ Right ["()", "()", "bool", "!", "()"]
      , Right ["()", "()", "bool", "bool", "!", "()", "!", "()"]
      , Right ["()", "()", "bool", "!", "!", "()"]
      , Right ["()", "()", "!", "!", "()"]
      , Right ["()", "()", "bit (BitToBool)", "bool", "!", "()", "bit"]
      ]

  test "an open value or one that never finishes that a condition joins with a bit is a bit, also under a !" $
    map typesAndCoercionsInBody
      [ "fn f(i: usize, c: bool, b: bit) { let v = []; if if c { v[i] } else { b } { }; }"
      , "fn f(i: usize, c: bool, b: bit) { let v = []; if !if c { b } else { v[i] } { }; }"
      , "fn f(i: usize, c: bool, b: bit) { let v = []; if !loop { if c { break v[i]; } break b; } { }; }"
      , "fn f(c: bool, b: bit) { if !if c { return } else { b } { }; }"
      ] `shouldBe`
      [ Right ["[bit; 0]", "()", "()", "bit (BitToBool)", "bool", "[bit; 0]", "bit", "usize", "bit"]
      , Right ["[bit; 0]", "()", "()", "bit (BitToBool)", "bit", "bool", "bit", "[bit; 0]", "bit", "usize"]
      , Right ["[bit; 0]", "()", "()", "bit (BitToBool)", "bit", "()", "()", "bool", "!", "[bit; 0]", "bit", "usize", "!", "bit"]
      , Right ["()", "()", "bit (BitToBool)", "bit", "bool", "!", "()", "bit"]
      ]

  -- As in Rust. A `bit` is left to the rule of conditions, which coerces the whole condition.
  test "a value of another type than bool or bit is a mismatch where it is written in a condition" $
    map signaturesAndBodiesOutcome
      [ "fn f(x: i32) { if { x } { } }"
      , "fn f(x: i32) { if !{ x } { } }"
      , "fn f(x: i32) { if -{ x } { } }"
      , "fn f(x: i32) { while { { x } } { } }"
      , "fn f(c: bool, x: i32) { if if c { true } else { x } { } }"
      , "fn f(c: bool, x: i32) { while !if c { x } else { true } { } }"
      , "fn f(c: bool, x: i32) { if if c { true } else if c { x } else { true } { } }"
      , "fn f(x: i32) { while loop { break x; } { } }"
      , "fn f(c: bool, x: i32) { if !loop { if c { break true; } break x; } { } }"
      , "fn f(r: &bool) { if { r } { } }"
      , "fn f(r: &bit) { if !{ r } { } }"
      , "fn f() { if { 1.5 } { } }"
      , "fn f(a: [i32; 5]) { if { a[1..3] } { } }"
      , "fn f(a: [i32; 5]) { if loop { break a[1..3]; } { } }"
      , "fn f(x: i32) { if loop { break { x }; } { } }"
      , "fn f(r: &bool) { if loop { break !{ r }; } { } }"
      , "fn f(c: bool, r: &bool) { if loop { break !if c { r } else { r }; } { } }"
      , "fn f(c: bool, r: &bool) { if !if c { r } else { r } { } }"
      , "fn f(r: &bool) { if !loop { break r; } { } }"
      , "fn f(r: &bool) { while !{ r } { } }"
      , "fn f(c: bool, x: i32) { if !if c { x } else { x } { } }"
      , "fn f(x: i32) { if !loop { break x; } { } }"
      , "fn f(m: &mut bool) { if !{ m } { } }"
      , "fn f(c: bool, m: &mut bool, r: &bool) { while !if c { m } else { r } { } }"
      , "fn f(m: &mut bool) { while !loop { break m; } { } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch bool i32 (spanAt 1 21))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 22))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 22))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 26))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 49))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 39))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 54))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 35))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 63))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 23))
      , rejectedWith (TypeMismatch bool (ref bit) (spanAt 1 23))
      , rejectedWith (TypeMismatch bool f64 (spanAt 1 15))
      , rejectedWith (TypeMismatch bool (slice i32) (spanAt 1 26))
      , rejectedWith (TypeMismatch bool (slice i32) (spanAt 1 37))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 34))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 37))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 51))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 38))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 35))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 27))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 36))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 33))
      , rejectedWith (TypeMismatch bool (refMut bool) (spanAt 1 28))
      , rejectedWith (TypeMismatch bool (refMut bool) (spanAt 1 55))
      , rejectedWith (TypeMismatch bool (refMut bool) (spanAt 1 42))
      ]

  test "once an earlier break value of a condition is a bool, a later one that is not a bool is a mismatch where it is written" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { if loop { if c { break true; } break loop { break 1; }; } { } }"
      , "fn f(c: bool) { if !loop { if c { break true; } break loop { break 1; }; } { } }"
      , "fn f(c: bool) { if -loop { if c { break true; } break loop { break 1; }; } { } }"
      , "fn f(c: bool) { while loop { if c { break true; } break loop { break 1; }; } { } }"
      , "fn f(c: bool) { if loop { if c { break return; } if c { break true; } break loop { break 1; }; } { } }"
      , "fn f(c: bool) { if loop { if c { break true; } break { 1 }; } { } }"
      , "fn f(c: bool) { if { loop { if c { break true; } break { 1 }; } } { } }"
      , "fn f(c: bool) { if c { } else if loop { if c { break true; } break { 1 }; } { } }"
      , "fn f(c: bool) { if loop { if c { break true; } break if c { 1 } else { 1 }; } { } }"
      , "fn f(c: bool, i: usize) { let v = []; if loop { if c { break v[i]; } let _: bool = v[i]; break { 1 }; } { } }"
      , "fn f(c: bool, b: bit) { if loop { if c { break true; } break loop { break b; }; } { } }"
      , "fn f(c: bool, b: bit) { if loop { if c { break true; } break { b }; } { } }"
      , "fn f(c: bool, b: bit) { if loop { if c { break true; } break if c { b } else { b }; } { } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch bool i32 (spanAt 1 67))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 68))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 68))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 70))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 90))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 56))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 58))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 70))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 61))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 98))
      , rejectedWith (TypeMismatch bool bit (spanAt 1 75))
      , rejectedWith (TypeMismatch bool bit (spanAt 1 64))
      , rejectedWith (TypeMismatch bool bit (spanAt 1 69))
      ]

  test "a later break value of a condition may be a bool, a value of open type or one that never finishes after a bool, and a bit after a bit" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, r: &bool) { if loop { if c { break true; } break !r; } { } }"
      , "fn f(c: bool, i: usize) { let v = []; if loop { if c { break true; } break v[i]; } { } }"
      , "fn f(c: bool, i: usize) { let v = []; if loop { if c { break true; } break { v[i] }; } { } }"
      , "fn f(c: bool) { if loop { if c { break true; } break return; } { } }"
      , "fn f(c: bool) { if loop { if c { break true; } break loop { }; } { } }"
      , "fn f(c: bool, b: bit) { if loop { if c { break b; } break { b }; } { } }"
      , "fn f(c: bool, b: bit) { if loop { if c { break b; } break loop { break 1; }; } { } }"
      ] `shouldBe` replicate 7 accepted

  test "the operand of a - or ! in a condition is checked again when later code in it has decided the type of its value" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { for x in [] { if !if c { x } else { let _: &bool = x; return; } { } } }"
      , "fn f(c: bool) { for x in [] { while !if c { x } else { let _: &bool = x; return; } { } } }"
      , "fn f(c: bool) { for x in [] { if !if c { x } else if c { x } else { let _: &bool = x; return; } { } } }"
      , "fn f(c: bool) { for x in [] { if !!if c { x } else { let _: &bool = x; return; } { } } }"
      , "fn f(c: bool) { for x in [] { if !loop { if c { break x; } let _: &bool = x; return; } { } } }"
      , "fn f(c: bool) { for x in [] { if -if c { x } else { let _: &i32 = x; return; } { } } }"
      , "fn f(c: bool) { for x in [] { if !if c { x } else { let _: i32 = x; return; } { } } }"
      , "fn f(c: bool) { for x in [] { if !if c { x } else { let _: bool = x; return; } { } } }"
      , "fn f(c: bool) { for x in [] { if !loop { if c { break x; } let _: bool = x; return; } { } } }"
      , "fn f(c: bool, h: [&bool; 2]) { let a; let u = h[a]; if !if c { u } else { a = 0usize; return; } { } }"
      , "fn f(c: bool, h: [&bool; 2]) { let a; let u = h[a]; if !loop { if c { break u; } a = 0usize; return; } { } }"
      , "fn f(h: [&bool; 2]) { let a; let u = h[a]; if !{ let w = u; a = 0usize; w } { } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 35))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 38))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 35))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 36))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 35))
      , rejectedWith (TypeMismatch bool (ref i32) (spanAt 1 35))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 35))
      , accepted
      , accepted
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 57))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 57))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 73))
      ]

  test "a block that never finishes is a bool for an operator in a condition" $
    map signaturesAndBodiesOutcome
      [ "fn f() { if !{ return } { } }"
      , "fn f() { if -{ return } { } }"
      ] `shouldBe`
      [ accepted
      , rejectedWith (InvalidUnaryOperand "-" bool (spanAt 1 13))
      ]

  test "a block, a break or an if without else that gives a condition a () is a mismatch, and one that never finishes is not" $
    map signaturesAndBodiesOutcome
      [ "fn f() { if { } { } }"
      , "fn f() { while !{ } { } }"
      , "fn f() { if loop { break; } { } }"
      , "fn f(c: bool) { if if c { } { } }"
      , "fn f(c: bool) { while if c { true } else if c { } { } }"
      , "fn f() { if { return; } { } }"
      , "fn f() { while !{ return; } { } }"
      , "fn f(c: bool) { if !if c { return; } else { return; } { } }"
      , "fn f() { while !loop { break return; } { } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch bool unit (spanAt 1 13))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 17))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 20))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 20))
      , rejectedWith (TypeMismatch bool unit (spanAt 1 42))
      , accepted
      , accepted
      , accepted
      , accepted
      ]

  -- The integer may still become a `bit`, so it is only known to be wrong once the whole condition is.
  test "a condition that is no block, if or loop, or whose value is an unsuffixed integer, is invalid as a whole" $
    map signaturesAndBodiesOutcome
      [ "fn f(x: i32) { if x { } }"
      , "fn f(x: i32) { while !x { } }"
      , "fn f() { if { 1 } { } }"
      , "fn f() { while !{ 1 } { } }"
      ] `shouldBe`
      [ rejectedWith (InvalidConditionType "if" i32 (spanAt 1 19))
      , rejectedWith (InvalidConditionType "while" i32 (spanAt 1 22))
      , rejectedWith (InvalidConditionType "if" i32 (spanAt 1 13))
      , rejectedWith (InvalidConditionType "while" i32 (spanAt 1 16))
      ]

  test "an unsuffixed integer literal that defaults to i32 is not a condition" $
    signaturesAndBodiesOutcome "fn f() { if 1 { } }"
      `shouldBe` rejectedWith (InvalidConditionType "if" i32 (spanAt 1 13))

  test "a condition that is a reference to a type that nothing decides is reported at the condition" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let a = []; let r = &a[i]; if r { } }"
      `shouldBe` rejectedWith (InvalidConditionType "if" (ref unknown) (spanAt 1 48))

  test "an unsuffixed integer condition that later becomes a bit is accepted" $
    signaturesAndBodiesOutcome "fn f() { let x = 1; if x { }; let b: bit = x; }" `shouldBe` accepted

  test "an unsuffixed integer condition that becomes a bit records a BitToBool coercion" $
    bimap show recordedCoercionsAreOneBitToBool (signaturesAndBodiesTables "fn f() { let x = 1; if x { }; let b: bit = x; }")
      `shouldBe` Right True

  test "an unsuffixed integer condition is checked again once its type is known" $
    signaturesAndBodiesOutcome "fn f() { let x = 1; if x { }; let y: u8 = x; }"
      `shouldBe` rejectedWith (InvalidConditionType "if" u8 (spanAt 1 24))

  test "an unsuffixed integer condition that defaults to i32 is rejected" $
    signaturesAndBodiesOutcome "fn f() { let x = 1; if x { }; }"
      `shouldBe` rejectedWith (InvalidConditionType "if" i32 (spanAt 1 24))

  test "an unsuffixed float literal is never a condition" $
    signaturesAndBodiesOutcome "fn f() { if 1.5 { } }"
      `shouldBe` rejectedWith (InvalidConditionType "if" f64 (spanAt 1 13))

  test "an if whose branches all diverge makes the path diverge" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let x: bool = { if c { return 1; } else { return 2; }; }; 3 }" `shouldBe` accepted

  test "an if with one diverging branch does not make the path diverge" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let x: bool = { if c { return 1; } else { 2 }; }; 3 }"
      `shouldBe` rejectedWith (TypeMismatch bool unit (spanAt 1 38))

  test "an if without else does not make the path diverge" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let x: bool = { if c { return 1; }; }; 3 }"
      `shouldBe` rejectedWith (TypeMismatch bool unit (spanAt 1 38))

  test "an expected slice type reaches both branches" $
    signaturesAndBodiesOutcome "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let r: &[i32] = if c { a } else { s }; }"
      `shouldBe` accepted

  test "branches join when the expected type has an open part, with the classical branch first" $
    signaturesAndBodiesOutcome "fn f(c: bool, a: classical fn(), b: fn()) { let r = []..(if c { [a; 0] } else { [b; 0] }); }" `shouldBe` accepted

  test "branches join when the expected type has an open part, with the general branch first" $
    signaturesAndBodiesOutcome "fn f(c: bool, a: classical fn(), b: fn()) { let r = []..(if c { [b; 0] } else { [a; 0] }); }" `shouldBe` accepted

-- Loops
loopTests : List TestResult
loopTests = Test.do
  test "a while condition may be a bool or a bit" $
    signaturesAndBodiesOutcome "fn f(b: bit) { let mut count = 0; while count <= 5 { count += 1; } while b { } }"
      `shouldBe` accepted

  test "while conditions may be bools and bits" $
    signaturesAndBodiesOutcome "fn f(b: bit, c: bool) { while c { } while b { } }" `shouldBe` accepted

  test "a while condition must be a bool or a bit" $
    signaturesAndBodiesOutcome "fn f(n: i32) { while n { } }"
      `shouldBe` rejectedWith (InvalidConditionType "while" i32 (spanAt 1 22))

  test "an unsuffixed integer while condition that later becomes a bit is accepted" $
    signaturesAndBodiesOutcome "fn f() { let x = 1; while x { }; let b: bit = x; }" `shouldBe` accepted

  test "a while body must be unit" $
    signaturesAndBodiesOutcome "fn f(c: bool) { while c { 5 } }"
      `shouldBe` rejectedWith (TypeMismatch unit i32 (spanAt 1 27))

  test "a loop has the type of its break values" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let mut count = 0; let result = loop { if count == 3 { break count; } count += 1; }; result }"
      `shouldBe` accepted

  test "a loop has the type of its reachable break value" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let result = loop { if c { break 3; } }; result }" `shouldBe` accepted

  test "a bare break contributes unit to its loop's type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { loop { break; } }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 24))

  test "an expected slice type reaches a loop's break values" $
    signaturesAndBodiesOutcome "fn f(c: bool, a: &[i32; 2]) -> &[i32] { let s: &[i32] = &a[1..]; loop { if c { break a; } break s; } }" `shouldBe` accepted

  test "a loop with only a bare break has unit type" $
    signaturesAndBodiesOutcome "fn f() { let x = loop { break; }; let y: i32 = x; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 48))

  test "a loop without a break never produces a value" $
    signaturesAndBodiesOutcome "fn f() -> i32 { loop { } }" `shouldBe` accepted

  test "a loop's break values join" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { loop { if c { break 1; } else { break 2; } } }"
      `shouldBe` accepted

  test "a loop's break values must share a type" $
    signaturesAndBodiesOutcome "fn f(c: bool, a: i32) -> i32 { loop { if c { break a; } else { break true; } } }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 70))

  test "a while loop cannot break with a value" $
    signaturesAndBodiesOutcome "fn f() { while true { break 5; } }"
      `shouldBe` rejectedWith (BreakValueInUnitLoop (spanAt 1 23))

  test "a bare break may leave a while loop" $
    signaturesAndBodiesOutcome "fn f(c: bool) { while c { break; } }" `shouldBe` accepted

  test "a break leaves only the innermost loop" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { loop { while c { break; } break 4; } }" `shouldBe` accepted

  test "a loop body must be unit" $
    signaturesAndBodiesOutcome "fn f() { loop { 5 } }"
      `shouldBe` rejectedWith (TypeMismatch unit i32 (spanAt 1 17))

  test "continue never produces a value" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { loop { if c { continue; } else { break 1; } } }" `shouldBe` accepted

  test "a for loop cannot break with a value" $
    signaturesAndBodiesOutcome "fn f() { for i in 0..3 { break 1; } }"
      `shouldBe` rejectedWith (BreakValueInUnitLoop (spanAt 1 26))

  test "break values join when the expected type has an open part" $
    signaturesAndBodiesOutcome "fn f(c: bool, a: classical fn(), b: fn()) { let r = []..loop { if c { break [a; 0]; } break [b; 0]; }; }" `shouldBe` accepted

  test "an unreachable loop still has its own type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { return 1; let x: bool = loop { break 5; }; 3 }"
      `shouldBe` rejectedWith (TypeMismatch bool i32 (spanAt 1 54))

-- for loops (spec §32)
forLoopTests : List TestResult
forLoopTests = Test.do
  test "a for loop over a range binds integers" $
    signaturesAndBodiesOutcome "fn f() -> u32 { let mut s: u32 = 0; for i in 1..6 { s += i; } s }" `shouldBe` accepted

  test "a for loop over a reversed range binds integers" $
    signaturesAndBodiesOutcome "fn f() -> u32 { let mut s: u32 = 0; for i in rev(1..6) { s += i; } s }"
      `shouldBe` accepted

  test "a for loop over an owned array binds its elements" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let a = [1, 2, 3]; let mut s = 0; for x in a { s += x; } s }"
      `shouldBe` accepted

  test "a for loop over a borrowed array binds element references" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let a = [1, 2, 3]; let mut s = 0; for x in &a { s += x; } s }"
      `shouldBe` accepted

  test "a for loop over borrowed qubits binds qubit references" $
    signaturesAndBodiesOutcome "fn f() { let qs = qalloc(4); for q in &qs { H(q); } discard(qs); }" `shouldBe` accepted

  test "a constant loop bound written in parentheses before a block" $
    signaturesAndBodiesOutcome "const N: u32 = 3; fn f() -> u32 { let mut s: u32 = 0; for i in 0..(N) { s += i; } s }"
      `shouldBe` accepted

  test "a for binder over a range takes the range's element type" $
    bimap show (\typeTables => (localBindingTypes "i" typeTables, localBindingTypes "j" typeTables))
      (signaturesAndBodiesTables "fn f(n: u8) { for i in 0..n { } for j in 0.. { break; } }")
      `shouldBe` Right ([u8], [i32])

  test "a for binder over an owned array takes the element type" $
    bimap show (\typeTables => (localBindingTypes "q" typeTables, localBindingStorageDescriptions "q" typeTables))
      (signaturesAndBodiesTables "fn f(qs: [qbit; 2]) { for q in qs { } }")
      `shouldBe` Right ([linearQbit], ["qubit storage without automatic cleanup"])

  test "a use of the binder fixes the element type of an empty array" $
    bimap show (localBindingTypes "x")
      (signaturesAndBodiesTables "fn f() { for x in [] { let y: u8 = x; } }")
      `shouldBe` Right [u8]

  test "an empty array that nothing types is reported at the array" $
    signaturesAndBodiesOutcome "fn f() { for x in [] { } }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 19))

  test "a full range cannot be iterated" $
    signaturesAndBodiesOutcome "fn f() { for i in .. { } }"
      `shouldBe` rejectedWith (MissingRangeEndpoint "for" (spanAt 1 19))

  test "a break inside a for loop leaves only the for loop" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { loop { for i in 0..3 { break; } break 4; } }" `shouldBe` accepted

  test "a for binder fixes the type of the range it iterates" $
    signaturesAndBodiesOutcome "fn f() { for i in 0..300 { let x: u8 = i; } }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 300 u8 (spanAt 1 22))

  test "a range of floats cannot be iterated" $
    signaturesAndBodiesOutcome "fn f() { for x in 0.5..2.5 { } }"
      `shouldBe` rejectedWith (NotIterable (range (BoundedRange RangeExclusive) f64) (spanAt 1 19))

  test "a reversed range of floats cannot be iterated" $
    signaturesAndBodiesOutcome "fn f() { for x in rev(0.5..2.5) { } }"
      `shouldBe` rejectedWith (NotIterable (range (ReversedRange RangeExclusive) f64) (spanAt 1 19))

  test "a range of bools cannot be iterated" $
    signaturesAndBodiesOutcome "fn f(a: bool, b: bool) { for x in a..=b { } }"
      `shouldBe` rejectedWith (NotIterable (range (BoundedRange RangeInclusive) bool) (spanAt 1 35))

  test "an unsuffixed integer range that later becomes a bit range cannot be iterated" $
    signaturesAndBodiesOutcome "fn f() { for i in 0..2 { let b: bit = i; } }"
      `shouldBe` rejectedWith (NotIterable (range (BoundedRange RangeExclusive) bit) (spanAt 1 19))

  test "an iterable whose type nothing fixes is reported where it was created" $
    signaturesAndBodiesOutcome "fn f(k: usize) { let e = []; for x in e[k] { } }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 22))

  test "an unsized iterable is rejected" $
    signaturesAndBodiesOutcome "fn f(a: [i32; 4]) { for x in a[0..2] { } }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 30))

  test "a for body must be unit" $
    signaturesAndBodiesOutcome "fn f() { for i in 0..3 { 5 } }"
      `shouldBe` rejectedWith (TypeMismatch unit i32 (spanAt 1 26))

  test "a for loop has unit type" $
    signaturesAndBodiesOutcome "fn f() { let x = for i in 0..3 { }; let y: i32 = x; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 50))

  test "a for loop does not diverge even when its body returns" $
    signaturesAndBodiesOutcome "fn f() -> i32 { for i in 0..3 { return 1; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "a for loop over a diverging iterable diverges" $
    signaturesAndBodiesOutcome "fn f() -> i32 { for i in { return 1; 0..3 } { }; }" `shouldBe` accepted

  test "a value that never finishes cannot be iterated" $
    signaturesAndBodiesOutcome "fn f() -> i32 { for i in return 1 { } 2 }"
      `shouldBe` rejectedWith (NotIterable never (spanAt 1 26))

  test "a local that holds a value that never finishes cannot be iterated unless other code decides its type" $
    ( signaturesAndBodiesOutcome "fn f() -> i32 { let r = return 1; for i in r { } 2 }"
    , signaturesAndBodiesOutcome "fn f() -> i32 { let r = return 1; let a: [u8; 2] = r; for i in r { } 2 }"
    ) `shouldBe`
      ( rejectedWith (NotIterable never (spanAt 1 44))
      , accepted
      )

  test "a range whose start never finishes cannot be iterated" $
    signaturesAndBodiesOutcome "fn f() -> i32 { for i in (return 1).. { } 2 }"
      `shouldBe` rejectedWith (NotIterable (range FromRange never) (spanAt 1 26))

  test "a stored range whose endpoints both never finish cannot be iterated" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let r = (return 1)..(return 2); for i in r { } 3 }"
      `shouldBe` rejectedWith (NotIterable (range (BoundedRange RangeExclusive) never) (spanAt 1 58))

  test "a range with one integer endpoint can be iterated although the other never finishes" $
    signaturesAndBodiesOutcome "fn f() -> i32 { for i in (return 1)..3 { } for i in 0..(return 1) { } 2 }" `shouldBe` accepted

  test "a range that never finishes can be iterated when later code decides that its element is an integer" $
    ( signaturesAndBodiesOutcome "fn f() -> i32 { for i in (return 1).. { let n: u8 = i; } 2 }"
    , signaturesAndBodiesOutcome "fn f() -> i32 { for i in (return 1).. { let b: bool = i; } 2 }"
    ) `shouldBe`
      ( accepted
      , rejectedWith (NotIterable (range FromRange bool) (spanAt 1 26))
      )

  test "a range stored in a local can be iterated" $
    signaturesAndBodiesOutcome "fn f() { let r = 0..3; for i in r { } }" `shouldBe` accepted

  test "a range without a start cannot be iterated" $
    signaturesAndBodiesOutcome "fn f() { for i in ..5 { } }"
      `shouldBe` rejectedWith (MissingRangeEndpoint "for" (spanAt 1 19))

  test "a constant-named for variable is a refutable pattern" $
    signaturesAndBodiesOutcome "const ZERO: u32 = 0; fn f() { for ZERO in 0..3 { } }"
      `shouldBe` rejectedWith (RefutableBindingPattern (spanAt 1 35))

  test "an open-ended range can drive a for loop" $
    signaturesAndBodiesOutcome "fn f() { let r = 0..; for i in r { if i == 3 { break; } } }" `shouldBe` accepted

  test "a for loop over a slice reference binds element references" $
    signaturesAndBodiesOutcome "fn f(xs: &[i32]) -> i32 { let mut s = 0; for x in xs { s += x; } s }"
      `shouldBe` accepted

  test "a for loop over a mutable array reference binds mutable element references" $
    signaturesAndBodiesOutcome "fn f() { let mut a = [1, 2]; for x in &mut a { let r: &mut i32 = x; } }"
      `shouldBe` accepted

  test "a for loop over a shared array reference does not bind mutable references" $
    signaturesAndBodiesOutcome "fn f() { let a = [1, 2]; for x in &a { let r: &mut i32 = x; } }"
      `shouldBe` rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 58))

  test "a for loop over a qbit slice reference binds qbit references" $
    signaturesAndBodiesOutcome "fn f(qs: &[qbit]) { for q in qs { let r: &qbit = q; } }" `shouldBe` accepted

  test "a for loop over a reference to an array of qubit ranges binds unqualified range references" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let a = [q..]; for x in &a { let r: &i32 = x; } }"
      `shouldBe` rejectedWith (TypeMismatch (ref i32) (ref (range FromRange bareQbit)) (spanAt 1 60))

  test "a for variable named like a constant whose type has one value is an irrefutable pattern" $
    ( signaturesAndBodiesOutcome "const UNIT: () = (); fn f() { for UNIT in [(), ()] { } }"
    , signaturesAndBodiesOutcome "const NONE: [i32; 0] = []; fn f() { for NONE in [[], []] { } }"
    ) `shouldBe` (accepted, accepted)

  test "a constant-named for variable matches an element that never exists" $
    signaturesAndBodiesOutcome "const UNITS: ((), ()) = ((), ()); fn f() { for UNITS in [return] { } for UNITS in [(return, ())] { } }"
      `shouldBe` accepted

-- Ranges (spec §31)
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

-- Blocks, returns and divergence
blockTests : List TestResult
blockTests = Test.do
  test "a function tail must match its declared result type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { true }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 17))

  test "a block has the value of its tail expression" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x = { let a = 1; let b = 2; a + b }; x }" `shouldBe` accepted

  test "an expected slice type reaches a block's tail" $
    signaturesAndBodiesOutcome "fn f(a: &[i32; 2]) { let r: &[i32] = { let t = 1; a }; }" `shouldBe` accepted

  test "a block without a tail has unit type" $
    signaturesAndBodiesOutcome "fn f() { let unit: () = { let a = 1; }; }" `shouldBe` accepted

  test "a block's type must fit its use" $
    signaturesAndBodiesOutcome "fn f() { let x: i32 = { let a = 1; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 23))

  test "a block without a tail whose path has diverged is !" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x: bool = { return 1; }; 3 }" `shouldBe` accepted

  test "an unreachable tail still gives the block its type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x: bool = { return 1; 2 }; 3 }"
      `shouldBe` rejectedWith (TypeMismatch bool i32 (spanAt 1 43))

  test "a block diverges when a let initializer diverges" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x: bool = { let y: i32 = return 1; }; 3 }" `shouldBe` accepted

  test "a block diverges when a nested block diverges" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x: bool = { { return 1; }; }; 3 }" `shouldBe` accepted

  test "an unreachable block still has its own type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { return 1; let x: bool = { 2 }; 3 }"
      `shouldBe` rejectedWith (TypeMismatch bool i32 (spanAt 1 43))

  test "an unreachable block that does not diverge keeps the enclosing path diverged" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x: bool = { return 1; { 2 }; }; 4 }" `shouldBe` accepted

  test "an explicit return is checked against the declared result" $
    signaturesAndBodiesOutcome "fn f() -> i32 { return true; }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 24))

  test "a return without a value returns unit" $
    signaturesAndBodiesOutcome "fn f() -> i32 { return; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 17))

  test "a body without a result value returns unit" $
    signaturesAndBodiesOutcome "fn f() -> i32 { }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "returns in both branches make the generated unit return unreachable" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { if c { return 1; } else { return 2; }; }" `shouldBe` accepted

  test "an early return and a final return type-check" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { if c { return 1; } return 2; }" `shouldBe` accepted

  test "an unreachable generated return is recorded as ! and its value as ()" $
    bimap show
      (\typeTables => (length (filter (== unit) (values typeTables.expressionTypes)), length (filter (== never) (values typeTables.expressionTypes))))
      (signaturesAndBodiesTables "fn f(c: bool) -> i32 { if c { return 1; } else { return 2; }; }")
      `shouldBe` Right (1, 4)

  test "a loop without a break makes the generated unit return unreachable" $
    signaturesAndBodiesOutcome "fn f() -> i32 { loop { }; }" `shouldBe` accepted

  test "a reachable generated unit return is still checked against the result type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { while true { return 1; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "an unreachable written unit return is still checked against the result type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { return 1; return (); }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 34))

  test "an unreachable return without a value is still checked against the result type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { return 1; return; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 27))

  test "a return without a value is still checked after an if that returns in both branches" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { if c { return 1; } else { return 2; }; return; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 63))

  test "an unreachable return without a value in a nested block is still checked" $
    signaturesAndBodiesOutcome "fn f() -> i32 { return 1; { return; } }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 29))

  test "an unreachable return without a value fits a unit result" $
    signaturesAndBodiesOutcome "fn f() { return; return; }" `shouldBe` accepted

  test "unreachable code is still type-checked" $
    signaturesAndBodiesOutcome "fn f(y: i32) -> i32 { return 1; let x: bool = y; }"
      `shouldBe` rejectedWith (TypeMismatch bool i32 (spanAt 1 47))

  test "a block-like statement without a semicolon must be unit" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { if c { 1 } else { 2 } 3 }"
      `shouldBe` rejectedWith (TypeMismatch unit i32 (spanAt 1 31))

  test "a unit block-like statement without a semicolon is accepted" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { if c { } 3 }" `shouldBe` accepted

  test "a diverging block-like statement without a semicolon is accepted" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { if c { return 1; } else { return 2; } 3 }" `shouldBe` accepted

  test "a block statement without a semicolon must be unit" $
    signaturesAndBodiesOutcome "fn f() -> i32 { { true } 2 }"
      `shouldBe` rejectedWith (TypeMismatch unit bool (spanAt 1 19))

  test "a while loop does not diverge even when its body returns" $
    signaturesAndBodiesOutcome "fn f() -> i32 { while true { return 1; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "a while loop does not diverge even when its condition returns" $
    signaturesAndBodiesOutcome "fn f() -> i32 { while return 1 { }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "a while loop does not diverge even when its condition returns before its tail" $
    signaturesAndBodiesOutcome "fn f() -> i32 { while { return 1; true } { }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "a while loop after a return keeps the path diverged" $
    signaturesAndBodiesOutcome "fn f() -> i32 { return 1; while true { }; }" `shouldBe` accepted

  test "a diverging right operand of && does not make the path diverge" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let x = c && { return 1; true }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 22))

  test "a diverging right operand of || does not make the path diverge" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let x = c || { return 1; true }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 22))

  test "a diverging left operand of && or || makes the path diverge" $
    ( signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let x = { return 1; true } && c; }"
    , signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let x = { return 1; true } || c; }"
    ) `shouldBe` (accepted, accepted)

-- Bindings and patterns
patternTests : List TestResult
patternTests = Test.do
  test "unit and wildcard patterns" $
    signaturesAndBodiesOutcome "fn f() { let () = (); let _ = 5; }" `shouldBe` accepted

  test "an array pattern splits an array" $
    signaturesAndBodiesOutcome "fn f() -> bit { let [b0, b1, b2]: [bit; 3] = [0, 1, 0]; b1 }" `shouldBe` accepted

  test "an array pattern must have the array's length" $
    signaturesAndBodiesOutcome "fn f() { let [x, y] = [1, 2, 3]; }"
      `shouldBe` rejectedWith (WrongPatternArity 3 2 (spanAt 1 14))

  test "an annotated binding checks its initializer" $
    signaturesAndBodiesOutcome "fn f() { let x: bool = 5; }"
      `shouldBe` rejectedWith (TypeMismatch bool i32 (spanAt 1 24))

  test "a let naming a unit constant is an irrefutable pattern" $
    signaturesAndBodiesOutcome "const UNIT: () = (); fn f() { let UNIT = (); }" `shouldBe` accepted

  test "a constant whose type has only one value is an irrefutable pattern" $
    ( signaturesAndBodiesOutcome "const UNITS: ((), ()) = ((), ()); fn f(p: ((), ())) { let UNITS = p; }"
    , signaturesAndBodiesOutcome "const UNITS: [(); 2] = [(), ()]; fn f(p: [(); 2]) { let UNITS = p; }"
    , signaturesAndBodiesOutcome "const NONE: [i32; 0] = []; fn f(p: [i32; 0]) { let NONE = p; }"
    , signaturesAndBodiesOutcome "const NONE: [[(i32, bool); 0]; 2] = [[], []]; fn f(p: [[(i32, bool); 0]; 2]) { let NONE = p; }"
    , signaturesAndBodiesOutcome "const UNIT: &() = &(); fn f(p: &()) { let UNIT = p; }"
    , signaturesAndBodiesOutcome "const NONE: [i32; 0] = []; fn f(p: ([i32; 0], i32)) -> i32 { let (NONE, a) = p; a }"
    ) `shouldBe` (accepted, accepted, accepted, accepted, accepted, accepted)

  test "a constant whose type has more than one value is a refutable pattern" $
    ( signaturesAndBodiesOutcome "const PAIR: ((), i32) = ((), 1); fn f(p: ((), i32)) { let PAIR = p; }"
    , signaturesAndBodiesOutcome "const ONES: [i32; 1] = [1]; fn f(p: [i32; 1]) { let ONES = p; }"
    , signaturesAndBodiesOutcome "const ONE: &i32 = &1; fn f(p: &i32) { let ONE = p; }"
    , signaturesAndBodiesOutcome "const UNITS: &[()] = &[()]; fn f(p: &[()]) { let UNITS = p; }"
    ) `shouldBe`
      ( rejectedWith (RefutableBindingPattern (spanAt 1 59))
      , rejectedWith (RefutableBindingPattern (spanAt 1 53))
      , rejectedWith (RefutableBindingPattern (spanAt 1 43))
      , rejectedWith (RefutableBindingPattern (spanAt 1 50))
      )

  test "a constant-name pattern does not introduce a local" $
    bimap show (localBindingTypes "UNIT")
      (signaturesAndBodiesTables "const UNIT: () = (); fn f() -> () { let UNIT = (); UNIT }")
      `shouldBe` Right []

  test "a let naming a non-unit constant is a refutable pattern" $
    signaturesAndBodiesOutcome "const ZERO: i32 = 0; fn f() { let ZERO = 0; }"
      `shouldBe` rejectedWith (RefutableBindingPattern (spanAt 1 35))

  test "a constant name inside a tuple pattern is refutable" $
    signaturesAndBodiesOutcome "const ONE: i32 = 1; fn f() { let (a, ONE) = (2, 1); }"
      `shouldBe` rejectedWith (RefutableBindingPattern (spanAt 1 38))

  test "a constant name inside an array pattern is refutable" $
    signaturesAndBodiesOutcome "const ONE: i32 = 1; fn f() { let [a, ONE] = [2, 1]; }"
      `shouldBe` rejectedWith (RefutableBindingPattern (spanAt 1 38))

  test "a constant pattern must have the type of the value it matches" $
    signaturesAndBodiesOutcome "const UNIT: () = (); fn f() { let UNIT = 5; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 35))

  test "a diverging value, or a diverging part of a value, matches a constant pattern" $
    ( signaturesAndBodiesOutcome "const UNIT: () = (); fn f() -> i32 { let UNIT = return 1; }"
    , signaturesAndBodiesOutcome "const UNITS: ((), ()) = ((), ()); fn f() -> i32 { let UNITS = (return 1, ()); }"
    , signaturesAndBodiesOutcome "const UNITS: [(); 2] = [(), ()]; fn f() -> i32 { let UNITS = [return 1, return 2]; }"
    , signaturesAndBodiesOutcome "const UNITS: &((), ()) = &((), ()); fn f() -> i32 { let UNITS = &(return 1, ()); }"
    ) `shouldBe` (accepted, accepted, accepted, accepted)

  test "a constant pattern does not match a reference to a diverging value" $
    signaturesAndBodiesOutcome "const UNIT: &() = &(); fn f() { let UNIT = &return; }"
      `shouldBe` rejectedWith (TypeMismatch (ref never) (ref unit) (spanAt 1 37))

  test "a constant pattern that does not match every value is refutable for a diverging value too" $
    signaturesAndBodiesOutcome "const ONE: i32 = 1; fn f() { let ONE = return; }"
      `shouldBe` rejectedWith (RefutableBindingPattern (spanAt 1 34))

  test "a unit pattern must match a unit value" $
    signaturesAndBodiesOutcome "fn f() { let () = 5; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 14))

  test "a unit pattern may be nested in a tuple pattern" $
    signaturesAndBodiesOutcome "fn f() { let ((), x) = ((), 5); }" `shouldBe` accepted

  test "a nested unit pattern must match a unit component" $
    signaturesAndBodiesOutcome "fn f() { let ((), x) = (5, 5); }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "an empty array pattern leaves the element type open" $
    signaturesAndBodiesOutcome "fn f() { let [] = []; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 14))

  test "an empty array pattern matches an annotated empty array" $
    signaturesAndBodiesOutcome "fn f() { let []: [i32; 0] = []; }" `shouldBe` accepted

  test "nested tuple and array patterns split their components" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let (a, [b, c]) = (1, [2, 3]); a + b + c }" `shouldBe` accepted

  test "each binder of a nested pattern gets its component's type" $
    bimap show (\typeTables => (localBindingTypes "a" typeTables, localBindingTypes "c" typeTables))
      (signaturesAndBodiesTables "fn f() { let (a, [b, c]): (bool, [u8; 2]) = (true, [1, 2]); }")
      `shouldBe` Right ([bool], [u8])

  test "each pattern node records the type of the part it matches" $
    bimap show (\typeTables => values typeTables.patternTypes)
      (signaturesAndBodiesTables "fn f() { let (a, [_, c], ()) = (true, [1u8, 2], ()); }")
      `shouldBe` Right [tuple [bool, array u8 2, unit], bool, array u8 2, u8, u8, unit]

  test "a later use of a binder fixes the literal it was split from" $
    bimap show (\typeTables => (localBindingTypes "a" typeTables, localBindingTypes "b" typeTables))
      (signaturesAndBodiesTables "fn f() { let (a, b) = (1, 2); let c: u8 = a; }")
      `shouldBe` Right ([u8], [i32])

  test "a nested pattern must have its component's arity" $
    signaturesAndBodiesOutcome "fn f() { let ((a, b), c) = ((1, 2, 3), 4); }"
      `shouldBe` rejectedWith (WrongPatternArity 3 2 (spanAt 1 15))

  test "a tuple pattern cannot split a value that is not a tuple" $
    signaturesAndBodiesOutcome "fn f() { let (a, b) = 5; }"
      `shouldBe` rejectedWith (PatternShapeMismatch "tuple" i32 (spanAt 1 14))

  test "a tuple pattern cannot split an array" $
    signaturesAndBodiesOutcome "fn f() { let (a, b) = [1.5, 2.5]; }"
      `shouldBe` rejectedWith (PatternShapeMismatch "tuple" (array f64 2) (spanAt 1 14))

  test "an array pattern cannot split a tuple" $
    signaturesAndBodiesOutcome "fn f() { let [a, b] = (true, false); }"
      `shouldBe` rejectedWith (PatternShapeMismatch "array" (tuple [bool, bool]) (spanAt 1 14))

  test "a nested pattern must have its component's shape" $
    signaturesAndBodiesOutcome "fn f() { let (a, [b, c]) = (1, 2); }"
      `shouldBe` rejectedWith (PatternShapeMismatch "array" i32 (spanAt 1 18))

  test "a value of the wrong shape is shown with its open part as `_`" $
    signaturesAndBodiesOutcome "fn f() { let (a, b) = []; }"
      `shouldBe` rejectedWith (PatternShapeMismatch "tuple" (array unknown 0) (spanAt 1 14))

  test "an array pattern splits an array of qubits" $
    signaturesAndBodiesOutcome "fn f(qs: [qbit; 2]) -> (qbit, qbit) { let [q0, q1] = qs; (q0, q1) }" `shouldBe` accepted

  test "a value of still open type takes the pattern's shape" $
    signaturesAndBodiesOutcome "fn f(i: usize) -> u8 { let e = []; let [a, b] = e[i]; a }" `shouldBe` accepted

  test "a value of still open type takes a tuple pattern's shape" $
    signaturesAndBodiesOutcome "fn f(i: usize) -> (u8, bool) { let e = []; let (a, b) = e[i]; (a, b) }" `shouldBe` accepted

  test "the shape a pattern gives an open value sticks to it" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let e = []; let [a, b] = e[i]; let x: [bool; 3] = e[i]; }"
      `shouldBe` rejectedWith (TypeMismatch (array bool 3) (array bool 2) (spanAt 1 68))

  test "pattern parts that nothing fixes are reported at the first let whose type holds them" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let e = []; let (a, b) = e[i]; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 22))

  -- As in Rust, a diverging value takes the pattern's shape, and other code decides its parts.
  test "a diverging value matches tuple, array and unit patterns when later code decides the parts" $
    ( signaturesAndBodiesOutcome "fn f() -> i32 { let (a, [b, c], ()) = return 1; let d: (bool, i32) = (a, b); b }"
    , signaturesAndBodiesOutcome "fn f() { let (a, (b, c)) = (1, return); let d: (u8, bool) = (b, c); }"
    , signaturesAndBodiesOutcome "fn f() { let (a, (b, c)) = &(1, return); let d: (&u8, &bool) = (b, c); }"
    , signaturesAndBodiesOutcome "fn f() { let a = return; let (b, c) = a; let d: (u8, bool) = (b, c); }"
    , signaturesAndBodiesOutcome "fn f() -> i32 { let () = return 1; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted, accepted)

  test "the parts of a diverging value have the types that later code gives them" $
    bimap show (\typeTables => (localBindingTypes "a" typeTables, localBindingTypes "b" typeTables))
      (signaturesAndBodiesTables "fn f() -> i32 { let (a, b) = return 1; let c: (u8, bool) = (a, b); 2 }")
      `shouldBe` Right ([u8], [bool])

  test "parts of a diverging value that nothing decides are reported at the first let whose type holds them" $
    ( signaturesAndBodiesOutcome "fn f() { let (a, b) = return; }"
    , signaturesAndBodiesOutcome "fn f() { let (_, _) = return; }"
    , signaturesAndBodiesOutcome "fn f() -> i32 { let [] = return 1; }"
    , signaturesAndBodiesOutcome "fn f() { let (a, (b, c)) = (1, return); }"
    , signaturesAndBodiesOutcome "fn f() { let (a, (b, c)) = &(1, return); }"
    , signaturesAndBodiesOutcome "fn f() { let a = return; let (b, c) = a; }"
    ) `shouldBe`
      ( rejectedWith (CannotInferType (spanAt 1 14))
      , rejectedWith (CannotInferType (spanAt 1 14))
      , rejectedWith (CannotInferType (spanAt 1 21))
      , rejectedWith (CannotInferType (spanAt 1 14))
      , rejectedWith (CannotInferType (spanAt 1 14))
      , rejectedWith (CannotInferType (spanAt 1 14))
      )

  test "a name or a wildcard that matches a diverging value has the type `!` when nothing decides it" $
    bimap show (\typeTables => (localBindingTypes "a" typeTables, localBindingTypes "b" typeTables))
      (signaturesAndBodiesTables "fn f() -> i32 { let _ = return 1; let a = return 2; let (b, _) = (return 3, return 4); }")
      `shouldBe` Right ([never], [never])

  -- As in Rust, `!` coerces to any type, so a diverging value leaves the type of what holds it
  -- open, and that type is `!` only when no other code decides it.
  test "later code decides the type of a local that holds a diverging value" $
    ( signaturesAndBodiesOutcome "fn f() { let a = return; let b: i32 = a; }"
    , signaturesAndBodiesOutcome "fn f() { let mut a = return; a = 5; }"
    , signaturesAndBodiesOutcome "fn f() { let x = (return, ()); let y: ((), ()) = x; }"
    , signaturesAndBodiesOutcome "fn f() { let a = return; let b = [a, 1u8]; }"
    , signaturesAndBodiesOutcome "fn f() { let a = return; let b = -1 + { let c: i32 = a; c }; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted, accepted)

  test "the type that later code gives a diverging value is recorded" $
    bimap show (\typeTables => (localBindingTypes "a" typeTables, localBindingTypes "b" typeTables))
      (signaturesAndBodiesTables "fn f() -> i32 { let a = return 1; let b = (return 2, [return 3; 2]); let c: u8 = a; let d: (bool, [i64; 2]) = b; 4 }")
      `shouldBe` Right ([u8], [tuple [bool, array i64 2]])

  test "the first code that decides the type of a diverging value decides it for the rest" $
    ( signaturesAndBodiesOutcome "fn f() { let a = return; let b: i32 = a; let c: bool = a; }"
    , signaturesAndBodiesOutcome "fn f() { let mut a = return; a = 5u8; a = true; }"
    , signaturesAndBodiesOutcome "fn f() { let a = return; if a { } let b: i32 = a; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch bool i32 (spanAt 1 56))
      , rejectedWith (TypeMismatch u8 bool (spanAt 1 43))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 48))
      )

  test "a diverging value leaves the type open in every form that holds or produces it" $
    ( signaturesAndBodiesOutcome "fn f() { let a = [return]; let b: [u8; 1] = a; }"
    , signaturesAndBodiesOutcome "fn f() { let a = [return; 3]; let b: [u8; 3] = a; }"
    , signaturesAndBodiesOutcome "fn f() { let a = { return }; let b: u8 = a; }"
    , signaturesAndBodiesOutcome "fn f(c: bool) { let a = if c { return } else { return }; let b: u8 = a; }"
    , signaturesAndBodiesOutcome "fn f() { let a = loop { break (return); }; let b: u8 = a; }"
    , signaturesAndBodiesOutcome "fn f(s: [i32; 5]) { let r = (return)..; let t: &[i32] = &s[r]; }"
    , signaturesAndBodiesOutcome "fn f(s: [i32; 5]) { let r = ..(return); let t: &[i32] = &s[r]; }"
    , signaturesAndBodiesOutcome "fn f() { let a = &(return, 1); let b: &(u8, i32) = a; }"
    ) `shouldBe` (accepted, accepted, accepted, accepted, accepted, accepted, accepted, accepted)

  test "a value of type `!` itself is not left open" $
    ( signaturesAndBodiesOutcome "fn f() { let a = &return; let b: &i32 = a; }"
    , signaturesAndBodiesOutcome "fn f() { let a = &(return, 1); let b = !a.0; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch (ref i32) (ref never) (spanAt 1 41))
      , rejectedWith (CannotInferType (spanAt 1 14))
      )

  test "a tuple component that a later one makes a ! keeps that type" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let x = return; let t = (x, { let r = [&x, &return]; 1i32 }); let _: (i32, i32) = t; }"
      , "fn f() { let x = return; let mut t = (x, { let r = [&x, &return]; 1i32 }); t = (2i32, 1i32); }"
      , "fn f() { let x = return; let t = (x, { let r = [&x, &return]; 1i32 }); let y = !t.0; }"
      , "fn f() { let x = return; let t = (x, [&x, &return]); let y = !t.0; }"
      , "fn f() { let x = return; let t = (x, { let r = [&x, &return]; 1 }); let _: (i32, i32) = t; }"
      , "fn f() { let x = return; let t = (x, { let r = [&x, &return]; 1 }); let y = !t.0; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (tuple [i32, i32]) (tuple [never, i32]) (spanAt 1 92))
      , rejectedWith (TypeMismatch never i32 (spanAt 1 81))
      , accepted
      , accepted
      , rejectedWith (TypeMismatch (tuple [i32, i32]) (tuple [never, i32]) (spanAt 1 89))
      , accepted
      ]

  test "a tuple component that an earlier one makes a ! takes its type from other code" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let x = return; let t = ({ let r = [&x, &return]; 1i32 }, x); let _: (i32, i32) = t; }"
      , "fn f() { let x = return; let t = ({ let r = [&x, &return]; 1i32 }, x); let y = !t.1; }"
      ] `shouldBe`
      [ accepted
      , rejectedWith (CannotInferType (spanAt 1 30))
      ]

  test "a local assigned a diverging value has the type `!` when nothing else decides it" $
    ( signaturesAndBodiesOutcome "fn f() { let a; a = return; }"
    , signaturesAndBodiesOutcome "fn f() { let a; a = return; let b: i32 = a; }"
    , signaturesAndBodiesOutcome "fn f() { let a; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , rejectedWith (CannotInferType (spanAt 1 14))
      )

  test "an array element of open type that is joined with a diverging value has the type `!` when nothing decides it" $
    ( signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let a = [return, v[i]]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let a = [v[i], return]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let r = (return)..v[i]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let v = []; let a = [v[i]]; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , accepted
      , rejectedWith (CannotInferType (spanAt 1 22))
      )

  test "a mismatch shows the parts of a diverging value that nothing has decided as `!`" $
    ( signaturesAndBodiesOutcome "fn f() { let x: i32 = (return, true); }"
    , signaturesAndBodiesOutcome "fn f() { let y = [return]; let x: i32 = y; }"
    , signaturesAndBodiesOutcome "fn f() { let x = !(return, 1); }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch i32 (tuple [never, bool]) (spanAt 1 23))
      , rejectedWith (TypeMismatch i32 (array never 1) (spanAt 1 41))
      , rejectedWith (InvalidUnaryOperand "!" (tuple [never, i32]) (spanAt 1 18))
      )

  test "a reference to a diverging value does not take the pattern's shape" $
    signaturesAndBodiesOutcome "fn f() { let (a, b) = &return; }"
      `shouldBe` rejectedWith (PatternShapeMismatch "tuple" (ref never) (spanAt 1 14))

  -- As in Rust, a tuple, array or unit pattern looks through the references around its value.
  test "a tuple pattern on a reference binds references to the components" $
    ( bimap show (\typeTables => (localBindingTypes "a" typeTables, localBindingTypes "b" typeTables))
        (signaturesAndBodiesTables "fn f(p: &(i32, bool)) { let (a, b) = p; }")
    , bimap show (\typeTables => (localBindingTypes "a" typeTables, localBindingTypes "b" typeTables))
        (signaturesAndBodiesTables "fn f(p: &mut (i32, bool)) { let (a, b) = p; *a = 1; }")
    ) `shouldBe` (Right ([ref i32], [ref bool]), Right ([refMut i32], [refMut bool]))

  test "an array pattern on a reference binds references to the elements" $
    bimap show (\typeTables => (localBindingTypes "a" typeTables, localBindingTypes "b" typeTables))
      (signaturesAndBodiesTables "fn f(p: &[u8; 2]) { let [a, b] = p; }")
      `shouldBe` Right ([ref u8], [ref u8])

  test "a name behind both kinds of references binds a shared reference" $
    bimap show (\typeTables => (localBindingTypes "a" typeTables, localBindingTypes "b" typeTables))
      (signaturesAndBodiesTables "fn f(p: &mut (&(i32, i32), i32), q: &(&mut (i32, i32), i32)) { let ((a, _), _) = p; let ((b, _), _) = q; }")
      `shouldBe` Right ([ref i32], [ref i32])

  test "a component that is a reference itself is bound behind another reference" $
    bimap show (localBindingTypes "a") (signaturesAndBodiesTables "fn f(p: &(&mut i32, i32)) { let (a, _) = p; }")
      `shouldBe` Right [ref (refMut i32)]

  test "each pattern node behind a reference records the reference to its part" $
    bimap show (\typeTables => values typeTables.patternTypes)
      (signaturesAndBodiesTables "fn f(p: &(bool, [u8; 2], ())) { let (a, [_, c], ()) = p; }")
      `shouldBe` Right [ref (tuple [bool, array u8 2, unit]), ref bool, ref (array u8 2), ref u8, ref u8, ref unit]

  test "a pattern splits each element that a for loop borrows" $
    signaturesAndBodiesOutcome "fn f(ps: &[(i32, bool)], ms: &mut [(i32, bool)]) -> i32 { let mut s = 0; for p in ps { let (a, b) = p; if *b { s += a; } } for m in ms { let (a, b) = m; *a += 1; *b = false; } s }"
      `shouldBe` accepted

  test "a pattern on a qbit reference binds a qbit reference to each qubit" $
    bimap show (\typeTables => (localBindingTypes "q" typeTables, localBindingTypes "x" typeTables))
      (signaturesAndBodiesTables "fn g(q: &qbit) {} fn f(p: &(qbit, i32)) { let (q, x) = p; g(q); }")
      `shouldBe` Right ([qbitRef], [ref i32])

  test "a unit pattern looks through references, and a constant pattern compares the part itself" $
    signaturesAndBodiesOutcome "const UNIT: () = (); fn f(p: &((), i32)) { let () = & &(); let (UNIT, x) = p; }" `shouldBe` accepted

  test "a borrowed value of still open type takes the pattern's shape" $
    bimap show (localBindingTypes "e") (signaturesAndBodiesTables "fn f(i: usize) { let e = []; let (a, b) = &e[i]; let x: &u8 = a; let y: &bool = b; }")
      `shouldBe` Right [array (tuple [u8, bool]) 0]

  test "a constant pattern does not look through a reference" $
    signaturesAndBodiesOutcome "const UNIT: () = (); fn f() { let UNIT = &(); }"
      `shouldBe` rejectedWith (TypeMismatch (ref unit) unit (spanAt 1 35))

  test "a name that a pattern binds to a reference cannot be mut" $
    signaturesAndBodiesOutcome "fn f(p: &(i32, i32)) { let (a, mut b) = p; }"
      `shouldBe` rejectedWith (UnsupportedFeature "mut on a name that a pattern binds to a reference" (spanAt 1 32))

  -- A name bound to a `&mut` that way borrows mutably, as an explicit `&mut` of the part does.
  test "a pattern cannot borrow a part mutably through a shared reference" $
    ( signaturesAndBodiesOutcome "fn f(rs: &[&mut (i32, i32)]) { let (a, _) = rs[0]; *a = 3; }"
    , signaturesAndBodiesOutcome "fn f(rs: &[&mut [i32; 2]]) { let [_, b] = rs[0]; }"
    , signaturesAndBodiesOutcome "fn f(r: & &mut (i32, i32)) { let (a, _) = *r; }"
    , signaturesAndBodiesOutcome "fn f(r: &(&mut (i32, i32), i32)) { let (a, _) = r.0; }"
    , signaturesAndBodiesOutcome "fn f(r: &(&mut (i32, i32), i32)) { let ((a, _), _) = *r; }"
    , signaturesAndBodiesOutcome "fn f(r: &((&mut (i32, i32), i32), i32)) { let ((a, _), _): (&mut (i32, i32), i32) = r.0; }"
    ) `shouldBe`
      ( rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 37))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 38))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 35))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 41))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 42))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 49))
      )

  test "a pattern cannot borrow a part mutably through a qbit reference" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, &mut (i32, i32))) { let (a, _) = p.1; *a = 3; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 42))

  test "a pattern that borrows no part mutably may match a value behind a shared reference" $
    ( signaturesAndBodiesOutcome "fn f(rs: &[&mut (i32, i32)]) { let (_, _) = rs[0]; }"
    , signaturesAndBodiesOutcome "fn f(rs: &[&mut ((), i32)]) { let ((), _) = rs[0]; }"
    , bimap show (localBindingTypes "a") (signaturesAndBodiesTables "fn f(rs: &[&mut (&(i32, i32), i32)]) { let ((a, _), _) = rs[0]; }")
    , bimap show (localBindingTypes "a") (signaturesAndBodiesTables "fn f(r: &(&mut (i32, i32), i32)) { let ((_, _), a) = *r; }")
    ) `shouldBe` (accepted, accepted, Right [ref i32], Right [i32])

  test "a pattern may borrow a part mutably through mutable references" $
    signaturesAndBodiesOutcome "fn f(rs: &mut [&mut (i32, i32)]) { let (a, _) = rs[0]; *a = 3; }" `shouldBe` accepted

  test "a tuple pattern on a reference must have the tuple's arity" $
    signaturesAndBodiesOutcome "fn f(p: &(i32, i32)) { let (a, b, c) = p; }"
      `shouldBe` rejectedWith (WrongPatternArity 2 3 (spanAt 1 28))

  test "a tuple pattern cannot split a reference to a value that is not a tuple" $
    signaturesAndBodiesOutcome "fn f(p: &i32) { let (a, b) = p; }"
      `shouldBe` rejectedWith (PatternShapeMismatch "tuple" (ref i32) (spanAt 1 21))

  test "an array pattern cannot split a slice, whose length is not known" $
    signaturesAndBodiesOutcome "fn f(p: &[i32]) { let [a, b] = p; }"
      `shouldBe` rejectedWith (PatternShapeMismatch "array" (ref (slice i32)) (spanAt 1 23))

  test "a shared reference that a pattern bound cannot be written through" $
    signaturesAndBodiesOutcome "fn f(p: &(i32, i32)) { let (a, b) = p; *a = 1; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 40))

-- Constant initializers
constantInitializerTests : List TestResult
constantInitializerTests = Test.do
  test "a constant initializer is checked against its type" $
    signaturesAndBodiesOutcome "const FIVE: i32 = true;"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 19))

  test "a constant initializer's literal must fit its type" $
    signaturesAndBodiesOutcome "const SMALL: u8 = 300;"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 300 u8 (spanAt 1 19))

  test "a constant array initializer must have the declared length" $
    signaturesAndBodiesOutcome "const A: [i32; 3] = [1, 2];"
      `shouldBe` rejectedWith (TypeMismatch (array i32 3) (array i32 2) (spanAt 1 21))

-- Allocation and measurement (spec §10, §43)
qubitAllocationTests : List TestResult
qubitAllocationTests = Test.do
  test "qalloc returns a qubit and qalloc(n) an array of qubits" $
    signaturesAndBodiesOutcome "fn f() { let q: qbit = qalloc(); let qs: [qbit; 3] = qalloc(3); let r = qalloc(); let rs = qalloc(2); discard(q); discard(qs); discard(r); discard(rs); }"
      `shouldBe` accepted

  test "a qalloc count must equal the annotated length" $
    signaturesAndBodiesOutcome "fn f() { let qs: [qbit; 2] = qalloc(3); discard(qs); }"
      `shouldBe` rejectedWith (TypeMismatch (array linearQbit 2) (array linearQbit 3) (spanAt 1 30))

  test "a constant may be a qalloc count" $
    signaturesAndBodiesOutcome "const N: u32 = 2; fn f() { let qs: [qbit; 2] = qalloc(N as usize); discard(qs); }"
      `shouldBe` accepted

  test "a qalloc count must have type usize" $
    signaturesAndBodiesOutcome "const N: i64 = 2; fn f() { let qs = qalloc(N); discard(qs); }"
      `shouldBe` rejectedWith (IncorrectArrayLengthType i64 (spanAt 1 44))

  test "a qalloc count of another type is reported at the count" $
    map signaturesAndBodiesOutcome
      [ "fn f() { qalloc(3u8); }"
      , "fn f() { qalloc(true); }" ]
      `shouldBe`
      [ rejectedWith (IncorrectArrayLengthType u8 (spanAt 1 17))
      , rejectedWith (IncorrectArrayLengthType bool (spanAt 1 17)) ]

  test "a qalloc count may be any constant expression" $
    map signaturesAndBodiesOutcome
      [ "const N: usize = 2; fn f() { let qs: [qbit; 5] = qalloc(N * 2 + 1); }"
      , "fn f() { let qs: [qbit; 2] = qalloc(len([7, 8])); }"
      , "fn f() { let qs: [qbit; 0] = qalloc(0); }" ]
      `shouldBe` replicate 3 accepted

  test "a qalloc count may use a constant or call a const fn declared later" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let qs: [qbit; 3] = qalloc(N); } const N: usize = 3;"
      , "fn f() { let qs: [qbit; 4] = qalloc(two() + 2); } const fn two() -> usize { 2 }" ]
      `shouldBe` replicate 2 accepted

  test "break, continue and return cannot leave a qalloc count" $
    map signaturesAndBodiesOutcome
      [ "fn f() { loop { let qs = qalloc({ break; 3 }); } }"
      , "fn f() { loop { let qs = qalloc({ continue; 3 }); } }"
      , "fn f() { let qs = qalloc({ return; 3 }); }" ]
      `shouldBe`
      [ rejectedWith (InvalidConstantControlFlow "break" (spanAt 1 35))
      , rejectedWith (InvalidConstantControlFlow "continue" (spanAt 1 35))
      , rejectedWith (InvalidConstantControlFlow "return" (spanAt 1 28)) ]

  test "a qalloc call records its form and how its count is passed" $
    map (\program => bimap show describeCallResolutions (signaturesAndBodiesTables program))
      [ "fn f() { qalloc(); }"
      , "fn f() { qalloc(1 + 2); }" ]
      `shouldBe`
      [ Right ["builtin on one qubit, arguments []"]
      , Right ["builtin on an array of 3 qubits, arguments [\"by value\"]"] ]

  test "measr consumes or borrows a qubit and returns a bit" $
    signaturesAndBodiesOutcome "fn f() -> (bit, bit) { let q = qalloc(); let r = qalloc(); let b: bit = measr(&q); let c: bit = measr(q); let d = measr(r); (b, c) }"
      `shouldBe` accepted

  test "measr of several qubits returns a tuple of bits" $
    signaturesAndBodiesOutcome "fn f() -> (bit, bit, bit) { let q1 = qalloc(); let q2 = qalloc(); let q3 = qalloc(); measr(q1, q2, q3) }"
      `shouldBe` accepted

  test "measr of a qubit array returns an array of bits" $
    signaturesAndBodiesOutcome "fn f() -> [bit; 3] { let qs: [qbit; 3] = qalloc(3); let bs: [bit; 3] = measr(&qs); measr(qs) }"
      `shouldBe` accepted

  test "several qubits give a tuple, which is not an array, and an array of qubits gives an array" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: qbit, b: qbit, c: qbit) { let (x, y, z): (bit, bit, bit) = measr(&a, &b, &c); }"
      , "fn f(a: qbit, b: qbit, c: qbit) { let bs: [bit; 3] = measr(&a, &b, &c); }"
      , "fn f(qs: [qbit; 2]) { let bs: (bit, bit) = measr(qs); }"
      , "fn f(a: qbit, b: qbit) { let qs: [qbit; 2] = reset(a, b); }"
      , "fn f(qs: [qbit; 2]) { let (a, b): (qbit, qbit) = reset(qs); }" ]
      `shouldBe`
      [ accepted
      , rejectedWith (TypeMismatch (array bit 3) (tuple [bit, bit, bit]) (spanAt 1 54))
      , rejectedWith (TypeMismatch (tuple [bit, bit]) (array bit 2) (spanAt 1 44))
      , rejectedWith (TypeMismatch (array linearQbit 2) (tuple [linearQbit, linearQbit]) (spanAt 1 46))
      , rejectedWith (TypeMismatch (tuple [linearQbit, linearQbit]) (array linearQbit 2) (spanAt 1 50)) ]

  test "an array pattern can split measured bits" $
    signaturesAndBodiesOutcome "fn f() -> bit { let qs = qalloc(3); let [b0, b1, b2]: [bit; 3] = measr(qs); b0 }"
      `shouldBe` accepted

  test "a measurement is a bit, not a bool" $
    signaturesAndBodiesOutcome "fn f() -> bool { let q = qalloc(); measr(q) }"
      `shouldBe` rejectedWith (TypeMismatch bool bit (spanAt 1 36))

  test "measr's qubit arguments are all owned or all borrowed" $
    signaturesAndBodiesOutcome "fn f(a: qbit, b: &qbit) { let (x, y) = measr(a, b); }"
      `shouldBe` rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 49))

-- Qubit quantum usage qualifiers (spec §12)
quantumUsageTests : List TestResult
quantumUsageTests = Test.do
  test "a linear qualifier needs a qubit" $
    signaturesAndBodiesOutcome "fn f() { let linear x: i32 = 1; }"
      `shouldBe` rejectedWith (InvalidQuantumQualifier "linear" i32 (spanAt 1 14))

  test "a scratch binding is unsupported in stage 1" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let scratch r = q; }"
      `shouldBe` rejectedWith (UnsupportedFeature "scratch" (spanAt 1 21))

  test "an affine binding without an annotation is unsupported in stage 1" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let affine r = q; }"
      `shouldBe` rejectedWith (UnsupportedFeature "affine" (spanAt 1 21))

  test "an affine binding with a qubit annotation is unsupported in stage 1" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let affine r: qbit = q; }"
      `shouldBe` rejectedWith (UnsupportedFeature "affine" (spanAt 1 21))

  test "an auto-uncompute initializer is unsupported in stage 1" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let r: qbit := q; }"
      `shouldBe` rejectedWith (UnsupportedFeature ":=" (spanAt 1 29))

  test "a linear qualifier accepts a qubit binding" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> qbit { let linear r = q; r }" `shouldBe` accepted

  test "a linear qualifier accepts a binding whose type contains a qubit" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> (qbit, i32) { let linear t = (q, 1); t }" `shouldBe` accepted

  test "a linear qualifier does not accept a qubit reference" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let linear r = q; }"
      `shouldBe` rejectedWith (InvalidQuantumQualifier "linear" qbitRef (spanAt 1 22))

  test "a linear qualifier is checked against the binding's defaulted type" $
    signaturesAndBodiesOutcome "fn f() { let linear x = 5; }"
      `shouldBe` rejectedWith (InvalidQuantumQualifier "linear" i32 (spanAt 1 14))

  test "a linear qualifier is checked in turn with the other deferred type rules" $
    (signaturesAndBodiesOutcome "fn f() { let linear n = 5; let b = 1; let c = b + b; let d: bit = c; }", signaturesAndBodiesOutcome "fn f() { let b = 1; let c = b + b; let linear n = 5; let d: bit = c; }")
      `shouldBe` (rejectedWith (InvalidQuantumQualifier "linear" i32 (spanAt 1 14)), rejectedWith (InvalidBinaryOperands "+" bit bit (spanAt 1 29)))

  test "an affine qualifier written in a let annotation is unsupported in stage 1" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let r: affine qbit = q; }"
      `shouldBe` rejectedWith (UnsupportedFeature "affine" (spanAt 1 24))

  test "a local without an owned qubit is not a qubit local" $
    bimap show (\typeTables => (localBindingStorageDescriptions "x" typeTables, localBindingStorageDescriptions "r" typeTables))
      (signaturesAndBodiesTables "fn f(q: &qbit) { let x = 5; let r = q; }")
      `shouldBe` Right (["not a qubit local"], ["not a qubit local"])

  test "a local that holds an owned qubit gets qubit storage" $
    bimap show (\typeTables => (localBindingStorageDescriptions "r" typeTables, localBindingStorageDescriptions "t" typeTables))
      (signaturesAndBodiesTables "fn f(q: qbit) -> (qbit, i32) { let r = q; let t = (r, 1); t }")
      `shouldBe` Right (["qubit storage without automatic cleanup"], ["qubit storage without automatic cleanup"])

  test "discard takes owned qubits only" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { discard(q); }"
      `shouldBe` rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 26))

||| The number of `Reborrow` coercions recorded, those of places without a name included.
numberOfReborrows : TypeTables -> Nat
numberOfReborrows typeTables = length (filter isReborrow (concat (values typeTables.coercions)))
  where
    isReborrow : Coercion -> Bool
    isReborrow Reborrow = True
    isReborrow _ = False

||| Whether the only coercions recorded are one `Reborrow` at each of two nodes.
twoNodesRecordOneReborrowEach : TypeTables -> Bool
twoNodesRecordOneReborrowEach typeTables =
  case values typeTables.coercions of
    [[Reborrow], [Reborrow]] => True
    _ => False

||| The types recorded for the expressions that are a function, a gate or a reference to one,
||| in node order. The type of a call's callee is among them.
callableTypesOfExpressions : TypeTables -> List LeafType
callableTypesOfExpressions typeTables = filter isCallable (values typeTables.expressionTypes)
  where
    isCallable : LeafType -> Bool
    isCallable expressionType =
      case expressionType of
        LeafFunctionType _ _ _ _ => True
        LeafGateType _ _ _ => True
        LeafReferenceType _ referencedType => isCallable referencedType
        _ => False

-- Gates (spec §13, §14)
gateTests : List TestResult
gateTests = Test.do
  test "an owned gate call returns its qubit" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> qbit { let q: qbit = H(q); let linear q: qbit = H(q); let q = H(q); q }"
      `shouldBe` accepted

  test "a borrowed gate call returns unit" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let u: () = H(q); }" `shouldBe` accepted

  test "every single-qubit gate has owned and borrowed forms" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> qbit { let q = I(q); let q = X(q); let q = Y(q); let q = Z(q); let q = H(q); let q = S(q); let q = SDG(q); let q = T(q); let q = TDG(q); let q = SX(q); let q = SXDG(q); I(&q); X(&q); Y(&q); Z(&q); H(&q); S(&q); SDG(&q); T(&q); TDG(&q); SX(&q); SXDG(&q); q }"
      `shouldBe` accepted

  test "parametric single-qubit gates take their angles before the qubit" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> qbit { let q = RX(1.0, q); let q = RY(1.0, q); let q = RZ(1.0, q); let q = U(1.0, 2.0, 3.0, q); let q = U1(1.0, q); let q = U2(1.0, 2.0, q); let q = U3(1.0, 2.0, 3.0, q); let q = P(1.0, q); U3(1.0, 2.0, 3.0, &q); q }"
      `shouldBe` accepted

  test "two-qubit gates return both qubits" $
    signaturesAndBodiesOutcome "fn f(q0: qbit, q1: qbit) -> (qbit, qbit) { let (q0, q1) = CNOT(q0, q1); let (q0, q1) = CX(q0, q1); let (q0, q1) = CY(q0, q1); let (q0, q1) = CZ(q0, q1); let (q0, q1) = CH(q0, q1); let (q0, q1) = CS(q0, q1); let (q0, q1) = CSDG(q0, q1); let (q0, q1) = CT(q0, q1); let (q0, q1) = CTDG(q0, q1); let (q0, q1) = CSX(q0, q1); let (q0, q1) = CSXDG(q0, q1); let (q0, q1) = SWAP(q0, q1); CX(&q0, &q1); (q0, q1) }"
      `shouldBe` accepted

  test "parametric two-qubit gates take their angles first" $
    signaturesAndBodiesOutcome "fn f(q0: qbit, q1: qbit) -> (qbit, qbit) { let (q0, q1) = CRX(1.0, q0, q1); let (q0, q1) = CRY(1.0, q0, q1); let (q0, q1) = CRZ(1.0, q0, q1); let (q0, q1) = CU1(1.0, q0, q1); let (q0, q1) = CU2(1.0, 2.0, q0, q1); let (q0, q1) = CU3(1.0, 2.0, 3.0, q0, q1); let (q0, q1) = CU(1.0, 2.0, 3.0, 4.0, q0, q1); let (q0, q1) = CP(1.0, q0, q1); let (q0, q1) = RXX(1.0, q0, q1); let (q0, q1) = RYY(1.0, q0, q1); let (q0, q1) = RZZ(1.0, q0, q1); let (q0, q1) = RZX(1.0, q0, q1); (q0, q1) }"
      `shouldBe` accepted

  test "three-qubit gates return all three qubits" $
    signaturesAndBodiesOutcome "fn f(q0: qbit, q1: qbit, q2: qbit) -> (qbit, qbit, qbit) { let (q0, q1, q2) = CCX(q0, q1, q2); let (q0, q1, q2) = CSWAP(q0, q1, q2); CCX(&q0, &q1, &q2); (q0, q1, q2) }"
      `shouldBe` accepted

  test "the global phase gate takes only an angle and returns unit" $
    signaturesAndBodiesOutcome "fn f() { let u: () = GPHASE(1.0); GPHASE(turns(1, 4)); }"
      `shouldBe` accepted

  test "the global phase gate takes no qubit" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { GPHASE(1.0, q); }"
      `shouldBe` rejectedWith (WrongArgumentCount 1 2 (spanAt 1 18))

  test "a gate takes its declared number of qubits" $
    signaturesAndBodiesOutcome "fn f(q0: qbit, q1: qbit) -> qbit { H(q0, q1) }"
      `shouldBe` rejectedWith (WrongArgumentCount 1 2 (spanAt 1 36))

  test "a gate's qubit arguments are all owned or all borrowed" $
    signaturesAndBodiesOutcome "fn f(q0: &qbit, q1: qbit) -> qbit { CX(q0, q1); q1 }"
      `shouldBe` rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 44))

  test "a qubit reference selects the borrowed form" $
    signaturesAndBodiesOutcome "fn apply_gate(q: &qbit) { H(q); }" `shouldBe` accepted

  test "a gate does not accept a classical argument" $
    signaturesAndBodiesOutcome "fn f(x: &i32) { H(x); }"
      `shouldBe` rejectedWith (TypeMismatch qbitRef (ref i32) (spanAt 1 19))

  test "a gate angle cannot be a boolean" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { RX(true, q); }"
      `shouldBe` rejectedWith (TypeMismatch angle64 bool (spanAt 1 21))

  test "a gate angle cannot be an integer literal" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { RX(1, q); }"
      `shouldBe` rejectedWith (TypeMismatch angle64 i32 (spanAt 1 21))

  test "parametric single-qubit gates have borrowed forms" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { RX(1.0, q); RY(1.0, q); RZ(1.0, q); U1(1.0, q); U2(1.0, 2.0, q); U3(1.0, 2.0, 3.0, q); P(1.0, q); }"
      `shouldBe` accepted

  test "two-qubit gates have borrowed forms" $
    signaturesAndBodiesOutcome "fn f(a: &qbit, b: &qbit) { CNOT(a, b); CX(a, b); CY(a, b); CZ(a, b); CH(a, b); CS(a, b); CSDG(a, b); CT(a, b); CTDG(a, b); CSX(a, b); CSXDG(a, b); SWAP(a, b); }"
      `shouldBe` accepted

  test "parametric two-qubit gates have borrowed forms" $
    signaturesAndBodiesOutcome "fn f(a: &qbit, b: &qbit) { CRX(1.0, a, b); CRY(1.0, a, b); CRZ(1.0, a, b); CU1(1.0, a, b); CU2(1.0, 2.0, a, b); CU3(1.0, 2.0, 3.0, a, b); CU(1.0, 2.0, 3.0, 4.0, a, b); CP(1.0, a, b); RXX(1.0, a, b); RYY(1.0, a, b); RZZ(1.0, a, b); RZX(1.0, a, b); }"
      `shouldBe` accepted

  test "a gate angle may be a float literal, an angle, a converted float, a turns call or a param" $
    signaturesAndBodiesOutcome "fn f(q: &qbit, a32: angle32, a64: angle64, x: f32, y: f64) { RX(a32, q); RX(a64, q); RX(0.5, q); RX(-a64, q); RX(x as angle32, q); RX(y as angle64, q); RX(turns(1, 4), q); let theta = Param(\"theta\"); U1(theta, q); }"
      `shouldBe` accepted

  test "a turns call that is a gate angle is an angle32" $
    bimap show callableTypesOfExpressions (signaturesAndBodiesTables "fn f(q: &qbit) { RX(turns(1, 4), q); }")
      `shouldBe` Right [fnType EffectUnitary [angle32, qbitRef] unit, fnType EffectClassical [i64, i64] angle32]

  test "a gate does not convert an f32 or f64 value to an angle" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit, x: f32) { RX(x, q); }"
      , "fn f(q: &qbit, x: f64) { RX(x, q); }"
      , "fn f(q: &qbit) { RX(0.5f32, q); }"
      , "fn f(q: &qbit, x: &angle64) { RX(x, q); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch angle64 f32 (spanAt 1 29)), rejectedWith (TypeMismatch angle64 f64 (spanAt 1 29)), rejectedWith (TypeMismatch angle64 f32 (spanAt 1 21))
      , rejectedWith (TypeMismatch angle64 (ref angle64) (spanAt 1 34)) ]

  test "a type is expected of a gate angle, so a negated block may not hold a reference" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit, a: &angle64) { RX(-a, q); RX(-{ *a }, q); }"
      , "fn f(q: &qbit, a: &angle64) { RX(-{ a }, q); }" ]
      `shouldBe`
      [ accepted, rejectedWith (TypeMismatch (ref angle64) angle64 (spanAt 1 34)) ]

  test "an open float argument becomes angle64 at the gate call" $
    bimap show (localBindingTypes "a") (signaturesAndBodiesTables "fn f(q: &qbit) { let a = 0.5; RX(a, q); }")
      `shouldBe` Right [angle64]

  test "a negated literal, a sum of literals and a block are angle64 angles of a gate" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit) { RX(-0.5, q); }"
      , "fn f(q: &qbit) { RX(0.5 + 0.25, q); }"
      , "fn f(q: &qbit) { RX({ 0.5 }, q); }" ]
      `shouldBe` replicate 3 (Right [fnType EffectUnitary [angle64, qbitRef] unit])

  test "a gate angle whose type is open waits for later code to decide it" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit, xs: &[angle32]) { let j = &(!0); RX(xs[!j], q); let _: &usize = j; }"
      , "fn f(q: &qbit, xs: &[param]) { let j = &(!0); RX(xs[!j], q); let _: &usize = j; }"
      , "fn f(q: &qbit, xs: &[angle64]) { let j = &(!0); RX(xs[!j], q); let _: &usize = j; }"
      , "fn f(q: &qbit, xs: &[angle32], a: angle32) { let j = &(!0); RX(xs[!j] + a, q); let _: &usize = j; }"
      , "fn f(q: &qbit, a: param, i: usize) { let mut v = []; RX(v[i], q); v = [a; 0]; }"
      , "fn f(q: &qbit, a: angle32) { let theta; RX(theta, q); theta = a; }"
      , "fn f(p: &qbit, q: &qbit, xs: &[angle32]) { let j = &(!0); let g = CU3; g(xs[!j], 0.5, 0.25, p, q); let _: &usize = j; }" ]
      `shouldBe` replicate 7 accepted

  test "the angle parameter of a gate has the type that later code gives the argument" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit, xs: &[angle32]) { let j = &(!0); RX(xs[!j], q); let _: &usize = j; }"
      , "fn f(q: &qbit, xs: &[param]) { let j = &(!0); RX(xs[!j], q); let _: &usize = j; }"
      , "fn f(q: &qbit, i: usize) { let mut v = []; RX(v[i], q); v = [0.5; 0]; }"
      , "fn f(q: &qbit) { let v = return; RX(v, q); }" ]
      `shouldBe`
      [ Right [fnType EffectUnitary [angle32, qbitRef] unit]
      , Right [fnType EffectUnitary [param, qbitRef] unit]
      , Right [fnType EffectUnitary [angle64, qbitRef] unit]
      , Right [fnType EffectUnitary [angle64, qbitRef] unit] ]

  test "a gate angle that later code gives another type is a mismatch at the argument" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit, xs: &[f64]) { let j = &(!0); RX(xs[!j], q); let _: &usize = j; }"
      , "fn f(q: &qbit, xs: &[&angle32]) { let j = &(!0); RX(xs[!j], q); let _: &usize = j; }"
      , "fn f(q: &qbit, i: usize) { let mut v = []; RX(v[i], q); v = [true; 0]; }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch angle64 f64 (spanAt 1 48))
      , rejectedWith (TypeMismatch angle64 (ref angle32) (spanAt 1 53))
      , rejectedWith (TypeMismatch angle64 bool (spanAt 1 47)) ]

  test "a gate angle whose type nothing decides cannot be inferred" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit, i: usize) { let v = []; RX(v[i], q); }"
      , "fn f(q: &qbit) { let theta; RX(theta, q); }" ]
      `shouldBe` [rejectedWith (CannotInferType (spanAt 1 32)), rejectedWith (CannotInferType (spanAt 1 22))]

  test "the callee of a gate call has the function type of that call" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit) { H(q); }"
      , "fn f(q: qbit) -> qbit { H(q) }"
      , "fn f(a: qbit, b: qbit) -> (qbit, qbit) { CX(a, b) }"
      , "fn f(q: &qbit, a: angle32, p: param) { U3(a, 0.5, p, q); }"
      , "fn f(p: param) { let u: () = GPHASE(p); }" ]
      `shouldBe`
      [ Right [fnType EffectUnitary [qbitRef] unit], Right [fnType EffectUnitary [linearQbit] linearQbit]
      , Right [fnType EffectUncompsafe [linearQbit, linearQbit] (tuple [linearQbit, linearQbit])], Right [fnType EffectUnitary [angle32, angle64, param, qbitRef] unit]
      , Right [fnType EffectUnitary [param] unit] ]

  test "a gate call records the gate and how each argument is passed" $
    map (\program => bimap show describeCallResolutions (signaturesAndBodiesTables program))
      [ "fn f(q: qbit) -> qbit { H(q) }"
      , "fn f(q: qbit) -> qbit { H(&q); q }"
      , "fn f(a: &qbit, b: &qbit) { CU1(0.5, a, b); }"
      , "fn f(q: &qbit) { let h = H; h(q); }" ]
      `shouldBe`
      [ Right ["function H, arguments [\"by value\"]"], Right ["function H, arguments [\"threaded\"]"]
      , Right ["function CU1, arguments [\"by value\", \"threaded\", \"threaded\"]"], Right ["function value, arguments [\"threaded\"]"] ]

  test "a gate held by a value takes the form that each call selects and keeps its gate type" $
    bimap show (\typeTables => (localBindingTypes "g" typeTables, callableTypesOfExpressions typeTables))
      (signaturesAndBodiesTables "fn f(q: qbit) -> qbit { let g = X; g(&q); g(q) }")
      `shouldBe` Right
        ( [gateType 0 1 EffectUncompsafe]
        , [gateType 0 1 EffectUncompsafe, fnType EffectUncompsafe [qbitRef] unit, fnType EffectUncompsafe [linearQbit] linearQbit] )

  test "a gate can be called from a block, a tuple, an array and a loop" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit) { let u: () = { H }(q); }"
      , "fn f(q: &qbit) { let t = (H, 1); t.0(q); }"
      , "fn f(q: &qbit) { for g in [H, X, Y] { g(q); } }"
      , "fn f(q: &qbit) { let g = loop { break RX; }; g(0.5, q); }" ]
      `shouldBe` replicate 4 accepted

  test "a gate behind references can be called, and its callee keeps the references" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit) { (&H)(q); }"
      , "fn f(q: qbit) -> qbit { let g = H; let r = &g; let s = &r; s(q) }" ]
      `shouldBe`
      [ Right [ref (fnType EffectUnitary [qbitRef] unit), gateType 0 1 EffectUnitary]
      , Right [gateType 0 1 EffectUnitary, ref (gateType 0 1 EffectUnitary), gateType 0 1 EffectUnitary, ref (ref (gateType 0 1 EffectUnitary)), ref (gateType 0 1 EffectUnitary), ref (ref (fnType EffectUnitary [linearQbit] linearQbit))] ]

  test "the callee of a gate call behind a mutable reference keeps that reference" $
    bimap show callableTypesOfExpressions (signaturesAndBodiesTables "fn f(q: &qbit) { let mut g = H; let r = &mut g; r(q); }")
      `shouldBe` Right [gateType 0 1 EffectUnitary, refMut (gateType 0 1 EffectUnitary), gateType 0 1 EffectUnitary, refMut (fnType EffectUnitary [qbitRef] unit)]

  test "a gate's angles count as arguments, and their number is checked before their types" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit) { RX(q); }"
      , "fn f(q: &qbit) { let g = CU1; g(true, q); }"
      , "fn f() { H(); }" ]
      `shouldBe`
      [ rejectedWith (WrongArgumentCount 2 1 (spanAt 1 18)), rejectedWith (WrongArgumentCount 3 2 (spanAt 1 31)), rejectedWith (WrongArgumentCount 1 0 (spanAt 1 10)) ]

  test "the arguments of a gate are checked in order" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit) { CU2(true, 1, 5, q); }"
      , "fn f(q: &qbit) { CU2(0.5, 1, 5, q); }"
      , "fn f(q: &qbit) { CU2(0.5, 0.5, 5, q); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch angle64 bool (spanAt 1 22)), rejectedWith (TypeMismatch angle64 i32 (spanAt 1 27)), rejectedWith (TypeMismatch linearQbit i32 (spanAt 1 32)) ]

  test "the first qubit argument selects the form that the later ones must have" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: qbit, b: &qbit) { CX(a, b); }"
      , "fn f(a: &qbit, b: &qbit, c: qbit) { CCX(a, b, c); }"
      , "fn f(a: qbit, b: qbit, c: qbit) { CCX(a, &b, c); }"
      , "fn f(c: bool, a: &qbit, b: &qbit, d: qbit) { CX(a, if c { b } else { d }); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 33)), rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 47))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 42)), rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 70)) ]

  test "the form that the first qubit argument selects is expected of each branch of a later one" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: qbit, b: qbit, d: &qbit) { CX(a, if c { d } else { b }); }"
      , "fn f(c: bool, a: &qbit, b: &qbit, d: qbit) { CX(a, if c { d } else { b }); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 58))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 59)) ]

  test "a negated block that is a gate's qubit argument may not hold a reference" $
    signaturesAndBodiesOutcome "fn f(q: &qbit, r: &i32) { H(-{ r }); }"
      `shouldBe` rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 29))

  test "a gate takes a qubit of an array or a tuple by reference, and a reference to a qubit reference" $
    map signaturesAndBodiesOutcome
      [ "fn f(qs: [qbit; 2]) { H(&qs[0]); CX(&qs[0], &qs[1]); }"
      , "fn f(t: (qbit, i32)) { H(&t.0); }"
      , "fn f(p: & &qbit, q: &qbit) { H(p); CX(p, q); CX(q, p); }"
      , "fn f(a: qbit, b: &qbit) { CX(&a, b); CX(b, &a); }" ]
      `shouldBe` replicate 4 accepted

  test "a gate takes the qubit that an owned gate call returns, and not the unit of a borrowed one" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: qbit) -> qbit { H(X(q)) }"
      , "fn f(q: qbit) -> qbit { H(X(&q)); q }" ]
      `shouldBe`
      [ accepted, rejectedWith (TypeMismatch linearQbit unit (spanAt 1 27)) ]

  test "a gate takes neither an array nor a slice of qubits" $
    map signaturesAndBodiesOutcome
      [ "fn f(qs: [qbit; 2]) { H(qs); }"
      , "fn f(qs: &[qbit]) { H(qs); }"
      , "fn f(qs: &[qbit]) { H(qs[0..1]); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit (array linearQbit 2) (spanAt 1 25)), rejectedWith (TypeMismatch qbitRef (ref (slice bareQbit)) (spanAt 1 23))
      , rejectedWith (TypeMismatch linearQbit (slice linearQbit) (spanAt 1 23)) ]

  test "an argument of type ! selects no form, and a gate call without any other qubit argument is owned" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit) { CX(return, q); }"
      , "fn f(q: qbit) { CX(return, q); }"
      , "fn f() { H(return); }"
      , "fn f(q: &qbit) { RX(return, q); }" ]
      `shouldBe`
      [ Right [fnType EffectUncompsafe [qbitRef, qbitRef] unit], Right [fnType EffectUncompsafe [linearQbit, linearQbit] (tuple [linearQbit, linearQbit])]
      , Right [fnType EffectUnitary [linearQbit] linearQbit], Right [fnType EffectUnitary [angle64, qbitRef] unit] ]

  test "a gate call needs a qubit argument whose type is known" $
    map signaturesAndBodiesOutcome
      [ "fn f(r: qbit) { let q; H(q); q = r; }"
      , "fn f(r: &qbit) { let q; CX(q, return); q = r; }"
      , "fn f(i: usize) { let v = []; let w = []; CX(w[i], v[i]); }" ]
      `shouldBe`
      [ rejectedWith (CannotInferType (spanAt 1 21)), rejectedWith (CannotInferType (spanAt 1 22)), rejectedWith (CannotInferType (spanAt 1 34)) ]

  test "a qubit argument whose type is open takes the form that another one selects" $
    map (\program => bimap show (localBindingTypes "v") (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit, i: usize) { let v = []; CX(v[i], q); }"
      , "fn f(q: &qbit, i: usize) { let v = []; CX(q, v[i]); }"
      , "fn f(q: qbit) { let v; CX(v, q); v = return; }" ]
      `shouldBe`
      [ Right [array qbitRef 0], Right [array qbitRef 0], Right [linearQbit] ]

  test "once a qubit argument has selected the borrowed form, a later loop's breaks may come in any order" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { CX(r, loop { if c { break p; } break q; }); }"
      , "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { CX(r, loop { if c { break q; } break p; }); }"
      , "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { CX(return, r); CCX(r, p, loop { if c { break p; } break q; }); }"
      , "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { let g = CX; g(r, loop { if c { break p; } break q; }); }" ]
      `shouldBe` replicate 4 accepted

  test "a borrowed qubit argument of a gate is reborrowed, wherever its value is written" $
    map (\program => bimap show namesOfReborrowedReferences (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit) { H(q); H(q); }"
      , "fn f(q: &qbit, r: &qbit) { CX(q, r); }"
      , "fn f(c: bool, q: &qbit, r: &qbit) { H({ q }); H(if c { q } else { r }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit, s: &qbit) { CX(loop { if c { break q; } break r; }, loop { if c { break r; } break s; }); }"
      , "fn f(q: &qbit) { CX(return, q); CX(q, return); }" ]
      `shouldBe`
      [ Right ["q", "q"], Right ["q", "r"], Right ["q", "q", "r"], Right ["q", "r", "r", "s"], Right ["q", "q"] ]

  test "every break value of the loop that is a gate's qubit argument is reborrowed, wherever the break is written" $
    map (\program => bimap show namesOfReborrowedReferences (signaturesAndBodiesTables program))
      [ "fn f(c: bool, q: &qbit, r: &qbit) { H(loop { if c { break return; } if c { break q; } break r; }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit) { H(loop { break { if c { break q; } r }; }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit) { H(loop { if c { } else if c { break q; } break r; }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit) { H(loop { let t = (1, [if c { break q; } else { 2 }, 3]); break r; }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit) { H(loop { let a = [1, 2]; let n = a[if c { break q; } else { 0 }] + 1; break r; }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit) { H(loop { let mut n = 0; n = if c { break q; } else { 1 }; break r; }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit) { H(loop { for i in 0..(if c { break q; } else { 3 }) { } break r; }); }"
      , "fn take(n: i32) {} fn f(c: bool, q: &qbit, r: &qbit) { H(loop { take(if c { break q; } else { 1 }); break r; }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit) -> i32 { H(loop { if c { return if c { break q; } else { 1 }; } break r; }); 0 }" ]
      `shouldBe` replicate 9 (Right ["q", "r"])

  test "the break values of a loop nested in a gate's qubit argument are not values of that argument" $
    map (\program => bimap show namesOfReborrowedReferences (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit, r: &qbit) { H(loop { let x = loop { break r; }; break q; }); }"
      , "fn f(q: &qbit) { H(loop { break loop { break q; }; }); }" ]
      `shouldBe` replicate 2 (Right ["q"])

  test "every branch of an else-if chain that is a gate's qubit argument is reborrowed" $
    bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit, s: &qbit) { H(if c { q } else if c { r } else { { s } }); }")
      `shouldBe` Right ["q", "r", "s"]

  test "a break value that a join has already reborrowed for a gate is recorded once" $
    bimap show twoNodesRecordOneReborrowEach (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { H(loop { if c { break q; } break r; }); }")
      `shouldBe` Right True

  test "a borrowed qubit argument of a gate in a place whose type is open when it is typed is moved" $
    map (\program => bimap show numberOfReborrows (signaturesAndBodiesTables program))
      [ "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); CX(qs[!j], r); let _: &usize = j; }"
      , "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); CX({ qs[!j] }, r); let _: &usize = j; }"
      , "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); CX(if c { qs[!j] } else { q }, r); let _: &usize = j; }"
      , "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); CX(loop { if c { break qs[!j]; } break q; }, r); let _: &usize = j; }"
      , "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); CX(qs[!j], { let _: &usize = j; r }); }"
      , "fn f(q: &qbit, r: &qbit) { let v; v = q; CX(v, r); }" ]
      `shouldBe` [Right 1, Right 1, Right 2, Right 2, Right 1, Right 2]

  test "an owned qubit argument of a gate is moved" $
    bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: qbit, r: qbit) { H({ q }); X(if c { r } else { return }); }")
      `shouldBe` Right []

  test "a gate reborrows a qubit reference that an array reference holds" $
    bimap show numberOfReborrows (signaturesAndBodiesTables "fn f(rs: &[&qbit]) { H(rs[0]); CX(rs[0], rs[1]); }")
      `shouldBe` Right 3

  test "a gate can be applied to each borrowed qubit of a slice" $
    signaturesAndBodiesOutcome "fn f(qs: &[qbit]) { for q in qs { H(q); } }"
      `shouldBe` accepted

-- Builtins (spec §38 to §44)
builtinTests : List TestResult
builtinTests = Test.do
  test "reset consumes and returns or borrows its qubits" $
    signaturesAndBodiesOutcome "fn f() { let q: qbit = qalloc(); let q = reset(q); reset(&q); let qs: [qbit; 3] = qalloc(3); let qs = reset(qs); reset(&qs); let q1 = qalloc(); let q2 = qalloc(); let (q1, q2) = reset(q1, q2); discard(q); discard(qs); discard(q1, q2); }"
      `shouldBe` accepted

  test "measr returns a bit for each of several qubits, and reset returns them only when it owns them" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: &qbit, b: &qbit) -> (bit, bit) { let u: () = reset(a, b); measr(a, b) }"
      , "fn f(a: qbit, b: qbit) -> (bit, bit) { let u: () = reset(&a, &b); measr(&a, &b) }"
      , "fn f(a: qbit, b: qbit, c: qbit) -> (qbit, qbit, qbit) { reset(a, b, c) }" ]
      `shouldBe` replicate 3 accepted

  test "discard accepts one qubit, several qubits or an array" $
    signaturesAndBodiesOutcome "fn f() { let q = qalloc(); discard(q); let q1 = qalloc(); let q2 = qalloc(); discard(q1, q2); let qs = qalloc(3); discard(qs); }"
      `shouldBe` accepted

  test "discard returns unit" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let q = qalloc(); discard(q) }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 35))

  test "barrier accepts no qubits or borrowed qubits" $
    signaturesAndBodiesOutcome "fn f() { barrier(); let q0 = qalloc(); let q1 = qalloc(); barrier(&q0, &q1); let qs = qalloc(2); barrier(&qs); discard(q0, q1); discard(qs); }"
      `shouldBe` accepted

  test "barrier does not accept an owned qubit" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { barrier(q); discard(q); }"
      `shouldBe` rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 25))

  test "borrowed builtins accept a qubit slice" $
    signaturesAndBodiesOutcome "fn f(qs: &[qbit]) { reset(qs); barrier(qs); }" `shouldBe` accepted

  test "measuring a qubit slice has no fixed-size result" $
    map signaturesAndBodiesOutcome
      [ "fn f(qs: &[qbit]) { let bs = measr(qs); }"
      , "fn f(qs: &[qbit]) { measr(qs); }"
      , "fn f(qs: &[qbit]) -> usize { len(measr(qs)) }" ]
      `shouldBe`
      [ rejectedWith (UnsizedValue (slice bit) (spanAt 1 30))
      , rejectedWith (UnsizedValue (slice bit) (spanAt 1 21))
      , rejectedWith (UnsizedValue (slice bit) (spanAt 1 34)) ]

  test "len returns usize for arrays and slices" $
    signaturesAndBodiesOutcome "fn f(xs: &[i32]) -> usize { let a = [1, 2, 3]; let n: usize = len(a); len(xs) + n }"
      `shouldBe` accepted

  test "len does not return i32" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let a = [1, 2]; len(a) }"
      `shouldBe` rejectedWith (TypeMismatch i32 usize (spanAt 1 33))

  test "len does not return u32" $
    signaturesAndBodiesOutcome "fn f() -> u32 { let a = [1, 2]; len(a) }"
      `shouldBe` rejectedWith (TypeMismatch u32 usize (spanAt 1 33))

  test "len accepts mutable slices and array references" $
    signaturesAndBodiesOutcome "fn f(xs: &mut [i32], a: &[i32; 3]) -> usize { len(xs) + len(a) }" `shouldBe` accepted

  test "len takes exactly one argument" $
    map signaturesAndBodiesOutcome
      [ "fn f() -> usize { let a = [1, 2]; len(a, a) }"
      , "fn f() { len(); }" ]
      `shouldBe`
      [ rejectedWith (WrongArgumentCount 1 2 (spanAt 1 35))
      , rejectedWith (WrongArgumentCount 1 0 (spanAt 1 10)) ]

  test "measr, reset and discard need an argument, and qalloc takes at most one" $
    ( signaturesAndBodiesOutcome "fn f() { measr(); }"
    , signaturesAndBodiesOutcome "fn f() { reset(); }"
    , signaturesAndBodiesOutcome "fn f() { discard(); }"
    , signaturesAndBodiesOutcome "fn f() { qalloc(1, 2); }"
    ) `shouldBe`
      ( rejectedWith (WrongArgumentCount 1 0 (spanAt 1 10))
      , rejectedWith (WrongArgumentCount 1 0 (spanAt 1 10))
      , rejectedWith (WrongArgumentCount 1 0 (spanAt 1 10))
      , rejectedWith (WrongArgumentCount 1 2 (spanAt 1 10))
      )

  test "rev takes exactly one argument" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let r = rev(0..3, 0..3); }"
      , "fn f() { rev(); }" ]
      `shouldBe`
      [ rejectedWith (WrongArgumentCount 1 2 (spanAt 1 18))
      , rejectedWith (WrongArgumentCount 1 0 (spanAt 1 10)) ]

  test "the count of a builtin's arguments is checked before the arguments, which are checked in order" $
    map signaturesAndBodiesOutcome
      [ "fn f(b: bool) { len(b + b, b); }"
      , "fn f(b: bool) { qalloc(true + true, true); }"
      , "fn f(b: bool) { measr(b + b, 1); }"
      , "fn f(b: bool) { measr(b, b + b); }"
      , "fn f(b: bool) { barrier(b, b + b); }" ]
      `shouldBe`
      [ rejectedWith (WrongArgumentCount 1 2 (spanAt 1 17))
      , rejectedWith (WrongArgumentCount 1 2 (spanAt 1 17))
      , rejectedWith (InvalidBinaryOperands "+" bool bool (spanAt 1 23))
      , rejectedWith (TypeMismatch linearQbit bool (spanAt 1 23))
      , rejectedWith (TypeMismatch qbitRef bool (spanAt 1 25)) ]

  test "several qubit arguments are all passed in the form that the builtin or the first of them selects" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: qbit, b: &qbit) { measr(b, a); }"
      , "fn f(a: qbit, b: &qbit) { reset(a, b); }"
      , "fn f(a: qbit, b: &qbit) { barrier(b, a); }"
      , "fn f(a: qbit, b: &qbit) { barrier(a, b); }"
      , "fn f(a: qbit, b: &qbit) { discard(a, b); }"
      , "fn f(a: qbit, b: &qbit) { discard(b, a); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 36))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 36))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 38))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 35))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 38))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 35)) ]

  test "the form of several qubit arguments is expected of each branch of an if" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, q: &qbit, r: &qbit, d: qbit) { barrier(if c { d } else { r }, q); }"
      , "fn f(c: bool, q: qbit, r: qbit, d: &qbit) { discard(if c { d } else { r }, q); }"
      , "fn f(c: bool, q: qbit, r: qbit, d: &qbit) { measr(q, if c { d } else { r }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit, d: qbit) { reset(q, if c { d } else { r }); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 61))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 60))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 61))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 62)) ]

  test "a negated block that is a builtin's argument may not hold a reference" $
    map signaturesAndBodiesOutcome
      [ "fn f(r: &i32) { measr(-{ r }); }"
      , "fn f(r: &i32) { len(-{ r }); }"
      , "fn f(r: &i32) { rev(-{ r }); }"
      , "fn f(q: &qbit, r: &i32) { measr(q, -{ r }); }"
      , "fn f(q: &qbit, r: &i32) { barrier(-{ r }, q); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 23))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 21))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 21))
      , rejectedWith (TypeMismatch qbitRef (ref i32) (spanAt 1 39))
      , rejectedWith (TypeMismatch qbitRef (ref i32) (spanAt 1 38)) ]

  test "each of several borrowed arguments is a single qubit" $
    map signaturesAndBodiesOutcome
      [ "fn f(qs: &[qbit], q: &qbit) { barrier(qs, q); }"
      , "fn f(qs: &[qbit; 2], q: &qbit) { measr(q, qs); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch qbitRef (ref (slice bareQbit)) (spanAt 1 39))
      , rejectedWith (TypeMismatch qbitRef (ref (array bareQbit 2)) (spanAt 1 43)) ]

  test "a slice of qubits that is not behind a reference cannot be passed" $
    map signaturesAndBodiesOutcome
      [ "fn f(qs: [qbit; 4]) { discard(qs[1..3]); }"
      , "fn f(qs: [qbit; 4]) { measr(qs[1..3]); }"
      , "fn f(qs: &[qbit; 4]) { reset(qs[1..3]); }"
      , "fn f(qs: [qbit; 4]) { barrier(qs[1..3]); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit (slice linearQbit) (spanAt 1 31))
      , rejectedWith (TypeMismatch linearQbit (slice linearQbit) (spanAt 1 29))
      , rejectedWith (TypeMismatch linearQbit (slice bareQbit) (spanAt 1 30))
      , rejectedWith (TypeMismatch (ref (slice bareQbit)) (slice linearQbit) (spanAt 1 31)) ]

  test "a reference to a reference to qubits is dereferenced to the one that a builtin borrows" $
    map signaturesAndBodiesOutcome
      [ "fn f(p: & &qbit, q: &qbit) { let b: bit = measr(p); reset(p); barrier(p); barrier(p, q); let (a, b) = measr(p, q); reset(q, p); }"
      , "fn f(ps: & &[qbit], pa: & &[qbit; 2]) { reset(ps); barrier(ps); let b: [bit; 2] = measr(pa); }" ]
      `shouldBe` replicate 2 accepted

  test "each of several qubit arguments is a single qubit" $
    signaturesAndBodiesOutcome "fn f(q: qbit, qs: [qbit; 2]) { discard(q, qs); }"
      `shouldBe` rejectedWith (TypeMismatch linearQbit (array linearQbit 2) (spanAt 1 43))

  test "barrier does not accept an owned qubit array" $
    signaturesAndBodiesOutcome "fn f(qs: [qbit; 2]) { barrier(qs); discard(qs); }"
      `shouldBe` rejectedWith (TypeMismatch (ref (array bareQbit 2)) (array linearQbit 2) (spanAt 1 31))

  test "discard does not accept a borrowed qubit array or slice" $
    map signaturesAndBodiesOutcome
      [ "fn f(qs: [qbit; 2]) { discard(&qs); }"
      , "fn f(qs: &[qbit]) { discard(qs); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (array linearQbit 2) (ref (array linearQbit 2)) (spanAt 1 31))
      , rejectedWith (TypeMismatch linearQbit (ref (slice bareQbit)) (spanAt 1 29)) ]

  test "an array or a slice whose elements are not single qubits cannot be passed" $
    map signaturesAndBodiesOutcome
      [ "fn f() { discard([1, 2]); }"
      , "fn f(a: [[qbit; 2]; 2]) { measr(a); }"
      , "fn f(a: &[i32; 2]) { barrier(a); }"
      , "fn f(a: &[[qbit; 2]]) { reset(a); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (array linearQbit 2) (array i32 2) (spanAt 1 18))
      , rejectedWith (TypeMismatch (array linearQbit 2) (array (array linearQbit 2) 2) (spanAt 1 33))
      , rejectedWith (TypeMismatch (ref (array bareQbit 2)) (ref (array i32 2)) (spanAt 1 30))
      , rejectedWith (TypeMismatch (ref (slice bareQbit)) (ref (slice (array bareQbit 2))) (spanAt 1 31)) ]

  test "a qubit operation does not accept a classical argument" $
    ( signaturesAndBodiesOutcome "fn f() { measr(5); }"
    , signaturesAndBodiesOutcome "fn f(x: &i32) { reset(x); }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch linearQbit i32 (spanAt 1 16))
      , rejectedWith (TypeMismatch qbitRef (ref i32) (spanAt 1 23))
      )

  test "a qubit operation needs an argument whose type is known" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let q; measr(q); q = qalloc(); }"
      , "fn f() { let q; discard(q); q = qalloc(); }"
      , "fn f() { let q; barrier(q); q = qalloc(); }"
      , "fn f() { let q; measr(&q); q = qalloc(); }"
      , "fn f() { let q; barrier(&q); q = qalloc(); }" ]
      `shouldBe` replicate 5 (rejectedWith (CannotInferType (spanAt 1 14)))

  test "an argument whose type an earlier assignment decides selects the form of that type" $
    map (\program => bimap show describeCallResolutions (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit) { let v; v = q; measr(v); }"
      , "fn f(qs: [qbit; 2]) { let v; v = qs; measr(v); }"
      , "fn f(qs: [qbit; 2]) { let v; v = qs; barrier(&v); }"
      , "fn f(qs: &[qbit]) { let v; v = qs; reset(v); }" ]
      `shouldBe`
      [ Right ["builtin on one qubit, arguments [\"threaded\"]"]
      , Right ["builtin on an array of 2 qubits, arguments [\"by value\"]"]
      , Right ["builtin on an array of 2 qubits, arguments [\"threaded\"]"]
      , Right ["builtin on a slice of qubits, arguments [\"threaded\"]"] ]

  test "several qubit arguments whose types are open take the form of the builtin or of a later argument" $
    map (\program => bimap show (localBindingTypes "v") (signaturesAndBodiesTables program))
      [ "fn f(i: usize) { let v = []; barrier(v[i], v[i]); }"
      , "fn f(i: usize) { let v = []; discard(v[i], v[i]); }"
      , "fn f(i: usize, q: &qbit) { let v = []; measr(v[i], q); }"
      , "fn f(i: usize, q: qbit) { let v = []; reset(v[i], q); }" ]
      `shouldBe`
      [ Right [array qbitRef 0]
      , Right [array linearQbit 0]
      , Right [array qbitRef 0]
      , Right [array linearQbit 0] ]

  test "measr of several qubits needs one whose type is known" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let v; measr(v, v); }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 22))

  test "the callee of a builtin's call has the function type of that call" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f() { qalloc(); qalloc(3); }"
      , "fn f(q: qbit) { measr(&q); measr(q); }"
      , "fn f(a: &qbit, b: &qbit) { measr(a, b); reset(a, b); }"
      , "fn f(qs: [qbit; 2]) { reset(&qs); reset(qs); }"
      , "fn f(a: qbit, b: qbit) { barrier(); barrier(&a, &b); discard(a, b); }"
      , "fn f(xs: &[i32]) { len(xs); rev(0..3); }"
      , "fn f() { discard(return, return); measr(return, return); }" ]
      `shouldBe`
      [ Right [fnType EffectUncompsafe [] linearQbit, fnType EffectUncompsafe [usize] (array linearQbit 3)]
      , Right [fnType EffectGeneral [qbitRef] bit, fnType EffectGeneral [linearQbit] bit]
      , Right [fnType EffectGeneral [qbitRef, qbitRef] (tuple [bit, bit]), fnType EffectGeneral [qbitRef, qbitRef] unit]
      , Right [fnType EffectGeneral [ref (array bareQbit 2)] unit, fnType EffectGeneral [array linearQbit 2] (array linearQbit 2)]
      , Right [fnType EffectClassical [] unit, fnType EffectClassical [qbitRef, qbitRef] unit, fnType EffectGeneral [linearQbit, linearQbit] unit]
      , Right [fnType EffectClassical [ref (slice i32)] usize, fnType EffectClassical [range (BoundedRange RangeExclusive) i32] (range (ReversedRange RangeExclusive) i32)]
      , Right [fnType EffectGeneral [linearQbit, linearQbit] unit, fnType EffectGeneral [linearQbit, linearQbit] (tuple [bit, bit])] ]

  test "a call records the form its qubit arguments select and how each one is passed" $
    ( bimap show describeCallResolutions (signaturesAndBodiesTables "fn f(q: qbit, r: &qbit) { measr(r); measr(q); }")
    , bimap show describeCallResolutions (signaturesAndBodiesTables "fn f(q: qbit, p: qbit, r: &qbit, s: &qbit) { measr(q, p); barrier(r, s); }")
    , bimap show describeCallResolutions (signaturesAndBodiesTables "fn f(qs: [qbit; 2], rs: &[qbit; 3]) { discard(qs); reset(rs); }")
    , bimap show describeCallResolutions (signaturesAndBodiesTables "fn f(rs: &[qbit]) { reset(rs); barrier(); }")
    , bimap show describeCallResolutions (signaturesAndBodiesTables "fn f(a: &[i32]) { len(a); rev(0..3); }")
    ) `shouldBe`
      ( Right ["builtin on one qubit, arguments [\"threaded\"]", "builtin on one qubit, arguments [\"by value\"]"]
      , Right ["builtin on 2 selected qubits, arguments [\"by value\", \"by value\"]", "builtin on 2 selected qubits, arguments [\"threaded\", \"threaded\"]"]
      , Right ["builtin on an array of 2 qubits, arguments [\"by value\"]", "builtin on an array of 3 qubits, arguments [\"threaded\"]"]
      , Right ["builtin on a slice of qubits, arguments [\"threaded\"]", "builtin on one qubit, arguments []"]
      , Right ["builtin without overloads, arguments [\"by value\"]", "builtin without overloads, arguments [\"by value\"]"]
      )

  test "a call on several qubits records how many there are and passes all of them in one way" $
    map (\program => bimap show describeCallResolutions (signaturesAndBodiesTables program))
      [ "fn f(a: qbit, b: qbit, c: qbit) { measr(a, b, c); }"
      , "fn f(a: &qbit, b: &qbit, c: &qbit) { barrier(a, b, c); }"
      , "fn f(a: qbit, b: qbit, c: qbit, d: qbit) { discard(a, b, c, d); }"
      , "fn f(q: &qbit) { reset(return, return, q); }" ]
      `shouldBe`
      [ Right ["builtin on 3 selected qubits, arguments [\"by value\", \"by value\", \"by value\"]"]
      , Right ["builtin on 3 selected qubits, arguments [\"threaded\", \"threaded\", \"threaded\"]"]
      , Right ["builtin on 4 selected qubits, arguments [\"by value\", \"by value\", \"by value\", \"by value\"]"]
      , Right ["builtin on 3 selected qubits, arguments [\"threaded\", \"threaded\", \"threaded\"]"] ]

  test "an array of one qubit is an array, not a single qubit" $
    map (\program => bimap show (\typeTables => (describeCallResolutions typeTables, localBindingTypes "r" typeTables)) (signaturesAndBodiesTables program))
      [ "fn f(qs: [qbit; 1]) { let r = measr(qs); }"
      , "fn f(qs: &[qbit; 1]) { let r = measr(qs); }"
      , "fn f() { let r = qalloc(1); }" ]
      `shouldBe`
      [ Right (["builtin on an array of 1 qubits, arguments [\"by value\"]"], [array bit 1])
      , Right (["builtin on an array of 1 qubits, arguments [\"threaded\"]"], [array bit 1])
      , Right (["builtin on an array of 1 qubits, arguments [\"by value\"]"], [array linearQbit 1]) ]

  test "an argument of type ! fits a qubit operation, but len cannot measure it" $
    ( signaturesAndBodiesOutcome "fn f() -> i32 { measr(return 1); }"
    , signaturesAndBodiesOutcome "fn f(q: &qbit) -> i32 { measr(return 1, q); }"
    , signaturesAndBodiesOutcome "fn f() -> i32 { len(return 1); }"
    ) `shouldBe`
      ( accepted
      , accepted
      , rejectedWith (NotAnArrayOrSlice never (spanAt 1 21))
      )

  test "len measures a bare slice" $
    bimap show (localBindingTypes "n") (signaturesAndBodiesTables "fn f(a: [i32; 5]) { let n = len(a[1..3]); }")
      `shouldBe` Right [usize]

  test "len measures an array or a slice behind any number of references" $
    signaturesAndBodiesOutcome "fn f(a: & &[i32], b: &[i32; 3]) { len(a); len(&a); len(&b); }"
      `shouldBe` accepted

  test "len only reads its operand, also one behind an exclusive reference" $
    bimap show describeCallResolutions (signaturesAndBodiesTables "fn f(a: &mut [i32]) { len(a); }")
      `shouldBe` Right ["builtin without overloads, arguments [\"by value\"]"]

  test "len and rev accept an operand whose type an earlier assignment decides" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let v; v = [1]; len(v); len(&v); }"
      , "fn f() { let r; r = 0..3; rev(r); }" ]
      `shouldBe` replicate 2 accepted

  test "len measures an array whose element type later code decides" $
    signaturesAndBodiesOutcome "fn f() { let v = []; let n = len(v); let w: [bool; 0] = v; }"
      `shouldBe` accepted

  test "len needs an operand whose type is not wholly open" $
    signaturesAndBodiesOutcome "fn f() { let v; len(v); v = [1]; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 14))

  test "len accepts only arrays and slices" $
    ( signaturesAndBodiesOutcome "fn f() { len(5); }"
    , signaturesAndBodiesOutcome "fn f() { len((1, 2)); }"
    , signaturesAndBodiesOutcome "fn f(x: &i32) { len(x); }"
    , signaturesAndBodiesOutcome "fn f() { let v = []; len((v, 1)); }"
    ) `shouldBe`
      ( rejectedWith (NotAnArrayOrSlice i32 (spanAt 1 14))
      , rejectedWith (NotAnArrayOrSlice (tuple [i32, i32]) (spanAt 1 14))
      , rejectedWith (NotAnArrayOrSlice (ref i32) (spanAt 1 21))
      , rejectedWith (NotAnArrayOrSlice (tuple [array unknown 0, i32]) (spanAt 1 26))
      )

  test "rev accepts a range stored in a local, also one whose end is a len" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let r = 0..3; let s = rev(r); for i in s { } }"
      , "fn f(xs: &[i32]) -> i32 { let mut sum = 0; for i in rev(0..len(xs)) { sum += xs[i]; } sum }" ]
      `shouldBe` replicate 2 accepted

  test "reversing a range twice gives a range that can index an array again" $
    bimap show (\typeTables => (localBindingTypes "r" typeTables, localBindingTypes "s" typeTables, localBindingTypes "t" typeTables, localBindingTypes "u" typeTables))
      (signaturesAndBodiesTables "fn f(a: [i32; 5]) { let r = rev(rev(0..3)); let s = rev(rev(0..=3)); let t = rev(rev(rev(0..=3))); let u = &a[rev(rev(1..3))]; }")
      `shouldBe` Right ([range (BoundedRange RangeExclusive) i32], [range (BoundedRange RangeInclusive) i32], [range (ReversedRange RangeInclusive) i32], [ref (slice i32)])

  test "rev does not accept a range without a start" $
    ( signaturesAndBodiesOutcome "fn f() { rev(..); }"
    , signaturesAndBodiesOutcome "fn f() { rev(..3); }"
    , signaturesAndBodiesOutcome "fn f() { rev(..=3); }"
    ) `shouldBe`
      ( rejectedWith (MissingRangeEndpoint "rev" (spanAt 1 14))
      , rejectedWith (MissingRangeEndpoint "rev" (spanAt 1 14))
      , rejectedWith (MissingRangeEndpoint "rev" (spanAt 1 14))
      )

  test "rev does not accept a reference to a range" $
    signaturesAndBodiesOutcome "fn f() { let r = 0..3; rev(&r); }"
      `shouldBe` rejectedWith (NotARange (ref (range (BoundedRange RangeExclusive) i32)) (spanAt 1 28))

  test "rev does not accept an operand that is no range, even while a part of its type is open" $
    ( signaturesAndBodiesOutcome "fn f() { let a = []; let x = rev(a); let b: [i32; 0] = a; }"
    , signaturesAndBodiesOutcome "fn f() { rev([]); }"
    , signaturesAndBodiesOutcome "fn f() { rev(&[]); }"
    , signaturesAndBodiesOutcome "fn f() { let v = []; rev((v, 1)); }"
    , signaturesAndBodiesOutcome "fn f() { rev(return); }"
    ) `shouldBe`
      ( rejectedWith (NotARange (array unknown 0) (spanAt 1 34))
      , rejectedWith (NotARange (array unknown 0) (spanAt 1 14))
      , rejectedWith (NotARange (ref (array unknown 0)) (spanAt 1 14))
      , rejectedWith (NotARange (tuple [array unknown 0, i32]) (spanAt 1 26))
      , rejectedWith (NotARange never (spanAt 1 14))
      )

  test "rev needs an operand whose type is not wholly open" $
    signaturesAndBodiesOutcome "fn f() { let r; rev(r); r = 0..3; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 14))

  test "a borrowed argument is reborrowed, also in a block, in the branches of an if and in a loop's break" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(q: &qbit) { barrier(q); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(q: &qbit) { barrier({ q }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(q: &qbit) { measr({ q }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(q: &qbit) { reset({ q }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { barrier(if c { q } else { r }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit, s: &qbit) { barrier(if c { q } else if c { r } else { { s } }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(q: &qbit) { barrier(loop { break q; }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit, s: &qbit) { barrier(if c { q } else { r }, { s }); barrier(q, r); }")
    ) `shouldBe`
      ( Right ["q"]
      , Right ["q"]
      , Right ["q"]
      , Right ["q"]
      , Right ["q", "r"]
      , Right ["q", "r", "s"]
      , Right ["q"]
      , Right ["q", "q", "r", "r", "s"]
      )

  test "a borrowed argument that is an element of an array or a tuple is reborrowed" $
    map (\program => bimap show numberOfReborrows (signaturesAndBodiesTables program))
      [ "fn f(rs: &[&qbit]) { measr(rs[0]); }"
      , "fn f(rs: &[&qbit]) { barrier(rs[1], rs[2]); }"
      , "fn f(t: (&qbit, i32)) { reset(t.0); }" ]
      `shouldBe`
      [ Right 1
      , Right 2
      , Right 1 ]

  test "every break value of the argument's own loop is reborrowed, wherever the break is written" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { barrier(loop { if c { break return; } if c { break q; } break r; }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { barrier(loop { break { if c { break q; } r }; }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { barrier(loop { let t = (1, [if c { break q; } else { 2 }, 3]); break r; }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { barrier(loop { let a = [1, 2]; let n = a[if c { break q; } else { 0 }] + 1; break r; }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { barrier(loop { let mut n = 0; n = if c { break q; } else { 1 }; break r; }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { barrier(loop { for i in 0..(if c { break q; } else { 3 }) { } break r; }); }")
    ) `shouldBe`
      ( Right ["q", "r"]
      , Right ["q", "r"]
      , Right ["q", "r"]
      , Right ["q", "r"]
      , Right ["q", "r"]
      , Right ["q", "r"]
      )

  test "the break values of a nested loop are not the argument's values" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(q: &qbit, r: &qbit) { barrier(loop { let x = loop { break r; }; break q; }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(q: &qbit) { barrier(loop { break loop { break q; }; }); }")
    ) `shouldBe`
      ( Right ["q"]
      , Right ["q"]
      )

  test "a break value that a join has already reborrowed is recorded once" $
    bimap show twoNodesRecordOneReborrowEach (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { barrier(loop { if c { break q; } break r; }); }")
      `shouldBe` Right True

  test "a borrowed argument in a place whose type is open when it is typed is moved" $
    ( bimap show numberOfReborrows (signaturesAndBodiesTables "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); barrier(qs[!j], r); let _: &usize = j; }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); barrier({ qs[!j] }, r); let _: &usize = j; }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); barrier(if c { qs[!j] } else { q }, r); let _: &usize = j; }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); barrier(loop { if c { break qs[!j]; } break q; }, r); let _: &usize = j; }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); barrier(qs[!j], { let _: &usize = j; r }); }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let v; v = q; barrier(v, r); }")
    ) `shouldBe` (Right 1, Right 1, Right 2, Right 2, Right 1, Right 2)

  test "an argument whose type is known before it is typed accepts a loop's breaks in any order" $
    ( signaturesAndBodiesOutcome "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { barrier(loop { if c { break p; } break q; }, r); }"
    , signaturesAndBodiesOutcome "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { barrier(loop { if c { break q; } break p; }, r); }"
    , signaturesAndBodiesOutcome "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { barrier(r, loop { if c { break p; } break q; }); }"
    , signaturesAndBodiesOutcome "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { measr(r, loop { if c { break p; } break q; }); }"
    , signaturesAndBodiesOutcome "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { measr(r, loop { if c { break q; } break p; }); }"
    , signaturesAndBodiesOutcome "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { reset(r, loop { if c { break p; } break q; }); }"
    , signaturesAndBodiesOutcome "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { reset(r, loop { if c { break q; } break p; }); }"
    ) `shouldBe` (accepted, accepted, accepted, accepted, accepted, accepted, accepted)

  test "each of several borrowed arguments is reborrowed once" $
    map (\program => bimap show numberOfReborrows (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit, r: &qbit) { barrier(q, r); }"
      , "fn f(q: &qbit, r: &qbit) { measr(q, r); }"
      , "fn f(q: &qbit, r: &qbit) { reset({ q }, { r }); }" ]
      `shouldBe`
      [ Right 2
      , Right 2
      , Right 2 ]

  test "an owned argument is moved" $
    bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: qbit, r: qbit) { discard({ q }); measr(if c { r } else { return }); }")
      `shouldBe` Right []

-- ctrl (spec §15)
controlTests : List TestResult
controlTests = Test.do
  test "owned controls are returned before the target's results" $
    signaturesAndBodiesOutcome "fn f(q0: qbit, q1: qbit, q2: qbit) -> (qbit, qbit, qbit) { let (q0, q1, q2): (qbit, qbit, qbit) = ctrl(q0, q1).apply(H)(q2); (q0, q1, q2) }"
      `shouldBe` accepted

  test "borrowed controls and targets give a unit result" $
    signaturesAndBodiesOutcome "fn f(q0: &qbit, q1: &qbit, q2: &qbit) { let u: () = ctrl(q0, q1).apply(H)(q2); }"
      `shouldBe` accepted

  test "a control selector keeps the result shape" $
    signaturesAndBodiesOutcome "fn f(q0: qbit, q1: qbit, q2: qbit) -> (qbit, qbit, qbit) { let (q0, q1, q2) = ctrl(q0, q1).on(bs\"10\").apply(H)(q2); (q0, q1, q2) }"
      `shouldBe` accepted

  test "controls and targets use one form" $
    signaturesAndBodiesOutcome "fn f(q0: &qbit, q1: qbit) -> qbit { ctrl(q0).apply(X)(q1) }"
      `shouldBe` rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 55))

  test "an owned controlled gate returns the controls and the target" $
    signaturesAndBodiesOutcome "fn f(c: qbit, t: qbit) { let (c, t, x) = ctrl(c).apply(X)(t); }"
      `shouldBe` rejectedWith (WrongPatternArity 2 3 (spanAt 1 30))

  test "a stored controlled callable with owned controls is an implementation limit" $
    signaturesAndBodiesOutcome "fn f(q0: qbit, q1: qbit) -> (qbit, qbit) { let g = ctrl(q0).apply(X); g(q1) }"
      `shouldBe` rejectedWith (UnsupportedFeature "stored controlled callable" (spanAt 1 52))

  test "owned controls are prepended to a multi-qubit target's results" $
    signaturesAndBodiesOutcome "fn f(c: qbit, a: qbit, b: qbit) -> (qbit, qbit, qbit) { let (c, a, b) = ctrl(c).apply(CX)(a, b); (c, a, b) }"
      `shouldBe` accepted

  test "a controlled rotation keeps its angle parameter" $
    signaturesAndBodiesOutcome "fn f(c: qbit, q: qbit) -> (qbit, qbit) { ctrl(c).apply(RX)(0.5, q) }"
      `shouldBe` accepted

  test "written references and reference-typed values both select the borrowed form" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: qbit, b: &qbit, t: qbit) { let u: () = ctrl(&a, b).apply(H)(&t); let u: () = ctrl(b).apply(H)(&t); }"
      , "fn f(qs: [qbit; 3]) { for i in 0..2 { ctrl(&qs[i]).on(bs\"0\").apply(X)(&qs[2]); } }"
      , "fn f(qs: &[qbit], t: &qbit) { for q in qs { ctrl(q).apply(X)(t); } }"
      , "fn f(p: & &qbit, q: &qbit) { ctrl(p).apply(X)(q); ctrl(q).apply(X)(p); }" ]
      `shouldBe` replicate 4 accepted

  test "the first control selects the form of the later controls and of a gate's targets" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: qbit, t: qbit) { ctrl(a).apply(X)(&t); }"
      , "fn f(a: &qbit, b: qbit, t: &qbit) { ctrl(a, b).apply(X)(t); }"
      , "fn f(a: qbit, b: &qbit, t: qbit) { ctrl(a, b).apply(X)(t); }"
      , "fn f(c: &qbit, a: &qbit, b: qbit) { ctrl(c).apply(CX)(a, b); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 43))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 45))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 44))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 58)) ]

  test "once a control or the function has selected the borrowed form, a later loop's breaks may come in any order" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(r, loop { if c { break p; } break q; }).apply(X)(t); }"
      , "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(r).apply(CX)(loop { if c { break p; } break q; }, t); }"
      , "fn g(a: &qbit) {} fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(r, loop { if c { break p; } break q; }).apply(g)(t); }"
      , "fn g(a: &qbit) {} fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(loop { if c { break p; } break q; }).apply(g)(t); }"
      , "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(r, loop { if c { break q; } break p; }).apply(X)(t); }"
      , "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(r).apply(CX)(loop { if c { break q; } break p; }, t); }"
      , "fn g(a: &qbit) {} fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(r, loop { if c { break q; } break p; }).apply(g)(t); }"
      , "fn g(a: &qbit) {} fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(loop { if c { break q; } break p; }).apply(g)(t); }"
      , "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(return, r, loop { if c { break p; } break q; }).apply(X)(t); }" ]
      `shouldBe` replicate 9 accepted

  test "the form that a control or the function has selected is expected of each branch of a later control" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: qbit, b: qbit, d: &qbit, t: qbit) { ctrl(a, if c { d } else { b }).apply(X)(t); }"
      , "fn f(c: bool, a: &qbit, b: &qbit, d: qbit, t: &qbit) { ctrl(a, if c { d } else { b }).apply(X)(t); }"
      , "fn g(q: &qbit) {} fn f(c: bool, b: &qbit, d: qbit, t: &qbit) { ctrl(if c { d } else { b }).apply(g)(t); }"
      , "fn g(q: qbit) -> qbit { q } fn f(c: bool, b: qbit, d: &qbit, t: qbit) { ctrl(if c { d } else { b }).apply(g)(t); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 69))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 71))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 76))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 85)) ]

  test "a control is a single qbit" $
    map signaturesAndBodiesOutcome
      [ "fn f(b: bit, t: qbit) { ctrl(b).apply(X)(t); }"
      , "fn f(b: &bit, t: &qbit) { ctrl(b).apply(X)(t); }"
      , "fn f(qs: [qbit; 2], t: qbit) { ctrl(qs).apply(X)(t); }"
      , "fn f(qs: &[qbit], t: &qbit) { ctrl(qs).apply(X)(t); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit bit (spanAt 1 30))
      , rejectedWith (TypeMismatch qbitRef (ref bit) (spanAt 1 32))
      , rejectedWith (TypeMismatch linearQbit (array linearQbit 2) (spanAt 1 37))
      , rejectedWith (TypeMismatch qbitRef (ref (slice bareQbit)) (spanAt 1 36)) ]

  test "a negated block that is a control may not hold a reference" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit, r: &i32) { ctrl(-{ r }).apply(X)(q); }"
      , "fn f(q: &qbit, r: &i32) { ctrl(q, -{ r }).apply(X)(q); }"
      , "fn g(q: &qbit) {} fn f(q: &qbit, r: &i32) { ctrl(-{ r }).apply(g)(q); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 32))
      , rejectedWith (TypeMismatch qbitRef (ref i32) (spanAt 1 38))
      , rejectedWith (TypeMismatch qbitRef (ref i32) (spanAt 1 53)) ]

  test "a controlled global phase takes only its angle and gives back the owned controls" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: qbit) -> qbit { let c: qbit = ctrl(c).apply(GPHASE)(0.5); c }"
      , "fn f(a: qbit, b: qbit) -> (qbit, qbit) { ctrl(a, b).apply(GPHASE)(turns(1, 4)) }"
      , "fn f(c: &qbit) { let u: () = ctrl(c).apply(GPHASE)(0.5); }" ]
      `shouldBe` replicate 3 accepted

  test "the qubits that a controlled gate returns can be controls and targets again" $
    signaturesAndBodiesOutcome "fn f(a: qbit, b: qbit) -> (qbit, qbit) { let (a, b) = ctrl(X(a)).apply(H)(Z(b)); ctrl(a).on(bs\"0\").apply(X)(b) }" `shouldBe` accepted

  test "the arguments of a controlled callable are those of the callable, without the controls" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: qbit, t: qbit) { ctrl(a).apply(X)(); }"
      , "fn f(a: qbit, t: qbit) { ctrl(a).apply(X)(a, t); }"
      , "fn f(a: &qbit, t: &qbit) { ctrl(a).apply(RX)(t); }"
      , "fn g(q: &qbit) {} fn f(a: &qbit, t: &qbit) { ctrl(a).apply(g)(a, t); }" ]
      `shouldBe`
      [ rejectedWith (WrongArgumentCount 1 0 (spanAt 1 26))
      , rejectedWith (WrongArgumentCount 1 2 (spanAt 1 26))
      , rejectedWith (WrongArgumentCount 2 1 (spanAt 1 28))
      , rejectedWith (WrongArgumentCount 1 2 (spanAt 1 46)) ]

  test "the callable is checked first, then the number of arguments, the controls and the arguments" $
    map signaturesAndBodiesOutcome
      [ "fn f(b: bool, q: &qbit) { ctrl(b + b).apply(5)(q, q); }"
      , "fn f(b: bool, q: &qbit) { ctrl(b + b).apply(X)(b + b, q); }"
      , "fn f(b: bool, q: &qbit) { ctrl(b + b).apply(X)(!q); }"
      , "fn f(b: bool, q: &qbit) { ctrl(b).apply(RX)(true, b + b); }"
      , "fn g(q: &qbit) {} fn f(b: bool, q: &qbit) { ctrl(b).apply(g)(b + b); }"
      , "fn f(b: bool, q: &qbit) { ctrl(q).apply(X)(b + b); }" ]
      `shouldBe`
      [ rejectedWith (NotCallable i32 (spanAt 1 45))
      , rejectedWith (WrongArgumentCount 1 2 (spanAt 1 27))
      , rejectedWith (InvalidBinaryOperands "+" bool bool (spanAt 1 32))
      , rejectedWith (TypeMismatch linearQbit bool (spanAt 1 32))
      , rejectedWith (TypeMismatch qbitRef bool (spanAt 1 50))
      , rejectedWith (InvalidBinaryOperands "+" bool bool (spanAt 1 44)) ]

  test "a controlled callable is a function or a gate whose type is known" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit) { ctrl(q).apply((H, X))(q); }"
      , "fn f(q: &qbit) { ctrl(q).apply(q)(q); }"
      , "fn f(q: &qbit) { ctrl(q).apply(return)(q); }"
      , "fn f(q: &qbit) { let g; ctrl(q).apply(g)(q); g = X; }"
      , "fn f(q: &qbit) { ctrl(q).apply(measr)(q); }"
      , "fn f(q: &qbit) { ctrl(q).apply(adjoint(S))(q); }" ]
      `shouldBe`
      [ rejectedWith (NotCallable (tuple [gateType 0 1 EffectUnitary, gateType 0 1 EffectUncompsafe]) (spanAt 1 32))
      , rejectedWith (NotCallable qbitRef (spanAt 1 32))
      , rejectedWith (NotCallable never (spanAt 1 32))
      , rejectedWith (CannotInferType (spanAt 1 22))
      , rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 32))
      , rejectedWith (UnsupportedFeature "adjoint" (spanAt 1 32)) ]

  test "each angle of a controlled gate gives its own parameter type" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(c: qbit, q: qbit, p: param, a: angle32) -> (qbit, qbit) { ctrl(c).apply(U3)(0.5, a, p, q) }"
      , "fn f(c: &qbit, q: &qbit, a: angle32, i: usize) { let mut v = []; ctrl(c).apply(RX)(v[i], q); v = [a; 0]; }" ]
      `shouldBe`
      [ Right [fnType EffectUnitary [angle64, angle32, param, linearQbit] (tuple [linearQbit, linearQbit]), gateType 3 1 EffectUnitary]
      , Right [fnType EffectUnitary [angle32, qbitRef] unit, gateType 1 1 EffectUnitary] ]

  test "each angle of a controlled gate is checked" $
    signaturesAndBodiesOutcome "fn f(c: &qbit, a: &qbit, b: &qbit) { ctrl(c).apply(CU2)(0.5, true, a, b); }"
      `shouldBe` rejectedWith (TypeMismatch angle64 bool (spanAt 1 62))

  test "the arguments of a controlled callable are checked against its parameters" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: qbit, q: qbit) { ctrl(c).apply(RX)(true, q); }"
      , "fn g(n: i32, q: &qbit) {} fn f(c: &qbit, q: &qbit) { ctrl(c).apply(g)(true, q); }"
      , "fn g(q: &qbit) {} fn f(c: &qbit, q: qbit) { ctrl(c).apply(g)(q); }"
      , "fn g(q: qbit) -> qbit { q } fn f(c: qbit, q: qbit) { ctrl(c).apply(g)(&q); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch angle64 bool (spanAt 1 44))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 71))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 62))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 71)) ]

  test "a controlled function that borrows its qbits gives its own result" $
    map signaturesAndBodiesOutcome
      [ "fn g(a: &qbit, b: &qbit) {} fn f(c: &qbit, d: &qbit, a: &qbit, b: &qbit) { let u: () = ctrl(c, d).apply(g)(a, b); }"
      , "fn g(q: &qbit) -> i32 { 1 } fn f(c: &qbit, q: &qbit) -> i32 { ctrl(c).apply(g)(q) }"
      , "fn g(q: &qbit) -> (bool, i32) { (true, 1) } fn f(c: &qbit, q: &qbit) -> (bool, i32) { ctrl(c).apply(g)(q) }" ]
      `shouldBe` replicate 3 accepted

  test "a controlled function that owns its qbits gives the controls and then each of its results" $
    map signaturesAndBodiesOutcome
      [ "fn g(q: qbit) -> qbit { q } fn f(c: qbit, q: qbit) -> (qbit, qbit) { ctrl(c).apply(g)(q) }"
      , "fn g(a: qbit, b: qbit) -> (qbit, qbit) { (a, b) } fn f(c: qbit, d: qbit, a: qbit, b: qbit) -> (qbit, qbit, qbit, qbit) { let (c, d, a, b): (qbit, qbit, qbit, qbit) = ctrl(c, d).apply(g)(a, b); (c, d, a, b) }"
      , "fn g(q: qbit, n: i32) -> (qbit, i32) { (q, n) } fn f(c: qbit, q: qbit) -> (qbit, qbit, i32) { ctrl(c).apply(g)(q, 1) }"
      , "fn g(qs: [qbit; 2]) -> [qbit; 2] { qs } fn f(c: qbit, qs: [qbit; 2]) -> (qbit, [qbit; 2]) { ctrl(c).apply(g)(qs) }"
      , "fn g(a: qbit, b: (qbit, bool)) -> (qbit, (qbit, bool)) { (a, b) } fn f(c: qbit, a: qbit, b: (qbit, bool)) -> (qbit, qbit, (qbit, bool)) { ctrl(c).apply(g)(a, b) }" ]
      `shouldBe` replicate 5 accepted

  test "each component of a controlled function's result tuple follows the controls, also a () or the only one" $
    map signaturesAndBodiesOutcome
      [ "fn g(q: qbit) -> (qbit, ()) { (q, ()) } fn f(c: qbit, q: qbit) -> (qbit, qbit, ()) { ctrl(c).apply(g)(q) }"
      , "fn g(q: qbit) -> (qbit,) { (q,) } fn f(c: qbit, q: qbit) -> (qbit, qbit) { ctrl(c).apply(g)(q) }" ]
      `shouldBe` replicate 2 accepted

  test "a controlled function that owns its qbits and returns nothing gives only the controls" $
    map signaturesAndBodiesOutcome
      [ "fn g(q: qbit) {} fn f(c: qbit, q: qbit) -> qbit { ctrl(c).apply(g)(q) }"
      , "fn g(q: qbit) {} fn f(c: qbit, d: qbit, q: qbit) -> (qbit, qbit) { ctrl(c, d).apply(g)(q) }" ]
      `shouldBe` replicate 2 accepted

  test "the parameters of a controlled function decide the form of its controls" $
    map signaturesAndBodiesOutcome
      [ "fn g(q: &qbit) {} fn f(c: qbit, q: &qbit) { ctrl(c).apply(g)(q); }"
      , "fn g(q: qbit) -> qbit { q } fn f(c: &qbit, q: qbit) { ctrl(c).apply(g)(q); }"
      , "fn g(q: &qbit) {} fn f(c: &qbit, d: qbit, q: &qbit) { ctrl(c, d).apply(g)(q); }"
      , "fn g(n: i32, qs: &[qbit]) {} fn f(c: qbit, qs: &[qbit]) { ctrl(c).apply(g)(1, qs); }"
      , "fn g(p: (&qbit, i32)) {} fn f(c: qbit, q: &qbit) { ctrl(c).apply(g)((q, 1)); }"
      , "fn g(p: (i32, qbit)) -> qbit { p.1 } fn f(c: &qbit, q: qbit) { ctrl(c).apply(g)((1, q)); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 50))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 60))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 63))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 64))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 57))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 69)) ]

  test "a function takes borrowed or owned qbits also inside arrays, tuples and references" $
    map signaturesAndBodiesOutcome
      [ "fn g(rs: [&qbit; 1]) {} fn f(c: qbit, q: &qbit) { ctrl(c).apply(g)([q]); }"
      , "fn g(qs: &[qbit; 2]) {} fn f(c: qbit, qs: &[qbit; 2]) { ctrl(c).apply(g)(qs); }"
      , "fn g(p: &(i32, qbit)) {} fn f(c: qbit, p: &(i32, qbit)) { ctrl(c).apply(g)(p); }"
      , "fn g(p: & &qbit) {} fn f(c: qbit, p: & &qbit) { ctrl(c).apply(g)(p); }"
      , "fn g(qs: [qbit; 2]) {} fn f(c: &qbit, qs: [qbit; 2]) { ctrl(c).apply(g)(qs); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 56))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 62))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 64))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 54))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 61)) ]

  test "a parameter that is a function holds none of the qbits that this function takes" $
    map signaturesAndBodiesOutcome
      [ "fn g(h: unitary fn(q: &qbit)) {} fn f(c: qbit) -> qbit { ctrl(c).apply(g)(H) }"
      , "fn g(h: unitary fn(q: qbit) -> qbit) {} fn f(c: &qbit) { let u: () = ctrl(c).apply(g)(H); }" ]
      `shouldBe` replicate 2 accepted

  test "a controlled function coerces its arguments as an ordinary call does" $
    map signaturesAndBodiesOutcome
      [ "fn g(qs: &[qbit]) {} fn f(c: &qbit, qs: [qbit; 2]) { ctrl(c).apply(g)(&qs); }"
      , "fn g(p: (&qbit, i32)) {} fn f(c: &qbit, q: &qbit) { ctrl(c).apply(g)((q, 1)); }" ]
      `shouldBe` replicate 2 accepted

  test "the controls decide their own form when the function takes no qbit" $
    map signaturesAndBodiesOutcome
      [ "fn g(n: i32) -> i32 { n } fn f(c: qbit) -> (qbit, i32) { ctrl(c).apply(g)(1) }"
      , "fn g(n: &mut i32) {} fn f(c: qbit, n: &mut i32) -> qbit { ctrl(c).apply(g)(n) }"
      , "fn g(n: i32) -> i32 { n } fn f(c: &qbit) -> i32 { ctrl(c).apply(g)(1) }"
      , "fn g() {} fn f(c: qbit) -> qbit { ctrl(c).apply(g)() }" ]
      `shouldBe` replicate 4 accepted

  test "the first control selects the form of the later ones when the function takes no qbit" $
    map signaturesAndBodiesOutcome
      [ "fn g() {} fn f(c: qbit, d: &qbit) { ctrl(c, d).apply(g)(); }"
      , "fn g() {} fn f(c: &qbit, d: qbit) { ctrl(c, d).apply(g)(); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 45))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 45)) ]

  test "a controlled function takes its qbits all owned or all borrowed" $
    map signaturesAndBodiesOutcome
      [ "fn g(a: &qbit, b: qbit) -> qbit { b } fn f(c: &qbit, a: &qbit, b: qbit) { ctrl(c).apply(g)(a, b); }"
      , "fn g(a: qbit, b: &qbit) -> qbit { a } fn f(c: qbit, a: qbit, b: &qbit) { ctrl(c).apply(g)(a, b); }"
      , "fn g(p: (&qbit, qbit)) -> qbit { p.1 } fn f(c: qbit, a: &qbit, b: qbit) { ctrl(c).apply(g)((a, b)); }" ]
      `shouldBe`
      [ rejectedWith (UnsupportedFeature "controlled callable with owned and borrowed qbits" (spanAt 1 89))
      , rejectedWith (UnsupportedFeature "controlled callable with owned and borrowed qbits" (spanAt 1 88))
      , rejectedWith (UnsupportedFeature "controlled callable with owned and borrowed qbits" (spanAt 1 89)) ]

  test "a value that holds a gate or a function, and a reference to one, can be controlled" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: qbit, t: qbit) -> (qbit, qbit) { let h = H; ctrl(&c).apply(h)(&t); ctrl(c).apply(h)(t) }"
      , "fn f(g: unitary fn(q: &qbit), c: &qbit, t: &qbit) { ctrl(c).apply(g)(t); ctrl(c).apply(&g)(t); }"
      , "fn f(c: &qbit, t: &qbit) { ctrl(c).apply(&H)(t); for g in [H, Y] { ctrl(c).apply(g)(t); } }"
      , "fn f(b: bool, c: &qbit, t: &qbit) { ctrl(c).apply(if b { H } else { Y })(t); }"
      , "fn g(q: &qbit) {} fn f(c: &qbit, t: &qbit) { let r = &g; ctrl(c).apply(r)(t); }" ]
      `shouldBe` replicate 5 accepted

  test "a control whose type is open takes the form that a later operand selects" $
    map (\program => bimap show (localBindingTypes "v") (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit, i: usize) { let v = []; ctrl(v[i]).apply(X)(q); }"
      , "fn f(q: qbit, i: usize) { let v = []; ctrl(v[i]).apply(X)(q); }"
      , "fn f(q: &qbit, i: usize) { let v = []; ctrl(v[i], q).apply(GPHASE)(0.5); }"
      , "fn g(q: &qbit) {} fn f(q: &qbit, i: usize) { let v = []; ctrl(v[i]).apply(g)(q); }"
      , "fn g(q: qbit) -> qbit { q } fn f(q: qbit, i: usize) { let v = []; ctrl(v[i]).apply(g)(q); }"
      , "fn g() {} fn f(q: &qbit, i: usize) { let v = []; ctrl(v[i], q).apply(g)(); }" ]
      `shouldBe`
      [ Right [array qbitRef 0]
      , Right [array linearQbit 0]
      , Right [array qbitRef 0]
      , Right [array qbitRef 0]
      , Right [array linearQbit 0]
      , Right [array qbitRef 0] ]

  test "a controlled call needs a qbit operand whose type is known" $
    map signaturesAndBodiesOutcome
      [ "fn f(r: &qbit) { let q; ctrl(q).apply(GPHASE)(0.5); q = r; }"
      , "fn g() {} fn f(r: &qbit) { let q; ctrl(q).apply(g)(); q = r; }"
      , "fn f(r: &qbit) { let q; ctrl(q).apply(X)(return); q = r; }" ]
      `shouldBe`
      [ rejectedWith (CannotInferType (spanAt 1 22))
      , rejectedWith (CannotInferType (spanAt 1 32))
      , rejectedWith (CannotInferType (spanAt 1 22)) ]

  test "a control of type ! selects no form" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit) { ctrl(return).apply(X)(q); }"
      , "fn f(q: qbit) { ctrl(return).apply(X)(q); }"
      , "fn f() { ctrl(return).apply(GPHASE)(0.5); }" ]
      `shouldBe`
      [ Right [fnType EffectUncompsafe [qbitRef] unit, gateType 0 1 EffectUncompsafe]
      , Right [fnType EffectUncompsafe [linearQbit] (tuple [linearQbit, linearQbit]), gateType 0 1 EffectUncompsafe]
      , Right [fnType EffectUnitary [angle64] linearQbit, gateType 1 0 EffectUnitary] ]

  test "a control of type ! takes the form of a function's parameters, and is owned when the function takes no qbit" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn g(q: &qbit) {} fn f(q: &qbit) { ctrl(return).apply(g)(q); }"
      , "fn g(q: qbit) -> qbit { q } fn f(q: qbit) { ctrl(return).apply(g)(q); }"
      , "fn g(n: i32) -> i32 { n } fn f() { ctrl(return).apply(g)(1); }" ]
      `shouldBe`
      [ Right [fnType EffectGeneral [qbitRef] unit, fnType EffectGeneral [qbitRef] unit]
      , Right [fnType EffectGeneral [linearQbit] (tuple [linearQbit, linearQbit]), fnType EffectGeneral [linearQbit] linearQbit]
      , Right [fnType EffectGeneral [i32] (tuple [linearQbit, i32]), fnType EffectGeneral [i32] i32] ]

  test "a controlled callable has the function type of its call, and the callable keeps its own type" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(c: &qbit, q: &qbit) { ctrl(c).apply(H)(q); }"
      , "fn f(c: qbit, a: qbit, b: qbit) -> (qbit, qbit, qbit) { ctrl(c).apply(CX)(a, b) }"
      , "fn f(c: qbit, q: qbit, a: angle32) -> (qbit, qbit) { ctrl(c).apply(RX)(a, q) }"
      , "fn f(c: &qbit, q: &qbit) { ctrl(c).apply(&H)(q); }"
      , "unitary fn g(q: qbit) -> qbit { q } fn f(c: qbit, q: qbit) -> (qbit, qbit) { ctrl(c).apply(g)(q) }" ]
      `shouldBe`
      [ Right [fnType EffectUnitary [qbitRef] unit, gateType 0 1 EffectUnitary]
      , Right [fnType EffectUncompsafe [linearQbit, linearQbit] (tuple [linearQbit, linearQbit, linearQbit]), gateType 0 2 EffectUncompsafe]
      , Right [fnType EffectUnitary [angle32, linearQbit] (tuple [linearQbit, linearQbit]), gateType 1 1 EffectUnitary]
      , Right [fnType EffectUnitary [qbitRef] unit, ref (gateType 0 1 EffectUnitary), gateType 0 1 EffectUnitary]
      , Right [fnType EffectUnitary [linearQbit] (tuple [linearQbit, linearQbit]), fnType EffectUnitary [linearQbit] linearQbit] ]

  test "the function type of a controlled callable leaves out every control" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(a: &qbit, b: &qbit, c: &qbit, q: &qbit) { ctrl(a, b, c).apply(H)(q); }"
      , "fn f(a: qbit, b: qbit, s: qbit, t: qbit) -> (qbit, qbit, qbit, qbit) { ctrl(a, b).apply(CU2)(0.5, 0.25, s, t) }"
      , "fn g(q: qbit) -> qbit { q } fn f(a: qbit, b: qbit, q: qbit) -> (qbit, qbit, qbit) { ctrl(a, b).apply(g)(q) }" ]
      `shouldBe`
      [ Right [fnType EffectUnitary [qbitRef] unit, gateType 0 1 EffectUnitary]
      , Right [fnType EffectUnitary [angle64, angle64, linearQbit, linearQbit] (tuple [linearQbit, linearQbit, linearQbit, linearQbit]), gateType 2 2 EffectUnitary]
      , Right [fnType EffectGeneral [linearQbit] (tuple [linearQbit, linearQbit, linearQbit]), fnType EffectGeneral [linearQbit] linearQbit] ]

  test "the call of a controlled callable records how each argument of the callable is passed" $
    map (\program => bimap show describeCallResolutions (signaturesAndBodiesTables program))
      [ "fn f(c: qbit, q: qbit) -> (qbit, qbit) { ctrl(c).apply(H)(q) }"
      , "fn f(c: &qbit, q: &qbit) { ctrl(c).apply(RX)(0.5, q); }"
      , "fn g(n: i32, q: &qbit) {} fn f(c: &qbit, q: &qbit) { ctrl(c).apply(g)(1, q); }" ]
      `shouldBe`
      [ Right ["function value, arguments [\"by value\"]"]
      , Right ["function value, arguments [\"by value\", \"threaded\"]"]
      , Right ["function value, arguments [\"by value\", \"threaded\"]"] ]

  test "borrowed controls and targets are reborrowed, also inside a block or an if" $
    map (\program => bimap show namesOfReborrowedReferences (signaturesAndBodiesTables program))
      [ "fn f(c: &qbit, d: &qbit, q: &qbit) { ctrl(c, { d }).apply(X)({ q }); }"
      , "fn f(b: bool, c: &qbit, d: &qbit, q: &qbit) { ctrl(if b { c } else { d }).apply(X)(q); }"
      , "fn g(q: &qbit) {} fn f(c: &qbit, d: &qbit, q: &qbit) { ctrl(c, { d }).apply(g)(q); }"
      , "fn f(b: bool, c: &qbit, d: &qbit, q: &qbit) { ctrl(c, loop { if b { break d; } break q; }).apply(X)(return); }"
      , "fn f(c: qbit, q: qbit) { ctrl({ c }).apply(X)({ q }); }" ]
      `shouldBe`
      [ Right ["c", "d", "q"]
      , Right ["c", "d", "q"]
      , Right ["c", "d", "q"]
      , Right ["c", "d", "q"]
      , Right [] ]

  test "a break inside a controlled call gives its loop a reference that is reborrowed" $
    map (\program => bimap show namesOfReborrowedReferences (signaturesAndBodiesTables program))
      [ "fn f(b: bool, c: &qbit, q: &qbit, t: &qbit) { H(loop { ctrl(if b { break q; } else { c }).apply(X)(t); }); }"
      , "fn f(b: bool, c: &qbit, d: &qbit, q: &qbit, t: &qbit) { H(loop { ctrl(c, if b { break q; } else { d }).apply(X)(t); }); }"
      , "fn f(b: bool, c: &qbit, q: &qbit, t: &qbit) { H(loop { ctrl(c).apply(if b { break q; } else { X })(t); }); }" ]
      `shouldBe`
      [ Right ["c", "q", "t"]
      , Right ["c", "d", "q", "t"]
      , Right ["c", "q", "t"] ]

  test "each control and target is reborrowed once" $
    map (\program => bimap show numberOfReborrows (signaturesAndBodiesTables program))
      [ "fn f(c: &qbit, d: &qbit, q: &qbit) { ctrl(c, d).apply(X)(q); }"
      , "fn g(q: &qbit) {} fn f(c: &qbit, d: &qbit, q: &qbit) { ctrl(c, d).apply(g)(q); }"
      , "fn g() {} fn f(c: &qbit, d: &qbit) { ctrl(c, d).apply(g)(); }" ]
      `shouldBe`
      [ Right 3
      , Right 3
      , Right 2 ]

  -- The limit is reported before the controls and the callable are checked.
  test "a controlled callable that is not called at once is an implementation limit" $
    map signaturesAndBodiesOutcome
      [ "fn f(q0: &qbit, q1: &qbit) { let g = ctrl(q0).apply(X); g(q1); }"
      , "fn f(c: &qbit) { ctrl(c).apply(X); }"
      , "fn g(h: unitary fn(q: &qbit)) {} fn f(c: &qbit) { g(ctrl(c).apply(H)); }"
      , "fn f(c: &qbit) -> unitary fn(q: &qbit) { ctrl(c).apply(H) }"
      , "fn f(c: &qbit, q: &qbit) { { ctrl(c).apply(H) }(q); }"
      , "fn f(c: &qbit, d: &qbit, q: &qbit) { ctrl(c).apply(ctrl(d).apply(X))(q); }"
      , "fn f(b: bool) { let g = ctrl(b + b).apply(5); }" ]
      `shouldBe`
      [ rejectedWith (UnsupportedFeature "stored controlled callable" (spanAt 1 38))
      , rejectedWith (UnsupportedFeature "stored controlled callable" (spanAt 1 18))
      , rejectedWith (UnsupportedFeature "stored controlled callable" (spanAt 1 53))
      , rejectedWith (UnsupportedFeature "stored controlled callable" (spanAt 1 42))
      , rejectedWith (UnsupportedFeature "stored controlled callable" (spanAt 1 30))
      , rejectedWith (UnsupportedFeature "stored controlled callable" (spanAt 1 52))
      , rejectedWith (UnsupportedFeature "stored controlled callable" (spanAt 1 25)) ]

  test "a controlled callable in parentheses is called at once" $
    signaturesAndBodiesOutcome "fn f(c: &qbit, q: &qbit) { (ctrl(c).apply(H))(q); }" `shouldBe` accepted

-- A gate held by a value: it keeps both of its forms until a function type is expected or
-- joined, and has only the form of that function from then on.
gateAliasTests : List TestResult
gateAliasTests = Test.do
  test "a gate alias keeps both forms" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> qbit { let g = H; g(&q); g(q) }" `shouldBe` accepted

  test "a mutable gate alias can be reassigned" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let mut h = H; h = X; h(q); }" `shouldBe` accepted

  -- The gate types are those of H, of the target h and of X.
  test "a reassigned gate alias is called as a value with the effect of the gate that initialized it" $
    bimap show (\typeTables => (localBindingTypes "h" typeTables, callableTypesOfExpressions typeTables, describeCallResolutions typeTables))
      (signaturesAndBodiesTables "fn f(q: &qbit) { let mut h = H; h = X; h(q); }")
      `shouldBe` Right
        ( [gateType 0 1 EffectUnitary]
        , [gateType 0 1 EffectUnitary, gateType 0 1 EffectUnitary, gateType 0 1 EffectUncompsafe, fnType EffectUnitary [qbitRef] unit]
        , ["function value, arguments [\"threaded\"]"] )

  test "a gate keeps both forms wherever a value can hold it" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: qbit) -> qbit { let h; h = H; h(&q); h(q) }"
      , "fn f(q: qbit) -> qbit { let t = (H, 1); t.0(&q); t.0(q) }"
      , "fn f(q: qbit) -> qbit { let (h, n) = (H, 1); h(&q); h(q) }"
      , "fn f(q: qbit) -> qbit { let hs = [H, X]; hs[0](&q); hs[0](q) }"
      , "fn f(q: qbit) -> qbit { let r = &H; r(&q); r(q) }"
      , "fn f(q: qbit) -> qbit { let mut h = H; let r = &mut h; *r = X; r(&q); r(q) }"
      , "fn f(q: qbit) -> qbit { let h = loop { break H; }; h(&q); h(q) }"
      , "fn f(b: bool, q: qbit) -> qbit { let h = if b { H } else { X }; h(&q); h(q) }" ]
      `shouldBe` replicate 8 accepted

  test "a gate joined with a function has only the form of that function" $
    map signaturesAndBodiesOutcome
      [ "unitary fn owned(q: qbit) -> qbit { q } fn f(b: bool, q: qbit) -> qbit { let g = if b { H } else { owned }; g(q) }"
      , "unitary fn owned(q: qbit) -> qbit { q } fn f(b: bool, q: &qbit) { let g = if b { H } else { owned }; g(q); }"
      , "unitary fn borrowed(q: &qbit) {} fn f(b: bool, q: &qbit) { let g = if b { H } else { borrowed }; g(q); }"
      , "unitary fn borrowed(q: &qbit) {} fn f(b: bool, q: qbit) { let g = if b { H } else { borrowed }; g(q); }" ]
      `shouldBe`
      [ accepted, rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 104))
      , accepted, rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 99)) ]

  test "a gate held as a function type has only the form of that type" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit) { let g: unitary fn(q: qbit) -> qbit = H; g(q); }"
      , "fn f(q: qbit) { let g: unitary fn(q: &qbit) = H; g(q); }"
      , "fn f(a: angle32, q: &qbit) { let g: unitary fn(t: param, q: &qbit) = RX; g(a, q); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 60))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 52))
      , rejectedWith (TypeMismatch param angle32 (spanAt 1 76)) ]

-- Context propagation and delayed writeback (spec §6, §7, §48)
contextualInferenceTests : List TestResult
contextualInferenceTests = Test.do
  test "a return context fixes an unsuffixed integer before range checking" $
    signaturesAndBodiesOutcome "fn f() -> u8 { 255 }"
      `shouldBe` accepted

  test "a call argument is checked before its integer type is defaulted" $
    signaturesAndBodiesOutcome "fn keep(x: u8) -> u8 { x } fn f() -> u8 { keep(255) }"
      `shouldBe` accepted

  test "an assignment propagates the target type to its literal" $
    signaturesAndBodiesOutcome "fn f() -> u8 { let mut x: u8 = 0; x = 255; x }"
      `shouldBe` accepted

  test "nested tuple and array expectations reach each literal" $
    signaturesAndBodiesOutcome "fn f() -> ([u8; 2], (bool, i16)) { ([1, 255], (true, -32768)) }"
      `shouldBe` accepted

  test "a later array annotation range-checks every previously inferred element" $
    signaturesAndBodiesOutcome "fn f() { let xs = [1, 256]; let ys: [u8; 2] = xs; }"
      `shouldBe` rejectedWith (IntegerLiteralOutOfRange 256 u8 (spanAt 1 23))

  test "a gate call makes an open float local an angle64, which a later f32 constraint does not fit" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let theta = 0.5; RX(theta, q); let x: f32 = theta; }"
      `shouldBe` rejectedWith (TypeMismatch f32 angle64 (spanAt 1 62))

  test "ordinary angle parameters do not inherit a gate float coercion" $
    signaturesAndBodiesOutcome "fn rotate(theta: angle64) {} fn f(x: f64) { rotate(x); }"
      `shouldBe` rejectedWith (TypeMismatch angle64 f64 (spanAt 1 52))

  test "ordinary float parameters do not implicitly convert integers" $
    signaturesAndBodiesOutcome "fn take(x: f64) {} fn f(x: i32) { take(x); }"
      `shouldBe` rejectedWith (TypeMismatch f64 i32 (spanAt 1 40))

  test "an unreachable tail still gives a diverging block its type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { { return 1; true } }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 29))

  test "nested loops keep their break-value types separate" $
    signaturesAndBodiesOutcome "fn f() -> i32 { loop { let done: bool = loop { break true; }; if done { break 7; } } }"
      `shouldBe` accepted


-- The type of a gate used as a value. A gate keeps it until a function is expected or
-- joined, whose form it then takes.
gateKeepsItsTypeAndIsNotCoerced : TypeTables -> Bool
gateKeepsItsTypeAndIsNotCoerced typeTables =
  let recordedTypes = values typeTables.expressionTypes
  in elem (gateType 0 1 EffectUnitary) recordedTypes
       && not (elem (fnType EffectUnitary [qbitRef] unit) recordedTypes)
       && null (values typeTables.coercions)

gateTypeTests : List TestResult
gateTypeTests = Test.do
  test "a local, a tuple, an array and a reference keep the type of a gate" $
    map (\program => bimap show (localBindingTypes "g") (signaturesAndBodiesTables program))
      [ "fn f() { let g = CU1; }"
      , "fn f() { let g; g = X; }"
      , "fn f() { let g = (H, 1); }"
      , "fn f() { let g = [H; 2]; }"
      , "fn f() { let g = &H; }" ]
      `shouldBe`
      [ Right [gateType 1 2 EffectUnitary], Right [gateType 0 1 EffectUncompsafe], Right [tuple [gateType 0 1 EffectUnitary, i32]], Right [array (gateType 0 1 EffectUnitary) 2]
      , Right [ref (gateType 0 1 EffectUnitary)] ]

  test "a gate holds no owned qubit" $
    signaturesAndBodiesOutcome "fn f() { let linear g = H; }"
      `shouldBe` rejectedWith (InvalidQuantumQualifier "linear" (gateType 0 1 EffectUnitary) (spanAt 1 14))

  test "a gate fits a function type that takes the gate's qubits owned, and one that takes them borrowed" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let g: unitary fn(q: qbit) -> qbit = H; }"
      , "fn f() { let g: unitary fn(q: &qbit) = H; }"
      , "fn f() { let g: unitary fn(a: qbit, b: qbit) -> (qbit, qbit) = CX; }"
      , "fn f() { let g: unitary fn(a: &qbit, b: &qbit) = CX; }"
      , "fn f() { let g: unitary fn(theta: angle64) = GPHASE; }" ]
      `shouldBe` replicate 5 accepted

  test "a gate takes each angle as the angle32, angle64 or param that the function type states" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let g: unitary fn(a: angle32, b: param, c: angle64, q: qbit) -> qbit = U; }"
      , "fn f() { let g: unitary fn(a: param, q: &qbit) = RX; }"
      , "fn f() { let g: unitary fn(a: f64, q: qbit) -> qbit = RX; }" ]
      `shouldBe`
      [ accepted, accepted, rejectedWith (TypeMismatch (fnType EffectUnitary [f64, linearQbit] linearQbit) (gateType 1 1 EffectUnitary) (spanAt 1 55)) ]

  test "a gate does not fit a function type that takes one qubit owned and another one borrowed" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let g: unitary fn(a: &qbit, b: qbit) -> qbit = CX; }"
      , "fn f() { let g: unitary fn(a: qbit, b: &qbit) -> qbit = CX; }"
      , "fn f() { let g: unitary fn(a: &qbit, b: qbit) = CX; }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (fnType EffectUnitary [qbitRef, linearQbit] linearQbit) (gateType 0 2 EffectUncompsafe) (spanAt 1 57))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [linearQbit, qbitRef] linearQbit) (gateType 0 2 EffectUncompsafe) (spanAt 1 57))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [qbitRef, linearQbit] unit) (gateType 0 2 EffectUncompsafe) (spanAt 1 49)) ]

  test "a gate does not fit a function type that takes other numbers of angles or qubits" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let g: unitary fn(q: qbit) -> qbit = CH; }"
      , "fn f() { let g: unitary fn(q: qbit) -> qbit = RX; }"
      , "fn f() { let g: unitary fn(a: param, q: &qbit) = H; }"
      , "fn f() { let g: unitary fn(a: param, q: &qbit) = U2; }"
      , "fn f() { let g: unitary fn(a: param, q: &qbit) = CU1; }"
      , "fn f() { let g: unitary fn(a: &qbit, b: &qbit) = H; }"
      , "fn f() { let g: unitary fn() = H; }"
      , "fn f() { let g: unitary fn() = GPHASE; }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (fnType EffectUnitary [linearQbit] linearQbit) (gateType 0 2 EffectUnitary) (spanAt 1 47))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [linearQbit] linearQbit) (gateType 1 1 EffectUnitary) (spanAt 1 47))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [param, qbitRef] unit) (gateType 0 1 EffectUnitary) (spanAt 1 50))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [param, qbitRef] unit) (gateType 2 1 EffectUnitary) (spanAt 1 50))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [param, qbitRef] unit) (gateType 1 2 EffectUnitary) (spanAt 1 50))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [qbitRef, qbitRef] unit) (gateType 0 1 EffectUnitary) (spanAt 1 50))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [] unit) (gateType 0 1 EffectUnitary) (spanAt 1 32))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [] unit) (gateType 1 0 EffectUnitary) (spanAt 1 32)) ]

  test "a gate gives back each qubit it owns and nothing for a borrowed one" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let g: unitary fn(q: qbit) = H; }"
      , "fn f() { let g: unitary fn(q: &qbit) -> qbit = H; }"
      , "fn f() { let g: unitary fn(a: qbit, b: qbit) -> qbit = CH; }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (fnType EffectUnitary [linearQbit] unit) (gateType 0 1 EffectUnitary) (spanAt 1 39))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [qbitRef] linearQbit) (gateType 0 1 EffectUnitary) (spanAt 1 48))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [linearQbit, linearQbit] linearQbit) (gateType 0 2 EffectUnitary) (spanAt 1 56)) ]

  test "a gate fits a function type only when its effect is at most the expected one" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let g: fn(q: qbit) -> qbit = H; }"
      , "fn f() { let g: uncompsafe fn(q: qbit) -> qbit = X; }"
      , "fn f() { let g: uncompsafe fn(q: qbit) -> qbit = H; }"
      , "fn f() { let g: classical fn(q: &qbit) = X; }" ]
      `shouldBe`
      [ accepted, accepted, rejectedWith (TypeMismatch (fnType EffectUncompsafe [linearQbit] linearQbit) (gateType 0 1 EffectUnitary) (spanAt 1 50))
      , rejectedWith (TypeMismatch (fnType EffectClassical [qbitRef] unit) (gateType 0 1 EffectUncompsafe) (spanAt 1 42)) ]

  test "a gate can be neither compared nor cast" $
    map signaturesAndBodiesOutcome
      [ "fn f() -> bool { H == H }"
      , "fn f() -> i32 { H as i32 }" ]
      `shouldBe`
      [ rejectedWith (InvalidBinaryOperands "==" (gateType 0 1 EffectUnitary) (gateType 0 1 EffectUnitary) (spanAt 1 18))
      , rejectedWith (InvalidCast (gateType 0 1 EffectUnitary) i32 (spanAt 1 17)) ]

  test "a gate that is used as a function keeps the type of the gate and records no coercion" $
    bimap show gateKeepsItsTypeAndIsNotCoerced (signaturesAndBodiesTables "fn f() { let g: unitary fn(q: &qbit) = H; }")
      `shouldBe` Right True

  test "a gate fits a gate type only with the same counts and an effect that is at most the expected one" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let mut h = H; h = X; }"
      , "fn f() { let mut h = X; h = H; }"
      , "fn f() { let mut h = H; h = CH; }"
      , "fn f() { let mut h = H; h = RX; }" ]
      `shouldBe`
      [ accepted, rejectedWith (TypeMismatch (gateType 0 1 EffectUncompsafe) (gateType 0 1 EffectUnitary) (spanAt 1 29))
      , rejectedWith (TypeMismatch (gateType 0 1 EffectUnitary) (gateType 0 2 EffectUnitary) (spanAt 1 29))
      , rejectedWith (TypeMismatch (gateType 0 1 EffectUnitary) (gateType 1 1 EffectUnitary) (spanAt 1 29)) ]

  test "a function does not fit a gate type, and an annotated function type takes both" $
    map signaturesAndBodiesOutcome
      [ "unitary fn owned(q: qbit) -> qbit { q } fn f() { let mut h = H; h = owned; }"
      , "unitary fn owned(q: qbit) -> qbit { q } fn f() { let mut h: unitary fn(q: qbit) -> qbit = H; h = owned; h = X; }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (gateType 0 1 EffectUnitary) (fnType EffectUnitary [linearQbit] linearQbit) (spanAt 1 69)), accepted ]

  test "a gate becomes a function where it is written, and not inside an array or behind a reference" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let gs: [unitary fn(q: qbit) -> qbit; 2] = [H, X]; }"
      , "fn f() { let gs = [H, X]; let ks: [unitary fn(q: qbit) -> qbit; 2] = gs; }"
      , "fn f() { let r = &H; let s: &unitary fn(q: qbit) -> qbit = r; }" ]
      `shouldBe`
      [ accepted, rejectedWith (TypeMismatch (array (fnType EffectUnitary [linearQbit] linearQbit) 2) (array (gateType 0 1 EffectUnitary) 2) (spanAt 1 70))
      , rejectedWith (TypeMismatch (ref (fnType EffectUnitary [linearQbit] linearQbit)) (ref (gateType 0 1 EffectUnitary)) (spanAt 1 60)) ]

  test "the gates inside two arrays must have the same counts and the same effect" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let a = [H, X]; let mut b = [Y, Z]; b = a; }"
      , "fn f() { let a = [X, X]; let mut b = [H, H]; b = a; }"
      , "fn f() { let a = [H, H]; let mut b = [CH, CH]; b = a; }"
      , "fn f() { let a = [H, H]; let mut b = [RX, RX]; b = a; }" ]
      `shouldBe`
      [ accepted, rejectedWith (TypeMismatch (array (gateType 0 1 EffectUnitary) 2) (array (gateType 0 1 EffectUncompsafe) 2) (spanAt 1 50))
      , rejectedWith (TypeMismatch (array (gateType 0 2 EffectUnitary) 2) (array (gateType 0 1 EffectUnitary) 2) (spanAt 1 52))
      , rejectedWith (TypeMismatch (array (gateType 1 1 EffectUnitary) 2) (array (gateType 0 1 EffectUnitary) 2) (spanAt 1 52)) ]

  test "joined gates are a gate with the weaker effect" $
    map (\program => bimap show (localBindingTypes "g") (signaturesAndBodiesTables program))
      [ "fn f(c: bool) { let g = if c { H } else { X }; }"
      , "fn f(c: bool) { let g = if c { X } else { H }; }"
      , "fn f(c: bool) { let g = if c { X } else { I }; }"
      , "fn f() { let g = [CX, CZ, SWAP]; }"
      , "fn f(c: bool) { let g = loop { if c { break X; } break H; }; }"
      , "fn f(c: bool) { let g = if c { (X, 1) } else { (H, 2) }; }" ]
      `shouldBe`
      [ Right [gateType 0 1 EffectUnitary], Right [gateType 0 1 EffectUnitary], Right [gateType 0 1 EffectUncompsafe], Right [array (gateType 0 2 EffectUnitary) 3]
      , Right [gateType 0 1 EffectUnitary], Right [tuple [gateType 0 1 EffectUnitary, i32]] ]

  test "gates that take other numbers of angles or qubits do not join" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { let g = if c { H } else { RX }; }"
      , "fn f() { let g = [H, CH]; }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (gateType 0 1 EffectUnitary) (gateType 1 1 EffectUnitary) (spanAt 1 43))
      , rejectedWith (TypeMismatch (gateType 0 1 EffectUnitary) (gateType 0 2 EffectUnitary) (spanAt 1 22)) ]

  test "a gate and a function join to a function in the form of that function" $
    map (\program => bimap show (localBindingTypes "g") (signaturesAndBodiesTables program))
      [ "unitary fn owned(q: qbit) -> qbit { q } fn f(c: bool) { let g = if c { H } else { owned }; }"
      , "unitary fn owned(q: qbit) -> qbit { q } fn f(c: bool) { let g = if c { owned } else { H }; }"
      , "unitary fn borrowed(q: &qbit) {} fn f(c: bool) { let g = if c { X } else { borrowed }; }"
      , "fn general_borrowed(q: &qbit) {} fn f() { let g = [general_borrowed, H]; }"
      , "unitary fn owned(q: qbit) -> qbit { q } fn f() { let g = [H, owned, X]; }"
      , "unitary fn rotated(a: param, q: &qbit) {} fn f(c: bool) { let g = loop { if c { break RX; } break rotated; }; }" ]
      `shouldBe`
      [ Right [fnType EffectUnitary [linearQbit] linearQbit], Right [fnType EffectUnitary [linearQbit] linearQbit], Right [fnType EffectUnitary [qbitRef] unit]
      , Right [array (fnType EffectGeneral [qbitRef] unit) 2], Right [array (fnType EffectUnitary [linearQbit] linearQbit) 3], Right [fnType EffectUnitary [param, qbitRef] unit] ]

  test "a gate does not join a function with parameters that the gate cannot take" $
    map signaturesAndBodiesOutcome
      [ "unitary fn pair(a: &qbit, b: &qbit) {} fn f(c: bool) { let g = if c { H } else { pair }; }"
      , "unitary fn pair(a: &qbit, b: &qbit) {} fn f() { let g = [pair, H]; }"
      , "unitary fn owned(q: qbit) -> qbit { q } unitary fn borrowed(q: &qbit) {} fn f() { let g = [H, owned, borrowed]; }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (gateType 0 1 EffectUnitary) (fnType EffectUnitary [qbitRef, qbitRef] unit) (spanAt 1 82))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [qbitRef, qbitRef] unit) (gateType 0 1 EffectUnitary) (spanAt 1 64))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [linearQbit] linearQbit) (fnType EffectUnitary [qbitRef] unit) (spanAt 1 102)) ]

  test "a gate beside a reference in an array element still joins the one in the next element" $
    map (\program => bimap show (localBindingTypes "g") (signaturesAndBodiesTables program))
      [ "fn f(x: &i32) { let g = [(X, x), (H, x)]; }"
      , "unitary fn owned(q: qbit) -> qbit { q } fn f(x: &i32) { let g = [(H, x), (owned, x)]; }" ]
      `shouldBe`
      [ Right [array (tuple [gateType 0 1 EffectUnitary, ref i32]) 2], Right [array (tuple [fnType EffectUnitary [linearQbit] linearQbit, ref i32]) 2] ]

-- Joined callable types and schemes (spec §53, §61)
functionJoinTests : List TestResult
functionJoinTests = Test.do
  test "a branch join retains the weaker function effect" $
    signaturesAndBodiesOutcome "classical fn pure_value(x: i32) -> i32 { x } fn general_value(x: i32) -> i32 { x } fn f(flag: bool) -> i32 { let g = if flag { pure_value } else { general_value }; g(1) }"
      `shouldBe` accepted

  test "a joined function cannot regain the stronger effect of one branch" $
    signaturesAndBodiesOutcome "classical fn pure_value(x: i32) -> i32 { x } fn general_value(x: i32) -> i32 { x } fn f(flag: bool) { let g = if flag { pure_value } else { general_value }; let h: classical fn(x: i32) -> i32 = g; }"
      `shouldBe` rejectedWith (TypeMismatch (fnType EffectClassical [i32] i32) (fnType EffectGeneral [i32] i32) (spanAt 1 195))

  test "an inferred array joins function effects across its elements" $
    signaturesAndBodiesOutcome "classical fn pure_value(x: i32) -> i32 { x } fn general_value(x: i32) -> i32 { x } fn f() -> i32 { let fs = [pure_value, general_value]; fs[0](1) }"
      `shouldBe` accepted

  test "a tuple branch join recursively joins its callable component" $
    signaturesAndBodiesOutcome "classical fn pure_value(x: i32) -> i32 { x } fn general_value(x: i32) -> i32 { x } fn f(flag: bool) -> i32 { let pair = if flag { (pure_value, 1) } else { (general_value, 2) }; pair.0(pair.1) }"
      `shouldBe` accepted

  test "loop breaks join function effects before the callable is used" $
    signaturesAndBodiesOutcome "classical fn pure_value(x: i32) -> i32 { x } fn general_value(x: i32) -> i32 { x } fn f(flag: bool) -> i32 { let g = loop { if flag { break pure_value; } break general_value; }; g(1) }"
      `shouldBe` accepted

  test "joining two gates preserves a compatible borrowed signature" $
    signaturesAndBodiesOutcome "fn f(flag: bool, q: &qbit) { let gate = if flag { H } else { X }; gate(q); }"
      `shouldBe` accepted

  test "a gate array preserves a compatible borrowed signature" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let gates = [H, X]; gates[0](q); gates[1](q); }"
      `shouldBe` accepted


-- Directional coercions at checked boundaries (spec §9, §51, §61)
mutableArrayBorrowRecordsBothReferenceCoercionsInOrder : TypeTables -> Bool
mutableArrayBorrowRecordsBothReferenceCoercionsInOrder typeTables =
  case Data.SortedMap.toList typeTables.coercions of
    [(coercedNodeId, [MutableToSharedReference, ArrayToSlice 2])] =>
      lookup coercedNodeId typeTables.expressionTypes == Just (refMut (array i32 2))
    _ => False

referenceToMutableReferenceRecordsBothCoercionsInOrder : TypeTables -> Bool
referenceToMutableReferenceRecordsBothCoercionsInOrder typeTables =
  case values typeTables.coercions of
    [[ReferenceToInnerReference, MutableToSharedReference]] => True
    _ => False

coercionBoundaryTests : List TestResult
coercionBoundaryTests = Test.do
  test "a returned array reference coerces to a slice reference" $
    signaturesAndBodiesOutcome "fn f(xs: &[i32; 3]) -> &[i32] { xs }"
      `shouldBe` accepted

  test "an assigned array reference coerces to a slice reference" $
    signaturesAndBodiesOutcome "fn f(a: &[i32; 2], s: &[i32]) { let mut t = s; t = a; }"
      `shouldBe` accepted

  test "a mutable array reference can reborrow as a shared slice argument" $
    signaturesAndBodiesOutcome "fn first(xs: &[i32]) -> i32 { xs[0] } fn f() -> i32 { let mut xs = [1, 2]; first(&mut xs) }"
      `shouldBe` accepted

  test "a mutable array reference coerces to a mutable slice argument" $
    signaturesAndBodiesOutcome "fn replace(xs: &mut [i32]) { xs[0] = 7; } fn f() -> i32 { let mut xs = [1, 2]; replace(&mut xs); xs[0] }"
      `shouldBe` accepted

  test "a gate specializes to a borrowed function-typed parameter" $
    signaturesAndBodiesOutcome "fn apply_gate(g: unitary fn(q: &qbit), q: &qbit) { g(q); } fn f(q: &qbit) { apply_gate(H, q); }"
      `shouldBe` accepted

  test "an ordinary call cannot widen a concrete f32 to f64" $
    signaturesAndBodiesOutcome "fn take(x: f64) {} fn f(x: f32) { take(x); }"
      `shouldBe` rejectedWith (TypeMismatch f64 f32 (spanAt 1 40))

  test "an expected tuple type coerces an array reference component to a slice" $
    signaturesAndBodiesOutcome "fn f(a: &[i32; 2]) -> i32 { let t: (&[i32], i32) = (a, 1); t.1 }" `shouldBe` accepted

  test "a mutable array reference coerces to a shared slice reference, recording both coercions in order" $
    bimap show mutableArrayBorrowRecordsBothReferenceCoercionsInOrder (signaturesAndBodiesTables "fn f() { let mut a = [1, 2]; let s: &[i32] = &mut a; }")
      `shouldBe` Right True

  test "a shared array reference does not coerce to a mutable slice reference" $
    signaturesAndBodiesOutcome "fn f() { let a = [1, 2]; let s: &mut [i32] = &a; }"
      `shouldBe` rejectedWith (TypeMismatch (refMut (slice i32)) (ref (array i32 2)) (spanAt 1 46))

  test "a reference to a reference coerces to the reference it reaches" $
    signaturesAndBodiesOutcome "fn g(x: &i32) -> i32 { *x } fn f(xs: &[i32]) -> i32 { let mut s = 0; for x in xs { s += g(&x) + g(& &x); } s }"
      `shouldBe` accepted

  test "a reference to a mutable reference coerces to a shared reference, and to a mutable one when it is mutable itself" $
    signaturesAndBodiesOutcome "fn g(x: &i32) {} fn h(x: &mut i32) {} fn f(r: &mut i32) { let mut m = r; g(&m); g(&mut m); h(&mut m); h(&mut &mut m); }"
      `shouldBe` accepted

  test "a reference to a slice reference coerces to the slice reference" $
    signaturesAndBodiesOutcome "fn g(xs: &[i32]) {} fn h(xs: &mut [i32]) {} fn f(s: &[i32], m: &mut [i32]) { g(&s); g(&m); let mut n = m; h(&mut n); }"
      `shouldBe` accepted

  test "a reference to a qbit reference coerces to the qbit reference" $
    signaturesAndBodiesOutcome "fn g(q: &qbit) {} fn h(qs: &[qbit]) {} fn f(qs: &[qbit]) { for q in qs { g(&q); } h(&qs); }"
      `shouldBe` accepted

  test "removing an outer reference and sharing the inner one are recorded in that order" $
    bimap show referenceToMutableReferenceRecordsBothCoercionsInOrder (signaturesAndBodiesTables "fn g(x: &i32) {} fn f(r: & &mut i32) { g(r); }")
      `shouldBe` Right True

  test "a reference to an array reference does not coerce to a slice reference" $
    signaturesAndBodiesOutcome "fn g(xs: &[i32]) {} fn f(a: &[i32; 2]) { g(&a); }"
      `shouldBe` rejectedWith (TypeMismatch (ref (slice i32)) (ref (ref (array i32 2))) (spanAt 1 44))

  test "a shared reference to a mutable reference does not coerce to a mutable reference" $
    signaturesAndBodiesOutcome "fn g(x: &mut i32) {} fn f(r: & &mut i32) { g(r); }"
      `shouldBe` rejectedWith (TypeMismatch (refMut i32) (ref (refMut i32)) (spanAt 1 46))

  test "a mutable reference cannot be reached through a shared reference inside a mutable one" $
    signaturesAndBodiesOutcome "fn g(x: &mut i32) {} fn f(r: &i32) { let mut s = r; g(&mut s); }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 55))

  test "a reference does not coerce to a reference to a reference" $
    signaturesAndBodiesOutcome "fn g(x: & &i32) {} fn f(r: &i32) { g(r); }"
      `shouldBe` rejectedWith (TypeMismatch (ref (ref i32)) (ref i32) (spanAt 1 38))

  test "a reference to a reference to another type is a mismatch of the whole types" $
    signaturesAndBodiesOutcome "fn g(x: &u8) {} fn f(r: &i32) { g(&r); }"
      `shouldBe` rejectedWith (TypeMismatch (ref u8) (ref (ref i32)) (spanAt 1 35))

  test "each element of a borrowed array coerces to the element type of the expected slice or array" $
    signaturesAndBodiesOutcome "fn g(xs: &[&[i32]]) {} fn f() { let a: &[&[i32]] = &[&[1, 2], &[3]]; let b: &[&[i32]; 2] = &[&[1, 2], &[3]]; let c: &mut [&[i32]] = &mut [&[1, 2], &[3]]; let d: &[&[&[i32]]] = &[&[&[1, 2], &[3]], &[&[4]]]; g(&[&[1, 2], &[3]]); }"
      `shouldBe` accepted

  test "each component of a borrowed tuple coerces to its expected component type" $
    signaturesAndBodiesOutcome "fn f() { let a: &(&[i32], i32) = &(&[1, 2], 3); let b: &[(&[i32], u8)] = &[(&[1, 2], 1), (&[3], 2)]; }"
      `shouldBe` accepted

  test "a borrowed repetition, block, if or loop passes on the expected referenced type" $
    signaturesAndBodiesOutcome "fn f(c: bool, r: &[i32; 2]) { let a: &[&[i32]; 3] = &[&[1, 2]; 3]; let b: & &[i32] = &{ r }; let d: &[&[i32]; 2] = &if c { [&[1, 2], &[3]] } else { [&[1], &[]] }; let e: &[&[i32]; 2] = &loop { break [&[1, 2], &[3]]; }; }"
      `shouldBe` accepted

  test "a borrow of a borrow passes on the expected type, but the inner borrow does not coerce" $
    ( signaturesAndBodiesOutcome "fn f() { let a: & &[&[i32]; 2] = & &[&[1, 2], &[3]]; let b: & &(&[i32], i32) = & &(&[1, 2], 3); }"
    , signaturesAndBodiesOutcome "fn f() { let a: & &[i32] = & &[1, 2]; }"
    ) `shouldBe` (accepted, rejectedWith (TypeMismatch (ref (ref (slice i32))) (ref (ref (array i32 2))) (spanAt 1 28)))

  test "the elements of a borrowed local array do not coerce" $
    signaturesAndBodiesOutcome "fn f() { let a = [&[1, 2], &[3, 4]]; let s: &[&[i32]] = &a; }"
      `shouldBe` rejectedWith (TypeMismatch (ref (slice (ref (slice i32)))) (ref (array (ref (array i32 2)) 2)) (spanAt 1 57))

  -- As in Rust, which passes no element type from a slice to a repetition.
  test "the element of a borrowed repetition does not coerce to the element type of an expected slice" $
    signaturesAndBodiesOutcome "fn f() { let s: &[&[i32]] = &[&[1, 2]; 3]; }"
      `shouldBe` rejectedWith (TypeMismatch (ref (slice (ref (slice i32)))) (ref (array (ref (array i32 2)) 3)) (spanAt 1 29))

  test "a borrowed array reports a wrong element at the element, and a wrong length at the borrow" $
    ( signaturesAndBodiesOutcome "fn f() { let s: &[i32] = &[true]; }"
    , signaturesAndBodiesOutcome "fn f() { let s: &[&[i32]; 3] = &[&[1, 2], &[3]]; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch i32 bool (spanAt 1 28))
      , rejectedWith (TypeMismatch (ref (array (ref (slice i32)) 3)) (ref (array (ref (slice i32)) 2)) (spanAt 1 32)) )

  -- The expected type of a reference states no quantum usage for the qubits it borrows.
  test "owned qubits can be borrowed as parts of a new tuple, array or block value" $
    signaturesAndBodiesOutcome "fn f(p: qbit, q: qbit, r: qbit, s: qbit, t: qbit) { let a: &(qbit, qbit) = &(p, q); let b: &[qbit] = &[r, s]; let c: &qbit = &{ t }; }"
      `shouldBe` accepted

  -- Checking the elements in turn would fix the open element type to a's type.
  test "the elements of a borrowed array assigned where the element type is open are joined" $
    signaturesAndBodiesOutcome "classical fn a(x: u32) -> u32 { x } fn b(x: u32) -> u32 { x } fn f() { let mut s = &[][0..0]; s = &[a, b]; }"
      `shouldBe` accepted


-- References joined without an expected type. As in Rust, the branches of an `if` and the
-- elements of an array coerce in either direction, and the breaks of a `loop` only to the
-- type of the breaks before them, unless the `loop` is itself joined with values before it.
twoValuesRecordTheirArrayToSliceCoercion : TypeTables -> Bool
twoValuesRecordTheirArrayToSliceCoercion typeTables =
  case values typeTables.coercions of
    [[ArrayToSlice 2], [ArrayToSlice 2]] => True
    _ => False

earlierElementsRecordTheCoercionsOfEachJoinInOrder : TypeTables -> Bool
earlierElementsRecordTheCoercionsOfEachJoinInOrder typeTables =
  case values typeTables.coercions of
    [[Reborrow, MutableToSharedReference, ArrayToSlice 2], [ArrayToSlice 2]] => True
    _ => False

referenceJoinTests : List TestResult
referenceJoinTests = Test.do
  test "a mutable and a shared reference join to a shared reference, in either order" $
    ( bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, s: &i32) { let r = if c { m } else { s }; }")
    , bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, s: &i32) { let r = if c { s } else { m }; }")
    ) `shouldBe` (Right [ref i32], Right [ref i32])

  test "a reference and a reference to a reference join to the reference, in either order" $
    ( bimap show (localBindingTypes "a") (signaturesAndBodiesTables "fn f(r: &i32, rr: & &i32) { let a = [r, rr]; }")
    , bimap show (localBindingTypes "a") (signaturesAndBodiesTables "fn f(r: &i32, rr: & &i32) { let a = [rr, r]; }")
    ) `shouldBe` (Right [array (ref i32) 2], Right [array (ref i32) 2])

  test "every branch of a chained if joins to the slice reference in one of them" $
    ( bimap show twoValuesRecordTheirArrayToSliceCoercion (signaturesAndBodiesTables "fn f(c: bool, d: bool, s: &[i32]) { let r = if c { s } else if d { &[1, 2] } else { &[3, 4] }; }")
    , bimap show twoValuesRecordTheirArrayToSliceCoercion (signaturesAndBodiesTables "fn f(c: bool, d: bool, s: &[i32]) { let r = if c { &[1, 2] } else if d { &[3, 4] } else { s }; }")
    ) `shouldBe` (Right True, Right True)

  test "each earlier array element records the coercions of every later join, in order" $
    bimap show earlierElementsRecordTheCoercionsOfEachJoinInOrder (signaturesAndBodiesTables "fn f(m: &mut [i32; 2], a: &[i32; 2], s: &[i32]) { let xs = [m, a, s]; }")
      `shouldBe` Right True

  test "a diverging branch records no coercion when the others join" $
    bimap show twoValuesRecordTheirArrayToSliceCoercion (signaturesAndBodiesTables "fn f(c: bool, d: bool, e: bool, s: &[i32]) { let r = if c { return } else if d { &[1, 2] } else if e { &[3, 4] } else { s }; }")
      `shouldBe` Right True

  test "array references of qubits join to a slice reference" $
    signaturesAndBodiesOutcome "fn f(c: bool, a: &[qbit; 2], s: &[qbit]) { let r: (&[qbit], i32) = (if c { a } else { s }, 1); let t = if c { a } else { s }; let u: &[qbit] = t; }"
      `shouldBe` accepted

  test "a later break value coerces to the type of the earlier ones" $
    ( bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(c: bool, s: &[i32]) { let r = loop { if c { break s; } break &[1]; }; }")
    , bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, s: &i32) { let r = loop { if c { break s; } break m; }; }")
    ) `shouldBe` (Right [ref (slice i32)], Right [ref i32])

  test "a later break value that changes the type of a loop does not change the type that a let expects of it" $
    signaturesAndBodiesOutcome "fn f(c: bool, s: &[i32]) { let r = loop { if c { break &[1]; } break s; }; }"
      `shouldBe` rejectedWith (TypeMismatch (ref (array i32 1)) (ref (slice i32)) (spanAt 1 36))

  -- A `&mut` that a join coerces, or that joins an earlier `&mut`, is reborrowed, as an explicit `&mut *rs[0]` is.
  test "an array element cannot be reborrowed mutably through a shared reference" $
    ( signaturesAndBodiesOutcome "fn f(rs: &[&mut [i32; 2]], m: &mut [i32]) { let a = [m, rs[0]]; a[1][0] = 3; }"
    , signaturesAndBodiesOutcome "fn f(rs: &[&mut [i32; 2]], m: &mut [i32]) { let a = [rs[0], m]; a[0][0] = 3; }"
    , signaturesAndBodiesOutcome "fn f(rs: &[&mut i32], m: &mut i32) { let a = [m, rs[0]]; }"
    , signaturesAndBodiesOutcome "fn f(r: &(&mut [i32; 2], i32), k: &mut [i32; 2], m: &mut [i32]) { let a = [r.0, k, m]; }"
    , signaturesAndBodiesOutcome "fn f(r: & &mut &mut i32, m: &mut i32) { let a = [m, *r]; }"
    ) `shouldBe`
      ( rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 57))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 54))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 50))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 76))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 53))
      )

  test "a later break value cannot be reborrowed mutably through a shared reference" $
    ( signaturesAndBodiesOutcome "fn f(c: bool, rs: &[&mut [i32; 2]], m: &mut [i32]) { let r = loop { if c { break m; } break rs[0]; }; r[0] = 3; }"
    , signaturesAndBodiesOutcome "fn f(c: bool, rs: &[&mut i32], m: &mut i32) { let r = loop { if c { break m; } break rs[0]; }; }"
    ) `shouldBe`
      ( rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 93))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 86))
      )

  test "an array element cannot be reborrowed mutably through a qbit reference" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, &mut [i32; 2]), m: &mut [i32]) { let a = [m, p.1]; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 62))

  test "a value behind a shared reference may join as a shared reference" $
    ( signaturesAndBodiesOutcome "fn f(rs: &[&mut [i32; 2]], s: &[i32]) { let a = [s, rs[0]]; let b = [rs[0], s]; }"
    , signaturesAndBodiesOutcome "fn f(c: bool, rs: &[&mut i32], s: &i32) { let r = loop { if c { break s; } break rs[0]; }; }"
    ) `shouldBe` (accepted, accepted)

  test "a later array element that makes the elements shared references allows an earlier one behind a shared reference" $
    signaturesAndBodiesOutcome "fn f(rs: &[&mut i32], m: &mut i32, s: &i32) { let a = [m, rs[0], s]; let b = [rs[0], m, s]; }"
      `shouldBe` accepted

  -- `s` would make the common type a shared reference, but the join before it already needs a `&mut`.
  test "a coercion to a mutable reference that passes a shared one is rejected before a later value is joined" $
    ( signaturesAndBodiesOutcome "fn f(x: &mut &i32, m: &mut i32, s: &i32) { let a = [m, x, s]; }"
    , signaturesAndBodiesOutcome "fn f(x: &mut &i32, y: &mut &i32, m: &mut i32, s: &i32) { let a = [x, y, m, s]; }"
    , signaturesAndBodiesOutcome "fn f(z: &mut & &i32, m: &mut i32, s: &i32) { let a = [m, z, s]; }"
    , signaturesAndBodiesOutcome "fn f(x: &mut &[i32; 2], m: &mut [i32; 2], s: &[i32]) { let a = [m, x, s]; }"
    , signaturesAndBodiesOutcome "fn f(c: bool, x: &mut &i32, m: &mut i32, s: &i32) { let a = [m, loop { if c { break x; } break s; }]; }"
    ) `shouldBe`
      ( rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 56))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 67))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 58))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 68))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 85))
      )

  test "a reference to a shared reference joins with a mutable one once the common type is a shared reference" $
    ( bimap show (localBindingTypes "a") (signaturesAndBodiesTables "fn f(x: &mut &i32, m: &mut i32, s: &i32) { let a = [m, s, x]; }")
    , bimap show (localBindingTypes "a") (signaturesAndBodiesTables "fn f(x: &mut &i32, m: &mut i32, s: &i32) { let a: [&i32; 3] = [m, x, s]; }")
    ) `shouldBe` (Right [array (ref i32) 3], Right [array (ref i32) 3])

  test "an earlier array element that borrows mutably through a shared reference is reported at itself" $
    signaturesAndBodiesOutcome "fn f(x: &mut &i32, m: &mut i32) { let a = [x, m]; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 44))

  test "a first if branch that borrows mutably through a shared reference is reported at its value" $
    signaturesAndBodiesOutcome "fn f(c: bool, x: &mut &i32, m: &mut i32) { let r = if c { x } else { m }; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 59))

  test "a chained if is joined before the if around it" $
    signaturesAndBodiesOutcome "fn f(c: bool, x: &mut &i32, m: &mut i32, s: &i32) { let r = if c { s } else if c { m } else { x }; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 95))

  test "a value behind mutable references may be reborrowed mutably by a join" $
    signaturesAndBodiesOutcome "fn f(rs: &mut [&mut [i32; 2]], m: &mut [i32]) { let a = [m, rs[0]]; a[1][0] = 3; }" `shouldBe` accepted

  test "the first value's type reaches the parts of a later array element" $
    ( bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(c: bool, s: &[i32]) { let r = [s, if c { &[1] } else { &[2, 3] }]; }")
    , signaturesAndBodiesOutcome "fn f(c: bool, s: &[i32]) { let r = [s, loop { if c { break &[1]; } break &[2, 3]; }]; }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32]) { let r = [(s, 1), (&[1, 2], 1)]; }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32]) { let r = [[s, s], [&[1], &[2, 3]]]; }"
    , signaturesAndBodiesOutcome "fn f(s: &[i32]) { let r = [&[s, s], &[&[1], &[2, 3]]]; }"
    ) `shouldBe` (Right [array (ref (slice i32)) 2], accepted, accepted, accepted, accepted)

  test "the first break value's type reaches the parts of a later one" $
    ( bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(c: bool, d: bool, s: &[i32]) { let r = loop { if c { break s; } break if d { &[1] } else { &[2, 3] }; }; }")
    , signaturesAndBodiesOutcome "fn f(c: bool, s: &[i32]) { let r = loop { if c { break (s, 1); } break (&[1], 1); }; }"
    ) `shouldBe` (Right [ref (slice i32)], accepted)

  test "a later break of a loop that is joined with earlier values coerces the loop's earlier ones" $
    ( bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32, s: &i32) { let r = [m, loop { if c { break n; } break s; }]; }")
    , bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(c: bool, a: &[i32; 2], b: &[i32; 2], s: &[i32]) { let r = [a, loop { if c { break b; } break s; }]; }")
    , bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32, o: &mut i32, s: &i32) { let r = [m, loop { if c { break n; } break loop { if c { break o; } break s; }; }]; }")
    , bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, s: &i32) { let r = [m, loop { if c { break return; } break s; }]; }")
    , bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, s: &i32) { let r = [return, loop { if c { break m; } break s; }]; }")
    , bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(c: bool, x: & & &i32, y: & &i32, s: &i32) { let r = [x, &loop { if c { break y; } break s; }]; }")
    ) `shouldBe`
      ( Right [array (ref i32) 2]
      , Right [array (ref (slice i32)) 2]
      , Right [array (ref i32) 2]
      , Right [array (ref i32) 2]
      , Right [array (ref i32) 2]
      , Right [array (ref (ref i32)) 2]
      )

  test "the first break value of a loop that is joined with earlier values must fit their type" $
    ( signaturesAndBodiesOutcome "fn f(c: bool, m: &mut i32, n: &mut i32, s: &i32) { let r = [m, loop { if c { break s; } break n; }]; }"
    , signaturesAndBodiesOutcome "fn f(c: bool, m: &mut i32, n: &mut i32, s: &i32) { let r = [m, loop { break loop { if c { break n; } break s; }; }]; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 84))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 77))
      )

  test "a loop with no value before it, or only ones of type !, must fit the type of its first break value where a type is expected of it" $
    ( signaturesAndBodiesOutcome "fn f(c: bool, m: &mut i32, n: &mut i32, s: &i32) { let r = [loop { if c { break m; } break s; }, n]; }"
    , signaturesAndBodiesOutcome "fn f(c: bool, m: &mut i32, s: &i32) { let r = loop { if c { break return; } break loop { if c { break m; } break s; }; }; }"
    , signaturesAndBodiesOutcome "fn f(c: bool, m: &mut i32, s: &i32) { let r = [return, loop { break loop { if c { break m; } break s; }; }]; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 61))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 47))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 69))
      )

  test "a loop of which nothing is expected joins its break values in either direction" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut i32, r: &i32) { loop { if c { break m; } break r; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e = &loop { if c { break m; } break r; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e = *loop { if c { break m; } break r; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e = loop { if c { break m; } break r; } == r; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e = &{ loop { if c { break m; } break r; } }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e = if c { loop { if c { break m; } break r; } } else { r }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { loop { if c { break a; } break s; }; }"
      , "fn f(c: bool, r: &i32, rr: & &i32) { loop { if c { break rr; } break r; }; }"
      ] `shouldBe` replicate 8 accepted

  test "a later break coerces the earlier ones of a loop of which nothing is expected" $
    map describeCoercedExpressions
      [ "fn f(c: bool, m: &mut i32, r: &i32) { loop { if c { break m; } break r; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { loop { if c { break a; } break s; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { loop { if c { break r; } break m; }; }"
      ] `shouldBe`
      [ Right ["&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&[i32; 2] (ArrayToSlice 2)"]
      , Right ["&mut i32 (Reborrow, MutableToSharedReference)"]
      ]

  test "a later break coerces every earlier one of a loop of which nothing is expected, also when a nested loop or a break value of type ! comes between them" $
    map describeCoercedExpressions
      [ "fn f(c: bool, m: &mut i32, n: &mut i32, r: &i32) { loop { if c { break m; } if c { break n; } break r; }; }"
      , "fn f(c: bool, m: &mut [i32; 2], a: &[i32; 2], s: &[i32]) { loop { if c { break m; } if c { break a; } break s; }; }"
      , "fn f(c: bool, m: &mut [i32; 2], t: &mut [i32]) { loop { if c { break m; } break t; }; }"
      , "fn f(c: bool, s: &[i32]) { loop { if c { break &[1, 2]; } if c { break s; } break &[1]; }; }"
      , "fn f(c: bool, m: &mut i32, n: &mut i32, r: &i32) { loop { if c { break m; } break loop { if c { break n; } break r; }; }; }"
      , "fn f(c: bool, m: &mut i32, n: &mut i32, r: &i32) { loop { if c { break loop { if c { break n; } break m; }; } break r; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { loop { if c { break m; } if c { break return; } break r; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { return; loop { if c { break m; } break r; }; }"
      ] `shouldBe`
      [ Right ["&mut i32 (Reborrow, MutableToSharedReference)", "&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&mut [i32; 2] (Reborrow, MutableToSharedReference, ArrayToSlice 2)", "&[i32; 2] (ArrayToSlice 2)"]
      , Right ["&mut [i32; 2] (Reborrow, ArrayToSlice 2)"]
      , Right ["&[i32; 2] (ArrayToSlice 2)", "&[i32; 1] (ArrayToSlice 1)"]
      , Right ["&mut i32 (Reborrow, MutableToSharedReference)", "&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&mut i32 (Reborrow, MutableToSharedReference)", "&mut i32 (Reborrow)"]
      , Right ["&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&mut i32 (Reborrow, MutableToSharedReference)"]
      ]

  test "a loop of which nothing is expected borrows a break value mutably only when its break values share a &mut, or when that value was coerced to one" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut i32, rs: &[&mut i32]) { loop { if c { break m; } break rs[0]; }; }"
      , "fn f(c: bool, m: &mut i32, rs: &[&mut i32]) { let e = &loop { if c { break m; } break loop { break rs[0]; }; }; }"
      , "fn f(c: bool, m: &mut i32, rs: &mut &i32, r: &i32) { loop { if c { break m; } if c { break rs; } break r; }; }"
      , "fn f(c: bool, m: &mut i32, rs: &[&mut i32], r: &i32) { loop { if c { break m; } if c { break rs[0]; } break r; }; }"
      , "fn f(c: bool, rs: &[&mut i32], r: &i32) { loop { if c { break rs[0]; } break r; }; }"
      , "fn f(c: bool, m: &mut i32, rs: &mut &i32, r: &i32) { loop { if c { break m; } if c { break r; } break rs; }; }"
      ] `shouldBe`
      [ rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 78))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 100))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 92))
      , accepted
      , accepted
      , accepted
      ]

  test "a loop that starts an operation, or whose value a field, an index, a dereference or a condition reads, joins its break values in either direction" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut i32, r: &i32) { let e = loop { if c { break m; } break r; } + 1; }"
      , "fn f(c: bool, m: &mut (i32, bool), r: &(i32, bool)) { let e = loop { if c { break m; } break r; }.0; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let e = loop { if c { break a; } break s; }[0]; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { -loop { if c { break m; } break r; }; }"
      , "fn f(c: bool, m: &mut bool, r: &bool) { let e = &!loop { if c { break m; } break r; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { while *loop { if c { break m; } break r; } == 1 { } }"
      , "fn f(c: bool, m: &mut bool, r: &bool) { if *loop { if c { break m; } break r; } { } }"
      ] `shouldBe` replicate 7 accepted

  test "a loop that is a right operand, a repeated element or an iterated value must fit the type of its first break value, and so must a - over a loop, while a cast takes the type that its break values share" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut i32, r: &i32) { let e = 1 + loop { if c { break m; } break r; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e = [loop { if c { break m; } break r; }; 2]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in loop { if c { break a; } break s; } { } }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e = loop { if c { break m; } break r; } as i64; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e = -loop { if c { break m; } break r; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e = [-loop { if c { break m; } break r; }]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 51))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 48))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 51))
      , rejectedWith (InvalidCast (ref i32) i64 (spanAt 1 47))
      , rejectedWith (TypeMismatch (refMut i32) i32 (spanAt 1 47))
      , rejectedWith (TypeMismatch (refMut i32) i32 (spanAt 1 48))
      ]

  test "references to an array whose element type is open join in either direction in a loop, unless the first one decides the type expected of the loop" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { let mut v = []; let w = []; loop { if c { break &mut v; } break &w; }; let d: [i32; 0] = v; }"
      , "fn f(c: bool) { let mut v = []; let w = []; let e = &loop { if c { break &mut v; } break &w; }; let d: [i32; 0] = v; }"
      , "fn f(c: bool) { let mut v = []; let w = []; let e = loop { if c { break &mut v; } break &w; }; let d: [i32; 0] = v; }"
      ] `shouldBe`
      [ accepted
      , accepted
      , rejectedWith (TypeMismatch (refMut (array unknown 0)) (ref (array unknown 0)) (spanAt 1 53))
      ]

  test "a later break value that is a block or an if must fit the type of the first one, also when the break values already share another type" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, s: &[i32]) { loop { if c { break &[1, 2]; } if c { break s; } break { s }; }; }"
      , "fn f(c: bool, s: &[i32]) { loop { if c { break &[1, 2]; } if c { break s; } break if c { s } else { &[1, 2] }; }; }"
      , "fn f(c: bool, s: &[i32]) { loop { if c { break &[1, 2]; } if c { break s; } break s; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 85))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 90))
      , accepted
      ]

  test "a break inside the value of another break of the same loop is joined before that value" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut i32, r: &i32) { loop { break { if c { break r; } m }; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { loop { break if c { break m } else { r }; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { loop { if c { break m; } break { if c { break r; } m }; }; }"
      , "fn f(c: bool, m: &mut i32, n: &mut i32, r: &i32) { loop { break { if c { break m; } if c { break r; } n }; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { loop { if c { break m; } break { if c { break r; } r }; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { loop { if c { break m; } break if c { break r } else { r }; }; }"
      ] `shouldBe`
      [ accepted
      , accepted
      , accepted
      , accepted
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 90))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 94))
      ]

  test "a break inside the value of the first break of a loop decides the type that the rest of that value must fit, also after a break value of type !" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut i32, r: &i32) { loop { break { if c { break m; } r }; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let e = &loop { break { if c { break a; } s }; }; }"
      , "fn f(c: bool, r: &i32, rr: & &i32) { let e = loop { break { if c { break rr; } r }; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { loop { break { { if c { break m; } r } }; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { loop { break { if c { break m; } if c { r } else { r } }; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { loop { break { if c { break m; } loop { break r; } }; }; }"
      , "fn f(c: bool) { loop { break { if c { break 1u8; } 2i32 }; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { loop { if c { break return; } break { if c { break m; } r }; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e = [return, loop { break { if c { break m; } r }; }]; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { loop { if c { break return; } if c { break loop { if c { break m; } break r; }; } break { r }; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 72))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 84))
      , rejectedWith (TypeMismatch (ref (ref i32)) (ref i32) (spanAt 1 80))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 74))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 79))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 85))
      , rejectedWith (TypeMismatch u8 i32 (spanAt 1 52))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 95))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 89))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 129))
      ]

  test "a type that a break inside a value decides is not expected of the branches of an if there, and the value may be coerced to it" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut i32, r: &i32) { loop { if c { break return; } if c { break loop { if c { break m; } break r; }; } break r; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { loop { if c { break return; } break { if c { break r; } m }; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { loop { if c { break return; } break if c { break m } else { r }; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e = loop { if c { break return; } break if c { break m } else { r }; }; }"
      ] `shouldBe`
      [ accepted
      , accepted
      , accepted
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 47))
      ]

  test "a break inside the value of another break is coerced to the type that the breaks share, and so is that value" $
    map describeCoercedExpressions
      [ "fn f(c: bool, m: &mut i32, r: &i32) { loop { break { if c { break r; } m }; }; }"
      , "fn f(c: bool, m: &mut i32, n: &mut i32, r: &i32) { loop { break { if c { break m; } if c { break r; } n }; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { for x in [] { let mut e = &x; e = loop { break { if c { break m; } r }; }; } }"
      ] `shouldBe`
      [ Right ["&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&mut i32 (Reborrow, MutableToSharedReference)", "&mut i32 (Reborrow, MutableToSharedReference)", "&mut i32 (Reborrow)"]
      , Right ["&mut i32 (Reborrow, MutableToSharedReference)"]
      ]

  test "functions and gates join their effects also when a break inside the value of another break gives the first one" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { let g = loop { break { if c { break X; } H }; }; }"
      , "fn f(c: bool) { let g = loop { break { if c { break { X }; } H }; }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let g = loop { if c { break return; } break { if c { break k; } h }; }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { loop { if c { break return; } break loop { break { if c { break [k; 0]; } [h; 0] }; }; }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let t = [y, loop { break { if c { break k; } h }; }]; } }"
      ] `shouldBe` replicate 5 accepted

  test "a later if need not fit a type that is still open as a whole when the if begins, unless the if is a part of the value" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { let x = return; let t = [x, if c { let _ = [&x, &return]; 1i32 } else { 2i32 }]; }"
      , "fn f(c: bool) { let x = return; loop { if c { break x; } break if c { let _ = [&x, &return]; 1i32 } else { 2i32 }; }; }"
      , "fn f(c: bool) { let x = return; let e = loop { if c { break x; } break if c { let _ = [&x, &return]; 1i32 } else { 2i32 }; }; }"
      , "fn f(c: bool) { let x = return; let t = [(x, 1), (if c { let _ = [&x, &return]; 1i32 } else { 2i32 }, 1)]; }"
      , "fn f(c: bool, i: usize) { let v = []; let t = [v[i], if c { let _: [i32; 0] = v; 1u8 } else { 2 }]; }"
      ] `shouldBe`
      [ accepted
      , accepted
      , rejectedWith (TypeMismatch never i32 (spanAt 1 41))
      , rejectedWith (TypeMismatch never i32 (spanAt 1 51))
      , rejectedWith (TypeMismatch i32 u8 (spanAt 1 54))
      ]

  test "a later repetition need not fit a type that is still open as a whole when the repetition begins and becomes ! in it, unless the repetition ends a block or is a part of the value" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let x = return; let t = [x, [{ let _ = [&x, &return]; 1i32 }; 1]]; }"
      , "fn f() { let x = return; let t = [return, x, [{ let _ = [&x, &return]; 1i32 }; 1]]; }"
      , "fn f(c: bool) { let x = return; loop { if c { break x; } break [{ let _ = [&x, &return]; 1i32 }; 1]; }; }"
      , "fn f(c: bool) { let x = return; let e = loop { if c { break x; } break [{ let _ = [&x, &return]; 1i32 }; 1]; }; }"
      , "fn f() { let x = return; let t = [x, { [{ let _ = [&x, &return]; 1i32 }; 1] }]; }"
      , "fn f() { let x = return; let t = [(x, 1), ([{ let _ = [&x, &return]; 1i32 }; 1], 1)]; }"
      , "fn f() { let x = return; let t = [x, [{ let _: bool = x; 1i32 }; 1]]; }"
      , "fn f() { let x = return; let t = [x, [{ let _: [u8; 1] = x; 1i32 }; 1]]; }"
      ] `shouldBe`
      [ accepted
      , accepted
      , accepted
      , rejectedWith (TypeMismatch never (array i32 1) (spanAt 1 41))
      , rejectedWith (TypeMismatch never (array i32 1) (spanAt 1 40))
      , rejectedWith (TypeMismatch never (array i32 1) (spanAt 1 44))
      , rejectedWith (TypeMismatch bool (array i32 1) (spanAt 1 38))
      , rejectedWith (TypeMismatch (array u8 1) (array i32 1) (spanAt 1 38))
      ]

  test "a later repetition of functions joins its effect with that of a type that is still open when the repetition begins and holds a function after it" $
    map signaturesAndBodiesOutcome
      [ "fn f(k: classical fn(), h: fn()) { for x in [] { let t = [x, { let _ = [x, [k; 1]]; [h; 1] }]; } }"
      , "fn f(h: fn(), i: usize) { let v = []; let x = v[i]; let t = [x, { let _: [classical fn(); 1] = x; [h; 1] }]; }"
      , "fn f(h: fn()) { let x = return; let t = [x, { let _: [classical fn(); 1] = x; [h; 1] }]; }"
      , "fn f(c: bool, h: fn(), i: usize) { let v = []; let x = v[i]; loop { if c { break x; } let _: [classical fn(); 1] = x; break { [h; 1] }; }; }"
      ] `shouldBe` replicate 4 accepted

  test "a reference type with an open part that is expected of a loop is expected of its first break value, wherever that is written" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut i32, r: &i32) { for x in [] { let mut e = &x; e = loop { break { if c { break m; } r }; }; } }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { for x in [] { let mut e = &x; e = loop { break loop { if c { break m; } break r; }; }; } }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let v = [1]; for x in [] { let mut e = &[x; 2]; e = loop { break { a }; }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut e = &[x; 2]; e = loop { if c { break a; } break s; }; } }"
      , "fn f(c: bool, r: &i32) { for x in [] { let mut e = &[x; 2]; e = loop { break r; }; } }"
      , "fn f(a: &mut &[i32; 0]) { let mut v = []; let mut e = &mut v; e = loop { break a; }; }"
      ] `shouldBe`
      [ accepted
      , accepted
      , accepted
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 81))
      , rejectedWith (TypeMismatch (ref (array unknown 2)) (ref i32) (spanAt 1 78))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 80))
      ]

  test "a break value whose type nothing decides is reported where that type was created inside the loop" $
    map signaturesAndBodiesOutcome
      [ "fn f(i: usize) { loop { let v = []; break v[i]; }; }"
      , "fn f(i: usize) { let e = loop { let v = []; break v[i]; }; }"
      , "fn f(i: usize) { let e = loop { let v = []; break { v[i] }; }; }"
      ] `shouldBe`
      [ rejectedWith (CannotInferType (spanAt 1 29))
      , rejectedWith (CannotInferType (spanAt 1 37))
      , rejectedWith (CannotInferType (spanAt 1 37))
      ]

  test "a break value that would be a slice is reported where it is written, also at the end of a block" $
    map signaturesAndBodiesOutcome
      [ "fn f(s: &[i32]) { loop { break { *s }; }; }"
      , "fn f(s: &[i32]) { let r = loop { break { *s }; }; }"
      , "fn f(s: &[i32]) { let r = &loop { break { *s }; }; }"
      , "fn f(c: bool, s: &[i32]) { loop { if c { break return; } break { *s }; }; }"
      ] `shouldBe`
      [ rejectedWith (UnsizedValue (slice i32) (spanAt 1 34))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 42))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 43))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 66))
      ]

  test "the first break of a loop decides the type that the code around it expects, which the loop must then fit" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut i32, r: &i32) { let e = loop { if c { break m; } break r; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e = { loop { if c { break m; } break r; } }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e = [loop { if c { break m; } break r; }]; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e = (loop { if c { break m; } break r; }, 1); }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e = r == loop { if c { break m; } break r; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e = loop { break loop { if c { break m; } break r; }; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let e; e = loop { if c { break m; } break r; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 47))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 49))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 48))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 48))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 52))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 60))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 50))
      ]

  test "the first break of a loop decides a type that is still open for the code after it, which must fit that type" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let mut e; e = loop { if c { break a; } e = s; break e; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let mut e; e = loop { if c { break a; } e = s; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let mut e; e = loop { if c { break m; } e = r; break e; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let mut e; e = { loop { if c { break a; } e = s; break e; } }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let mut e; let t = (loop { if c { break e; } if c { break a; } e = s; }, 1); }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let mut e; e = loop { break loop { if c { break a; } e = s; break e; }; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let mut e; e = loop { break { if c { break a; } e = s; e }; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let mut e; e = loop { if c { break return; } if c { break a; } e = s; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let mut e; e = loop { if c { break return; } break loop { if c { break a; } e = s; }; }; }"
      , "fn f(c: bool, x: i32) { let mut e; e = loop { if c { break x; } e = true; break e; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let mut e; e = loop { e = m; if c { break r; } break m; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 86))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 86))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 83))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 88))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 109))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 99))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 94))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 109))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 122))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 69))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 81))
      ]

  test "the code after the first break of a loop may use the type that the break decided, and a value may be coerced to it" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, t: (i32, bool)) { let mut e; e = loop { if c { break t; } let y: i32 = e.0; break e; }; }"
      , "fn f(c: bool, r: &i32) { let mut e; e = loop { if c { break r; } let y: i32 = *e; }; }"
      , "fn f(c: bool, a: [i32; 2]) { let mut e; e = loop { if c { break a; } let y: i32 = e[0]; }; }"
      , "fn f(c: bool) { let mut e; e = loop { if c { break 1; } let y: i64 = -e; }; }"
      , "fn f(c: bool, t: (i32, bool)) { let mut e; e = loop { break loop { if c { break t; } let y: i32 = e.0; }; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let mut e; e = loop { if c { break s; } e = a; break e; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let mut e; e = loop { if c { break r; } e = m; break e; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let mut e; e = loop { e = s; if c { break a; } break e; }; }"
      , "fn f(c: bool, a: &[i32; 2], b: &[i32; 5], s: &[i32]) { let mut e; e = loop { e = s; if c { break a; } break b; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let mut e; e = loop { if c { break return; } e = s; break a; }; }"
      ] `shouldBe` replicate 10 accepted

  test "a function or a gate in the first break of a loop does not decide a type that is still open, so a later one may have a greater effect" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, k: classical fn(), h: fn()) { let g = loop { if c { break { k }; } break h; }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let g; g = loop { if c { break k; } break h; }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let g; g = loop { if c { break { k }; } break { h }; }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let g; g = loop { if c { break return; } if c { break k; } break h; }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let g; g = loop { if c { break return; } break loop { if c { break k; } break h; }; }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let g; g = loop { break loop { if c { break k; } break h; }; }; }"
      , "fn f(c: bool, k: classical fn(), h: fn(), i: usize) { let v = []; let x = v[i]; let g; g = loop { if c { break x; } if c { break k; } break h; }; }"
      , "fn f(c: bool) { let g; g = loop { if c { break { X }; } break H; }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let g; g = loop { if c { break ({ k }, 1); } break (h, 1); }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let g; g = loop { if c { break [k]; } break { [h] }; }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let g = [loop { if c { break { k }; } break h; }]; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for x in [] { let mut g = (x, 1); g = loop { if c { break (k, 1); } break (h, 1); }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { loop { if c { break { k }; } break h; }; }"
      , "fn f(k: classical fn()) { let g = { k }; let j: classical fn() = g; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let mut e; loop { if c { break e; } break { e = k; h }; }; }"
      ] `shouldBe` replicate 15 accepted

  test "a first break value whose type is still open decides the type of the loop, also when that turns out to be a function or a gate later" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, i: usize, h: fn()) { let v = []; let x = v[i]; let g = loop { if c { break x; } let _: classical fn() = x; break h; }; }"
      , "fn f(c: bool, i: usize, h: fn()) { let v = []; let x = v[i]; let g; g = loop { if c { break x; } let _: classical fn() = x; break h; }; }"
      , "fn f(c: bool, i: usize, h: fn()) { let v = []; let x = v[i]; let g = (loop { if c { break x; } let _: classical fn() = x; break h; }, 1); }"
      , "fn f(c: bool, i: usize, h: fn()) { let v = []; let x = v[i]; let g = loop { if c { break [x]; } let _: classical fn() = x; break [h]; }; }"
      , "fn f(c: bool, i: usize) { let v = []; let x = v[i]; let g = loop { if c { break x; } let _ = [x, X]; break H; }; }"
      , "fn f(c: bool, i: usize, h: fn()) { let v = []; let x = v[i]; loop { if c { break x; } let _: classical fn() = x; break h; }; }"
      , "fn f(c: bool, i: usize, h: fn()) { let v = []; let x = v[i]; let g = &loop { if c { break x; } let _: classical fn() = x; break h; }; }"
      , "fn f(c: bool, i: usize, k: classical fn()) { let v = []; let x = v[i]; let g = loop { if c { break x; } let _: classical fn() = x; break k; }; }"
      , "fn f(c: bool, i: usize, h: fn()) { let v = []; let x = v[i]; let _: classical fn() = x; let g = loop { if c { break x; } break h; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 70))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 73))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 71))
      , rejectedWith (TypeMismatch (array (fnType EffectClassical [] unit) 1) (array (fnType EffectGeneral [] unit) 1) (spanAt 1 70))
      , rejectedWith (TypeMismatch (gateType 0 1 EffectUncompsafe) (gateType 0 1 EffectUnitary) (spanAt 1 61))
      , accepted
      , accepted
      , accepted
      , accepted
      ]

  test "a function in a break value does not decide an open part of the type expected of the loop, so a later one may have a greater effect" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let mut e = (y, 1); e = loop { if c { break (k, 1); } break (h, 1); }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let mut e = [y]; e = loop { if c { break [k]; } break [h]; }; } }"
      , "fn f(c: bool) { for y in [] { let mut g = (y, 1); g = loop { if c { break (X, 1); } break (H, 1); }; } }"
      ] `shouldBe` replicate 3 accepted

  test "a loop whose breaks give functions gives the variable it is assigned to the least effect that allows them all" $
    ( bimap show (localBindingTypes "g") (signaturesAndBodiesTables "fn f(c: bool, k: classical fn(), h: fn()) { let g; g = loop { if c { break { k }; } break h; }; }")
    , bimap show (localBindingTypes "g") (signaturesAndBodiesTables "fn f(c: bool, k: classical fn(), j: classical fn()) { let g; g = loop { if c { break { k }; } break j; }; }")
    , signaturesAndBodiesOutcome "fn f(c: bool, k: classical fn(), h: fn()) { let g: classical fn(); let j; j = loop { if c { break { k }; } break h; }; g = j; }"
    ) `shouldBe`
      ( Right [fnType EffectGeneral [] unit]
      , Right [fnType EffectClassical [] unit]
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 124))
      )

  -- The loop may return `z`, so `g` has the type that the annotation gives to `z`. A function inside an array is not
  -- coerced to a greater effect, so the loop that gives `[k]` does not fit that type.
  test "a variable initialized with a loop has the function type that later code decided a first break value of open type to be" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, k: classical fn()) { for z in [] { let g = loop { if c { break z; } if c { break k; } let _: fn() = z; }; let _: classical fn() = g; } }"
      , "fn f(c: bool, k: classical fn()) { for z in [] { let g = loop { if c { break return; } if c { break z; } if c { break k; } let _: fn() = z; }; let _: classical fn() = g; } }"
      , "fn f(c: bool, k: classical fn()) { for z in [] { let g = loop { if c { break z; } if c { break k; } let _: &fn() = &z; }; let _: classical fn() = g; } }"
      , "fn f(c: bool, k: classical fn()) { for z in [] { let g = (loop { if c { break z; } if c { break k; } let _: fn() = z; }, 1); let _: (classical fn(), i32) = g; } }"
      , "fn f(c: bool, k: classical fn()) { for z in [] { let g = [loop { if c { break z; } if c { break k; } let _: fn() = z; }]; let _: [classical fn(); 1] = g; } }"
      , "fn f(c: bool, k: classical fn()) { for z in [] { let g = loop { if c { break z; } if c { break X; } let _: unitary fn(q: qbit) -> qbit = z; }; let _: uncompsafe fn(q: qbit) -> qbit = g; } }"
      , "fn f(c: bool, k: classical fn()) { for z in [] { let g = loop { if c { break z; } if c { break [k]; } let _: [fn(); 1] = z; }; } }"
      , "fn f(c: bool, k: classical fn()) { for z in [] { let g = loop { if c { break z; } if c { break k; } let _: fn() = z; }; let _: fn() = g; } }"
      , "fn f(c: bool, k: classical fn()) { for z in [] { let g = loop { if c { break z; } if c { break k; } let _: classical fn() = z; }; let _: classical fn() = g; } }"
      , "fn f(c: bool, k: classical fn()) { for z in [] { let g = loop { if c { break z; } if c { break k; } }; let _: classical fn() = g; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 145))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 168))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 147))
      , rejectedWith (TypeMismatch (tuple [(fnType EffectClassical [] unit), i32]) (tuple [(fnType EffectGeneral [] unit), i32]) (spanAt 1 157))
      , rejectedWith (TypeMismatch (array (fnType EffectClassical [] unit) 1) (array (fnType EffectGeneral [] unit) 1) (spanAt 1 152))
      , rejectedWith (TypeMismatch (fnType EffectUncompsafe [linearQbit] linearQbit) (fnType EffectUnitary [linearQbit] linearQbit) (spanAt 1 184))
      , rejectedWith (TypeMismatch (array (fnType EffectGeneral [] unit) 1) (array (fnType EffectClassical [] unit) 1) (spanAt 1 58))
      , accepted
      , accepted
      , accepted
      ]

  test "a type that has met a ! may still fall back to ! after a break value of another open type takes its place" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, i: usize) { let v = []; loop { if c { break return; } break loop { break v[i]; }; }; }"
      , "fn f(c: bool, i: usize) { let v = []; let mut e; e = return; e = loop { break v[i]; }; }"
      , "fn f(c: bool, i: usize) { let v = []; let mut e; e = loop { e = return; break v[i]; }; }"
      , "fn f(c: bool, i: usize) { let v = []; let mut e; e = loop { if c { break return; } break loop { break loop { break v[i]; }; }; }; }"
      , "fn f(i: usize) { let v = []; let mut e; e = loop { break v[i]; }; }"
      ] `shouldBe`
      [ accepted
      , accepted
      , accepted
      , accepted
      , rejectedWith (CannotInferType (spanAt 1 22))
      ]

  test "each break value is coerced at its own place to a type that the loop body decides before the first break" $
    map describeCoercedExpressions
      [ "fn f(c: bool, a: &[i32; 2], b: &[i32; 5], s: &[i32]) { let mut e; e = loop { e = s; if c { break a; } break b; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let mut e; e = loop { if c { break r; } e = m; break m; }; }"
      ] `shouldBe`
      [ Right ["&[i32; 2] (ArrayToSlice 2)", "&[i32; 5] (ArrayToSlice 5)"]
      , Right ["&mut i32 (Reborrow, MutableToSharedReference)", "&mut i32 (Reborrow, MutableToSharedReference)"]
      ]

  test "a type that the loop body decides after a break value of type ! is expected of the later break values, also in a block, an if and an array" $
    map describeCoercedExpressions
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let mut e; e = loop { if c { break return; } e = s; break { a }; }; }"
      , "fn f(c: bool, a: &[i32; 2], b: &[i32; 5], s: &[i32]) { let mut e; e = loop { if c { break return; } e = s; break if c { a } else { b }; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let mut e; e = loop { if c { break return; } e = r; break { m }; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let mut e; e = loop { if c { break return; } e = [s, s]; break [a, a]; }; }"
      ] `shouldBe`
      [ Right ["&[i32; 2] (ArrayToSlice 2)"]
      , Right ["&[i32; 2] (ArrayToSlice 2)", "&[i32; 5] (ArrayToSlice 5)"]
      , Right ["&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&[i32; 2] (ArrayToSlice 2)", "&[i32; 2] (ArrayToSlice 2)"]
      ]

  -- As in Rust, the type expected of a repetition does not reach its element here.
  test "a later break value must fit a type that the loop body decides after a break value of type !" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let mut e; e = loop { if c { break return; } e = [s, s]; break [a; 2]; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let mut e; e = loop { if c { break return; } e = [s, s]; break { [a; 2] }; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let mut e; e = loop { if c { break return; } e = [s, s]; break [s; 2]; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let mut e; e = loop { if c { break return; } e = m; break { r }; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (array (ref (slice i32)) 2) (array (ref (array i32 2)) 2) (spanAt 1 105))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 2) (array (ref (array i32 2)) 2) (spanAt 1 107))
      , accepted
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 99))
      ]

  test "a ! is checked against the type that the first break of the loop under it decides" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut bool, r: &bool) { let e = !loop { if c { break m; } break r; }; }"
      , "fn f(c: bool, m: &mut bool, r: &bool) { let e = !loop { if c { break r; } break m; }; }"
      , "fn f(c: bool, m: &mut bool, r: &bool) { let mut e; e = !loop { if c { break m; } break r; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (refMut bool) bool (spanAt 1 49))
      , rejectedWith (TypeMismatch (ref bool) bool (spanAt 1 49))
      , rejectedWith (TypeMismatch (refMut bool) bool (spanAt 1 56))
      ]

  -- The value of the first break has type `!`, so the loop in the second one decides the type that a `let`, an array or a tuple expects.
  test "a loop that is a later break value joins its own breaks in either direction, also after a break value of type !" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let x = return; let _ = [&x, &return]; loop { if c { break x; } break loop { if c { break a; } break s; }; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let x = return; let _ = [&x, &return]; let e = &loop { if c { break x; } break loop { if c { break a; } break s; }; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { loop { if c { break return; } break loop { if c { break a; } break s; }; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let x = return; let _ = [&x, &return]; let e = loop { if c { break x; } break loop { if c { break a; } break s; }; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let x = return; let _ = [&x, &return]; let e = [loop { if c { break x; } break loop { if c { break a; } break s; }; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let x = return; let _ = [&x, &return]; let e = (loop { if c { break x; } break loop { if c { break a; } break s; }; }, 1); }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let e = loop { if c { break return; } break loop { if c { break a; } break s; }; }; }"
      ] `shouldBe`
      [ accepted
      , accepted
      , accepted
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 89))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 90))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 90))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 50))
      ]

  test "a loop whose first break value becomes ! only later is ! where a type is expected of it, and takes the type of a later break otherwise" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { let x = return; loop { if c { break x; } break [{ let _ = [&x, &return]; 1i32 }]; }; }"
      , "fn f(c: bool) { let x = return; let e = &loop { if c { break x; } break [{ let _ = [&x, &return]; 1i32 }]; }; }"
      , "fn f(c: bool) { let x = return; let e = loop { if c { break x; } break [{ let _ = [&x, &return]; 1i32 }]; }; }"
      , "fn f(c: bool) { let x = return; let e = [loop { if c { break x; } break [{ let _ = [&x, &return]; 1i32 }]; }]; }"
      , "fn f(c: bool) { let x = return; let e = (loop { if c { break x; } break [{ let _ = [&x, &return]; 1i32 }]; }, 1); }"
      ] `shouldBe`
      [ accepted
      , accepted
      , rejectedWith (TypeMismatch never (array i32 1) (spanAt 1 41))
      , rejectedWith (TypeMismatch never (array i32 1) (spanAt 1 42))
      , rejectedWith (TypeMismatch never (array i32 1) (spanAt 1 42))
      ]

  test "a break value that does not join the earlier ones is reported where it is written, whether or not a type is expected of the loop" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], b: &[i32; 3]) { loop { if c { break a; } break b; }; }"
      , "fn f(c: bool, a: &[i32; 2], b: &[i32; 3]) { let e = loop { if c { break a; } break b; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { loop { if c { break m; } if c { break r; } break true; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (array i32 2)) (ref (array i32 3)) (spanAt 1 76))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (array i32 3)) (spanAt 1 84))
      , rejectedWith (TypeMismatch (ref i32) bool (spanAt 1 88))
      ]

  test "a - or ! in a break of a loop of which a reference is expected is compared with the type that the earlier break values have joined to" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let t: &mut i32 = loop { break -1; }; }"
      , "fn f() { let t: &bool = loop { break !true; }; }"
      , "fn f(c: bool, n: &mut i32) { let t: &mut i32 = loop { if c { break n; } break -1; }; }"
      , "fn f(c: bool, n: &mut i32, s: &i32) { let t: &mut i32 = loop { if c { break n; } if c { break s; } break -1; }; }"
      , "fn f(c: bool, n: &mut i32, s: &i32) { let t: &mut i32 = loop { if c { break n; } if c { break s; } break !true; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t: &[i32; 2] = loop { if c { break a; } if c { break s; } break -1; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (refMut i32) i32 (spanAt 1 41))
      , rejectedWith (TypeMismatch (ref bool) bool (spanAt 1 38))
      , rejectedWith (TypeMismatch (refMut i32) i32 (spanAt 1 79))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 106))
      , rejectedWith (TypeMismatch (ref i32) bool (spanAt 1 106))
      , rejectedWith (TypeMismatch (ref (slice i32)) i32 (spanAt 1 110))
      ]

  test "a loop leaves the type of a break value open when nothing decides it, and does not make it !" $
    map signaturesAndBodiesOutcome
      [ "fn f(i: usize) { let v = []; loop { break v[i]; }; }"
      , "fn f(i: usize) { let v = []; let e = &loop { break v[i]; }; }"
      , "fn f(i: usize) { let v = []; let e = loop { break v[i]; }; }"
      , "fn f(i: usize) { let v = []; let e = &loop { break v[i]; }; let d: [bool; 0] = v; }"
      ] `shouldBe`
      [ rejectedWith (CannotInferType (spanAt 1 22))
      , rejectedWith (CannotInferType (spanAt 1 22))
      , rejectedWith (CannotInferType (spanAt 1 22))
      , accepted
      ]

  test "the first break of a loop decides the open part of the type expected of it, and may be coerced to that type" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut i32, q: &i32) { for x in [] { let mut e = &x; e = loop { if c { break m; } break q; }; } }"
      , "fn f(c: bool, m: &mut i32, q: &i32) { for x in [] { let mut e = &x; e = loop { if c { break q; } break m; }; } }"
      , "fn f(c: bool, q: &i32, rr: & &i32) { for x in [] { let mut e = &x; e = loop { if c { break q; } break rr; }; } }"
      , "fn f(c: bool, q: &i32, rr: & &i32) { for x in [] { let mut e = &x; e = loop { if c { break rr; } break q; }; } }"
      ] `shouldBe`
      [ accepted
      , accepted
      , accepted
      , rejectedWith (TypeMismatch (ref (ref i32)) (ref i32) (spanAt 1 72))
      ]

  test "a first break value that cannot fit the known parts of the type expected of the loop is an error at the component of a tuple and otherwise at the break value, also under a - or !" $
    map signaturesAndBodiesOutcome
      [ "fn f() { for x in [] { let mut t = (x, 1i32); t = !loop { break (true, 1i64); }; } }"
      , "fn f() { for x in [] { let mut t = [x]; t = -loop { break [true, false]; }; } }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { for x in [] { let mut v = [x]; v = loop { if c { break m; } break r; }; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 i64 (spanAt 1 72))
      , rejectedWith (TypeMismatch (array unknown 1) (array bool 2) (spanAt 1 59))
      , rejectedWith (TypeMismatch (array unknown 1) (refMut i32) (spanAt 1 94))
      ]

  test "a - or ! of a loop whose first break value fits the type expected of it is an error at the operator when that type is a tuple or an array" $
    map signaturesAndBodiesOutcome
      [ "fn f() { for x in [] { let mut t = (x, 1i32); t = !loop { break (true, 1i32); }; } }"
      , "fn f() { for x in [] { let mut t = [x]; t = -loop { break [1i32]; }; } }"
      , "fn f() { for x in [] { let mut v = []; v = -loop { break x; }; } }"
      ] `shouldBe`
      [ rejectedWith (InvalidUnaryOperand "!" (tuple [bool, i32]) (spanAt 1 51))
      , rejectedWith (InvalidUnaryOperand "-" (array i32 1) (spanAt 1 45))
      , rejectedWith (InvalidUnaryOperand "-" (array unknown 0) (spanAt 1 44))
      ]

  test "a loop whose first break decides an open part of the type expected of it is coerced to that type in a tuple, an array, a block and an if as well" $
    map describeCoercedExpressions
      [ "fn f(c: bool, m: &mut i32, r: &i32) { for x in [] { let mut e = (&x, 1); e = (loop { if c { break m; } break r; }, 1); } }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { for x in [] { let mut e = [&x]; e = [loop { if c { break m; } break r; }]; } }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { for x in [] { let mut e = &x; e = { loop { if c { break m; } break r; } }; } }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { for x in [] { let mut e = &x; e = if c { loop { if c { break m; } break r; } } else { r }; } }"
      ] `shouldBe`
      [ Right ["&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&mut i32 (Reborrow, MutableToSharedReference)"]
      ]

  test "the type that an earlier assignment gives a variable is expected of each break value of a loop assigned to it" $
    map signaturesAndBodiesOutcome
      [ "fn f(r: &i32) { let mut e; e = 1i32; e = loop { break { r }; }; }"
      , "fn f(c: bool) { let mut e; e = 1i32; e = loop { break if c { 1u8 } else { 2 }; }; }"
      , "fn f() { let mut e; e = (1i32, 2i32); e = loop { break (1, 2u8); }; }"
      , "fn f(a: [i32; 3]) { let mut e; e = 1; e = loop { break a[0..2]; }; }"
      , "fn f(r: &i32, a: [i32; 3]) { let mut e; e = r; e = loop { break a[0..2]; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 (ref i32) (spanAt 1 57))
      , rejectedWith (TypeMismatch i32 u8 (spanAt 1 62))
      , rejectedWith (TypeMismatch i32 u8 (spanAt 1 60))
      , rejectedWith (TypeMismatch i32 (slice i32) (spanAt 1 56))
      , rejectedWith (TypeMismatch (ref i32) (slice i32) (spanAt 1 65))
      ]

  test "functions and gates join their effects in every loop, also in a loop inside a break and after a break value of type !" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { let g = loop { if c { break X; } break H; }; }"
      , "fn f(c: bool) { let g; g = loop { if c { break X; } break H; }; }"
      , "fn f(c: bool) { let g = [loop { if c { break X; } break H; }]; }"
      , "fn f(c: bool) { let g = loop { break loop { if c { break X; } break H; }; }; }"
      , "fn f(c: bool) { let g = loop { if c { break X; } break loop { if c { break X; } break H; }; }; }"
      , "fn f(c: bool) { let g = loop { if c { break return; } break loop { if c { break X; } break H; }; }; }"
      , "fn f(c: bool) { let g; g = loop { if c { break return; } if c { break { X }; } break H; }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let g = loop { if c { break (k, 1); } break (h, 1); }; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let mut g = []; g = loop { if c { break [k; 0]; } break [h; 0]; }; }"
      ] `shouldBe` replicate 9 accepted

  test "the break values of a loop that is joined with a value of still open type join their functions' effects" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, g: classical fn(), h: fn()) { for k in [] { let r = [k, loop { if c { break g; } break h; }]; } }"
      , "fn f(c: bool, g: classical fn(), h: fn()) { for k in [] { let r = [k, loop { if c { break h; } break g; }]; } }"
      , "fn f(c: bool, g: classical fn(), h: fn()) { for k in [] { let r = [(k, 1), loop { if c { break (g, 1); } break (h, 1); }]; } }"
      ] `shouldBe` replicate 3 accepted

  test "the breaks of a loop that is joined with earlier values decide whether one is reborrowed mutably" $
    ( signaturesAndBodiesOutcome "fn f(c: bool, rs: &[&mut i32], m: &mut i32, s: &i32) { let r = [m, loop { if c { break rs[0]; } break s; }]; }"
    , signaturesAndBodiesOutcome "fn f(c: bool, rs: &[&mut i32], m: &mut i32, n: &mut i32) { let r = [m, loop { if c { break rs[0]; } break n; }]; }"
    ) `shouldBe` (accepted, rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 92)))

  -- `[a, s]` joins to slice references, but the parts of an element are not joined with the first one.
  test "a part of a later array element must fit the first element's type" $
    ( signaturesAndBodiesOutcome "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let r = [a, if c { a } else { s }]; }"
    , signaturesAndBodiesOutcome "fn f(a: &[i32; 2], s: &[i32]) { let r = [a, s, { s }]; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 72))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 50))
      )

  test "a later tuple or array that fits no part of the first value is a mismatch with the type that the values before it share" $
    map signaturesAndBodiesOutcome
      [ "fn f(m: &mut i32, s: &i32) { let t = [m, s, (1, 2)]; }"
      , "fn f(m: &mut i32, s: &i32) { let t = [m, s, [1, 2]]; }"
      , "fn f(s: &i32) { let t = [[], [s]]; }"
      , "fn f(s: &i32, i: usize) { let v = []; let t = [[v[i]], [s, s]]; let _: &i32 = v[i]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref i32) (tuple [i32, i32]) (spanAt 1 45))
      , rejectedWith (TypeMismatch (ref i32) (array i32 2) (spanAt 1 45))
      , rejectedWith (TypeMismatch (array unknown 0) (array (ref i32) 1) (spanAt 1 30))
      , rejectedWith (TypeMismatch (array unknown 1) (array (ref i32) 2) (spanAt 1 56))
      ]

  test "a type ! inside an array or a tuple joins no other type, whether an earlier statement or a later value decides it" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let x = return; let t = [[x], [{ let _ = [&x, &return]; 1i32 }]]; }"
      , "fn f(c: bool) { let x = return; let t = loop { if c { break [x]; } break [{ let _ = [&x, &return]; 1i32 }]; }; }"
      , "fn f(c: bool) { let x = return; let t = [[x], loop { if c { break [x]; } break [{ let _ = [&x, &return]; 1i32 }]; }]; }"
      , "fn f() { let x = return; let t = [(x, 1), ({ let _ = [&x, &return]; 1i32 }, 1)]; }"
      , "fn f() { let x = return; let a = [x]; let _ = [&x, &return]; let b = [1i32]; let t = [a, b]; }"
      , "fn f() { let x = return; let a = [x]; let _ = [&x, &return]; let b = [1i32]; let t = [b, a]; }"
      , "fn f(c: bool) { let x = return; let a = (x, 1); let _ = [&x, &return]; let b = (1i32, 1); let t = if c { a } else { b }; }"
      , "fn f(c: bool) { let x = return; let a = (x, 1); let _ = [&x, &return]; let b = (1i32, 1); let t = loop { if c { break b; } break a; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (array never 1) (array i32 1) (spanAt 1 40))
      , rejectedWith (TypeMismatch (array never 1) (array i32 1) (spanAt 1 74))
      , rejectedWith (TypeMismatch (array never 1) (array i32 1) (spanAt 1 80))
      , rejectedWith (TypeMismatch never i32 (spanAt 1 69))
      , rejectedWith (TypeMismatch (array never 1) (array i32 1) (spanAt 1 90))
      , rejectedWith (TypeMismatch (array i32 1) (array never 1) (spanAt 1 90))
      , rejectedWith (TypeMismatch (tuple [never, i32]) (tuple [i32, i32]) (spanAt 1 117))
      , rejectedWith (TypeMismatch (tuple [i32, i32]) (tuple [never, i32]) (spanAt 1 130))
      ]

  test "an open type inside an array or a tuple that joins a type ! there becomes !" $
    map signaturesAndBodiesOutcome
      [ "fn f(i: usize) { let v = []; let x = return; let a = [x]; let _ = [&x, &return]; let b = [v[i]]; let t = [a, b]; let _: [i32; 0] = v; }"
      , "fn f(c: bool, i: usize) { let v = []; let x = return; let a = (x, 1); let _ = [&x, &return]; let b = (v[i], 1); let t = if c { b } else { a }; let _: [i32; 0] = v; }"
      , "fn f(i: usize) { let v = []; let x = return; let a = [x]; let _ = [&x, &return]; let b = [v[i]]; let t = [a, b]; }"
      , "fn f() { let x = return; let a = [x]; let b = [x]; let _ = [&x, &return]; let t = [a, b]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (array i32 0) (array never 0) (spanAt 1 132))
      , rejectedWith (TypeMismatch (array i32 0) (array never 0) (spanAt 1 162))
      , accepted
      , accepted
      ]

  test "a whole value of type ! joins any other one, also when the later value gives it that type" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let x = return; let t = [x, ({ let _ = [&x, &return]; 1i32 }, 1)]; }"
      , "fn f() { let x = return; let t = [x, [{ let _ = [&x, &return]; 1i32 }]]; }"
      , "fn f() { let x = return; let _ = [&x, &return]; let t = [[x], [1i32]]; }"
      , "fn f() { let x = return; let _ = [&x, &return]; let a = (x, 1); let b = (1i32, 1); let t = [b, a]; }"
      ] `shouldBe` replicate 4 accepted

  test "the first break of a later loop must fit the type of the first value, also when that becomes ! only in the break" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let x = return; let t = [x, loop { break [{ let _ = [&x, &return]; 1i32 }]; }]; }"
      , "fn f() { let x = return; let t = [x, loop { break ({ let _ = [&x, &return]; 1i32 }, true); }]; }"
      , "fn f() { let x = return; let t = [x, loop { break { let _ = [&x, &return]; 1i32 }; }]; }"
      , "fn f() { let x = return; let t = [x, loop { break { let _ = [&x, &return]; 1 }; }]; }"
      , "fn f(s: &i32) { let x = return; let t = [x, loop { break { let _ = [&x, &return]; s }; }]; }"
      , "fn f(c: bool) { let x = return; let t = [x, loop { if c { break [{ let _ = [&x, &return]; 1i32 }]; } break x; }]; }"
      , "fn f() { let x = return; let t = [return, x, loop { break [{ let _ = [&x, &return]; 1i32 }]; }]; }"
      , "fn g(i: i32) -> i32 { i } fn f() { let x = return; let t = [x, loop { break g({ let _ = [&x, &return]; 1i32 }); }]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch never (array i32 1) (spanAt 1 51))
      , rejectedWith (TypeMismatch never (tuple [i32, bool]) (spanAt 1 51))
      , rejectedWith (TypeMismatch never i32 (spanAt 1 76))
      , rejectedWith (TypeMismatch never i32 (spanAt 1 76))
      , rejectedWith (TypeMismatch never (ref i32) (spanAt 1 83))
      , rejectedWith (TypeMismatch never (array i32 1) (spanAt 1 65))
      , rejectedWith (TypeMismatch never (array i32 1) (spanAt 1 59))
      , rejectedWith (TypeMismatch never i32 (spanAt 1 77))
      ]

  test "a later loop accepts any later break once its first one fits a type that becomes !, and any first break after a value whose type is ! before the loop" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let x = return; let t = [x, loop { break { let _ = [&x, &return]; x }; }]; }"
      , "fn f() { let x = return; let y = return; let t = [x, loop { break { let _ = [&x, &return]; y }; }]; }"
      , "fn f() { let x = return; let t = [x, loop { break { let _ = [&x, &return]; return }; }]; }"
      , "fn f(c: bool) { let x = return; let t = [x, loop { if c { break x; } break [{ let _ = [&x, &return]; 1i32 }]; }]; }"
      , "fn f(c: bool) { let x = return; let t = [x, loop { if c { break { let _ = [&x, &return]; x }; } break [2i32]; }]; }"
      , "fn f(c: bool) { let x = return; let t = [x, loop { if c { break { let _ = [&x, &return]; x }; } break [2i32]; }, [3i32]]; }"
      , "fn f() { let x = return; let _ = [&x, &return]; let t = [x, loop { break [1i32]; }]; }"
      , "fn f() { let t = [return, loop { break [1i32]; }]; }"
      ] `shouldBe` replicate 8 accepted

  test "functions inside arrays join their effects, whether an earlier statement or the later array decides the type of the first one" $
    map signaturesAndBodiesOutcome
      [ "fn f(g: classical fn(), h: fn()) { for k in [] { let _ = [k, g]; let t = [[k], [h]]; } }"
      , "fn f(g: classical fn(), h: fn()) { for k in [] { let t = [[k], [{ let _ = [k, g]; h }]]; } }"
      ] `shouldBe` replicate 2 accepted

  test "a later if must fit the first value's type when a part of that is open, though a later borrow joins it in either direction" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, i: usize) { let v = []; let t = [&mut [v[i]; 1], if c { &[1] } else { &[2] }]; let _: i32 = v[i]; }"
      , "fn f(c: bool, i: usize) { let v = []; let t = loop { if c { break &mut [v[i]; 1]; } break if c { &[1] } else { &[2] }; }; let _: i32 = v[i]; }"
      , "fn f(c: bool, i: usize) { let v = []; let t = [&mut [v[i]; 1], loop { if c { break &mut [v[i]; 1]; } break if c { &[1] } else { &[2] }; }]; let _: i32 = v[i]; }"
      , "fn f(c: bool, i: usize) { let v = []; let t = [&mut [v[i]; 1], if c { &mut [1] } else { &mut [2] }]; let _: i32 = v[i]; }"
      , "fn f(i: usize) { let v = []; let t = [&mut [v[i]; 1], &[1]]; let _: i32 = v[i]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (refMut (array unknown 1)) (ref (array i32 1)) (spanAt 1 71))
      , rejectedWith (TypeMismatch (refMut (array unknown 1)) (ref (array i32 1)) (spanAt 1 98))
      , rejectedWith (TypeMismatch (refMut (array unknown 1)) (ref (array i32 1)) (spanAt 1 115))
      , accepted
      , accepted
      ]

  test "an array element of type ! does not count as the first one" $
    ( signaturesAndBodiesOutcome "fn f(c: bool, s: &[i32]) { let r = [return, s, if c { &[1] } else { &[2, 3] }]; }"
    , signaturesAndBodiesOutcome "fn f(a: &[i32; 2], s: &[i32]) { let r = [return, a, { s }]; }"
    ) `shouldBe` (accepted, rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 55)))

  test "a place in a part of a later array element cannot be reborrowed mutably through a shared reference" $
    signaturesAndBodiesOutcome "fn f(rs: &[&mut i32], m: &mut i32) { let a = [m, { rs[0] }]; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 52))

  test "functions in a part of a later array element join their effects with the first one" $
    signaturesAndBodiesOutcome "classical fn pure_value(x: i32) -> i32 { x } fn general_value(x: i32) -> i32 { x } fn f(c: bool, s: &[i32]) { let fs = [pure_value, if c { general_value } else { pure_value }]; let ps = [(pure_value, s), (general_value, s)]; }"
      `shouldBe` accepted

  test "references to arrays of different lengths do not join without a slice reference" $
    signaturesAndBodiesOutcome "fn f() { let a = [&[1, 2], &[3]]; }"
      `shouldBe` rejectedWith (TypeMismatch (ref (array i32 2)) (ref (array i32 1)) (spanAt 1 28))

  test "a repetition that is a later array element takes nothing from the type of the first element" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: &[i32; 2], s: &[i32]) { let t = [[s; 3], [a; 3]]; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let t = [[s, s], [a; 2]]; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let t = [return, [s; 3], [a; 3]]; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let t = [[[s; 3]; 2], [[a; 3]; 2]]; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let t = [[(s, 1u8); 2], [(a, 1u8); 2]]; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { for k in [] { let t = [[k; 2], [s; 2], [a; 2]]; }; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { for k in [] { let mut t = [k; 2]; t = [[s; 3], [a; 3]]; }; }"
      , "fn f(s: &[i32]) { let t = [[s; 2], [1i64; 2]]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 50))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 2) (array (ref (array i32 2)) 2) (spanAt 1 50))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 58))
      , rejectedWith (TypeMismatch (array (array (ref (slice i32)) 3) 2) (array (array (ref (array i32 2)) 3) 2) (spanAt 1 55))
      , rejectedWith (TypeMismatch (array (tuple [ref (slice i32), u8]) 2) (array (tuple [ref (array i32 2), u8]) 2) (spanAt 1 57))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 2) (array (ref (array i32 2)) 2) (spanAt 1 72))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 80))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 2) (array i64 2) (spanAt 1 36))
      ]

  test "a repetition that is the final expression of a block in a later array element takes nothing from the type of the first element" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: &[i32; 2], s: &[i32]) { let t = [[s; 3], { [a; 3] }]; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let t = [[s; 3], { { let x = 1; [a; 3] } }]; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { for k in [] { let t = [[k; 2], [s; 2], { [a; 2] }]; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 52))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 65))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 2) (array (ref (array i32 2)) 2) (spanAt 1 74))
      ]

  test "a repetition that is a later break value, or the final expression of a block there, takes nothing from the type of the first one" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = loop { if c { break [s; 3]; } break [a; 3]; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = loop { if c { break [s; 3]; } break { [a; 3] }; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = loop { if c { break return; } if c { break [s; 3]; } break [a; 3]; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 86))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 88))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 109))
      ]

  test "a repetition that is a later break value of a loop after values of type ! takes nothing from the type of the first break value" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [return, loop { if c { break [s; 3]; } break [a; 3]; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [return, loop { if c { break [s; 3]; } break { [a; 3] }; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [return, loop { if c { break [s; 3]; } break { { let x = 1; [a; 3] } }; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [return, return, loop { if c { break [s; 3]; } break [a; 3]; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [loop { }, loop { if c { break [s; 3]; } break [a; 3]; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [return, loop { if c { break return; } if c { break [s; 3]; } break [a; 3]; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [return, loop { if c { break [s, s, s]; } break [a; 3]; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = loop { if c { break return; } break loop { if c { break [s; 3]; } break [a; 3]; }; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 95))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 97))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 110))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 103))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 97))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 118))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 98))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 122))
      ]

  test "a repetition that is a later break value of a loop after a value of still open type takes nothing from the type of the first break value" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [{ return }, loop { if c { break [s; 3]; } break [a; 3]; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [loop { break return; }, loop { if c { break [s; 3]; } break [a; 3]; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [if c { return } else { return }, loop { if c { break [s; 3]; } break [a; 3]; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let x = return; let t = [x, loop { if c { break [s; 3]; } break [a; 3]; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let x = return; let t = [x, loop { if c { break [s; 3]; } break { [a; 3] }; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for k in [] { let t = [k, loop { if c { break [s; 3]; } break [a; 3]; }]; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 99))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 111))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 120))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 106))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 108))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 104))
      ]

  test "a repetition in any other part of a later break value of such a loop takes the type of that part of the first break value" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [return, loop { if c { break [s; 3]; } break if c { [a; 3] } else { [a; 3] }; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [return, loop { if c { break [s; 3]; } break loop { break [a; 3]; }; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [return, loop { if c { break ([s; 3], 1); } break ([a; 3], 1); }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [return, loop { if c { break &[s; 3]; } break &[a; 3]; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [return, loop { if c { break [[s; 3], [s; 3]]; } break [[a; 3], [a; 3]]; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let x = return; let t = [x, loop { if c { break [s; 3]; } break if c { [a; 3] } else { [a; 3] }; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let x = return; let t = [x, loop { if c { break [s; 3]; } break loop { break [a; 3]; }; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let x = return; let t = [x, loop { if c { break ([s; 3], 1); } break ([a; 3], 1); }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let x = return; let t = [x, loop { if c { break &[s; 3]; } break &[a; 3]; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let x = return; let t = [x, loop { if c { break [[s; 3], [s; 3]]; } break [[a; 3], [a; 3]]; }]; }"
      ] `shouldBe` replicate 10 accepted

  -- The type of `x` is still open where the loop begins, and is decided before the break.
  test "a repetition that is the first break value of a loop takes nothing from an earlier value whose type the loop itself decides" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: &[i32; 2]) { let x = return; let t = [x, loop { let _: [&[i32]; 3] = x; break [a; 3]; }]; }"
      , "fn f(a: &[i32; 2]) { let x = return; let t = [x, loop { let _: [&[i32]; 3] = x; break { [a; 3] }; }]; }"
      , "fn f(a: &[i32; 2]) { for k in [] { let t = [k, loop { let _: [&[i32]; 3] = k; break [a; 3]; }]; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 87))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 89))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (array i32 2)) 3) (spanAt 1 85))
      ]

  test "the first break value of a loop still takes the type of an earlier value in its other parts, or when that type is decided before the loop" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: &[i32; 2]) { let x = return; let t = [x, loop { let _: [&[i32]; 3] = x; break [a, a, a]; }]; }"
      , "fn f(a: &[i32; 2]) { let x = return; let t = [x, loop { let _: [&[i32]; 3] = x; break if true { [a; 3] } else { [a; 3] }; }]; }"
      , "fn f(a: &[i32; 2]) { let x = return; let _: [&[i32]; 3] = x; let t = [x, loop { break [a; 3]; }]; }"
      ] `shouldBe` replicate 3 accepted

  test "a repetition that is a later break value of a loop takes the type of the value before the loop when that type is known or open only in part" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [return, [s; 3], loop { if c { break [s; 3]; } break [a; 3]; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let x = return; let t = [[x; 3], loop { if c { break [s; 3]; } break [a; 3]; }]; }"
      ] `shouldBe` replicate 2 accepted

  test "a repetition that is a later break value of a loop after a value of type ! still joins with the first one of the same type" $
    map (bimap show (localBindingTypes "t") . signaturesAndBodiesTables)
      [ "fn f(c: bool) { let t = [return, loop { if c { break [1u8; 2]; } break [2; 2]; }]; }"
      , "fn f(c: bool) { let t = [return, loop { if c { break [1u8; 2]; } break { [2; 2] }; }]; }"
      ] `shouldBe` replicate 2 (Right [array (array u8 2) 2])

  test "references in a loop after a value of type ! or of still open type join in either direction" $
    map (bimap show (localBindingTypes "t") . signaturesAndBodiesTables)
      [ "fn f(c: bool, m: &mut i32, s: &i32) { let t = [return, loop { if c { break m; } break s; }]; }"
      , "fn f(c: bool, m: &mut i32, s: &i32) { let t = [return, loop { if c { break s; } break m; }]; }"
      , "fn f(c: bool, m: &mut i32, s: &i32) { let x = return; let t = [x, loop { if c { break m; } break s; }]; }"
      , "fn f(c: bool, m: &mut i32, s: &i32) { let x = return; let t = [x, loop { if c { break s; } break m; }]; }"
      ] `shouldBe` replicate 4 (Right [array (ref i32) 2])

  test "a repetition in any other part of a later array element or break value takes the type of that part of the first one" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [[s; 3], if c { [a; 3] } else { { [a; 3] } }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [[s; 3], { if c { [a; 3] } else { [a; 3] } }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [[s; 3], loop { if c { break [a; 3]; } break { [a; 3] }; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = [[s; 3], { loop { break [a; 3]; } }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = loop { if c { break [s; 3]; } break loop { break [a; 3]; }; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = loop { if c { break [s; 3]; } break if c { [a; 3] } else { [a; 3] }; }; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let t = [&[s; 3], &{ [a; 3] }, &loop { break [a; 3]; }]; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let t = [&&[s; 3], &&[a; 3]]; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let t = [([s; 3], 1), ({ [a; 3] }, 1)]; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let t = [[[s; 3]; 2], [[a; 3], { [a; 3] }]]; }"
      ] `shouldBe` replicate 10 accepted

  test "a repetition takes the type expected of the array or loop around it" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: &[i32; 2], s: &[i32]) { let t: [[&[i32]; 3]; 2] = [[s; 3], { [a; 3] }]; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let mut t; t = [s; 3]; t = [a; 3]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t: [&[i32]; 3] = loop { if c { break [s; 3]; } break [a; 3]; }; }"
      ] `shouldBe` replicate 3 accepted

  test "a repetition that is a later array element still joins with an earlier one of the same type" $
    ( map (bimap show (localBindingTypes "t") . signaturesAndBodiesTables)
        [ "fn f() { let t = [[1u8; 2], [2; 2]]; }"
        , "fn f(s: &[i32]) { let t = [[s; 2], { [s; 2] }]; }"
        , "fn f(s: &[i32]) { for i in [] { let t = [[i; 2], { [s; 2] }]; }; }"
        ]
    , signaturesAndBodiesOutcome "classical fn pure_value(x: i32) -> i32 { x } fn general_value(x: i32) -> i32 { x } fn f() { let fs = [[pure_value; 2], [general_value; 2]]; }"
    ) `shouldBe`
      ( [ Right [array (array u8 2) 2]
        , Right [array (array (ref (slice i32)) 2) 2]
        , Right [array (array (ref (slice i32)) 2) 2]
        ]
      , accepted
      )

  -- The one coercion is that of `m`.
  test "a block that never finishes is not coerced to the type of the elements around it" $
    bimap show (\typeTables => length (values typeTables.coercions)) (signaturesAndBodiesTables "fn f(m: &mut i32, s: &i32) { let a = [m, { return; }, s]; }")
      `shouldBe` Right 1

  test "a name whose type has become ! before an array or a loop decides nothing of the later values, so the next value does" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: &[i32; 2], s: &[i32]) { let x = return; let b = [return]; let _ = [&b[0], &return]; let _ = [[x], b]; let t = [x, a, { s }]; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let x = return; let _ = [&x, &return]; let t = [x, a, { s }]; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let x = return; let _ = [&x, &return]; let t = [return, x, a, { s }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let x = return; let _ = [&x, &return]; let t = [return, loop { if c { break x; } if c { break a; } break { s }; }]; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let x = return; let _ = [&x, &return]; let t = [return, loop { if c { break return; } if c { break x; } if c { break a; } break { s }; }]; }"
      , "fn f(c: bool, s: &[i32]) { let x = return; let b = [return]; let _ = [&b[0], &return]; let _ = [[x], b]; let t = [x, s, if c { &[1] } else { &[1, 2] }]; }"
      , "fn f(s: &[i32]) { let x = return; let _ = [&x, &return]; let t = [x, (s, 1), (&[1], 1)]; }"
      , "fn f(s: &[i32]) { let x = return; let _ = [&x, &return]; let t = [return, x, (s, 1), (&[1], 1)]; }"
      , "fn f(c: bool, s: &[i32]) { let x = return; let _ = [&x, &return]; let t = [return, loop { if c { break x; } if c { break s; } break if c { &[1] } else { &[1, 2] }; }]; }"
      , "fn f(c: bool, s: &[i32]) { let x = return; let _ = [&x, &return]; let t = [return, loop { if c { break return; } if c { break x; } if c { break s; } break if c { &[1] } else { &[1, 2] }; }]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 128))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 89))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 97))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 149))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 172))
      , accepted
      , accepted
      , accepted
      , accepted
      , accepted
      ]

  test "each branch of a later if takes the coercion to the type of the first value once" $
    map describeCoercedExpressions
      [ "fn f(c: bool) { let x = return; let _ = [&x, &return]; let v = []; let a: [i32; 0] = []; let t = [x, &v, if c { &&a } else { &&a }]; }"
      , "fn f(c: bool) { let v = []; let a: [i32; 0] = []; let t = [&v, if c { &&a } else { &&a }]; }"
      , "fn f(c: bool) { let v = []; let a: [i32; 0] = []; let t = [&&v, if c { &&&a } else { &&&a }]; }"
      , "fn f(c: bool) { let v = []; let a: [i32; 0] = []; let t = loop { if c { break &v; } break if c { &&a } else { &&a }; }; }"
      , "fn f(c: bool) { let v = []; let a: [i32; 0] = []; let t = [&v, loop { break if c { &&a } else { &&a }; }]; }"
      , "fn f(c: bool, m: &mut [i32; 0], n: &mut [i32; 0]) { let v = []; let t = [&v, if c { m } else { n }]; }"
      ] `shouldBe`
      [ Right ["& &[i32; 0] (ReferenceToInnerReference)", "& &[i32; 0] (ReferenceToInnerReference)"]
      , Right ["& &[i32; 0] (ReferenceToInnerReference)", "& &[i32; 0] (ReferenceToInnerReference)"]
      , Right ["& & &[i32; 0] (ReferenceToInnerReference)", "& & &[i32; 0] (ReferenceToInnerReference)"]
      , Right ["& &[i32; 0] (ReferenceToInnerReference)", "& &[i32; 0] (ReferenceToInnerReference)"]
      , Right ["& &[i32; 0] (ReferenceToInnerReference)", "& &[i32; 0] (ReferenceToInnerReference)"]
      , Right ["&mut [i32; 0] (Reborrow, MutableToSharedReference)", "&mut [i32; 0] (Reborrow, MutableToSharedReference)"]
      ]

  test "a later if that is coerced to the first value's &mut through a shared reference is rejected, also when the values before it already share a &" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &mut &[i32; 0]) { let mut v = []; let w = []; let t = [&mut v, &w, if c { a } else { a }]; }"
      , "fn f(c: bool, a: &mut &[i32; 0]) { let mut v = []; let w = []; let t = [&mut v, &w, if c { a } else { return }]; }"
      , "fn f(c: bool, a: &mut &[i32; 0]) { let mut v = []; let w = []; let t = [&mut v, &w, if c { a } else if c { a } else { a }]; }"
      , "fn f(c: bool, a: &mut &[i32; 0]) { let mut v = []; let w = []; loop { if c { break &mut v; } if c { break &w; } break if c { a } else { a }; }; }"
      , "fn f(c: bool, a: &mut &[i32; 0]) { let mut v = []; let w = []; let t = [&mut v, loop { if c { break &mut v; } if c { break &w; } break if c { a } else { a }; }]; }"
      , "fn f(c: bool, a: &mut &[i32; 0]) { let mut v = []; let w = []; loop { if c { break &mut v; } if c { break &w; } break loop { if c { break &mut v; } if c { break &w; } break if c { a } else { a }; }; }; }"
      , "fn f(c: bool, a: &mut & &[i32; 0]) { let mut v = []; let w = []; let t = [&mut v, &w, if c { a } else { a }]; }"
      ] `shouldBe`
      [ rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 92))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 92))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 92))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 126))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 143))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 181))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 94))
      ]

  test "a later if that needs no mutable borrow through a shared reference is accepted, and so is a later name that is coerced only to the shared &" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, n: &mut [i32; 0]) { let mut v = []; let w = []; let t = [&mut v, &w, if c { n } else { n }]; }"
      , "fn f(c: bool, am: &mut &mut [i32; 0]) { let mut v = []; let w = []; let t = [&mut v, &w, if c { am } else { am }]; }"
      , "fn f(c: bool, a: &mut &[i32; 0]) { let mut v = []; let w = []; let t = [&mut v, &w, a]; }"
      , "fn f(c: bool, a: &mut &[i32; 0]) { let mut v = []; let w = []; let t = [&w, &mut v, if c { a } else { a }]; }"
      , "fn f(c: bool, n: &mut [i32; 0]) { let mut v = []; let w = []; loop { if c { break &mut v; } if c { break &w; } break if c { n } else { n }; }; }"
      , "fn f(c: bool, a: &mut &[i32; 0]) { let mut v = []; let w = []; loop { if c { break &mut v; } if c { break &w; } break a; }; }"
      ] `shouldBe` replicate 6 accepted

  test "a value whose open type becomes ! is not coerced to the type of the values it is joined with" $
    map describeCoercedExpressions
      [ "fn f(c: bool, m: &mut i32, s: &i32) { let x = return; let t = [x, loop { if c { break { let _ = [&x, &return]; x }; } if c { break m; } break s; }]; }"
      , "fn f(c: bool, m: &mut i32, s: &i32) { let x = return; let y = return; let t = [x, loop { if c { break { let _ = [&x, &return]; y }; } if c { break m; } break s; }]; }"
      , "fn f(m: &mut i32, s: &i32) { let x = return; let _ = [&x, &return]; let t = [x, m, s]; }"
      , "fn f(m: &mut i32, s: &i32) { let x = return; let _ = [&x, &return]; let t = [m, x, s]; }"
      , "fn f(m: &mut i32, s: &i32) { let x = return; let t = [x, { let _ = [&x, &return]; x }, m, s]; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let x = return; let _ = [&x, &return]; let t = [x, a, s]; }"
      , "fn f(r: & &i32, s: &i32) { let x = return; let _ = [&x, &return]; let t = [x, r, s]; }"
      , "fn f(c: bool, r: & &i32, s: &i32) { let x = return; let _ = [&x, &return]; let t = [return, loop { if c { break r; } if c { break x; } break s; }]; }"
      ] `shouldBe`
      [ Right ["&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&[i32; 2] (ArrayToSlice 2)"]
      , Right ["& &i32 (ReferenceToInnerReference)"]
      , Right ["& &i32 (ReferenceToInnerReference)"]
      ]

  test "a loop that never finishes behind two borrows keeps its own type" $
    signaturesAndBodiesOutcome "fn f(x: i32) { let a = [&&x, &&loop { }]; }"
      `shouldBe` rejectedWith (TypeMismatch (ref (ref i32)) (ref (ref never)) (spanAt 1 30))

  test "a break value under a - in a loop that is joined with earlier values must not be a reference" $
    signaturesAndBodiesOutcome "fn f(r: &i32) { let a = [1, loop { break -{ r }; }]; }"
      `shouldBe` rejectedWith (TypeMismatch i32 (ref i32) (spanAt 1 45))

  test "a reference to an array and a mutable slice reference do not join" $
    signaturesAndBodiesOutcome "fn f(a: &[i32; 2], m: &mut [i32]) { let xs = [a, m]; }"
      `shouldBe` rejectedWith (TypeMismatch (ref (array i32 2)) (refMut (slice i32)) (spanAt 1 50))

  test "a component of a tuple does not coerce when two tuples join" $
    signaturesAndBodiesOutcome "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let r = if c { (a, 1) } else { (s, 1) }; }"
      `shouldBe` rejectedWith (TypeMismatch (tuple [ref (array i32 2), i32]) (tuple [ref (slice i32), i32]) (spanAt 1 73))

-- Each construct in three situations: nothing is expected of it, a type is expected of it,
-- and it is joined with an earlier value. A test with one program for each of them has them
-- in this order.
constructSituationTests : List TestResult
constructSituationTests = Test.do
  test "a number literal, also under a minus, takes the type expected of it or that of an earlier element" $
    map typesAndCoercionsInBody
      [ "fn f() { let i = 1; let j = -1; let x = 1.5; let y = -1.5; }"
      , "fn f() { let t: (u8, i8, f32, f32) = (1, -1, 1.5, -1.5); }"
      , "fn f() { let i = [1u8, 2]; let j = [1i8, -2]; let x = [1.5f32, 2.5]; let y = [1.5f32, -2.5]; }"
      ] `shouldBe`
      [ Right ["i32", "i32", "i32", "f64", "f64", "f64"]
      , Right ["(u8, i8, f32, f32)", "u8", "i8", "i8", "f32", "f32", "f32"]
      , Right ["[u8; 2]", "u8", "u8", "[i8; 2]", "i8", "i8", "i8", "[f32; 2]", "f32", "f32", "[f32; 2]", "f32", "f32", "f32"]
      ]

  test "a component of a tuple is coerced to the type expected of it" $
    map typesAndCoercionsInBody
      [ "fn f(a: &[i32; 2]) { let t = (a, 1); }"
      , "fn f(a: &[i32; 2]) { let t: (&[i32], u8) = (a, 1); }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let t = [(s, 1u8), (a, 2)]; }"
      ] `shouldBe`
      [ Right ["(&[i32; 2], i32)", "&[i32; 2]", "i32"]
      , Right ["(&[i32], u8)", "&[i32; 2] (ArrayToSlice 2)", "u8"]
      , Right ["[(&[i32], u8); 2]", "(&[i32], u8)", "&[i32]", "u8", "(&[i32], u8)", "&[i32; 2] (ArrayToSlice 2)", "u8"]
      ]

  test "an element of an array is coerced to the common type, or to the type expected of it" $
    map typesAndCoercionsInBody
      [ "fn f(a: &[i32; 2], s: &[i32]) { let t = [a, s]; }"
      , "fn f(a: &[i32; 2], b: &[i32; 3]) { let t: [&[i32]; 2] = [a, b]; }"
      , "fn f(a: &[i32; 2], b: &[i32; 3], s: &[i32]) { let t = [[s, s], [a, b]]; }"
      ] `shouldBe`
      [ Right ["[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "&[i32]"]
      , Right ["usize", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "&[i32; 3] (ArrayToSlice 3)"]
      , Right ["[[&[i32]; 2]; 2]", "[&[i32]; 2]", "&[i32]", "&[i32]", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "&[i32; 3] (ArrayToSlice 3)"]
      ]

  test "the element of a repetition is coerced to the type expected of it" $
    map typesAndCoercionsInBody
      [ "fn f(a: &[i32; 2]) { let t = [a; 3]; }"
      , "fn f(a: &[i32; 2]) { let t: [&[i32]; 3] = [a; 3]; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let t = [([s; 3], 1), ([a; 3], 1)]; }"
      ] `shouldBe`
      [ Right ["[&[i32; 2]; 3]", "&[i32; 2]", "usize"]
      , Right ["usize", "[&[i32]; 3]", "&[i32; 2] (ArrayToSlice 2)", "usize"]
      , Right ["[([&[i32]; 3], i32); 2]", "([&[i32]; 3], i32)", "[&[i32]; 3]", "&[i32]", "usize", "i32", "([&[i32]; 3], i32)", "[&[i32]; 3]", "&[i32; 2] (ArrayToSlice 2)", "usize", "i32"]
      ]

  -- As in Rust, `n` is moved into a repetition that is itself the later value.
  test "a mutable reference in a repetition is reborrowed only where a type is expected of the repetition" $
    map typesAndCoercionsInBody
      [ "fn f(m: &mut i32, n: &mut i32) { let t = [[m; 1], [n; 1]]; }"
      , "fn f(m: &mut i32, n: &mut i32) { let t = [[m; 1], { [n; 1] }]; }"
      , "fn f(m: &mut i32, n: &mut i32) { let t = [[m; 1], loop { break [n; 1]; }]; }"
      , "fn f(m: &mut i32, n: &mut i32) { let t: [[&mut i32; 1]; 2] = [[m; 1], [n; 1]]; }"
      ] `shouldBe`
      [ Right ["[[&mut i32; 1]; 2]", "[&mut i32; 1]", "&mut i32", "usize", "[&mut i32; 1]", "&mut i32", "usize"]
      , Right ["[[&mut i32; 1]; 2]", "[&mut i32; 1]", "&mut i32", "usize", "[&mut i32; 1]", "[&mut i32; 1]", "&mut i32", "usize"]
      , Right ["[[&mut i32; 1]; 2]", "[&mut i32; 1]", "&mut i32", "usize", "[&mut i32; 1]", "!", "[&mut i32; 1]", "&mut i32 (Reborrow)", "usize"]
      , Right ["usize", "usize", "[[&mut i32; 1]; 2]", "[&mut i32; 1]", "&mut i32 (Reborrow)", "usize", "[&mut i32; 1]", "&mut i32 (Reborrow)", "usize"]
      ]

  test "the final expression of a block is coerced to the type expected of the block" $
    map typesAndCoercionsInBody
      [ "fn f(a: &[i32; 2]) { let t = { a }; }"
      , "fn f(a: &[i32; 2]) { let t: &[i32] = { a }; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { let t = [s, { a }]; }"
      ] `shouldBe`
      [ Right ["&[i32; 2]", "&[i32; 2]"]
      , Right ["&[i32]", "&[i32; 2] (ArrayToSlice 2)"]
      , Right ["[&[i32]; 2]", "&[i32]", "&[i32]", "&[i32; 2] (ArrayToSlice 2)"]
      ]

  test "the value of each branch of an if is coerced to the common type, or to the type expected of the if" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = if c { a } else { s }; }"
      , "fn f(c: bool, a: &[i32; 2], b: &[i32; 3]) { let t: &[i32] = if c { a } else { b }; }"
      , "fn f(c: bool, a: &[i32; 2], b: &[i32; 3], s: &[i32]) { let t = [s, if c { a } else { b }]; }"
      ] `shouldBe`
      [ Right ["&[i32]", "bool", "&[i32; 2] (ArrayToSlice 2)", "&[i32]"]
      , Right ["&[i32]", "bool", "&[i32; 2] (ArrayToSlice 2)", "&[i32; 3] (ArrayToSlice 3)"]
      , Right ["[&[i32]; 2]", "&[i32]", "&[i32]", "bool", "&[i32; 2] (ArrayToSlice 2)", "&[i32; 3] (ArrayToSlice 3)"]
      ]

  test "the value of each branch of an else-if chain is coerced to the common type, or to the type expected of the if" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, a: &[i32; 2], b: &[i32; 3], s: &[i32]) { let t = if c { a } else if c { b } else { s }; }"
      , "fn f(c: bool, a: &[i32; 2], b: &[i32; 3], d: &[i32; 4]) { let t: &[i32] = if c { a } else if c { b } else { d }; }"
      , "fn f(c: bool, a: &[i32; 2], b: &[i32; 3], d: &[i32; 4], s: &[i32]) { let t = [s, if c { a } else if c { b } else { d }]; }"
      ] `shouldBe`
      [ Right ["&[i32]", "bool", "&[i32; 2] (ArrayToSlice 2)", "bool", "&[i32; 3] (ArrayToSlice 3)", "&[i32]"]
      , Right ["&[i32]", "bool", "&[i32; 2] (ArrayToSlice 2)", "bool", "&[i32; 3] (ArrayToSlice 3)", "&[i32; 4] (ArrayToSlice 4)"]
      , Right ["[&[i32]; 2]", "&[i32]", "&[i32]", "bool", "&[i32; 2] (ArrayToSlice 2)", "bool", "&[i32; 3] (ArrayToSlice 3)", "&[i32; 4] (ArrayToSlice 4)"]
      ]

  test "an if without an else is unit in every situation" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool) { let t = if c { }; }"
      , "fn f(c: bool) { let t: () = if c { }; }"
      , "fn f(c: bool) { let t = [(), if c { }]; }"
      ] `shouldBe`
      [ Right ["()", "()", "bool"]
      , Right ["()", "()", "bool"]
      , Right ["[(); 2]", "()", "()", "()", "bool"]
      ]

  test "a break value of a loop is coerced to the type of the first one, or to the type expected of the loop" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = loop { if c { break s; } break a; }; }"
      , "fn f(c: bool, a: &[i32; 2], b: &[i32; 3]) { let t: &[i32] = loop { if c { break a; } break b; }; }"
      , "fn f(c: bool, a: &[i32; 2], b: &[i32; 3], s: &[i32]) { let t = [s, loop { if c { break a; } break b; }]; }"
      ] `shouldBe`
      [ Right ["&[i32]", "()", "()", "bool", "!", "&[i32]", "!", "&[i32; 2] (ArrayToSlice 2)"]
      , Right ["&[i32]", "()", "()", "bool", "!", "&[i32; 2] (ArrayToSlice 2)", "!", "&[i32; 3] (ArrayToSlice 3)"]
      , Right ["[&[i32]; 2]", "&[i32]", "&[i32]", "()", "()", "bool", "!", "&[i32; 2] (ArrayToSlice 2)", "!", "&[i32; 3] (ArrayToSlice 3)"]
      ]

  test "a loop with a bare break is unit in every situation" $
    map typesAndCoercionsInBody
      [ "fn f() { let t = loop { break; }; }"
      , "fn f() { let t: () = loop { break; }; }"
      , "fn f() { let t = [(), loop { break; }]; }"
      ] `shouldBe`
      [ Right ["()", "!"]
      , Right ["()", "!"]
      , Right ["[(); 2]", "()", "()", "!"]
      ]

  -- Every other test joins a value with an earlier array element.
  test "a part of a later break value is coerced to the type of that part of the first one" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = loop { if c { break (s, 1u8); } break (a, 2); }; }"
      , "fn f(c: bool, a: &[i32; 2], b: &[i32; 3], s: &[i32]) { let t = loop { if c { break [s, s]; } break [a, b]; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = loop { if c { break ([s; 3], 1); } break ([a; 3], 1); }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = loop { if c { break s; } break { a }; }; }"
      , "fn f(c: bool, a: &[i32; 2], b: &[i32; 3], s: &[i32]) { let t = loop { if c { break s; } break if c { a } else { b }; }; }"
      , "fn f(c: bool, a: &[i32; 2], b: &[i32; 3], s: &[i32]) { let t = loop { if c { break s; } break loop { if c { break a; } break b; }; }; }"
      , "fn f(c: bool, r: &[&[i32]]) { let t = loop { if c { break r; } break &[&[1, 2], &[3]]; }; }"
      , "fn f(c: bool, m: &mut i32, n: &mut i32) { let t = loop { if c { break (m, 1); } break (n, 1); }; }"
      ] `shouldBe`
      [ Right ["(&[i32], u8)", "()", "()", "bool", "!", "(&[i32], u8)", "&[i32]", "u8", "!", "(&[i32], u8)", "&[i32; 2] (ArrayToSlice 2)", "u8"]
      , Right ["[&[i32]; 2]", "()", "()", "bool", "!", "[&[i32]; 2]", "&[i32]", "&[i32]", "!", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "&[i32; 3] (ArrayToSlice 3)"]
      , Right ["([&[i32]; 3], i32)", "()", "()", "bool", "!", "([&[i32]; 3], i32)", "[&[i32]; 3]", "&[i32]", "usize", "i32", "!", "([&[i32]; 3], i32)", "[&[i32]; 3]", "&[i32; 2] (ArrayToSlice 2)", "usize", "i32"]
      , Right ["&[i32]", "()", "()", "bool", "!", "&[i32]", "!", "&[i32]", "&[i32; 2] (ArrayToSlice 2)"]
      , Right ["&[i32]", "()", "()", "bool", "!", "&[i32]", "!", "&[i32]", "bool", "&[i32; 2] (ArrayToSlice 2)", "&[i32; 3] (ArrayToSlice 3)"]
      , Right ["&[i32]", "()", "()", "bool", "!", "&[i32]", "!", "&[i32]", "()", "()", "bool", "!", "&[i32; 2] (ArrayToSlice 2)", "!", "&[i32; 3] (ArrayToSlice 3)"]
      , Right ["&[&[i32]]", "()", "()", "bool", "!", "&[&[i32]]", "!", "&[&[i32]; 2] (ArrayToSlice 2)", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["(&mut i32, i32)", "()", "()", "bool", "!", "(&mut i32, i32)", "&mut i32", "i32", "!", "(&mut i32, i32)", "&mut i32 (Reborrow)", "i32"]
      ]

  test "an expected type or that of an earlier element reaches a value through a block, an if, a loop, a tuple and an array inside each other" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, a: &[i32; 2]) { let t = { if c { ([a, a], 1) } else { loop { break ([a, a], 2); } } }; }"
      , "fn f(c: bool, a: &[i32; 2], b: &[i32; 3]) { let t: ([&[i32]; 2], u8) = { if c { ([a, b], 1) } else { loop { break ([b, a], 2); } } }; }"
      , "fn f(c: bool, a: &[i32; 2], b: &[i32; 3], s: &[i32]) { let t = [([s, s], 1u8), { if c { ([a, b], 1) } else { loop { break ([b, a], 2); } } }]; }"
      ] `shouldBe`
      [ Right
          [ "([&[i32; 2]; 2], i32)", "([&[i32; 2]; 2], i32)", "bool"
          , "([&[i32; 2]; 2], i32)", "[&[i32; 2]; 2]", "&[i32; 2]", "&[i32; 2]", "i32"
          , "([&[i32; 2]; 2], i32)", "!", "([&[i32; 2]; 2], i32)", "[&[i32; 2]; 2]", "&[i32; 2]", "&[i32; 2]", "i32"
          ]
      , Right
          [ "usize", "([&[i32]; 2], u8)", "([&[i32]; 2], u8)", "bool"
          , "([&[i32]; 2], u8)", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "&[i32; 3] (ArrayToSlice 3)", "u8"
          , "([&[i32]; 2], u8)", "!", "([&[i32]; 2], u8)", "[&[i32]; 2]", "&[i32; 3] (ArrayToSlice 3)", "&[i32; 2] (ArrayToSlice 2)", "u8"
          ]
      , Right
          [ "[([&[i32]; 2], u8); 2]", "([&[i32]; 2], u8)", "[&[i32]; 2]", "&[i32]", "&[i32]", "u8"
          , "([&[i32]; 2], u8)", "([&[i32]; 2], u8)", "bool"
          , "([&[i32]; 2], u8)", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "&[i32; 3] (ArrayToSlice 3)", "u8"
          , "([&[i32]; 2], u8)", "!", "([&[i32]; 2], u8)", "[&[i32]; 2]", "&[i32; 3] (ArrayToSlice 3)", "&[i32; 2] (ArrayToSlice 2)", "u8"
          ]
      ]

  -- Only the type of `k` is open, and the tuple is checked against the rest of the type.
  test "a tuple, a block, an array and a repetition are checked against an expected type that has an open part" $
    map typesAndCoercionsInBody
      [ "fn f(a: &[i32; 2], s: &[i32]) { for k in [] { let mut t = (k, s); t = (1, a); }; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { for k in [] { let mut t = (k, s); t = { (1, a) }; }; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { for k in [] { let mut t = [(k, s); 2]; t = [(1, a), (2, a)]; }; }"
      , "fn f(a: &[i32; 2], s: &[i32]) { for k in [] { let mut t = [(k, s); 2]; t = [(1, a); 2]; }; }"
      ] `shouldBe`
      [ Right ["()", "[i32; 0]", "(i32, &[i32])", "i32", "&[i32]", "(i32, &[i32])", "(i32, &[i32])", "i32", "&[i32; 2] (ArrayToSlice 2)"]
      , Right ["()", "[i32; 0]", "(i32, &[i32])", "i32", "&[i32]", "(i32, &[i32])", "(i32, &[i32])", "(i32, &[i32])", "i32", "&[i32; 2] (ArrayToSlice 2)"]
      , Right
          [ "()", "[i32; 0]", "[(i32, &[i32]); 2]", "(i32, &[i32])", "i32", "&[i32]", "usize", "[(i32, &[i32]); 2]"
          , "[(i32, &[i32]); 2]", "(i32, &[i32])", "i32", "&[i32; 2] (ArrayToSlice 2)", "(i32, &[i32])", "i32", "&[i32; 2] (ArrayToSlice 2)"
          ]
      , Right
          [ "()", "[i32; 0]", "[(i32, &[i32]); 2]", "(i32, &[i32])", "i32", "&[i32]", "usize", "[(i32, &[i32]); 2]"
          , "[(i32, &[i32]); 2]", "(i32, &[i32])", "i32", "&[i32; 2] (ArrayToSlice 2)", "usize"
          ]
      ]

  test "a borrowed tuple passes on the type expected of each component" $
    map typesAndCoercionsInBody
      [ "fn f(a: &[i32; 2]) { let t = &(a, 1); }"
      , "fn f(a: &[i32; 2]) { let t: &(&[i32], u8) = &(a, 1); }"
      , "fn f(a: &[i32; 2], r: &(&[i32], u8)) { let t = [r, &(a, 1)]; }"
      ] `shouldBe`
      [ Right ["&(&[i32; 2], i32)", "(&[i32; 2], i32)", "&[i32; 2]", "i32"]
      , Right ["&(&[i32], u8)", "(&[i32], u8)", "&[i32; 2] (ArrayToSlice 2)", "u8"]
      , Right ["[&(&[i32], u8); 2]", "&(&[i32], u8)", "&(&[i32], u8)", "(&[i32], u8)", "&[i32; 2] (ArrayToSlice 2)", "u8"]
      ]

  test "a borrowed array passes on the type expected of its elements, and is itself coerced to a slice" $
    map typesAndCoercionsInBody
      [ "fn f(a: &[i32; 2]) { let t = &[a, a]; }"
      , "fn f(a: &[i32; 2]) { let t: &[&[i32]] = &[a, a]; }"
      , "fn f(a: &[i32; 2], r: &[&[i32]]) { let t = [r, &[a, a]]; }"
      ] `shouldBe`
      [ Right ["&[&[i32; 2]; 2]", "[&[i32; 2]; 2]", "&[i32; 2]", "&[i32; 2]"]
      , Right ["&[&[i32]; 2] (ArrayToSlice 2)", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "&[i32; 2] (ArrayToSlice 2)"]
      , Right ["[&[&[i32]]; 2]", "&[&[i32]]", "&[&[i32]; 2] (ArrayToSlice 2)", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "&[i32; 2] (ArrayToSlice 2)"]
      ]

  test "a mutably borrowed array passes on the type expected of its elements, and is reborrowed where it joins an earlier value" $
    map typesAndCoercionsInBody
      [ "fn f(a: &[i32; 2]) { let t = &mut [a, a]; }"
      , "fn f(a: &[i32; 2], b: &[i32; 3]) { let t: &mut [&[i32]] = &mut [a, b]; }"
      , "fn f(a: &[i32; 2], b: &[i32; 3], r: &mut [&[i32]]) { let t = [r, &mut [a, b]]; }"
      ] `shouldBe`
      [ Right ["&mut [&[i32; 2]; 2]", "[&[i32; 2]; 2]", "&[i32; 2]", "&[i32; 2]"]
      , Right ["&mut [&[i32]; 2] (ArrayToSlice 2)", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "&[i32; 3] (ArrayToSlice 3)"]
      , Right ["[&mut [&[i32]]; 2]", "&mut [&[i32]]", "&mut [&[i32]; 2] (Reborrow, ArrayToSlice 2)", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "&[i32; 3] (ArrayToSlice 3)"]
      ]

  test "a mutably borrowed array also passes on the type expected of its elements where a shared reference is expected, or is the earlier value" $
    map typesAndCoercionsInBody
      [ "fn f(a: &[i32; 2], b: &[i32; 3]) { let t: &[&[i32]] = &mut [a, b]; }"
      , "fn f(a: &[i32; 2], b: &[i32; 3], r: &[&[i32]]) { let t = [r, &mut [a, b]]; }"
      ] `shouldBe`
      [ Right ["&mut [&[i32]; 2] (MutableToSharedReference, ArrayToSlice 2)", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "&[i32; 3] (ArrayToSlice 3)"]
      , Right ["[&[&[i32]]; 2]", "&[&[i32]]", "&mut [&[i32]; 2] (Reborrow, MutableToSharedReference, ArrayToSlice 2)", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "&[i32; 3] (ArrayToSlice 3)"]
      ]

  test "a borrowed repetition passes on the type expected of its element" $
    map typesAndCoercionsInBody
      [ "fn f(a: &[i32; 2]) { let t = &[a; 3]; }"
      , "fn f(a: &[i32; 2]) { let t: &[&[i32]; 3] = &[a; 3]; }"
      , "fn f(a: &[i32; 2], r: &[&[i32]; 3]) { let t = [r, &[a; 3]]; }"
      ] `shouldBe`
      [ Right ["&[&[i32; 2]; 3]", "[&[i32; 2]; 3]", "&[i32; 2]", "usize"]
      , Right ["usize", "&[&[i32]; 3]", "[&[i32]; 3]", "&[i32; 2] (ArrayToSlice 2)", "usize"]
      , Right ["[&[&[i32]; 3]; 2]", "&[&[i32]; 3]", "&[&[i32]; 3]", "[&[i32]; 3]", "&[i32; 2] (ArrayToSlice 2)", "usize"]
      ]

  test "a borrowed block passes on the type expected of its final expression" $
    map typesAndCoercionsInBody
      [ "fn f(a: &[i32; 2]) { let t = &{ a }; }"
      , "fn f(a: &[i32; 2]) { let t: & &[i32] = &{ a }; }"
      , "fn f(a: &[i32; 2], r: & &[i32]) { let t = [r, &{ a }]; }"
      ] `shouldBe`
      [ Right ["& &[i32; 2]", "&[i32; 2]", "&[i32; 2]"]
      , Right ["& &[i32]", "&[i32]", "&[i32; 2] (ArrayToSlice 2)"]
      , Right ["[& &[i32]; 2]", "& &[i32]", "& &[i32]", "&[i32]", "&[i32; 2] (ArrayToSlice 2)"]
      ]

  test "a borrowed if passes on the type expected of its branches" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t = &if c { a } else { s }; }"
      , "fn f(c: bool, a: &[i32; 2], b: &[i32; 3]) { let t: & &[i32] = &if c { a } else { b }; }"
      , "fn f(c: bool, a: &[i32; 2], b: &[i32; 3], r: & &[i32]) { let t = [r, &if c { a } else { b }]; }"
      ] `shouldBe`
      [ Right ["& &[i32]", "&[i32]", "bool", "&[i32; 2] (ArrayToSlice 2)", "&[i32]"]
      , Right ["& &[i32]", "&[i32]", "bool", "&[i32; 2] (ArrayToSlice 2)", "&[i32; 3] (ArrayToSlice 3)"]
      , Right ["[& &[i32]; 2]", "& &[i32]", "& &[i32]", "&[i32]", "bool", "&[i32; 2] (ArrayToSlice 2)", "&[i32; 3] (ArrayToSlice 3)"]
      ]

  test "a borrowed loop passes on the type expected of its break values" $
    map typesAndCoercionsInBody
      [ "fn f(a: &[i32; 2]) { let t = &loop { break a; }; }"
      , "fn f(a: &[i32; 2]) { let t: & &[i32] = &loop { break a; }; }"
      , "fn f(a: &[i32; 2], r: & &[i32]) { let t = [r, &loop { break a; }]; }"
      ] `shouldBe`
      [ Right ["& &[i32; 2]", "&[i32; 2]", "!", "&[i32; 2]"]
      , Right ["& &[i32]", "&[i32]", "!", "&[i32; 2] (ArrayToSlice 2)"]
      , Right ["[& &[i32]; 2]", "& &[i32]", "& &[i32]", "&[i32]", "!", "&[i32; 2] (ArrayToSlice 2)"]
      ]

  test "a borrowed loop passes on the type expected of its break values also when that holds a function" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, g: fn(), a: &[i32; 2], s: &[i32]) { let t: &(fn(), &[i32]) = &loop { if c { break (g, a); } break (g, s); }; }"
      , "fn f(c: bool, g: fn(), a: &[i32; 2], s: &[i32]) { let t = [&(g, s), &loop { if c { break (g, a); } break (g, s); }]; }"
      ] `shouldBe` replicate 2 accepted

  test "a borrowed loop passes on the type of an earlier element to a call of turns, a - or a !, also behind two borrows" $
    map signaturesAndBodiesOutcome
      [ "fn f(x: &angle64) { let t = [x, &loop { break turns(1, 4); }]; }"
      , "fn f(c: bool, x: &angle64) { let t = [x, &loop { if c { break *x; } break turns(1, 4); }]; }"
      , "fn f(c: bool, x: &angle64) { let t = [x, &loop { if c { break turns(1, 4); } break *x; }]; }"
      , "fn f(x: & &angle64) { let t = [x, & &loop { break turns(1, 4); }]; }"
      , "fn f(i: usize, r: &i32) { let v = []; let t = [r, &loop { break -{ v[i] }; }]; }"
      , "fn f(i: usize, r: &bool) { let v = []; let t = [r, &loop { break !{ v[i] }; }]; }"
      , "fn f(i: usize, r: & &i32) { let v = []; let t = [r, & &loop { break -{ v[i] }; }]; }"
      ] `shouldBe` replicate 7 accepted

  test "a borrow of a borrow passes on the type expected of the value behind both" $
    map typesAndCoercionsInBody
      [ "fn f(a: &[i32; 2]) { let t = & &(a, 1); }"
      , "fn f(a: &[i32; 2]) { let t: & &(&[i32], u8) = & &(a, 1); }"
      , "fn f(a: &[i32; 2], r: & &(&[i32], u8)) { let t = [r, & &(a, 1)]; }"
      ] `shouldBe`
      [ Right ["& &(&[i32; 2], i32)", "&(&[i32; 2], i32)", "(&[i32; 2], i32)", "&[i32; 2]", "i32"]
      , Right ["& &(&[i32], u8)", "&(&[i32], u8)", "(&[i32], u8)", "&[i32; 2] (ArrayToSlice 2)", "u8"]
      , Right ["[& &(&[i32], u8); 2]", "& &(&[i32], u8)", "& &(&[i32], u8)", "&(&[i32], u8)", "(&[i32], u8)", "&[i32; 2] (ArrayToSlice 2)", "u8"]
      ]

  test "a literal in a block, an if or a loop under a - or a ! takes the type expected of the operation, or that of an earlier element" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool) { let t = !{ 1 }; let u = -if c { 2 } else { 3 }; let v = -loop { break 4; }; }"
      , "fn f(c: bool) { let t: u8 = !{ 1 }; let u: i8 = -if c { 2 } else { 3 }; let v: i64 = -loop { break 4; }; }"
      , "fn f(c: bool, x: i8) { let t = [x, !{ 1 }, -if c { 2 } else { 3 }, -loop { break 4; }]; }"
      ] `shouldBe`
      [ Right ["i32", "i32", "i32", "i32", "i32", "bool", "i32", "i32", "i32", "i32", "!", "i32"]
      , Right ["u8", "u8", "u8", "i8", "i8", "bool", "i8", "i8", "i64", "i64", "!", "i64"]
      , Right ["[i8; 4]", "i8", "i8", "i8", "i8", "i8", "i8", "bool", "i8", "i8", "i8", "i8", "!", "i8"]
      ]

  test "a literal operand of an operation takes the type expected of the operation, or that of an earlier element, but not that of a comparison or a shift amount" $
    map typesAndCoercionsInBody
      [ "fn f() { let t = 1 + 2; let u = 1 < 2; let v = 1 << 2; }"
      , "fn f() { let t: u8 = 1 + 2; let u: bool = 1 < 2; let v: u8 = 1 << 2; }"
      , "fn f() { let t = [1u8, 1 + 2]; let u = [true, 1 < 2]; let v = [1u8, 1 << 2]; }"
      ] `shouldBe`
      [ Right ["i32", "i32", "i32", "i32", "bool", "i32", "i32", "i32", "i32"]
      , Right ["u8", "u8", "u8", "i32", "bool", "i32", "u8", "u8", "i32"]
      , Right ["[u8; 2]", "u8", "u8", "u8", "u8", "[bool; 2]", "bool", "i32", "bool", "i32", "[u8; 2]", "u8", "u8", "u8", "i32"]
      ]

  test "a cast, a range, a while and a for keep their own types in every situation" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, x: i32) { let t = x as u8; let u = x..2; let v = while c { }; let w = for i in 0..x { }; }"
      , "fn f(c: bool, x: i32) { let t: u8 = x as u8; let mut u = 0..1; u = x..2; let v: () = while c { }; let w: () = for i in 0..x { }; }"
      , "fn f(c: bool, x: i32) { let t = [1, x as u8]; let u = [0..1, x..2]; let v = [(), while c { }, for i in 0..x { }]; }"
      ] `shouldBe`
      [ Right ["i32", "u8", "i32", "Range<a..b, i32>", "i32", "()", "bool", "()", "i32", "Range<a..b, i32>", "i32"]
      , Right ["i32", "u8", "i32", "Range<a..b, i32>", "i32", "Range<a..b, i32>", "i32", "Range<a..b, i32>", "i32", "()", "bool", "()", "i32", "Range<a..b, i32>", "i32"]
      , Right ["[u8; 2]", "u8", "i32", "u8", "[Range<a..b, i32>; 2]", "i32", "Range<a..b, i32>", "i32", "i32", "Range<a..b, i32>", "i32", "[(); 3]", "()", "()", "bool", "()", "i32", "Range<a..b, i32>", "i32"]
      ]

  test "a part of a tuple parameter keeps its own type, and is coerced where another one is expected of it" $
    map typesAndCoercionsInBody
      [ "fn f(p: (&[i32; 2], i32)) { let t = p.0; }"
      , "fn f(p: (&[i32; 2], i32)) { let t: &[i32] = p.0; }"
      , "fn f(p: (&[i32; 2], i32), s: &[i32]) { let t = [s, p.0]; }"
      ] `shouldBe`
      [ Right ["(&[i32; 2], i32)", "&[i32; 2]"]
      , Right ["(&[i32; 2], i32)", "&[i32; 2] (ArrayToSlice 2)"]
      , Right ["[&[i32]; 2]", "&[i32]", "(&[i32; 2], i32)", "&[i32; 2] (ArrayToSlice 2)"]
      ]

  test "a mutable reference in a repetition is reborrowed only where a type is expected of it" $
    map typesAndCoercionsInBody
      [ "fn f(m: &mut i32) { let t = [m; 1]; }"
      , "fn f(m: &mut i32) { let t: [&mut i32; 1] = [m; 1]; }"
      , "fn f(m: &mut i32, n: &mut i32) { let t = [([m; 1], 1), ([n; 1], 1)]; }"
      ] `shouldBe`
      [ Right ["[&mut i32; 1]", "&mut i32", "usize"]
      , Right ["usize", "[&mut i32; 1]", "&mut i32 (Reborrow)", "usize"]
      , Right ["[([&mut i32; 1], i32); 2]", "([&mut i32; 1], i32)", "[&mut i32; 1]", "&mut i32", "usize", "i32", "([&mut i32; 1], i32)", "[&mut i32; 1]", "&mut i32 (Reborrow)", "usize", "i32"]
      ]

  test "a mutable reference in a borrowed if is reborrowed only where a type is expected of it" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, m: &mut i32, n: &mut i32) { let t = &if c { m } else { n }; }"
      , "fn f(c: bool, m: &mut i32, n: &mut i32) { let t: & &mut i32 = &if c { m } else { n }; }"
      , "fn f(c: bool, m: &mut i32, n: &mut i32, r: & &mut i32) { let t = [r, &if c { m } else { n }]; }"
      ] `shouldBe`
      [ Right ["& &mut i32", "&mut i32", "bool", "&mut i32", "&mut i32"]
      , Right ["& &mut i32", "&mut i32", "bool", "&mut i32 (Reborrow)", "&mut i32 (Reborrow)"]
      , Right ["[& &mut i32; 2]", "& &mut i32", "& &mut i32", "&mut i32", "bool", "&mut i32 (Reborrow)", "&mut i32 (Reborrow)"]
      ]

  -- Checking the tuples in turn would fix the open type of `k` to the type of `h`.
  test "the elements of a borrowed array are joined when the type expected of the borrow has an open part" $
    signaturesAndBodiesOutcome "classical fn h(x: i32) -> i32 { x } fn g(x: i32) -> i32 { x } fn f() { for k in [] { let mut t = &[(k, 1), (k, 2)]; t = &[(h, 1), (g, 2)]; } }"
      `shouldBe` accepted

  test "an unreachable block, if or loop keeps the path diverged" $
    map signaturesAndBodiesOutcome
      [ "fn f() -> i32 { return 1; let x = { 2 }; }"
      , "fn f() -> i32 { return 1; let x: i32 = { 2 }; }"
      , "fn f(r: &i32) -> i32 { return 1; let x = [r, { r }]; }"
      , "fn f(c: bool) -> i32 { return 1; let x = if c { 2 } else { 3 }; }"
      , "fn f(c: bool) -> i32 { return 1; let x: i32 = if c { 2 } else { 3 }; }"
      , "fn f(c: bool, r: &i32) -> i32 { return 1; let x = [r, if c { r } else { r }]; }"
      , "fn f() -> i32 { return 1; let x = loop { break 2; }; }"
      , "fn f() -> i32 { return 1; let x: i32 = loop { break 2; }; }"
      , "fn f() -> i32 { return 1; let x = [2, loop { break 3; }]; }"
      ] `shouldBe` replicate 9 accepted

  test "an unreachable empty block is unit, so it does not fit another type" $
    ( bimap show (localBindingTypes "x") (signaturesAndBodiesTables "fn f() { return; let x = { }; }")
    , signaturesAndBodiesOutcome "fn f() { return; let x: i32 = { }; }"
    , signaturesAndBodiesOutcome "fn f(r: &i32) { return; let x = [r, { }]; }"
    ) `shouldBe`
      ( Right [unit]
      , rejectedWith (TypeMismatch i32 unit (spanAt 1 31))
      , rejectedWith (TypeMismatch (ref i32) unit (spanAt 1 37))
      )

  test "an if whose condition diverges makes the path diverge" $
    map signaturesAndBodiesOutcome
      [ "fn f() -> i32 { let x = if return 1 { 2 } else { 3 }; }"
      , "fn f() -> i32 { let x: i32 = if return 1 { 2 } else { 3 }; }"
      , "fn f(r: &i32) -> i32 { let x = [r, if return 1 { r } else { r }]; }"
      ] `shouldBe` replicate 3 accepted

  test "an if of which a type is expected makes the path diverge only when every branch diverges" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) -> i32 { let x: i32 = if c { return 1 } else if c { return 2 } else { return 3 }; }"
      , "fn f(c: bool) -> i32 { let x: i32 = if c { return 1 } else if c { return 2 } else { 3 }; }"
      , "fn f(c: bool) -> i32 { let x: i32 = if c { return 1 } else { 2 }; }"
      , "fn f(c: bool) -> i32 { let x: i32 = if c { 2 } else { return 1 }; }"
      , "fn f(c: bool) -> i32 { let x: () = if c { return 1; }; }"
      ] `shouldBe` (accepted :: replicate 4 (rejectedWith (TypeMismatch i32 unit (spanAt 1 22))))

  test "an if that joins an earlier value makes the path diverge only when every branch diverges" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, r: &i32) -> i32 { let x = [r, if c { return 1 } else { return 2 }]; }"
      , "fn f(c: bool, r: &i32) -> i32 { let x = [r, if c { return 1 } else { r }]; }"
      , "fn f(c: bool, r: &i32) -> i32 { let x = [r, if c { r } else { return 1 }]; }"
      ] `shouldBe` (accepted :: replicate 2 (rejectedWith (TypeMismatch i32 unit (spanAt 1 31))))

  test "a part of a value that does not fit the type expected of it is a mismatch at that part" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let t: (i32, i32) = (1, 2i64); }"
      , "fn f() { let t: [i32; 2] = [1, 2i64]; }"
      , "fn f() { let t: [i32; 2] = [2i64; 2]; }"
      , "fn f() { let t: i32 = { 2i64 }; }"
      , "fn f(c: bool) { let t: i32 = if c { 2i64 } else { 1 }; }"
      , "fn f(c: bool) { let t: i32 = if c { 1 } else if c { 2i64 } else { 3 }; }"
      , "fn f(c: bool) { let t: i32 = loop { if c { break 1; } break 2i64; }; }"
      , "fn f() { let t: &i32 = &{ 2i64 }; }"
      , "fn f() { let t: &(i32, i32) = &(1, 2i64); }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 i64 (spanAt 1 34))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 32))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 29))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 25))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 37))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 53))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 61))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 27))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 36))
      ]

  test "an if without an else is a mismatch where another type than unit is expected of it, or is that of an earlier value" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { let t: i32 = if c { }; }"
      , "fn f(c: bool) { let t = [1, if c { }]; }"
      , "fn f(c: bool, r: &i32) { let t = [r, if c { }]; }"
      , "fn f(c: bool) { let t: i32 = if c { return; } else if c { }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 unit (spanAt 1 30))
      , rejectedWith (TypeMismatch i32 unit (spanAt 1 29))
      , rejectedWith (TypeMismatch (ref i32) unit (spanAt 1 38))
      , rejectedWith (TypeMismatch i32 unit (spanAt 1 52))
      ]

  test "a branch without a final expression is a mismatch at its block where another type than unit is expected of the if" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { let t: i32 = if c { } else { 1 }; }"
      , "fn f(c: bool) { let t: i32 = if c { 1 } else { }; }"
      , "fn f(c: bool) { let t: i32 = if c { 1 } else if c { } else { 2 }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 unit (spanAt 1 35))
      , rejectedWith (TypeMismatch i32 unit (spanAt 1 46))
      , rejectedWith (TypeMismatch i32 unit (spanAt 1 51))
      ]

  test "the elements of an array take the expected element type also when the expected array has another length" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let t: [i32; 2] = [true]; }"
      , "fn f(a: &[i32; 2]) { let t: [&[i32]; 2] = [a]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 bool (spanAt 1 29))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 2) (array (ref (slice i32)) 1) (spanAt 1 43))
      ]

  test "an array of another length than the expected one is a mismatch before an earlier operation whose operand type its elements decide" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: [bool; 2] = [k; 1]; }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: ([bool; 2], i32) = ([k; 1], 1); }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let mut t = [true; 2]; t = [k; 1]; }"
      , "fn f(a: [i32; 1]) -> [bool; 2] { let k = return [true; 2]; let x = a[k]; [k; 1] }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: [(bool, bool); 2] = [(true, k); 1]; }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: [[bool; 1]; 2] = [[k]; 1]; }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: [[bool; 1]; 2] = [[k; 1]; 1]; }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: [bool; 2] = [{ k }; 1]; }"
      , "fn f(a: [i32; 1], c: bool) { let k = return; let x = a[k]; let t: [bool; 2] = [if c { true } else { k }; 1]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (array bool 2) (array bool 1) (spanAt 1 70))
      , rejectedWith (TypeMismatch (array bool 2) (array bool 1) (spanAt 1 78))
      , rejectedWith (TypeMismatch (array bool 2) (array bool 1) (spanAt 1 78))
      , rejectedWith (TypeMismatch (array bool 2) (array bool 1) (spanAt 1 74))
      , rejectedWith (TypeMismatch (array (tuple [bool, bool]) 2) (array (tuple [bool, bool]) 1) (spanAt 1 78))
      , rejectedWith (TypeMismatch (array (array bool 1) 2) (array (array bool 1) 1) (spanAt 1 75))
      , rejectedWith (TypeMismatch (array (array bool 1) 2) (array (array bool 1) 1) (spanAt 1 75))
      , rejectedWith (TypeMismatch (array bool 2) (array bool 1) (spanAt 1 70))
      , rejectedWith (TypeMismatch (array bool 2) (array bool 1) (spanAt 1 79))
      ]

  test "an empty else block is a mismatch before an earlier operation whose operand type the first branch decides" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: [i32; 1], c: bool) { let k = return; let x = a[k]; let t: bool = if c { { k } } else { }; }"
      , "fn f(a: [i32; 1], c: bool) { let k = return; let x = a[k]; let t: [bool; 1] = if c { [k; 1] } else { }; }"
      , "fn f(a: [i32; 1], c: bool) { let k = return; let x = a[k]; let t: (bool, bool) = if c { (true, k) } else { }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch bool unit (spanAt 1 94))
      , rejectedWith (TypeMismatch (array bool 1) unit (spanAt 1 100))
      , rejectedWith (TypeMismatch (tuple [bool, bool]) unit (spanAt 1 106))
      ]

  test "a borrow or a loop of another type than the expected one is a mismatch before an earlier operation whose operand type its value or body decides" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: &mut bool = &{ k }; }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: & &mut bool = & &{ k }; }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: &mut [bool; 1] = &[k; 1]; }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: &[bool; 2] = &[k; 1]; }"
      , "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: &i32 = &loop { k }; }"
      , "fn f(a: [i32; 1], c: bool, m: &mut i32, s: &i32) { let k = return; let x = a[k]; let t: &mut i32 = loop { if c { break m; } if c { break s; } k }; }"
      , "fn f(a: [i32; 1], c: bool) { let k = return; let x = a[k]; let mut t = []; t = loop { if c { break [true]; } k }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (refMut bool) (ref bool) (spanAt 1 70))
      , rejectedWith (TypeMismatch (ref (refMut bool)) (ref (ref bool)) (spanAt 1 72))
      , rejectedWith (TypeMismatch (refMut (array bool 1)) (ref (array bool 1)) (spanAt 1 75))
      , rejectedWith (TypeMismatch (ref (array bool 2)) (ref (array bool 1)) (spanAt 1 71))
      , rejectedWith (TypeMismatch (ref i32) (ref never) (spanAt 1 65))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 100))
      , rejectedWith (TypeMismatch (array unknown 0) (array bool 1) (spanAt 1 100))
      ]

  test "an earlier operation is a mismatch where the value that decides its operand type fits" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: [i32; 1]) { let k = return; let x = a[k]; let t: [bool; 2] = [k; 2]; }"
      , "fn f(a: [i32; 1], c: bool) { let k = return; let x = a[k]; let t: bool = if c { { k } } else { c }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch usize bool (spanAt 1 47))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 56))
      ]

  test "an earlier operation whose operand type a join decides is completed before the joined value is compared or coerced" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: [i32; 1], c: bool) { let k = return; let x = a[k]; let mut t = [k; 2]; t = [if c { true } else { k }; 1]; }"
      , "fn f(a: [i32; 1]) { let k = return; let l = return; let x = a[k]; let t: [(bool, i32); 1] = [(true, 1), (k, l)]; }"
      , "fn f(a: [&[usize]; 1], c: bool) { let k = return; let mut x = a[k]; x = if c { &[k] } else { &[1usize] }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch usize bool (spanAt 1 56))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 63))
      , accepted
      ]

  test "a bare break is a mismatch in a loop that joins an earlier value of another type than unit" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let t = [1, loop { break; }]; }"
      , "fn f(r: &i32) { let t = [r, loop { break; }]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 unit (spanAt 1 29))
      , rejectedWith (TypeMismatch (ref i32) unit (spanAt 1 36))
      ]

  test "the body of a loop that joins an earlier value must be unit" $
    signaturesAndBodiesOutcome "fn f(c: bool) { let t = [1, loop { if c { break 2; } 3 }]; }"
      `shouldBe` rejectedWith (TypeMismatch unit i32 (spanAt 1 54))

  test "a later element that does not fit is a mismatch at the part that does not fit, and at a repetition as a whole, whether or not the first one holds a reference" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let t = [1i32, { 2i64 }]; }"
      , "fn f(r: &i32) { let t = [r, { 2i64 }]; }"
      , "fn f(c: bool) { let t = [1i32, if c { 2i64 } else { 3i64 }]; }"
      , "fn f(r: &i32, c: bool) { let t = [r, if c { r } else { 3i64 }]; }"
      , "fn f() { let t = [(1i32, 1), (2i64, 1)]; }"
      , "fn f(r: &i32) { let t = [(r, 1i32), (r, 2i64)]; }"
      , "fn f() { let t = [[1i32, 2], [3i64, 4]]; }"
      , "fn f(r: &i32) { let t = [[r, r], [3i64, 4]]; }"
      , "fn f() { let t = [[1i32; 2], [3i64; 2]]; }"
      , "fn f(r: &i32) { let t = [([r; 2], 1), ([3i64; 2], 1)]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 i64 (spanAt 1 27))
      , rejectedWith (TypeMismatch (ref i32) i64 (spanAt 1 31))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 39))
      , rejectedWith (TypeMismatch (ref i32) i64 (spanAt 1 56))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 31))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 41))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 31))
      , rejectedWith (TypeMismatch (ref i32) i64 (spanAt 1 35))
      , rejectedWith (TypeMismatch (array i32 2) (array i64 2) (spanAt 1 30))
      , rejectedWith (TypeMismatch (ref i32) i64 (spanAt 1 41))
      ]

  test "a break value of a loop that joins an earlier value is a mismatch at the value, whether or not that holds a reference" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let t = [1i32, loop { break 3i64; }]; }"
      , "fn f(r: &i32) { let t = [r, loop { break 3i64; }]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 i64 (spanAt 1 38))
      , rejectedWith (TypeMismatch (ref i32) i64 (spanAt 1 42))
      ]

  test "a later break that changes the type of a loop is a mismatch at the loop where a type is expected of it, or at the borrow of the loop" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut i32, s: &i32) { let t: &mut i32 = loop { if c { break m; } break s; }; }"
      , "fn f(c: bool, m: &mut i32, s: &i32) { let t: &mut i32 = loop { if c { break m; } if c { break s; } break m; }; }"
      , "fn f(c: bool, m: &mut i32, s: &i32) { let t: &mut i32 = loop { break loop { if c { break m; } break s; }; }; }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { let t: &[i32; 2] = loop { if c { break a; } break s; }; }"
      , "fn f(c: bool, r: &i32, p: & &i32) { let t: & &i32 = loop { if c { break p; } break r; }; }"
      , "fn f(c: bool, m: &mut i32, s: &i32) { let mut t = m; t = loop { if c { break m; } break s; }; }"
      , "fn g(m: &mut i32) { } fn f(c: bool, m: &mut i32, s: &i32) { g(loop { if c { break m; } break s; }); }"
      , "fn f(c: bool, m: &mut i32, s: &i32) { let t: & &mut i32 = &loop { if c { break m; } break s; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 57))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 57))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 70))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 61))
      , rejectedWith (TypeMismatch (ref (ref i32)) (ref i32) (spanAt 1 53))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 58))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 63))
      , rejectedWith (TypeMismatch (ref (refMut i32)) (ref (ref i32)) (spanAt 1 59))
      ]

  test "the first break value of a loop, and a later tuple, - or !, must fit the type expected of the loop, or that of an earlier element" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut i32, s: &i32) { let t: &mut i32 = loop { if c { break s; } break m; }; }"
      , "fn f(c: bool, m: &mut i32, s: &i32) { let t: (&mut i32, i32) = loop { if c { break (m, 1); } break (s, 1); }; }"
      , "fn f(c: bool, r: &i32) { let t: &i32 = loop { if c { break r; } break -{ 1i64 }; }; }"
      , "fn f(i: usize, r: &bool) { let v = []; let t = [r, loop { break !{ v[i] }; }]; }"
      , "fn f(i: usize) { let v = []; let t: &i32 = loop { break -{ v[i] }; }; }"
      , "fn f(i: usize, r: &i32) { let v = []; let t = [r, loop { break -{ v[i] }; }]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 77))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 101))
      , rejectedWith (TypeMismatch (ref i32) i64 (spanAt 1 74))
      , rejectedWith (TypeMismatch (ref bool) bool (spanAt 1 65))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 57))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 64))
      ]

  test "a later break value is checked as a part of the type expected of the loop when it is a block or an if" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut i32, s: &i32) { let t: &mut i32 = loop { if c { break m; } break { s }; }; }"
      , "fn f(c: bool, m: &mut i32, s: &i32) { let t: &mut i32 = loop { if c { break m; } break if c { s } else { m }; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 90))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 95))
      ]

  test "a break value is compared with the type that the breaks before it share, also where another one is expected of the loop" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut i32, s: &i32) { let t: &mut i32 = loop { if c { break m; } if c { break s; } break 1; }; }"
      , "fn f(c: bool, m: &mut i32, s: &i32) { let t: &mut i32 = loop { if c { break m; } if c { break s; } break true; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 106))
      , rejectedWith (TypeMismatch (ref i32) bool (spanAt 1 106))
      ]

  test "a break value with a component of type ! does not fit the type of an earlier value" $
    signaturesAndBodiesOutcome "fn f(r: &i32) { let x = return; let p = (r, x); let q = [&x, &return]; let t = [(r, 1), loop { break p; }]; }"
      `shouldBe` rejectedWith (TypeMismatch (tuple [ref i32, i32]) (tuple [ref i32, never]) (spanAt 1 102))

  test "a borrowed loop that never finishes is a reference to !, which does not fit the type expected of the borrow" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let t: &i32 = &loop { }; }"
      , "fn f() { let t: & &i32 = & &loop { }; }"
      , "fn f() { let t: &mut i32 = &mut loop { }; }"
      , "fn f() { let t: &i32 = &loop { return; }; }"
      , "fn f() { let t: (&i32, i32) = (&loop { }, 1); }"
      , "fn g(x: &i32) { } fn f() { g(&loop { }); }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref i32) (ref never) (spanAt 1 24))
      , rejectedWith (TypeMismatch (ref (ref i32)) (ref (ref never)) (spanAt 1 26))
      , rejectedWith (TypeMismatch (refMut i32) (refMut never) (spanAt 1 28))
      , rejectedWith (TypeMismatch (ref i32) (ref never) (spanAt 1 24))
      , rejectedWith (TypeMismatch (ref i32) (ref never) (spanAt 1 32))
      , rejectedWith (TypeMismatch (ref i32) (ref never) (spanAt 1 30))
      ]

  test "a borrowed block or ! that never finishes and gives no value is a reference to !, which does not fit the type expected of the borrow" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let t: &i32 = &{ return; }; }"
      , "fn f() { let t: &() = &{ return; }; }"
      , "fn f() { let t: &mut i32 = &mut { return; }; }"
      , "fn f() { let t: & &i32 = & &{ return; }; }"
      , "fn f() { let t: & &i32 = &{ &{ return; } }; }"
      , "fn f() { let t: &bool = &!{ return; }; }"
      , "fn f() { let t: &bool = &!return; }"
      , "fn f() { let t: (&i32, i32) = (&{ return; }, 1); }"
      , "fn f(c: bool) { let t: &i32 = if c { &1 } else { &{ return; } }; }"
      , "fn f(r: &i32) { let mut t = r; t = &{ return; }; }"
      , "fn g(x: &i32) { } fn f() { g(&{ return; }); }"
      , "fn f(r: &i32) { let t = [r, &{ return; }]; }"
      , "fn f(c: bool, r: &i32) { let t = loop { if c { break r; } break &{ return; }; }; }"
      , "fn f() { let t: &i32 = -&{ return; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref i32) (ref never) (spanAt 1 24))
      , rejectedWith (TypeMismatch (ref unit) (ref never) (spanAt 1 23))
      , rejectedWith (TypeMismatch (refMut i32) (refMut never) (spanAt 1 28))
      , rejectedWith (TypeMismatch (ref (ref i32)) (ref (ref never)) (spanAt 1 26))
      , rejectedWith (TypeMismatch (ref i32) (ref never) (spanAt 1 29))
      , rejectedWith (TypeMismatch (ref bool) (ref never) (spanAt 1 25))
      , rejectedWith (TypeMismatch (ref bool) (ref never) (spanAt 1 25))
      , rejectedWith (TypeMismatch (ref i32) (ref never) (spanAt 1 32))
      , rejectedWith (TypeMismatch (ref i32) (ref never) (spanAt 1 50))
      , rejectedWith (TypeMismatch (ref i32) (ref never) (spanAt 1 36))
      , rejectedWith (TypeMismatch (ref i32) (ref never) (spanAt 1 30))
      , rejectedWith (TypeMismatch (ref i32) (ref never) (spanAt 1 29))
      , rejectedWith (TypeMismatch (ref i32) (ref never) (spanAt 1 65))
      , rejectedWith (InvalidUnaryOperand "-" (ref never) (spanAt 1 24))
      ]

  test "a ! that is coerced inside a borrowed value fits the type expected of the borrow" $
    map typesAndCoercionsInBody
      [ "fn f() { let t: &i32 = &{ loop { } }; }"
      , "fn f() { let t: &mut i32 = &mut { loop { } }; }"
      , "fn f() { let t: & &i32 = & &{ loop { } }; }"
      , "fn f() { let t: &bool = &!{ loop { } }; }"
      , "fn f(c: bool) { let t: &i32 = &if c { return; } else { return; }; }"
      , "fn f() { let t: &i32 = &loop { break { return; }; }; }"
      , "fn f() { let t: &(i32, i32) = &({ return; }, 1); }"
      , "fn f() { let t: &[i32; 2] = &[{ return; }, 1]; }"
      , "fn f() { let t: &[i32; 2] = &[{ return; }; 2]; }"
      , "fn g(x: &i32) { } fn f() { g(&{ loop { } }); }"
      , "fn f(r: &i32) { let t = [r, &{ loop { } }]; }"
      ] `shouldBe`
      [ Right ["&i32", "i32", "!"]
      , Right ["&mut i32", "i32", "!"]
      , Right ["& &i32", "&i32", "i32", "!"]
      , Right ["&bool", "bool", "bool", "!"]
      , Right ["&i32", "i32", "bool", "!", "()", "!", "()"]
      , Right ["&i32", "i32", "!", "!", "!", "()"]
      , Right ["&(i32, i32)", "(i32, i32)", "!", "!", "()", "i32"]
      , Right ["usize", "&[i32; 2]", "[i32; 2]", "!", "!", "()", "i32"]
      , Right ["usize", "&[i32; 2]", "[i32; 2]", "!", "!", "()", "usize"]
      , Right ["!", "()", "general fn(&i32) -> ()", "()", "&i32", "i32", "!"]
      , Right ["[&i32; 2]", "&i32", "&i32", "i32", "!"]
      ]

  test "a borrowed repetition of another length, and a borrowed - or ! of another type, do not fit the type expected of the borrow" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let t: &[i32; 3] = &[0; 2]; }"
      , "fn f() { let t: &mut [i32; 3] = &mut [0; 2]; }"
      , "fn f() { let t: & &[i32; 3] = & &[0; 2]; }"
      , "fn g(x: &[i32; 3]) { } fn f() { g(&[0; 2]); }"
      , "fn f(a: &[i32; 3]) { let t = [a, &[0; 2]]; }"
      , "const C: &[i32; 3] = &[0; 2];"
      , "fn f(x: i64) { let t: &i32 = &-x; }"
      , "fn f(x: i64) { let t: &mut i32 = &mut -x; }"
      , "fn f(x: i64) { let t: & &i32 = & &-x; }"
      , "fn f(x: i64) { let t: &i32 = &- -x; }"
      , "fn f(x: i32) { let t: &bool = &!x; }"
      , "fn f(c: bool, r: &i32, x: i64) { let t = loop { if c { break r; } break &-x; }; }"
      , "fn g(x: &i32) { } fn f(x: i64) { g(&-x); }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (array i32 3)) (ref (array i32 2)) (spanAt 1 29))
      , rejectedWith (TypeMismatch (refMut (array i32 3)) (refMut (array i32 2)) (spanAt 1 33))
      , rejectedWith (TypeMismatch (ref (ref (array i32 3))) (ref (ref (array i32 2))) (spanAt 1 31))
      , rejectedWith (TypeMismatch (ref (array i32 3)) (ref (array i32 2)) (spanAt 1 35))
      , rejectedWith (TypeMismatch (ref (array i32 3)) (ref (array i32 2)) (spanAt 1 34))
      , rejectedWith (TypeMismatch (ref (array i32 3)) (ref (array i32 2)) (spanAt 1 22))
      , rejectedWith (TypeMismatch (ref i32) (ref i64) (spanAt 1 30))
      , rejectedWith (TypeMismatch (refMut i32) (refMut i64) (spanAt 1 34))
      , rejectedWith (TypeMismatch (ref (ref i32)) (ref (ref i64)) (spanAt 1 32))
      , rejectedWith (TypeMismatch (ref i32) (ref i64) (spanAt 1 30))
      , rejectedWith (TypeMismatch (ref bool) (ref i32) (spanAt 1 31))
      , rejectedWith (TypeMismatch (ref i32) (ref i64) (spanAt 1 73))
      , rejectedWith (TypeMismatch (ref i32) (ref i64) (spanAt 1 36))
      ]

  test "a repetition or a - that is a part of a borrowed value must fit the type expected of that part" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let t: &(bool, [i32; 3]) = &(true, [0; 2]); }"
      , "fn f(x: i64) { let t: &(bool, i32) = &(true, -x); }"
      , "fn f(x: i64) { let t: &i32 = &{ -x }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (array i32 3) (array i32 2) (spanAt 1 45))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 46))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 33))
      ]

  test "a - or a ! of a borrowed - or ! is an error at the outer operator, whatever is expected of it" $
    map signaturesAndBodiesOutcome
      [ "fn f(b: bool) { let t: &i32 = -&!b; }"
      , "fn f(b: bool) { let t: &i32 = !&!b; }"
      , "fn f(x: i32) { let t: &bool = !&-x; }"
      ] `shouldBe`
      [ rejectedWith (InvalidUnaryOperand "-" bool (spanAt 1 31))
      , rejectedWith (TypeMismatch (ref i32) bool (spanAt 1 31))
      , rejectedWith (TypeMismatch (ref bool) i32 (spanAt 1 31))
      ]

  -- As in Rust, a later element does not have to fit the type of the first one: `&-x` is a `&i32`,
  -- to which the first element is then coerced.
  test "a borrowed - or ! in a later array element keeps its own type, which may change the type of the array" $
    map typesAndCoercionsInBody
      [ "fn f(a: & &i32, x: i32) { let z = [a, &-x]; let _: [&i32; 2] = z; }"
      , "fn f(a: & &bool, b: bool) { let z = [a, &!b]; }"
      , "fn f(a: & &i32) { let z = [a, &-1]; }"
      , "fn f(a: & & &i32, x: i32) { let z = [a, & &-x]; }"
      , "fn f(a: &mut &i32, x: i32) { let z = [a, &-x]; }"
      , "fn f(a: & &mut i32, x: i32) { let z = [a, &-x]; }"
      , "fn f(a: & &i32, x: i32) { let z = [a, &-x, &1]; }"
      , "fn f(a: & &i32, x: i32) { let z = [a, &-x, a]; }"
      ] `shouldBe`
      [ Right ["[&i32; 2]", "& &i32 (ReferenceToInnerReference)", "&i32", "i32", "i32", "usize", "[&i32; 2]"]
      , Right ["[&bool; 2]", "& &bool (ReferenceToInnerReference)", "&bool", "bool", "bool"]
      , Right ["[&i32; 2]", "& &i32 (ReferenceToInnerReference)", "&i32", "i32", "i32"]
      , Right ["[& &i32; 2]", "& & &i32 (ReferenceToInnerReference)", "& &i32", "&i32", "i32", "i32"]
      , Right ["[&i32; 2]", "&mut &i32 (Reborrow, ReferenceToInnerReference)", "&i32", "i32", "i32"]
      , Right ["[&i32; 2]", "& &mut i32 (ReferenceToInnerReference, MutableToSharedReference)", "&i32", "i32", "i32"]
      , Right ["[&i32; 3]", "& &i32 (ReferenceToInnerReference)", "&i32", "i32", "i32", "&i32", "i32"]
      , Right ["[&i32; 3]", "& &i32 (ReferenceToInnerReference)", "&i32", "i32", "i32", "& &i32 (ReferenceToInnerReference)"]
      ]

  test "a borrowed - that changes the type of an earlier element is a mismatch at the borrow in a part of a later element, or when it has another type" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: & &i32, x: i32) { let z = [(a, 1), (&-x, 1)]; }"
      , "fn f(a: & &i32, x: i32) { let z = [[a], [&-x]]; }"
      , "fn f(a: & &i32, x: i32) { let z = [a, { &-x }]; }"
      , "fn f(a: & &i32, x: i32, c: bool) { let z = [a, if c { &-x } else { &1 }]; }"
      , "fn f(a: & &i32, x: i32) { let z = [a, loop { break &-x; }]; }"
      , "fn f(a: & &i32, x: i64) { let z = [a, &-x]; }"
      , "fn f(a: & &i32, x: i32) { let z = [a, &mut -x]; }"
      , "fn f(a: &mut &i32) { let z = [a, &mut -1]; }"
      , "fn f(a: & &i32, x: i32) { let z = [a, &{ -x }]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (ref i32)) (ref i32) (spanAt 1 45))
      , rejectedWith (TypeMismatch (ref (ref i32)) (ref i32) (spanAt 1 42))
      , rejectedWith (TypeMismatch (ref (ref i32)) (ref i32) (spanAt 1 41))
      , rejectedWith (TypeMismatch (ref (ref i32)) (ref i32) (spanAt 1 55))
      , rejectedWith (TypeMismatch (ref (ref i32)) (ref i32) (spanAt 1 52))
      , rejectedWith (TypeMismatch (ref (ref i32)) (ref i64) (spanAt 1 39))
      , rejectedWith (TypeMismatch (ref (ref i32)) (refMut i32) (spanAt 1 39))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 31))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 42))
      ]

  test "the type expected of a borrow decides the type of a literal under a - or a ! that it borrows, or is a mismatch at the borrow" $
    map typesAndCoercionsInBody
      [ "fn f() { let k = 1; let t: &u8 = &!k; }"
      , "fn f() { let k = 1.5; let t: &f32 = &-k; }"
      , "fn f() { let k = 1; let t: &u8 = &mut !k; }"
      , "fn f() { let k = 1; let t: &bool = &!k; }"
      , "fn f() { let k = 1; let t: &f32 = &-k; }"
      ] `shouldBe`
      [ Right ["u8", "&u8", "u8", "u8"]
      , Right ["f32", "&f32", "f32", "f32"]
      , Right ["u8", "&mut u8 (MutableToSharedReference)", "u8", "u8"]
      , Left (show (TypeMismatch (ref bool) (ref i32) (spanAt 1 36)))
      , Left (show (TypeMismatch (ref f32) (ref i32) (spanAt 1 35)))
      ]

  test "a borrowed repetition, - or ! of a type that Rust does not have is also a mismatch at the borrow" $
    map signaturesAndBodiesOutcome
      [ "fn f(z: bit) { let t: &bool = &!z; }"
      , "fn f(z: bit, r: &bool) { let t = [r, &!z]; }"
      , "fn f(x: angle64) { let t: &angle32 = &-x; }"
      , "fn f() { let t: &angle64 = &-turns(1, 4); }"
      , "classical fn h(n: i32) -> i32 { n } fn f() { let t: &[fn(n: i32) -> i32; 3] = &[h; 2]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref bool) (ref bit) (spanAt 1 31))
      , rejectedWith (TypeMismatch (ref bool) (ref bit) (spanAt 1 38))
      , rejectedWith (TypeMismatch (ref angle32) (ref angle64) (spanAt 1 38))
      , rejectedWith (TypeMismatch (ref angle64) (ref angle32) (spanAt 1 28))
      , rejectedWith (TypeMismatch (ref (array (fnType EffectGeneral [i32] i32) 3)) (ref (array (fnType EffectGeneral [i32] i32) 2)) (spanAt 1 79))
      ]

  test "a condition expects nothing of the value of a block that is borrowed under a !" $
    map signaturesAndBodiesOutcome
      [ "fn f(b: &bool) { if !&{ b } { } }"
      , "fn f(b: &bool) { while !&{ b } { } }"
      , "fn f(b: bool) { if !&{ b } { } }"
      ] `shouldBe`
      [ rejectedWith (InvalidUnaryOperand "!" (ref (ref bool)) (spanAt 1 21))
      , rejectedWith (InvalidUnaryOperand "!" (ref (ref bool)) (spanAt 1 24))
      , accepted
      ]

  test "a borrowed block that never finishes has the type expected of it only when it ends in a value" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let t: &i32 = &{ return; 1 }; }"
      , "fn f() { let t: &(i32, bool) = &{ return; (1, true) }; }"
      , "fn f(c: bool) { let t: &i32 = &{ if c { return; } else { return; } }; }"
      , "fn f(c: bool) { let t: &i32 = &{ if c { return; } else { return; }; }; }"
      , "fn f() { let t: &i32 = &{ return; true }; }"
      , "fn f() { let t: &i32 = &{ let u: bool = 1; return; }; }"
      ] `shouldBe`
      [ accepted
      , accepted
      , accepted
      , rejectedWith (TypeMismatch (ref i32) (ref never) (spanAt 1 31))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 35))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 41))
      ]

  test "a loop that never finishes fits the type expected of it, and a borrowed one with a break whose value never finishes has the expected type" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let t: i32 = loop { }; }"
      , "fn f() { let t: &(i32, i32) = &(1, loop { }); }"
      , "fn f() { let t: &i32 = &loop { break return; }; }"
      , "fn f() { let t: &i32 = &loop { break loop { }; }; }"
      , "fn f() { let t: &i32 = &{ loop { break return; } }; }"
      , "fn f(x: i32) { let t = [&x, &loop { break return; }]; }"
      ] `shouldBe` replicate 6 accepted

  test "a slice that a break takes by value is a mismatch where a known type is expected of the loop or is that of an earlier element, and an unsized value elsewhere" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: [i32; 5]) { let t: &[i32] = loop { break a[1..3]; }; }"
      , "fn f(a: [i32; 5]) { let t: i32 = loop { break a[1..3]; }; }"
      , "fn f(a: [i32; 5], s: &[i32]) { let t = [s, loop { break a[1..3]; }]; }"
      , "fn f(a: [i32; 5], s: &[i32]) { let t = [(s, 1), loop { break a[1..3]; }]; }"
      , "fn f(a: [i32; 5]) { let t = loop { break a[1..3]; }; }"
      , "fn f(a: [i32; 5]) { let t = [1, loop { break a[1..3]; }]; }"
      , "fn f(a: [i32; 5]) { for k in [] { let t = [(k, 1), loop { break a[1..3]; }]; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (slice i32)) (slice i32) (spanAt 1 50))
      , rejectedWith (TypeMismatch i32 (slice i32) (spanAt 1 47))
      , rejectedWith (TypeMismatch (ref (slice i32)) (slice i32) (spanAt 1 57))
      , rejectedWith (TypeMismatch (tuple [ref (slice i32), i32]) (slice i32) (spanAt 1 62))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 42))
      , rejectedWith (TypeMismatch i32 (slice i32) (spanAt 1 46))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 65))
      ]

-- An expected type of which a later value, a branch, a `break` value or the operand of a borrow
-- cannot use every part. The programs of this group are accepted or rejected as in Rust.
partlyKnownExpectedTypeTests : List TestResult
partlyKnownExpectedTypeTests = Test.do
  -- Every element must fit the annotation, so no function is left to join.
  test "an annotated type with a function is expected whole of every element" $
    typesAndCoercionsInBody "fn f(h: fn(), s: &[i32]) { let t: [(fn(), &[i32]); 2] = [(h, s), (h, &[1])]; }"
      `shouldBe` Right ["usize", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]

  -- A join does not change what a reference refers to, so no function is left to join here either.
  test "the type of an earlier value with a function behind a reference is expected whole of a later value" $
    map typesAndCoercionsInBody
      [ "fn f(h: fn(), s: &[i32]) { let t = [&(h, s), &(h, &[1])]; }"
      , "fn f(h: fn(), s: &[i32]) { let t = [(&h, s), (&h, &[1])]; }"
      ] `shouldBe`
      [ Right ["[&(general fn() -> (), &[i32]); 2]", "&(general fn() -> (), &[i32])", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "&(general fn() -> (), &[i32])", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[(&general fn() -> (), &[i32]); 2]", "(&general fn() -> (), &[i32])", "&general fn() -> ()", "general fn() -> ()", "&[i32]", "(&general fn() -> (), &[i32])", "&general fn() -> ()", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      ]

  test "a later value decides the type of a component whose earlier value never finishes" $
    map typesAndCoercionsInBody
      [ "fn f(s: &[i32]) { let t = [(s, loop {}), (s, 1)]; }"
      , "fn f(c: bool, s: &[i32]) { let t = loop { if c { break (s, loop {}); } break (s, 1); }; }"
      , "fn f(s: &[i32]) { let t = [&(s, loop {}), &(s, 1)]; }"
      , "fn f(s: &[i32]) { let t = (s, loop {}); let u: (&[i32], i32) = t; }"
      ] `shouldBe`
      [ Right ["[(&[i32], i32); 2]", "(&[i32], i32)", "&[i32]", "!", "(&[i32], i32)", "&[i32]", "i32"]
      , Right ["(&[i32], i32)", "()", "()", "bool", "!", "(&[i32], i32)", "&[i32]", "!", "!", "(&[i32], i32)", "&[i32]", "i32"]
      , Right ["[&(&[i32], i32); 2]", "&(&[i32], i32)", "(&[i32], i32)", "&[i32]", "!", "&(&[i32], i32)", "(&[i32], i32)", "&[i32]", "i32"]
      , Right ["(&[i32], i32)", "&[i32]", "!", "(&[i32], i32)"]
      ]

  -- `[&p.1, &return]` makes the second component of `p` a `!`.
  test "a component of an earlier value whose type has become ! is expected to be a ! in a later value too" $
    map signaturesAndBodiesOutcome
      [ "fn f(s: &[i32]) { let p = (s, return); let r = [&p.1, &return]; let t = [p, (s, 1)]; }"
      , "fn f(c: bool, s: &[i32]) { let p = (s, return); let r = [&p.1, &return]; let t = loop { if c { break p; } break (s, 1); }; }"
      , "fn f(s: &[i32]) { let p = (s, return); let r = [&p.1, &return]; let t = [&p, &(s, 1)]; }"
      , "fn f(s: &[i32]) { let p = (s, return); let r = [&p.1, &return]; let t = [p, (&[1], return)]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch never i32 (spanAt 1 81))
      , rejectedWith (TypeMismatch never i32 (spanAt 1 117))
      , rejectedWith (TypeMismatch never i32 (spanAt 1 83))
      , accepted
      ]

  test "the elements of an expected array reach a repetition and a loop in a borrowed block" $
    map typesAndCoercionsInBody
      [ "fn f() { let t: &[&[i32]; 2] = &{ [&[1]; 2] }; }"
      , "fn f() { let t: &[&[i32]; 2] = &{ loop { break [&[1, 2], &[1]]; } }; }"
      ] `shouldBe`
      [ Right ["usize", "&[&[i32]; 2]", "[&[i32]; 2]", "[&[i32]; 2]", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "usize"]
      , Right ["usize", "&[&[i32]; 2]", "[&[i32]; 2]", "[&[i32]; 2]", "!", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      ]

  test "the elements of an expected array are checked one by one, whatever the first one is" $
    map typesAndCoercionsInBody
      [ "fn f(h: fn()) { let t: [(fn(), &[i32]); 2] = [{ return }, (h, &[1])]; }"
      , "fn f(m: &mut i32, r: &i32) { let mut y = [([], r), ([], r)]; y = [{ return }, ([1; 0], m)]; }"
      , "fn f(s: &[i32], m: &mut i32, r: &i32, i: usize) { let mut v = []; let mut y = [(v[i], r), (v[i], r)]; y = [(s, m), (&[1], r)]; }"
      , "fn f(s: &[i32], m: &mut i32, r: &i32, i: usize) { let mut v = []; let mut y = [(v[i], r), (v[i], r)]; y = [{ return }, (s, m)]; }"
      ] `shouldBe`
      [ Right ["usize", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "!", "()", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[([i32; 0], &i32); 2]", "([i32; 0], &i32)", "[i32; 0]", "&i32", "([i32; 0], &i32)", "[i32; 0]", "&i32", "[([i32; 0], &i32); 2]", "[([i32; 0], &i32); 2]", "([i32; 0], &i32)", "!", "()", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["[&[i32]; 0]", "[(&[i32], &i32); 2]", "(&[i32], &i32)", "[&[i32]; 0]", "&[i32]", "usize", "&i32", "(&[i32], &i32)", "[&[i32]; 0]", "&[i32]", "usize", "&i32", "[(&[i32], &i32); 2]", "[(&[i32], &i32); 2]", "(&[i32], &i32)", "&[i32]", "&mut i32 (Reborrow, MutableToSharedReference)", "(&[i32], &i32)", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "&i32"]
      , Right ["[&[i32]; 0]", "[(&[i32], &i32); 2]", "(&[i32], &i32)", "[&[i32]; 0]", "&[i32]", "usize", "&i32", "(&[i32], &i32)", "[&[i32]; 0]", "&[i32]", "usize", "&i32", "[(&[i32], &i32); 2]", "[(&[i32], &i32); 2]", "(&[i32], &i32)", "!", "()", "(&[i32], &i32)", "&[i32]", "&mut i32 (Reborrow, MutableToSharedReference)"]
      ]

  test "the elements of an expected slice do not reach an array through a loop or a repetition" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let t: &[&[i32]] = &loop { break [&[1, 2], &[1]]; }; }"
      , "fn f() { let t: &[&[i32]] = &[&[1]; 2]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (array i32 2)) (ref (array i32 1)) (spanAt 1 53))
      , rejectedWith (TypeMismatch (ref (slice (ref (slice i32)))) (ref (array (ref (array i32 1)) 2)) (spanAt 1 29))
      ]

-- An expected type with a part of which nothing is expected: a function that is still to be
-- joined, a type that is still open, an owned qubit behind a reference, or the length of an array
-- where a slice is expected. As in Rust, the other parts are still expected of their own values.
expectedTypeWithHolesTests : List TestResult
expectedTypeWithHolesTests = Test.do
  test "a value beside a function is coerced to the type of the same component of an earlier value" $
    map typesAndCoercionsInBody
      [ "fn f(h: fn(), s: &[i32]) { let t = [(h, s), (h, &[1])]; }"
      , "fn f(c: bool, h: fn(), s: &[i32]) { let t = loop { if c { break (h, s); } break (h, &[1]); }; }"
      ] `shouldBe`
      [ Right ["[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["(general fn() -> (), &[i32])", "()", "()", "bool", "!", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "!", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      ]

  test "the effects of functions are joined although the values beside them are coerced" $
    map typesAndCoercionsInBody
      [ "fn f(k: classical fn(), h: fn(), s: &[i32]) { let t = [(k, s), (h, &[1])]; }"
      , "fn f(c: bool, k: classical fn(), h: fn(), s: &[i32]) { let t = loop { if c { break (k, s); } break (h, &[1]); }; }"
      ] `shouldBe`
      [ Right ["[(general fn() -> (), &[i32]); 2]", "(classical fn() -> (), &[i32])", "classical fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["(general fn() -> (), &[i32])", "()", "()", "bool", "!", "(classical fn() -> (), &[i32])", "classical fn() -> ()", "&[i32]", "!", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      ]

  test "the effects of functions in the branches of an if, the break values of a loop and the elements of nested arrays are joined beside coerced values" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, k: classical fn(), h: fn(), m: &mut i32, r: &i32, i: usize) { let v = []; let mut y = (v[i], r); y = if c { (k, m) } else if c { (h, r) } else { (k, m) }; let _: () = y.0(); }"
      , "fn f(c: bool, k: classical fn(), h: fn(), m: &mut i32, r: &i32, i: usize) { let v = []; let mut y = [(v[i], r), (v[i], r)]; y = if c { [(k, m), (h, r)] } else { [(h, r), (k, r)] }; }"
      , "fn f(c: bool, k: classical fn(), h: fn(), m: &mut i32, r: &i32, i: usize) { let v = []; let mut y = (v[i], r); y = loop { if c { break (k, m); } break (h, r); }; }"
      , "fn f(k: classical fn(), h: fn(), s: &[i32]) { let t = [[(k, s), (k, s)], [{ return }, (h, &[1])], [(k, &[1]), (h, s)]]; }"
      ] `shouldBe`
      [ Right ["[general fn() -> (); 0]", "(general fn() -> (), &i32)", "[general fn() -> (); 0]", "general fn() -> ()", "usize", "&i32", "(general fn() -> (), &i32)", "(general fn() -> (), &i32)", "bool", "(classical fn() -> (), &i32)", "classical fn() -> ()", "&mut i32 (Reborrow, MutableToSharedReference)", "bool", "(general fn() -> (), &i32)", "general fn() -> ()", "&i32", "(classical fn() -> (), &i32)", "classical fn() -> ()", "&mut i32 (Reborrow, MutableToSharedReference)", "(general fn() -> (), &i32)", "general fn() -> ()", "()"]
      , Right ["[general fn() -> (); 0]", "[(general fn() -> (), &i32); 2]", "(general fn() -> (), &i32)", "[general fn() -> (); 0]", "general fn() -> ()", "usize", "&i32", "(general fn() -> (), &i32)", "[general fn() -> (); 0]", "general fn() -> ()", "usize", "&i32", "[(general fn() -> (), &i32); 2]", "[(general fn() -> (), &i32); 2]", "bool", "[(general fn() -> (), &i32); 2]", "(classical fn() -> (), &i32)", "classical fn() -> ()", "&mut i32 (Reborrow, MutableToSharedReference)", "(general fn() -> (), &i32)", "general fn() -> ()", "&i32", "[(general fn() -> (), &i32); 2]", "(general fn() -> (), &i32)", "general fn() -> ()", "&i32", "(classical fn() -> (), &i32)", "classical fn() -> ()", "&i32"]
      , Right ["[general fn() -> (); 0]", "(general fn() -> (), &i32)", "[general fn() -> (); 0]", "general fn() -> ()", "usize", "&i32", "(general fn() -> (), &i32)", "(general fn() -> (), &i32)", "()", "()", "bool", "!", "(classical fn() -> (), &i32)", "classical fn() -> ()", "&mut i32 (Reborrow, MutableToSharedReference)", "!", "(general fn() -> (), &i32)", "general fn() -> ()", "&i32"]
      , Right ["[[(general fn() -> (), &[i32]); 2]; 3]", "[(classical fn() -> (), &[i32]); 2]", "(classical fn() -> (), &[i32])", "classical fn() -> ()", "&[i32]", "(classical fn() -> (), &[i32])", "classical fn() -> ()", "&[i32]", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "!", "()", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "[(general fn() -> (), &[i32]); 2]", "(classical fn() -> (), &[i32])", "classical fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]"]
      ]

  test "a value beside a function that does not fit the type of the same component of an earlier value is a mismatch at that value" $
    signaturesAndBodiesOutcome "fn f(h: fn(), s: &[i32]) { let t = [(h, s), (h, 5)]; }"
      `shouldBe` rejectedWith (TypeMismatch (ref (slice i32)) i32 (spanAt 1 49))

  test "a value beside one of open type is coerced to the type of the same component of an earlier value" $
    map typesAndCoercionsInBody
      [ "fn f(s: &[i32]) { let mut v = []; let t = [&(v, s), &(v, &[1])]; v = [1u8; 0]; }"
      , "fn f(c: bool, s: &[i32]) { let mut v = []; let t = [(v, s), if c { (v, &[1]) } else { (v, &[1, 2]) }]; v = [1u8; 0]; }"
      , "fn f(s: &[i32]) { let t = [&(s, loop {}), &(&[1], 1)]; }"
      ] `shouldBe`
      [ Right ["[u8; 0]", "[&([u8; 0], &[i32]); 2]", "&([u8; 0], &[i32])", "([u8; 0], &[i32])", "[u8; 0]", "&[i32]", "&([u8; 0], &[i32]) (Reborrow)", "([u8; 0], &[i32])", "[u8; 0]", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "[u8; 0]", "[u8; 0]", "u8", "usize"]
      , Right ["[u8; 0]", "[([u8; 0], &[i32]); 2]", "([u8; 0], &[i32])", "[u8; 0]", "&[i32]", "([u8; 0], &[i32])", "bool", "([u8; 0], &[i32])", "[u8; 0]", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "([u8; 0], &[i32])", "[u8; 0]", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32", "[u8; 0]", "[u8; 0]", "u8", "usize"]
      , Right ["[&(&[i32], i32); 2]", "&(&[i32], i32)", "(&[i32], i32)", "&[i32]", "!", "&(&[i32], i32)", "(&[i32], i32)", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "i32"]
      ]

  test "a value beside one of open type is coerced to its part of the type of an assignment's target" $
    map typesAndCoercionsInBody
      [ "fn f(m: &mut i32, r: &i32) { let mut y = ([], r); y = loop { break ([1; 0], m); }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let mut y = ([], r); y = if c { ([1; 0], m) } else { ([1; 0], m) }; }"
      , "fn f(m: &mut i32, r: &i32) { let mut y = &([], r); y = &([1; 0], m); }"
      , "fn f(s: &[i32]) { let mut y = &([], s); y = loop { break &([1; 0], &[1, 2]); }; }"
      ] `shouldBe`
      [ Right ["([i32; 0], &i32)", "[i32; 0]", "&i32", "([i32; 0], &i32)", "([i32; 0], &i32)", "!", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["([i32; 0], &i32)", "[i32; 0]", "&i32", "([i32; 0], &i32)", "([i32; 0], &i32)", "bool", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&([i32; 0], &i32)", "([i32; 0], &i32)", "[i32; 0]", "&i32", "&([i32; 0], &i32)", "&([i32; 0], &i32)", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&([i32; 0], &[i32])", "([i32; 0], &[i32])", "[i32; 0]", "&[i32]", "&([i32; 0], &[i32])", "&([i32; 0], &[i32])", "!", "&([i32; 0], &[i32])", "([i32; 0], &[i32])", "[i32; 0]", "i32", "usize", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32"]
      ]

  -- Only the type of the qubit is left out: a reference states no quantum usage.
  test "a value beside an owned qubit in a borrowed tuple is coerced to the type expected of it" $
    map typesAndCoercionsInBody
      [ "fn f(q: qbit) { let t: &(qbit, &[i32]) = &(q, &[1]); }"
      , "fn f(q: qbit) { let t: &[(qbit, &[i32])] = &[(q, &[1])]; }"
      ] `shouldBe`
      [ Right ["&(qbit, &[i32])", "(qbit, &[i32])", "qbit", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["&[(qbit, &[i32]); 1] (ArrayToSlice 1)", "[(qbit, &[i32]); 1]", "(qbit, &[i32])", "qbit", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      ]

  test "the elements of an array in a borrowed block or if are coerced to those of the expected slice" $
    map typesAndCoercionsInBody
      [ "fn f() { let t: &[&[i32]] = &{ [&[1, 2], &[1]] }; }"
      , "fn f(c: bool) { let t: &[&[i32]] = &if c { [&[1, 2], &[1]] } else { [&[1], &[1, 2]] }; }"
      ] `shouldBe`
      [ Right ["&[&[i32]; 2] (ArrayToSlice 2)", "[&[i32]; 2]", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["&[&[i32]; 2] (ArrayToSlice 2)", "[&[i32]; 2]", "bool", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "[&[i32]; 2]", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32"]
      ]

  test "the elements of an expected slice reach an array through nested blocks and ifs" $
    map typesAndCoercionsInBody
      [ "fn f() { let t: &[&[i32]] = &{ { [&[1, 2], &[1]] } }; }"
      , "fn f(c: bool) { let t: &[&[i32]] = &{ if c { [&[1, 2], &[1]] } else { [&[1], &[1, 2]] } }; }"
      , "fn f(c: bool) { let t: &[&[i32]] = &if c { { [&[1, 2], &[1]] } } else { [&[1], &[1, 2]] }; }"
      ] `shouldBe`
      [ Right ["&[&[i32]; 2] (ArrayToSlice 2)", "[&[i32]; 2]", "[&[i32]; 2]", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["&[&[i32]; 2] (ArrayToSlice 2)", "[&[i32]; 2]", "[&[i32]; 2]", "bool", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "[&[i32]; 2]", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32"]
      , Right ["&[&[i32]; 2] (ArrayToSlice 2)", "[&[i32]; 2]", "bool", "[&[i32]; 2]", "[&[i32]; 2]", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "[&[i32]; 2]", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32"]
      ]

  test "the elements of an expected slice do not reach a repetition or a loop in a borrowed block or if" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let t: &[&[i32]] = &{ [&[1]; 2] }; }"
      , "fn f() { let t: &[&[i32]] = &{ { [&[1]; 2] } }; }"
      , "fn f(c: bool) { let t: &[&[i32]] = &if c { [&[1]; 2] } else { [&[1]; 2] }; }"
      , "fn f() { let t: &mut [&[i32]] = &mut { [&[1]; 2] }; }"
      , "fn f(m: &mut i32, r: &i32) { let mut y = &[([], r)][0..1]; y = &{ [([1; 0], m); 1] }; }"
      , "fn f() { let t: &[&[i32]] = &{ loop { break [&[1, 2], &[1]]; } }; }"
      , "fn f(c: bool) { let t: &[&[i32]] = &if c { loop { break [&[1, 2], &[1]]; } } else { [&[1], &[1, 2]] }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (slice (ref (slice i32)))) (ref (array (ref (array i32 1)) 2)) (spanAt 1 29))
      , rejectedWith (TypeMismatch (ref (slice (ref (slice i32)))) (ref (array (ref (array i32 1)) 2)) (spanAt 1 29))
      , rejectedWith (TypeMismatch (ref (slice (ref (slice i32)))) (ref (array (ref (array i32 1)) 2)) (spanAt 1 36))
      , rejectedWith (TypeMismatch (refMut (slice (ref (slice i32)))) (refMut (array (ref (array i32 1)) 2)) (spanAt 1 33))
      , rejectedWith (TypeMismatch (ref (slice (tuple [array i32 0, ref i32]))) (ref (array (tuple [array i32 0, refMut i32]) 1)) (spanAt 1 64))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (array i32 1)) (spanAt 1 55))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (array i32 1)) (spanAt 1 67))
      ]

  test "the type of an element of an expected slice reaches a repetition or a loop that is an element" $
    map typesAndCoercionsInBody
      [ "fn f() { let t: &[[&[i32]; 2]] = &{ [[&[1]; 2]] }; }"
      , "fn f() { let t: &[[&[i32]; 2]] = &{ [loop { break [&[1], &[1, 2]]; }] }; }"
      ] `shouldBe`
      [ Right ["usize", "&[[&[i32]; 2]; 1] (ArrayToSlice 1)", "[[&[i32]; 2]; 1]", "[[&[i32]; 2]; 1]", "[&[i32]; 2]", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "usize"]
      , Right ["usize", "&[[&[i32]; 2]; 1] (ArrayToSlice 1)", "[[&[i32]; 2]; 1]", "[[&[i32]; 2]; 1]", "[&[i32]; 2]", "!", "[&[i32]; 2]", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32"]
      ]

  test "the elements of an expected array with an open part reach a repetition and a loop in a borrowed block" $
    map typesAndCoercionsInBody
      [ "fn f(m: &mut i32, r: &i32) { let mut y = &[([], r); 1]; y = &{ [([1; 0], m); 1] }; }"
      , "fn f(m: &mut i32, r: &i32) { let mut y = &[([], r)]; y = &{ loop { break [([1; 0], m)]; } }; }"
      ] `shouldBe`
      [ Right ["&[([i32; 0], &i32); 1]", "[([i32; 0], &i32); 1]", "([i32; 0], &i32)", "[i32; 0]", "&i32", "usize", "&[([i32; 0], &i32); 1]", "&[([i32; 0], &i32); 1]", "[([i32; 0], &i32); 1]", "[([i32; 0], &i32); 1]", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)", "usize"]
      , Right ["&[([i32; 0], &i32); 1]", "[([i32; 0], &i32); 1]", "([i32; 0], &i32)", "[i32; 0]", "&i32", "&[([i32; 0], &i32); 1]", "&[([i32; 0], &i32); 1]", "[([i32; 0], &i32); 1]", "[([i32; 0], &i32); 1]", "!", "[([i32; 0], &i32); 1]", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]
      ]

  test "the parts expected of a later value are expected of the value of a block, an if or a loop" $
    map typesAndCoercionsInBody
      [ "fn f(h: fn(), s: &[i32]) { let t = [(h, s), { (h, &[1]) }]; }"
      , "fn f(c: bool, h: fn(), s: &[i32]) { let t = [(h, s), if c { (h, &[1]) } else if c { (h, s) } else { (h, &[1, 2]) }]; }"
      , "fn f(h: fn(), s: &[i32]) { let t = [(h, s), loop { break (h, &[1]); }]; }"
      ] `shouldBe`
      [ Right ["[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "bool", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "bool", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32"]
      , Right ["[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "!", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      ]

  test "a value in a branch or a break that does not fit its part of the expected type is a mismatch at that value" $
    map signaturesAndBodiesOutcome
      [ "fn f(h: fn(), s: &[i32]) { let t = [(h, s), if true { (h, 5) } else { (h, s) }]; }"
      , "fn f(h: fn(), s: &[i32]) { let t = [(h, s), loop { break (h, 5); }]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (slice i32)) i32 (spanAt 1 59))
      , rejectedWith (TypeMismatch (ref (slice i32)) i32 (spanAt 1 62))
      ]

  test "the parts expected of a later value are expected inside nested tuples, arrays and repetitions" $
    map typesAndCoercionsInBody
      [ "fn f(h: fn(), s: &[i32]) { let t = [(1, (h, s)), (1, (h, &[1]))]; }"
      , "fn f(h: fn(), s: &[i32]) { let t = [[(h, s), (h, s)], [(h, &[1]), (h, &[1, 2])]]; }"
      , "fn f(h: fn(), s: &[i32]) { let t = [[(h, s), (h, s)], [return, (h, &[1])]]; }"
      , "fn f(h: fn(), s: &[i32]) { let t = [([(h, s); 2], 1), ([(h, &[1]); 2], 1)]; }"
      ] `shouldBe`
      [ Right ["[(i32, (general fn() -> (), &[i32])); 2]", "(i32, (general fn() -> (), &[i32]))", "i32", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(i32, (general fn() -> (), &[i32]))", "i32", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[[(general fn() -> (), &[i32]); 2]; 2]", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32"]
      , Right ["[[(general fn() -> (), &[i32]); 2]; 2]", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "[(general fn() -> (), &[i32]); 2]", "!", "()", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[([(general fn() -> (), &[i32]); 2], i32); 2]", "([(general fn() -> (), &[i32]); 2], i32)", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "usize", "i32", "([(general fn() -> (), &[i32]); 2], i32)", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "usize", "i32"]
      ]

  test "the parts expected of a loop are expected of each break value and of its branches" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, m: &mut i32, r: &i32) { let mut y = ([], r); y = loop { if c { break return; } break ([1; 0], m); }; }"
      , "fn f(m: &mut i32, r: &i32) { let mut y = ([], r); y = loop { break { ([1; 0], m) }; }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let mut y = ([], r); y = loop { break if c { ([1; 0], m) } else { ([1; 0], r) }; }; }"
      ] `shouldBe`
      [ Right ["([i32; 0], &i32)", "[i32; 0]", "&i32", "([i32; 0], &i32)", "([i32; 0], &i32)", "()", "()", "bool", "!", "!", "()", "!", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["([i32; 0], &i32)", "[i32; 0]", "&i32", "([i32; 0], &i32)", "([i32; 0], &i32)", "!", "([i32; 0], &i32)", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["([i32; 0], &i32)", "[i32; 0]", "&i32", "([i32; 0], &i32)", "([i32; 0], &i32)", "!", "([i32; 0], &i32)", "bool", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&i32"]
      ]

  test "the parts expected of a borrow are expected of the operand, whatever its form" $
    map typesAndCoercionsInBody
      [ "fn f(m: &mut i32, r: &i32) { let mut y = &([], r); y = &{ ([1; 0], m) }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let mut y = &([], r); y = &if c { ([1; 0], m) } else { ([1; 0], r) }; }"
      , "fn f(m: &mut i32, r: &i32) { let mut y = &([], r); y = &loop { break ([1; 0], m); }; }"
      , "fn f(m: &mut i32, r: &i32) { let mut y = &[([], r)]; y = &[([1; 0], m)]; }"
      , "fn f(m: &mut i32, r: &i32) { let mut y = &[([], r); 1]; y = &[([1; 0], m); 1]; }"
      , "fn f(m: &mut i32, r: &i32) { let mut y = & &([], r); y = & &([1; 0], m); }"
      ] `shouldBe`
      [ Right ["&([i32; 0], &i32)", "([i32; 0], &i32)", "[i32; 0]", "&i32", "&([i32; 0], &i32)", "&([i32; 0], &i32)", "([i32; 0], &i32)", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&([i32; 0], &i32)", "([i32; 0], &i32)", "[i32; 0]", "&i32", "&([i32; 0], &i32)", "&([i32; 0], &i32)", "([i32; 0], &i32)", "bool", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&i32"]
      , Right ["&([i32; 0], &i32)", "([i32; 0], &i32)", "[i32; 0]", "&i32", "&([i32; 0], &i32)", "&([i32; 0], &i32)", "([i32; 0], &i32)", "!", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&[([i32; 0], &i32); 1]", "[([i32; 0], &i32); 1]", "([i32; 0], &i32)", "[i32; 0]", "&i32", "&[([i32; 0], &i32); 1]", "&[([i32; 0], &i32); 1]", "[([i32; 0], &i32); 1]", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&[([i32; 0], &i32); 1]", "[([i32; 0], &i32); 1]", "([i32; 0], &i32)", "[i32; 0]", "&i32", "usize", "&[([i32; 0], &i32); 1]", "&[([i32; 0], &i32); 1]", "[([i32; 0], &i32); 1]", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)", "usize"]
      , Right ["& &([i32; 0], &i32)", "&([i32; 0], &i32)", "([i32; 0], &i32)", "[i32; 0]", "&i32", "& &([i32; 0], &i32)", "& &([i32; 0], &i32)", "&([i32; 0], &i32)", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]
      ]

  test "a borrowed array of any length fits an expected slice with an open part" $
    map typesAndCoercionsInBody
      [ "fn f() { let mut y = &[[]][0..1]; y = &[[1; 0], [1; 0]]; }"
      , "fn f(m: &mut i32, r: &i32) { let mut y = &[([], r)][0..1]; y = &[([1; 0], m)]; }"
      , "fn f(c: bool) { let mut y = &[[]][0..1]; y = if c { &[[1; 0]] } else { &[[1; 0], [1; 0]] }; }"
      ] `shouldBe`
      [ Right ["&[[i32; 0]]", "[[i32; 0]; 1]", "[i32; 0]", "[[i32; 0]]", "usize", "Range<a..b, usize>", "usize", "&[[i32; 0]]", "&[[i32; 0]; 2] (ArrayToSlice 2)", "[[i32; 0]; 2]", "[i32; 0]", "i32", "usize", "[i32; 0]", "i32", "usize"]
      , Right ["&[([i32; 0], &i32)]", "[([i32; 0], &i32); 1]", "([i32; 0], &i32)", "[i32; 0]", "&i32", "[([i32; 0], &i32)]", "usize", "Range<a..b, usize>", "usize", "&[([i32; 0], &i32)]", "&[([i32; 0], &i32); 1] (ArrayToSlice 1)", "[([i32; 0], &i32); 1]", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["&[[i32; 0]]", "[[i32; 0]; 1]", "[i32; 0]", "[[i32; 0]]", "usize", "Range<a..b, usize>", "usize", "&[[i32; 0]]", "&[[i32; 0]]", "bool", "&[[i32; 0]; 1] (ArrayToSlice 1)", "[[i32; 0]; 1]", "[i32; 0]", "i32", "usize", "&[[i32; 0]; 2] (ArrayToSlice 2)", "[[i32; 0]; 2]", "[i32; 0]", "i32", "usize", "[i32; 0]", "i32", "usize"]
      ]

  test "an element that never finishes does not hide what is expected of the later ones" $
    map typesAndCoercionsInBody
      [ "fn f(h: fn(), s: &[i32]) { let t = [[(h, s), (h, s)], [{ return }, (h, &[1])]]; }"
      , "fn f(c: bool, h: fn(), s: &[i32]) { let t = [[(h, s), (h, s)], [if c { return } else { return }, (h, &[1])]]; }"
      , "fn f(h: fn(), s: &[i32]) { let t = [[(h, s), (h, s)], [loop { break return; }, (h, &[1])]]; }"
      , "fn f(h: fn(), s: &[i32]) { let t = [[(h, s), (h, s), (h, s)], [{ return }, return, (h, &[1])]]; }"
      , "fn f(h: fn(), s: &[i32]) { let t = [[((h, s), 1), ((h, s), 1)], [(return, 1), ((h, &[1]), 1)]]; }"
      , "fn f(h: fn(), s: &[i32]) { let t = [[((h, s), 1), ((h, s), 1)], [({ return }, 1), ((h, &[1]), 1)]]; }"
      , "fn f(h: fn(), s: &[i32]) { let t = [{ return }, (h, s), (h, &[1])]; }"
      ] `shouldBe`
      [ Right ["[[(general fn() -> (), &[i32]); 2]; 2]", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "!", "()", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[[(general fn() -> (), &[i32]); 2]; 2]", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "bool", "!", "()", "!", "()", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[[(general fn() -> (), &[i32]); 2]; 2]", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "!", "!", "()", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[[(general fn() -> (), &[i32]); 3]; 2]", "[(general fn() -> (), &[i32]); 3]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "[(general fn() -> (), &[i32]); 3]", "(general fn() -> (), &[i32])", "!", "()", "!", "()", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[[((general fn() -> (), &[i32]), i32); 2]; 2]", "[((general fn() -> (), &[i32]), i32); 2]", "((general fn() -> (), &[i32]), i32)", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "i32", "((general fn() -> (), &[i32]), i32)", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "i32", "[((general fn() -> (), &[i32]), i32); 2]", "((general fn() -> (), &[i32]), i32)", "!", "()", "i32", "((general fn() -> (), &[i32]), i32)", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "i32"]
      , Right ["[[((general fn() -> (), &[i32]), i32); 2]; 2]", "[((general fn() -> (), &[i32]), i32); 2]", "((general fn() -> (), &[i32]), i32)", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "i32", "((general fn() -> (), &[i32]), i32)", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "i32", "[((general fn() -> (), &[i32]), i32); 2]", "((general fn() -> (), &[i32]), i32)", "(general fn() -> (), &[i32])", "!", "()", "i32", "((general fn() -> (), &[i32]), i32)", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "i32"]
      , Right ["[(general fn() -> (), &[i32]); 3]", "(general fn() -> (), &[i32])", "!", "()", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      ]

  test "an element of open type does not hide what is expected of the later ones" $
    map typesAndCoercionsInBody
      [ "fn f(h: fn(), s: &[i32], i: usize) { let mut v = []; let t = [[(h, s), (h, s)], [v[i], (h, &[1])]]; }"
      , "fn f(h: fn(), s: &[i32], i: usize) { let mut v = []; let t = [[((h, s), 1), ((h, s), 1)], [(v[i], 1), ((h, &[1]), 1)]]; }"
      ] `shouldBe`
      [ Right ["[(general fn() -> (), &[i32]); 0]", "[[(general fn() -> (), &[i32]); 2]; 2]", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "[(general fn() -> (), &[i32]); 2]", "[(general fn() -> (), &[i32]); 0]", "(general fn() -> (), &[i32])", "usize", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[(general fn() -> (), &[i32]); 0]", "[[((general fn() -> (), &[i32]), i32); 2]; 2]", "[((general fn() -> (), &[i32]), i32); 2]", "((general fn() -> (), &[i32]), i32)", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "i32", "((general fn() -> (), &[i32]), i32)", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "i32", "[((general fn() -> (), &[i32]), i32); 2]", "((general fn() -> (), &[i32]), i32)", "[(general fn() -> (), &[i32]); 0]", "(general fn() -> (), &[i32])", "usize", "i32", "((general fn() -> (), &[i32]), i32)", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "i32"]
      ]

  test "an element whose type waits for an operation does not hide what is expected of the later ones" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, b: [&[i32]; 1], s: &[i32], m: &mut i32, r: &i32, i: usize) { let j = []; let v = []; let w = []; let mut y = [(w[i], v[i], r), (w[i], v[i], r), (w[i], v[i], r)]; let k = j[i]; y = if c { [(k, b[k], r), (i, return, m), (i, &[1], r)] } else { [(i, s, r), (i, s, r), (i, s, r)] }; }"
      ] `shouldBe`
      [ Right ["[usize; 0]", "[&[i32]; 0]", "[usize; 0]", "[(usize, &[i32], &i32); 3]", "(usize, &[i32], &i32)", "[usize; 0]", "usize", "usize", "[&[i32]; 0]", "&[i32]", "usize", "&i32", "(usize, &[i32], &i32)", "[usize; 0]", "usize", "usize", "[&[i32]; 0]", "&[i32]", "usize", "&i32", "(usize, &[i32], &i32)", "[usize; 0]", "usize", "usize", "[&[i32]; 0]", "&[i32]", "usize", "&i32", "[usize; 0]", "usize", "usize", "[(usize, &[i32], &i32); 3]", "[(usize, &[i32], &i32); 3]", "bool", "[(usize, &[i32], &i32); 3]", "(usize, &[i32], &i32)", "usize", "[&[i32]; 1]", "&[i32]", "usize", "&i32", "(usize, &[i32], &i32)", "usize", "!", "()", "&mut i32 (Reborrow, MutableToSharedReference)", "(usize, &[i32], &i32)", "usize", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "&i32", "[(usize, &[i32], &i32); 3]", "(usize, &[i32], &i32)", "usize", "&[i32]", "&i32", "(usize, &[i32], &i32)", "usize", "&[i32]", "&i32", "(usize, &[i32], &i32)", "usize", "&[i32]", "&i32"]
      ]

  -- The `i` beside `&[1]` decides the type of `k`, and so the one of `b[k]`, which is expected of `&[1]`.
  test "a part of the first value with an open type takes its type from a later value" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = loop { if c { break (k, b[k]); } break (i, &[1]); }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = if c { (k, b[k]) } else { (i, &[1]) }; } }"
      , "fn f(b: [&[i32]; 1], i: usize) { for k in [] { let mut t = &[(k, b[k]), (k, b[k])]; t = &[(k, b[k]), (i, &[1])]; } }"
      ] `shouldBe`
      [ Right ["[usize; 0]", "(usize, &[i32])", "usize", "[&[i32]; 1]", "&[i32]", "usize", "(usize, &[i32])", "(usize, &[i32])", "()", "()", "bool", "!", "(usize, &[i32])", "usize", "[&[i32]; 1]", "&[i32]", "usize", "!", "(usize, &[i32])", "usize", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[usize; 0]", "(usize, &[i32])", "usize", "[&[i32]; 1]", "&[i32]", "usize", "(usize, &[i32])", "(usize, &[i32])", "bool", "(usize, &[i32])", "usize", "[&[i32]; 1]", "&[i32]", "usize", "(usize, &[i32])", "usize", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[usize; 0]", "&[(usize, &[i32]); 2]", "[(usize, &[i32]); 2]", "(usize, &[i32])", "usize", "[&[i32]; 1]", "&[i32]", "usize", "(usize, &[i32])", "usize", "[&[i32]; 1]", "&[i32]", "usize", "&[(usize, &[i32]); 2]", "&[(usize, &[i32]); 2]", "[(usize, &[i32]); 2]", "(usize, &[i32])", "usize", "[&[i32]; 1]", "&[i32]", "usize", "(usize, &[i32])", "usize", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      ]

  test "a part of the first value with an open type is expected of every later break value and branch, also behind a borrow and after a part that never finishes" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = loop { if c { break (k, b[k]); } if c { break (i, &[1]); } break (i, &[1, 2]); }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = if c { (k, b[k]) } else if c { (i, &[1]) } else { (i, &[1, 2]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = &(k, b[k]); t = &loop { if c { break (k, b[k]); } break (i, &[1]); }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = &(k, b[k]); t = &if c { (k, b[k]) } else { (i, &[1]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize, m: &mut i32, r: &i32) { for k in [] { let mut t = (k, b[k], r); t = loop { if c { break (k, b[k], r); } break (i, &[1], m); }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize, m: &mut i32, r: &i32) { for k in [] { let mut t = (k, b[k], r); t = if c { (k, b[k], r) } else if c { (i, return, m) } else { (i, &[1], r) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = loop { if c { break ({ return }, b[k]); } if c { break (k, b[k]); } break (i, &[1]); }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = if c { ({ return }, b[k]) } else if c { (k, b[k]) } else { (i, &[1]) }; } }"
      ] `shouldBe` replicate 8 accepted

  test "functions are joined where the first branch has an open type" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, i: usize, k: classical fn(), h: fn()) { let v = []; let w = []; let mut y = (v[i], 1); y = if c { (w[i], 1) } else if c { (k, 1) } else { (h, 1) }; }"
      , "fn f(c: bool, i: usize, k: classical fn(), h: fn()) { let v = []; let w = []; let mut y = &(v[i], 1); y = &if c { (w[i], 1) } else if c { (k, 1) } else { (h, 1) }; }"
      ] `shouldBe` replicate 2 accepted

  test "a first value of open type takes at once the type that is expected only in part of an if, a loop and a later array element" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool) { for (y, z) in [] { let mut e = [y]; e = if c { z } else { let w: &[i32] = z[0]; [&[1]] }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = &[y]; e = &loop { if c { break z; } let w: &[i32] = z[0]; break [&[1]]; }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = (y, 1); e = if c { z } else { let w: &[i32] = z.0; (&[1], 1) }; } }"
      , "fn f(c: bool, h: fn(), s: &[i32]) { for (y, z) in [] { let t = [(h, s), if c { z } else { let w: &[i32] = z.1; (h, &[1]) }]; let _: i32 = y; } }"
      , "fn f(c: bool, h: fn(), s: &[i32]) { for (y, z) in [] { let t = [(h, s), if c { (h, s) } else { loop { if c { break z; } let w: &[i32] = z.1; break (h, &[1]); } }]; let _: i32 = y; } }"
      ] `shouldBe`
      [ Right ["[(&[i32], [&[i32]; 1]); 0]", "[&[i32]; 1]", "&[i32]", "[&[i32]; 1]", "[&[i32]; 1]", "bool", "[&[i32]; 1]", "[&[i32]; 1]", "&[i32]", "usize", "[&[i32]; 1]", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[(&[i32], [&[i32]; 1]); 0]", "&[&[i32]; 1]", "[&[i32]; 1]", "&[i32]", "&[&[i32]; 1]", "&[&[i32]; 1]", "[&[i32]; 1]", "()", "()", "bool", "!", "[&[i32]; 1]", "[&[i32]; 1]", "&[i32]", "usize", "!", "[&[i32]; 1]", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[(&[i32], (&[i32], i32)); 0]", "(&[i32], i32)", "&[i32]", "i32", "(&[i32], i32)", "(&[i32], i32)", "bool", "(&[i32], i32)", "(&[i32], i32)", "&[i32]", "(&[i32], i32)", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "i32"]
      , Right ["[(i32, (general fn() -> (), &[i32])); 0]", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "bool", "(general fn() -> (), &[i32])", "(general fn() -> (), &[i32])", "&[i32]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "i32"]
      , Right ["[(i32, (general fn() -> (), &[i32])); 0]", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "bool", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "()", "()", "bool", "!", "(general fn() -> (), &[i32])", "(general fn() -> (), &[i32])", "&[i32]", "!", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "i32"]
      ]

  test "a first value of open type takes the type that is expected only in part, also behind a borrow, in a chain of ifs, in a nested if, in a part of a tuple and in an array" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { for (y, z) in [] { let mut e = [y]; e = if c { z } else { let _: [&[i32]; 1] = z; [&[1]] }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = &[y]; e = &if c { z } else { let _: [&[i32]; 1] = z; [&[1]] }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = &[y]; e = &if c { z } else { let w: &[i32] = z[0]; [&[1]] }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = [y]; e = if c { z } else if c { let _: [&[i32]; 1] = z; [&[1]] } else { [&[1, 2]] }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = [y]; e = if c { z } else { let _: [&[i32]; 1] = e; let n: i32 = z[0][0]; [&[1]] }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = [y]; e = if c { return } else if c { z } else { let w: &[i32] = z[0]; [&[1]] }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = [y]; e = if c { if c { { z } } else { z } } else { let w: &[i32] = z[0]; [&[1]] }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = [[y]]; e = if c { z } else { let w: [&[i32]; 1] = z[0]; [[&[1]]] }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = (1, [y]); e = (1, if c { z } else { let w: &[i32] = z[0]; [&[1]] }); } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = [[y]]; e = if c { [z] } else { let w: &[i32] = z[0]; [[&[1]]] }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = [[y]]; e = if c { [z; 1] } else { let w: &[i32] = z[0]; [[&[1]]] }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = &(y, 1); e = &loop { if c { break z; } let w: &[i32] = z.0; break (&[1], 1); }; } }"
      , "fn f() { for (y, z) in [] { let mut e = &[([y], 1), ([y], 1)]; e = &[(z, { let w: &[i32] = z[0]; 1 }), ([&[1]], 1)]; } }"
      , "fn f(c: bool, h: fn(), s: &[i32]) { for (y, z) in [] { let t = [[(h, s)], if c { z } else { let w: &[i32] = z[0].1; [(h, &[1])] }]; let _: i32 = y; } }"
      , "fn f(c: bool, h: fn(), s: &[i32]) { for (y, z) in [] { let t = [[(h, s)], loop { if c { break z; } let w: &[i32] = z[0].1; break [(h, &[1])]; }]; let _: i32 = y; } }"
      ] `shouldBe` replicate 15 accepted

  -- The effect of a function depends on all the joined values, so Leaf accepts these programs in any order of the
  -- functions, except the last one: its inner `if` decides the function before the outer `if` joins the other one.
  test "functions are joined after a first value of open type that takes the type expected only in part" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, k: classical fn(), h: fn()) { for (y, z) in [] { let mut e = [y]; e = if c { z } else if c { [k] } else { [h] }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for (y, z) in [] { let mut e = &[y]; e = &if c { z } else if c { [k] } else { [h] }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for (y, z) in [] { let mut e = [y]; e = loop { if c { break z; } if c { break [k]; } break [h]; }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for (y, z) in [] { let mut e = &[y]; e = &loop { if c { break z; } if c { break [k]; } break [h]; }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn(), s: &[i32]) { for (y, z) in [] { let t = [(k, s), if c { z } else if c { (k, &[1]) } else { (h, &[1]) }]; let _: i32 = y; } }"
      , "fn f(c: bool, k: classical fn(), h: fn(), s: &[i32]) { for (y, z) in [] { let t = [(k, s), loop { if c { break z; } if c { break (k, &[1]); } break (h, &[1]); }]; let _: i32 = y; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for (y, z) in [] { let mut e = [y]; e = if c { if c { z } else { [h] } } else { [k] }; } }"
      ] `shouldBe` replicate 7 accepted

  -- Nothing is expected of the function's part, so the loop decides the type that it has in `z`, unless an
  -- annotation does, as in the last program.
  test "a loop decides the function in a break value of open type when it ends" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, k: classical fn(), h: fn()) { for (y, z) in [] { let mut e = &(y, 1); e = &if c { (h, 1) } else { loop { if c { break z; } break { (k, 1) }; } }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn(), s: &[i32]) { for (y, z) in [] { let t = [(h, s), if c { (h, s) } else { loop { if c { break z; } break (k, &[1]); } }]; let _: i32 = y; } }"
      , "fn f(c: bool, h: fn(), s: &[i32]) { for (y, z) in [] { let t = [(h, s), if c { (h, s) } else { loop { if c { break z; } let _: classical fn() = z.0; break (h, &[1]); } }]; let _: i32 = y; } }"
      ] `shouldBe` replicate 3 accepted

  -- Rust reports each of these programs at the annotation.
  test "a loop must fit what later code decided of a first break value of open type after a function was joined" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, h: fn()) { for z in [] { let t = [[h], { loop { if c { break z; } if c { break [h]; } let _: i32 = z[0]; } }]; } }"
      , "fn f(c: bool, h: fn()) { for z in [] { let t = [(h, 1), { loop { if c { break z; } if c { break (h, 1); } let _: i32 = z.0; } }]; } }"
      , "fn f(c: bool, h: fn(), s: &[i32]) { for z in [] { let t = [(h, s), if c { (h, s) } else { loop { if c { break z; } if c { break (h, s); } let _: bool = z.0; } }]; } }"
      , "fn f(c: bool, h: fn()) { for z in [] { let t = [[h], { loop { if c { break z; } if c { break [h]; } let _: [i32; 1] = z; } }]; } }"
      , "fn f(c: bool, h: fn()) { for z in [] { loop { if c { break z; } if c { break h; } let _: i32 = z; }; } }"
      , "fn f(c: bool, h: fn()) { for z in [] { let t = (&loop { if c { break z; } if c { break h; } let _: i32 = z; }, 1); } }"
      , "fn f(c: bool, h: fn()) { for z in [] { loop { if c { break return; } if c { break z; } if c { break h; } let _: i32 = z; }; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (array i32 1) (array (fnType EffectGeneral [] unit) 1) (spanAt 1 56))
      , rejectedWith (TypeMismatch (tuple [i32, i32]) (tuple [(fnType EffectGeneral [] unit), i32]) (spanAt 1 59))
      , rejectedWith (TypeMismatch (tuple [bool, ref (slice i32)]) (tuple [(fnType EffectGeneral [] unit), ref (slice i32)]) (spanAt 1 91))
      , rejectedWith (TypeMismatch (array i32 1) (array (fnType EffectGeneral [] unit) 1) (spanAt 1 56))
      , rejectedWith (TypeMismatch i32 (fnType EffectGeneral [] unit) (spanAt 1 40))
      , rejectedWith (TypeMismatch i32 (fnType EffectGeneral [] unit) (spanAt 1 50))
      , rejectedWith (TypeMismatch i32 (fnType EffectGeneral [] unit) (spanAt 1 40))
      ]

  -- In Leaf, the annotation decides the function type of `z` itself, and the value of the loop may be `z`.
  test "the effect of a loop allows the function that later code decided a first break value of open type to be" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, k: classical fn()) { for z in [] { let t = [[k], { loop { if c { break z; } if c { break [k]; } let _: fn() = z[0]; } }]; let _: [[classical fn(); 1]; 2] = t; } }"
      , "fn f(c: bool, k: classical fn()) { for z in [] { let t = (&loop { if c { break z; } if c { break k; } let _: fn() = z; }, 1); let _: &classical fn() = t.0; } }"
      , "fn f(c: bool, k: classical fn()) { for z in [] { let t = [[k], { loop { if c { break z; } if c { break [k]; } let _: fn() = z[0]; } }]; let _: [[fn(); 1]; 2] = t; } }"
      , "fn f(c: bool, k: classical fn()) { for z in [] { let t = (&loop { if c { break z; } if c { break k; } let _: fn() = z; }, 1); let _: &fn() = t.0; } }"
      , "fn f(c: bool, h: fn()) { for z in [] { let t = (&loop { if c { break z; } if c { break h; } let _: classical fn() = z; }, 1); let _: &fn() = t.0; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (array (array (fnType EffectClassical [] unit) 1) 2) (array (array (fnType EffectGeneral [] unit) 1) 2) (spanAt 1 171))
      , rejectedWith (TypeMismatch (ref (fnType EffectClassical [] unit)) (ref (fnType EffectGeneral [] unit)) (spanAt 1 152))
      , accepted
      , accepted
      , accepted
      ]

  -- The elements of a slice tell no length, so `z` takes no type from them, and `z[0]` is CannotInferType.
  -- The last three programs give `z` a classical function, which the type expected of the later value then holds.
  test "a later use or value must fit the type that a first value of open type took from the one expected only in part" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { for (y, z) in [] { let mut e = [y]; e = if c { z } else { let _: [&[i32]; 2] = z; [&[1]] }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = [y]; e = if c { z } else { let _: i32 = z; [&[1]] }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = &[y]; e = &if c { z } else { let _: i32 = z; [&[1]] }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = (y, 1); e = loop { if c { break z; } let _: (i32, bool) = z; break (1, 1); }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = &(y, 1); e = &loop { if c { break z; } let _: (i32, bool) = z; break (1, 1); }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = [y]; e = if c { z } else { let w: &[i32] = z[0]; [&1] }; } }"
      , "fn f(c: bool, s: &[i32]) { for (y, z) in [] { let mut e: &[&[i32]] = &[s]; e = &if c { z } else { let w: &[i32] = z[0]; [s] }; let _: i32 = y; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for (y, z) in [] { let mut e = [y]; e = if c { if c { z } else { [k] } } else { [h] }; } }"
      , "fn f(k: classical fn(), h: fn()) { for (y, z) in [] { let mut e = &[(y, 1), (y, 1), (y, 1)]; e = &[z, (k, 1), (h, 1)]; } }"
      , "fn f(c: bool, h: fn()) { for (y, z) in [] { let mut e = [y]; e = if c { z } else { let _: [classical fn(); 1] = z; [h] }; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (array (ref (slice i32)) 2) (array (ref (slice i32)) 1) (spanAt 1 96))
      , rejectedWith (TypeMismatch i32 (array unknown 1) (spanAt 1 88))
      , rejectedWith (TypeMismatch i32 (array unknown 1) (spanAt 1 90))
      , rejectedWith (TypeMismatch (tuple [i32, bool]) (tuple [i32, i32]) (spanAt 1 106))
      , rejectedWith (TypeMismatch (tuple [i32, bool]) (tuple [i32, i32]) (spanAt 1 108))
      , rejectedWith (TypeMismatch (ref (slice i32)) (ref i32) (spanAt 1 98))
      , rejectedWith (CannotInferType (spanAt 1 32))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 126))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 112))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 117))
      ]

  -- `(h, [])` leaves a hole for its function, and the element type of its `[]` is open.
  test "the effect of functions that fill an open part of a type expected only in part does not depend on their order" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, k: classical fn(), h: fn()) { let t = [(h, []), if c { (h, [k; 0]) } else { (h, [h; 0]) }]; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let t = [(h, []), if c { (h, [h; 0]) } else { (h, [k; 0]) }]; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let t = [(h, []), loop { if c { break (h, [k; 0]); } break (h, [h; 0]); }]; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let t = [(h, []), loop { if c { break (h, [h; 0]); } break (h, [k; 0]); }]; }"
      ] `shouldBe`
      [ Right ["[(general fn() -> (), [general fn() -> (); 0]); 2]", "(general fn() -> (), [general fn() -> (); 0])", "general fn() -> ()", "[general fn() -> (); 0]", "(general fn() -> (), [general fn() -> (); 0])", "bool", "(general fn() -> (), [classical fn() -> (); 0])", "general fn() -> ()", "[classical fn() -> (); 0]", "classical fn() -> ()", "usize", "(general fn() -> (), [general fn() -> (); 0])", "general fn() -> ()", "[general fn() -> (); 0]", "general fn() -> ()", "usize"]
      , Right ["[(general fn() -> (), [general fn() -> (); 0]); 2]", "(general fn() -> (), [general fn() -> (); 0])", "general fn() -> ()", "[general fn() -> (); 0]", "(general fn() -> (), [general fn() -> (); 0])", "bool", "(general fn() -> (), [general fn() -> (); 0])", "general fn() -> ()", "[general fn() -> (); 0]", "general fn() -> ()", "usize", "(general fn() -> (), [classical fn() -> (); 0])", "general fn() -> ()", "[classical fn() -> (); 0]", "classical fn() -> ()", "usize"]
      , Right ["[(general fn() -> (), [general fn() -> (); 0]); 2]", "(general fn() -> (), [classical fn() -> (); 0])", "general fn() -> ()", "[classical fn() -> (); 0]", "(general fn() -> (), [general fn() -> (); 0])", "()", "()", "bool", "!", "(general fn() -> (), [classical fn() -> (); 0])", "general fn() -> ()", "[classical fn() -> (); 0]", "classical fn() -> ()", "usize", "!", "(general fn() -> (), [general fn() -> (); 0])", "general fn() -> ()", "[general fn() -> (); 0]", "general fn() -> ()", "usize"]
      , Right ["[(general fn() -> (), [general fn() -> (); 0]); 2]", "(general fn() -> (), [general fn() -> (); 0])", "general fn() -> ()", "[general fn() -> (); 0]", "(general fn() -> (), [general fn() -> (); 0])", "()", "()", "bool", "!", "(general fn() -> (), [general fn() -> (); 0])", "general fn() -> ()", "[general fn() -> (); 0]", "general fn() -> ()", "usize", "!", "(general fn() -> (), [classical fn() -> (); 0])", "general fn() -> ()", "[classical fn() -> (); 0]", "classical fn() -> ()", "usize"]
      ]

  test "an open part of a type expected only in part is joined, also in a block, in a chain of ifs, in a nested array, beside a part that is known and after a break value" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, k: classical fn(), h: fn()) { let t = [(h, []), { if c { (h, [k; 0]) } else { (h, [h; 0]) } }]; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let t = [(h, []), if c { (h, [k; 0]) } else if c { (h, [k; 0]) } else { (h, [h; 0]) }]; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let t = [(h, [[]]), if c { (h, [[k; 0]]) } else { (h, [[h; 0]]) }]; }"
      , "fn f(c: bool, k: classical fn(), h: fn(), s: &[i32]) { let t = [(h, [], s), if c { (h, [k; 0], &[1]) } else { (h, [h; 0], &[1, 2]) }]; }"
      , "fn f(c: bool, k: classical fn(), h: fn(), s: &[i32]) { let t = [(h, [], s), loop { if c { break (h, [k; 0], &[1]); } break (h, [h; 0], &[1, 2]); }]; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for x in [] { let t = [(h, x, x), if c { (h, k, k) } else { (h, h, h) }]; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for x in [] { let t = [(h, x, x), loop { if c { break (h, k, k); } break (h, h, h); }]; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let t = loop { if c { break (h, []); } break if c { (h, [k; 0]) } else { (h, [h; 0]) }; }; }"
      ] `shouldBe` replicate 8 accepted

  test "a first branch that never finishes or has an open type leaves it to the next branch what the later ones take" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, s: &[i32], m: &mut i32, r: &i32, i: usize) { let mut v = []; let mut y = (v[i], r); y = if c { { return } } else if c { (s, r) } else { (&[1], m) }; v = [s; 0]; }"
      , "fn f(c: bool, s: &[i32], m: &mut i32, r: &i32, i: usize) { let mut v = []; let mut y = (v[i], r); y = if c { { { return } } } else if c { (s, r) } else { (&[1], m) }; v = [s; 0]; }"
      , "fn f(c: bool, s: &[i32], m: &mut i32, r: &i32, i: usize) { let mut v = []; let mut w = []; let mut y = (v[i], r); y = if c { w[i] } else if c { (s, r) } else { (&[1], m) }; v = [s; 0]; }"
      , "fn f(c: bool, s: &[i32], m: &mut i32, r: &i32, i: usize) { let mut v = []; let mut y = (v[i], r); y = if c { return } else if c { (s, r) } else if c { (&[1], m) } else { (&[1, 2], r) }; v = [s; 0]; }"
      ] `shouldBe` replicate 4 accepted

  test "a later value that does not fit the type which it decided of an open part is a mismatch at its part" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = loop { if c { break (k, b[k]); } break (i, &[true]); }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = if c { (k, b[k]) } else { (i, &[true]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = if c { (k, b[k]) } else { (i, 5) }; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 bool (spanAt 1 129))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 116))
      , rejectedWith (TypeMismatch (ref (slice i32)) i32 (spanAt 1 114))
      ]

  -- A repetition takes nothing from a type that was open when the code around it last looked it up.
  test "a repetition does not take an array type that only an earlier value or statement gave to an open part" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x]; y = if c { [[s]] } else { [[a; 1]; 1] }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x]; y = if c { [[s]] } else { [{ [a; 1] }; 1] }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x]; y = if c { return } else if c { [[s]] } else { [[a; 1]; 1] }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x]; y = if c { { { return } } } else if c { [[s]] } else { [[a; 1]; 1] }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x]; y = loop { if c { break [[s]]; } break [[a; 1]; 1]; }; } }"
      , "fn f(a: &[i32; 2], s: &[i32]) { for x in [] { let p = [[x], [x]]; let mut y = &p; y = &[[[s]], [[a; 1]; 1]]; } }"
      , "fn f(a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [[x], [x]]; y = [[[s]], [[a; 1]; 1]]; } }"
      , "fn f(a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = (x, x); y = ([s], [a; 1]); } }"
      , "fn f(a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = (x, [x]); y = ([s], [[a; 1]; 1]); } }"
      , "fn f(a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x]; y = [{ y = [[s]]; [a; 1] }; 1]; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (array (ref (slice i32)) 1) (array (ref (array i32 2)) 1) (spanAt 1 100))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 1) (array (ref (array i32 2)) 1) (spanAt 1 102))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 1) (array (ref (array i32 2)) 1) (spanAt 1 121))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 1) (array (ref (array i32 2)) 1) (spanAt 1 129))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 1) (array (ref (array i32 2)) 1) (spanAt 1 113))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 1) (array (ref (array i32 2)) 1) (spanAt 1 97))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 1) (array (ref (array i32 2)) 1) (spanAt 1 84))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 1) (array (ref (array i32 2)) 1) (spanAt 1 77))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 1) (array (ref (array i32 2)) 1) (spanAt 1 80))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 1) (array (ref (array i32 2)) 1) (spanAt 1 82))
      ]

  test "every other expression takes an array type that an earlier value gave to an open part, and hands it on to a repetition" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x]; y = if c { [s] } else { [a; 1] }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x]; y = if c { [[s]] } else { [if c { [a; 1] } else { [a; 1] }; 1] }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x]; y = if c { [([s], 1)] } else { [([a; 1], 1); 1] }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = (x, 1); y = if c { ([[s]], 1) } else { ([[a; 1]; 1], 1) }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x]; y = if c { [[s]] } else { if c { [[a; 1]; 1] } else { [[s]] } }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x]; y = if c { [[s]] } else if c { [[a; 1]; 1] } else { [[a; 1]; 1] }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x]; y = loop { if c { break [[s]]; } break [[a]; 1]; }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x]; y = loop { if c { break [[s]]; } break if c { [[a; 1]; 1] } else { [[s]] }; }; } }"
      , "fn f(a: &[i32; 2], s: &[i32]) { for x in [] { let p = [[x], [x]]; let mut y = &p; y = &[[[s]], [[a]; 1]]; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = (x, x); y = ([s], if c { [a; 1] } else { [a; 1] }); } }"
      , "fn f(a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = (x, [x]); y = ([s], [[a]; 1]); } }"
      ] `shouldBe` replicate 11 accepted

  test "an array inside a repetition coerces its elements to what an earlier branch gave to an open part" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x]; y = if c { [[s]] } else { [[a]; 1] }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x]; y = if c { [[s]] } else { [[a; 1]] }; } }"
      ] `shouldBe`
      [ Right ["[[&[i32]; 1]; 0]", "[[&[i32]; 1]; 1]", "[&[i32]; 1]", "[[&[i32]; 1]; 1]", "[[&[i32]; 1]; 1]", "bool", "[[&[i32]; 1]; 1]", "[&[i32]; 1]", "&[i32]", "[[&[i32]; 1]; 1]", "[&[i32]; 1]", "&[i32; 2] (ArrayToSlice 2)", "usize"]
      , Right ["[[&[i32]; 1]; 0]", "[[&[i32]; 1]; 1]", "[&[i32]; 1]", "[[&[i32]; 1]; 1]", "[[&[i32]; 1]; 1]", "bool", "[[&[i32]; 1]; 1]", "[&[i32]; 1]", "&[i32]", "[[&[i32]; 1]; 1]", "[&[i32]; 1]", "&[i32; 2] (ArrayToSlice 2)", "usize"]
      ]

  test "a repetition inside another one takes a type that was known when the assignment began" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x]; y = [[s]]; y = [[a; 1]; 1]; } }"
      , "fn f(a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = x; y = [[s]]; y = [[a; 1]; 1]; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = x; y = [[s]]; y = if c { [[s]] } else { [[a; 1]; 1] }; } }"
      , "fn f(a: &[i32; 2], s: &[i32]) { for x in [] { let mut y = [x, x]; y[1] = [[s]]; y[0] = [[a; 1]; 1]; } }"
      ] `shouldBe` replicate 4 accepted

  test "a break value that never finishes or has an open type does not hide what is expected of the later ones" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, m: &mut i32, r: &i32) { let mut y = ([], r); y = loop { if c { break { return }; } break ([1; 0], m); }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let mut y = ([], r); y = loop { if c { break if c { return } else { return }; } break ([1; 0], m); }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let mut y = (([], r), 1); y = loop { if c { break (return, 1); } break (([1; 0], m), 1); }; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let mut y = (([], r), 1); y = loop { if c { break ({ return }, 1); } break (([1; 0], m), 1); }; }"
      , "fn f(c: bool, h: fn(), s: &[i32]) { let t = [(h, s), { loop { if c { break { return }; } break (h, &[1]); } }]; }"
      , "fn f(c: bool, m: &mut i32, r: &i32, i: usize) { let mut v = []; let mut y = ([], r); y = loop { if c { break v[i]; } break ([1; 0], m); }; }"
      ] `shouldBe`
      [ Right ["([i32; 0], &i32)", "[i32; 0]", "&i32", "([i32; 0], &i32)", "([i32; 0], &i32)", "()", "()", "bool", "!", "([i32; 0], &i32)", "!", "()", "!", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["([i32; 0], &i32)", "[i32; 0]", "&i32", "([i32; 0], &i32)", "([i32; 0], &i32)", "()", "()", "bool", "!", "([i32; 0], &i32)", "bool", "!", "()", "!", "()", "!", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]
      , Right ["(([i32; 0], &i32), i32)", "([i32; 0], &i32)", "[i32; 0]", "&i32", "i32", "(([i32; 0], &i32), i32)", "(([i32; 0], &i32), i32)", "()", "()", "bool", "!", "(([i32; 0], &i32), i32)", "!", "()", "i32", "!", "(([i32; 0], &i32), i32)", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)", "i32"]
      , Right ["(([i32; 0], &i32), i32)", "([i32; 0], &i32)", "[i32; 0]", "&i32", "i32", "(([i32; 0], &i32), i32)", "(([i32; 0], &i32), i32)", "()", "()", "bool", "!", "(([i32; 0], &i32), i32)", "([i32; 0], &i32)", "!", "()", "i32", "!", "(([i32; 0], &i32), i32)", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)", "i32"]
      , Right ["[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "(general fn() -> (), &[i32])", "()", "()", "bool", "!", "(general fn() -> (), &[i32])", "!", "()", "!", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[([i32; 0], &i32); 0]", "([i32; 0], &i32)", "[i32; 0]", "&i32", "([i32; 0], &i32)", "([i32; 0], &i32)", "()", "()", "bool", "!", "[([i32; 0], &i32); 0]", "([i32; 0], &i32)", "usize", "!", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]
      ]

  test "a break value that never finishes or has an open type does not hide what a loop takes from an earlier value" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, h: fn(), s: &[i32]) { let t = [(h, s), loop { if c { break { return }; } break (h, &[1]); }]; }"
      , "fn f(c: bool, h: fn(), s: &[i32], i: usize) { let mut v = []; let t = [(h, s), loop { if c { break v[i]; } break (h, &[1]); }]; }"
      , "fn f(c: bool, h: fn(), s: &[i32]) { let t = [((h, s), 1), loop { if c { break ({ return }, 1); } break ((h, &[1]), 1); }]; }"
      ] `shouldBe`
      [ Right ["[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "()", "()", "bool", "!", "(general fn() -> (), &[i32])", "!", "()", "!", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[(general fn() -> (), &[i32]); 0]", "[(general fn() -> (), &[i32]); 2]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "(general fn() -> (), &[i32])", "()", "()", "bool", "!", "[(general fn() -> (), &[i32]); 0]", "(general fn() -> (), &[i32])", "usize", "!", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[((general fn() -> (), &[i32]), i32); 2]", "((general fn() -> (), &[i32]), i32)", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "i32", "((general fn() -> (), &[i32]), i32)", "()", "()", "bool", "!", "((general fn() -> (), &[i32]), i32)", "(general fn() -> (), &[i32])", "!", "()", "i32", "!", "((general fn() -> (), &[i32]), i32)", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "i32"]
      ]

  -- Nothing is expected of the open part from outside, so the first branch or `break` value decides it.
  test "an open part that the first value decides is expected of the later ones" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, s: &[i32], m: &mut i32, r: &i32, i: usize) { let mut v = []; let mut y = (v[i], r); y = if c { (s, m) } else { (&[1], r) }; }"
      , "fn f(c: bool, s: &[i32], m: &mut i32, r: &i32, i: usize) { let mut v = []; let mut y = (v[i], r); y = if c { (s, m) } else if c { (&[1], r) } else { (&[1, 2], r) }; }"
      , "fn f(c: bool, s: &[i32], m: &mut i32, r: &i32, i: usize) { let mut v = []; let mut y = (v[i], r); y = loop { if c { break (s, m); } break (&[1], r); }; }"
      ] `shouldBe`
      [ Right ["[&[i32]; 0]", "(&[i32], &i32)", "[&[i32]; 0]", "&[i32]", "usize", "&i32", "(&[i32], &i32)", "(&[i32], &i32)", "bool", "(&[i32], &i32)", "&[i32]", "&mut i32 (Reborrow, MutableToSharedReference)", "(&[i32], &i32)", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "&i32"]
      , Right ["[&[i32]; 0]", "(&[i32], &i32)", "[&[i32]; 0]", "&[i32]", "usize", "&i32", "(&[i32], &i32)", "(&[i32], &i32)", "bool", "(&[i32], &i32)", "&[i32]", "&mut i32 (Reborrow, MutableToSharedReference)", "bool", "(&[i32], &i32)", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "&i32", "(&[i32], &i32)", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32", "&i32"]
      , Right ["[&[i32]; 0]", "(&[i32], &i32)", "[&[i32]; 0]", "&[i32]", "usize", "&i32", "(&[i32], &i32)", "(&[i32], &i32)", "()", "()", "bool", "!", "(&[i32], &i32)", "&[i32]", "&mut i32 (Reborrow, MutableToSharedReference)", "!", "(&[i32], &i32)", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "&i32"]
      ]

  test "a branch that never finishes does not hide what is expected of the other one" $
    typesAndCoercionsInBody "fn f(c: bool, m: &mut i32, r: &i32) { let mut y = ([], r); y = if c { { return } } else { ([1; 0], m) }; }"
      `shouldBe` Right ["([i32; 0], &i32)", "[i32; 0]", "&i32", "([i32; 0], &i32)", "([i32; 0], &i32)", "bool", "([i32; 0], &i32)", "!", "()", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)"]

  test "a repetition takes what is expected from outside and what the first value decided of it" $
    map typesAndCoercionsInBody
      [ "fn f(h: fn(), s: &[i32]) { let t = [[[(h, s)], [(h, s)]], [{ return }, [(h, &[1]); 1]]]; }"
      , "fn f(c: bool, h: fn(), s: &[i32]) { let t = [[(h, s)], loop { if c { break [(h, s)]; } break [(h, &[1]); 1]; }]; }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { let mut y = [([], r)]; y = loop { if c { break [([1; 0], r)]; } break [([1; 0], m); 1]; }; }"
      , "fn f(c: bool, s: &[i32], m: &mut i32, r: &i32, i: usize) { let mut v = []; let mut y = [(v[i], r)]; y = loop { if c { break [(s, m)]; } break [(&[1], r); 1]; }; }"
      , "fn f(c: bool, s: &[i32], m: &mut i32, r: &i32, i: usize) { let mut v = []; let mut y = [(v[i], r)]; y = if c { [(s, m)] } else { [(&[1], r); 1] }; }"
      , "fn f(c: bool, s: &[i32], m: &mut i32, r: &i32, i: usize) { let mut v = []; let mut y = [[(v[i], r)], [(v[i], r)]]; y = if c { [[(s, m)], [(&[1], r); 1]] } else { [[(s, m)], [(s, r)]] }; }"
      ] `shouldBe`
      [ Right ["[[[(general fn() -> (), &[i32]); 1]; 2]; 2]", "[[(general fn() -> (), &[i32]); 1]; 2]", "[(general fn() -> (), &[i32]); 1]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "[(general fn() -> (), &[i32]); 1]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "[[(general fn() -> (), &[i32]); 1]; 2]", "[(general fn() -> (), &[i32]); 1]", "!", "()", "[(general fn() -> (), &[i32]); 1]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "usize"]
      , Right ["[[(general fn() -> (), &[i32]); 1]; 2]", "[(general fn() -> (), &[i32]); 1]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "[(general fn() -> (), &[i32]); 1]", "()", "()", "bool", "!", "[(general fn() -> (), &[i32]); 1]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32]", "!", "[(general fn() -> (), &[i32]); 1]", "(general fn() -> (), &[i32])", "general fn() -> ()", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "usize"]
      , Right ["[([i32; 0], &i32); 1]", "([i32; 0], &i32)", "[i32; 0]", "&i32", "[([i32; 0], &i32); 1]", "[([i32; 0], &i32); 1]", "()", "()", "bool", "!", "[([i32; 0], &i32); 1]", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&i32", "!", "[([i32; 0], &i32); 1]", "([i32; 0], &i32)", "[i32; 0]", "i32", "usize", "&mut i32 (Reborrow, MutableToSharedReference)", "usize"]
      , Right ["[&[i32]; 0]", "[(&[i32], &i32); 1]", "(&[i32], &i32)", "[&[i32]; 0]", "&[i32]", "usize", "&i32", "[(&[i32], &i32); 1]", "[(&[i32], &i32); 1]", "()", "()", "bool", "!", "[(&[i32], &i32); 1]", "(&[i32], &i32)", "&[i32]", "&mut i32 (Reborrow, MutableToSharedReference)", "!", "[(&[i32], &i32); 1]", "(&[i32], &i32)", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "&i32", "usize"]
      , Right ["[&[i32]; 0]", "[(&[i32], &i32); 1]", "(&[i32], &i32)", "[&[i32]; 0]", "&[i32]", "usize", "&i32", "[(&[i32], &i32); 1]", "[(&[i32], &i32); 1]", "bool", "[(&[i32], &i32); 1]", "(&[i32], &i32)", "&[i32]", "&mut i32 (Reborrow, MutableToSharedReference)", "[(&[i32], &i32); 1]", "(&[i32], &i32)", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "&i32", "usize"]
      , Right ["[&[i32]; 0]", "[[(&[i32], &i32); 1]; 2]", "[(&[i32], &i32); 1]", "(&[i32], &i32)", "[&[i32]; 0]", "&[i32]", "usize", "&i32", "[(&[i32], &i32); 1]", "(&[i32], &i32)", "[&[i32]; 0]", "&[i32]", "usize", "&i32", "[[(&[i32], &i32); 1]; 2]", "[[(&[i32], &i32); 1]; 2]", "bool", "[[(&[i32], &i32); 1]; 2]", "[(&[i32], &i32); 1]", "(&[i32], &i32)", "&[i32]", "&mut i32 (Reborrow, MutableToSharedReference)", "[(&[i32], &i32); 1]", "(&[i32], &i32)", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "&i32", "usize", "[[(&[i32], &i32); 1]; 2]", "[(&[i32], &i32); 1]", "(&[i32], &i32)", "&[i32]", "&mut i32 (Reborrow, MutableToSharedReference)", "[(&[i32], &i32); 1]", "(&[i32], &i32)", "&[i32]", "&i32"]
      ]

  test "a repetition takes nothing from the first element of an array of which nothing is expected" $
    signaturesAndBodiesOutcome "fn f(h: fn(), s: &[i32]) { let t = [[(h, s)], [(h, &[1]); 1]]; }"
      `shouldBe` rejectedWith (TypeMismatch (array (tuple [fnType EffectGeneral [] unit, ref (slice i32)]) 1) (array (tuple [fnType EffectGeneral [] unit, ref (array i32 1)]) 1) (spanAt 1 47))

  test "a later value that does not fit what is expected from outside or what the first value decided is a mismatch at its part" $
    map signaturesAndBodiesOutcome
      [ "fn f(h: fn(), s: &[i32]) { let t = [[(h, s), (h, s)], [{ return }, (h, 5)]]; }"
      , "fn f(c: bool, r: &i32) { let mut y = ([], r); y = loop { if c { break { return }; } break ([1; 0], 5); }; }"
      , "fn f(c: bool, s: &[i32], m: &mut i32, r: &i32, i: usize) { let mut v = []; let mut y = (v[i], r); y = if c { (&[1], m) } else { (s, r) }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (slice i32)) i32 (spanAt 1 72))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 100))
      , rejectedWith (TypeMismatch (ref (array i32 1)) (ref (slice i32)) (spanAt 1 130))
      ]

  -- `m` is used again after the assignment, so it must not have been moved.
  test "an if reborrows an exclusive reference in a branch when only a reference is known to be expected" $
    typesAndCoercionsInBody "fn f(c: bool, m: &mut i32, r: &i32) { let mut v = []; let mut i = 0; let mut y = &v[i]; y = if c { m } else { r }; let z: &mut i32 = m; }"
      `shouldBe` Right ["[i32; 0]", "usize", "&i32", "[i32; 0]", "i32", "usize", "&i32", "&i32", "bool", "&mut i32 (Reborrow, MutableToSharedReference)", "&i32", "&mut i32 (Reborrow)"]

  test "each element of an array of another length than the expected one must fit the expected element type" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let e: [i32; 2] = [true]; }"
      , "fn f(r: &i32) { let e = [[r, r], [true]]; }"
      , "fn f(a: &[i32; 2], b: &[i32; 3]) { let e: [&[i32]; 3] = [a, b]; }"
      , "fn f(a: &[i32; 2]) { let e: [&[i32]; 2] = [a]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 bool (spanAt 1 29))
      , rejectedWith (TypeMismatch (ref i32) bool (spanAt 1 35))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 3) (array (ref (slice i32)) 2) (spanAt 1 57))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 2) (array (ref (slice i32)) 1) (spanAt 1 43))
      ]

  test "each component of a tuple with another number of components than expected must fit the type at its position" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let e: (i32, i32) = (true, 1, 2); }"
      , "fn f() { let e: (i32, i32, i32) = (1, true); }"
      , "fn f(r: &i32) { let e = [(r, 1), (true, 1, 2)]; }"
      , "fn f() { let e: &(i32, i32) = &(true, 1, 2); }"
      , "fn f(a: &[i32; 2]) { let e: (&[i32], i32, i32) = (a, 1); }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 bool (spanAt 1 31))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 39))
      , rejectedWith (TypeMismatch (ref i32) bool (spanAt 1 35))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 33))
      , rejectedWith (TypeMismatch (tuple [ref (slice i32), i32, i32]) (tuple [ref (slice i32), i32]) (spanAt 1 50))
      ]

-- Reborrows (spec section 51). An exclusive reference that is not reborrowed is moved. As in Rust, the
-- place a value is used in decides which, not its type.
elementsRecordAReborrowBeforeTheirCoercions : TypeTables -> Bool
elementsRecordAReborrowBeforeTheirCoercions typeTables =
  case values typeTables.coercions of
    [[Reborrow, MutableToSharedReference, ArrayToSlice 2], [Reborrow, MutableToSharedReference, ArrayToSlice 2]] => True
    _ => False

-- A tuple or an array type with an open part that is expected of a `loop`. As in Rust, the first
-- `break` value decides the part, and the code after the `break` must fit it. Where other code
-- has decided the part before a `break` value, it is expected of that value.
openPartsDecidedByBreakValuesTests : List TestResult
openPartsDecidedByBreakValuesTests = Test.do
  test "the first break value decides an open part of the type expected of a loop for the code after the break" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, t: (i32, bool)) { for y in [] { let mut e = (y, 1); e = loop { if c { break (t, 1); } let z: i32 = (e.0).0; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut e = (y, 1); e = loop { if c { break (a, 1); } let z: &[i32] = e.0; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut e = [y]; e = loop { if c { break [a]; } let z: &[i32] = e[0]; }; } }"
      ] `shouldBe`
      [ Right ["[(i32, bool); 0]", "((i32, bool), i32)", "(i32, bool)", "i32", "((i32, bool), i32)", "((i32, bool), i32)", "()", "()", "bool", "!", "((i32, bool), i32)", "(i32, bool)", "i32", "(i32, bool)", "((i32, bool), i32)", "i32"]
      , Right ["[&[i32; 2]; 0]", "(&[i32; 2], i32)", "&[i32; 2]", "i32", "(&[i32; 2], i32)", "(&[i32; 2], i32)", "()", "()", "bool", "!", "(&[i32; 2], i32)", "&[i32; 2]", "i32", "(&[i32; 2], i32)", "&[i32; 2] (ArrayToSlice 2)"]
      , Right ["[&[i32; 2]; 0]", "[&[i32; 2]; 1]", "&[i32; 2]", "[&[i32; 2]; 1]", "[&[i32; 2]; 1]", "()", "()", "bool", "!", "[&[i32; 2]; 1]", "&[i32; 2]", "[&[i32; 2]; 1]", "&[i32; 2] (ArrayToSlice 2)", "usize"]
      ]

  test "the first break value decides an open part in a block, an if, a break around it, an array element and a nested array, and beside another open part" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut e = (y, 1); e = { loop { if c { break (a, 1); } let z: &[i32] = e.0; } }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut e = (y, 1); e = loop { if c { break { (a, 1) }; } let z: &[i32] = e.0; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut e = (y, 1); e = loop { if c { break if c { (a, 1) } else { (a, 2) }; } let z: &[i32] = e.0; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut e = (y, 1); e = loop { break { if c { break (a, 1); } let z: &[i32] = e.0; (a, 1) }; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut e = (y, 1); let t = [e, loop { if c { break (a, 1); } let z: &[i32] = e.0; }]; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut e = ([y], 1); e = loop { if c { break ([a], 1); } let z: &[i32] = (e.0)[0]; }; } }"
      , "fn f(c: bool, t: (i32, bool), a: &[i32; 2]) { for y in [] { for w in [] { let mut e = (y, w); e = loop { if c { break (t, a); } let z: i32 = (e.0).0; let x: &[i32] = e.1; }; } } }"
      ] `shouldBe` replicate 7 accepted

  test "a break value that never finishes or has an open type, as a whole or in the open part, leaves the part to other code, and so does a loop without a value" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut e = (y, 1); e = loop { if c { break return; } if c { break (a, 1); } let z: &[i32] = e.0; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut e = (y, 1); e = loop { if c { break { return }; } if c { break (a, 1); } let z: &[i32] = e.0; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut e = (y, 1); e = loop { if c { break (return, 1); } if c { break (a, 1); } let z: &[i32] = e.0; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut e = (y, 1); e = loop { if c { break ({ return }, 1); } if c { break (a, 1); } let z: &[i32] = e.0; }; } }"
      , "fn f(c: bool, a: &[i32; 2], i: usize) { let v = []; for y in [] { let mut e = (y, 1); e = loop { if c { break v[i]; } if c { break (a, 1); } let z: &[i32] = e.0; }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32], i: usize) { let v = []; for y in [] { let mut e = (y, 1); e = loop { if c { break (v[i], 1); } e = (s, 1); break (a, 1); }; } }"
      , "fn f() { for y in [] { let mut e = (y, 1); e = loop { }; e = (1, 1); } }"
      , "fn f() { for y in [] { let mut e = (y, 1); e = loop { break return; }; e = (1, 1); } }"
      ] `shouldBe` replicate 8 accepted

  test "code after the first break and a later break value must fit the open part that the break value decided" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for y in [] { let mut e = (y, 1); e = loop { if c { break (a, 1); } e = (s, 1); }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for y in [] { let mut e = [y]; e = loop { if c { break [a]; } e = [s]; }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for y in [] { let mut e = (y, 1); e = loop { if c { break return; } if c { break (a, 1); } e = (s, 1); }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for y in [] { let mut e = (y, 1); e = loop { if c { break (return, 1); } if c { break (a, 1); } e = (s, 1); }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for y in [] { let mut e = (y, 1); e = loop { if c { break (a, 1); } break (s, 1); }; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 115))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 109))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 138))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 143))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 117))
      ]

  test "a first break value of another shape or with another known part is a mismatch at that value" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, t: (i32, bool)) { for y in [] { let mut e = (y, 1); e = loop { if c { break (t, 1, 2); } break (t, 1); }; } }"
      , "fn f(c: bool, t: (i32, bool)) { for y in [] { let mut e = (y, 1); e = loop { if c { break 5; } break (t, 1); }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut e = [y]; e = loop { if c { break [a, a]; } break [a]; }; } }"
      , "fn f(c: bool, t: (i32, bool)) { for y in [] { let mut e = (y, 1); let _: i32 = e.1; let p = (t, 2u8); e = loop { if c { break p; } break (t, 1i32); }; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (tuple [tuple [i32, bool], i32]) (tuple [tuple [i32, bool], i32, i32]) (spanAt 1 91))
      , rejectedWith (TypeMismatch (tuple [unknown, i32]) i32 (spanAt 1 91))
      , rejectedWith (TypeMismatch (array unknown 1) (array (ref (array i32 2)) 2) (spanAt 1 86))
      , rejectedWith (TypeMismatch (tuple [tuple [i32, bool], i32]) (tuple [tuple [i32, bool], u8]) (spanAt 1 127))
      ]

  test "functions in an open part are joined, also after a break value that decides nothing and beside a part that the first break value decides" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let mut e = (y, 1); e = loop { if c { break return; } if c { break (k, 1); } break (h, 1); }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn(), i: usize) { let v = []; for y in [] { let mut e = (y, 1); e = loop { if c { break v[i]; } if c { break (k, 1); } break (h, 1); }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn(), a: &[i32; 2]) { for y in [] { for w in [] { let mut e = (y, w); e = loop { if c { break (k, a); } let z: &[i32] = e.1; break (h, a); }; } } }"
      , "fn f(c: bool, k: classical fn(), h: fn(), a: &[i32; 2]) { for y in [] { for w in [] { let mut e = (y, w); e = loop { if c { break ([k], a); } let z: &[i32] = e.1; break ([h], a); }; } } }"
      ] `shouldBe` replicate 4 accepted

  -- A later value may need a greater effect, so the function is known only when the loop ends.
  test "a function leaves its open part undecided for the code after the break, but the parts beside it are decided" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, k: classical fn(), h: fn(), a: &[i32; 2], s: &[i32]) { for y in [] { for w in [] { let mut e = (y, w); e = loop { if c { break (k, a); } e.1 = s; break (h, a); }; } } }"
      , "fn f(c: bool, h: fn()) { for y in [] { let mut e = (y, 1); e = loop { if c { break (h, 1); } (e.0)(); }; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 158))
      , rejectedWith (CannotInferType (spanAt 1 44))
      ]

  test "a first break value that is open at its break decides the open part, also when it turns out to be a function, so a later one may not have a greater effect" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, h: fn(), i: usize) { let v = []; let x = v[i]; for y in [] { let mut g = (y, 1); g = loop { if c { break (x, 1); } let _: classical fn() = x; break (h, 1); }; } }"
      , "fn f(c: bool, h: fn(), i: usize) { let v = []; let x = v[i]; for y in [] { let mut g = [y]; g = loop { if c { break [x]; } let _: classical fn() = x; break [h]; }; } }"
      , "fn f(c: bool, i: usize, k: classical fn(), h: fn()) { let v = []; let w = []; let mut y = (v[i], 1); y = loop { if c { break (w[i], 1); } if c { break (k, 1); } break (h, 1); }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 164))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 158))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 169))
      ]

  test "a loop inside the first break value decides its own open part before the next break value is coerced" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, i: usize, b: [&[i32]; 1]) { for k in [] { let mut y = [(k, b[k]), (k, b[k])]; y = [loop { if c { break (i, loop { if c { break b[k]; } break b[k]; }); } break (i, &[1, 2]); }, (k, { return })]; let _: usize = k; } }"
      ] `shouldBe` [accepted]

  test "a later break value is coerced to the type that an annotation gave a first break value of open type" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool) { for (y, z) in [] { let mut e = (y, 1); e = loop { if c { break z; } let _: (&[i32], i32) = z; break (&[1], 1); }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = [y]; e = loop { if c { break z; } let _: [&[i32]; 1] = z; break [&[1]]; }; } }"
      , "fn f(c: bool, m: &mut i32) { for (y, z) in [] { let mut e = (y, 1); e = loop { if c { break z; } let _: (&i32, i32) = z; break (m, 1); }; } }"
      ] `shouldBe`
      [ Right ["[(&[i32], (&[i32], i32)); 0]", "(&[i32], i32)", "&[i32]", "i32", "(&[i32], i32)", "(&[i32], i32)", "()", "()", "bool", "!", "(&[i32], i32)", "(&[i32], i32)", "!", "(&[i32], i32)", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "i32"]
      , Right ["[(&[i32], [&[i32]; 1]); 0]", "[&[i32]; 1]", "&[i32]", "[&[i32]; 1]", "[&[i32]; 1]", "()", "()", "bool", "!", "[&[i32]; 1]", "usize", "[&[i32]; 1]", "!", "[&[i32]; 1]", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[(&i32, (&i32, i32)); 0]", "(&i32, i32)", "&i32", "i32", "(&i32, i32)", "(&i32, i32)", "()", "()", "bool", "!", "(&i32, i32)", "(&i32, i32)", "!", "(&i32, i32)", "&mut i32 (Reborrow, MutableToSharedReference)", "i32"]
      ]

  test "what other code decides after a break value of open type or one that never finishes reaches the parts of every later break value, also in a block, an if and a repetition" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2]) { for (y, z) in [] { let mut e = (y, 1); e = loop { if c { break z; } let _: (&[i32], i32) = e; break (a, 1); }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for (y, z) in [] { let mut e = (y, 1); e = loop { if c { break z; } let _: (&[i32], i32) = z; break { (a, 1) }; }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for (y, z) in [] { let mut e = (y, 1); e = loop { if c { break z; } let _: (&[i32], i32) = z; break if c { (a, 1) } else { (s, 1) }; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for (y, z) in [] { let mut e = (y, 1); e = loop { if c { break z; } let _: (&[i32], i32) = z; if c { break (a, 1); } break (&[1], 1); }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for (y, z) in [] { let mut e = (y, 1); e = loop { if c { break return; } if c { break z; } e = (s, 1); break (a, 1); }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for (y, z) in [] { let mut e = (y, 1); e = loop { if c { break (z, 1); } e = (s, 1); break (a, 1); }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for (y, z) in [] { let mut e = ([y], 1); e = loop { if c { break z; } let _: ([&[i32]; 1], i32) = z; break ([a], 1); }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for (y, z) in [] { let mut e = [y]; e = loop { if c { break z; } let _: [&[i32]; 1] = z; break [a; 1]; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for (y, z) in [] { let mut e = (y, 1); e = loop { if c { break z; } let _: ([&[i32]; 1], i32) = z; break ([a; 1], 1); }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for (y, z) in [] { let mut e = [y]; e = loop { if c { break z; } let _: [[&[i32]; 1]; 1] = z; break [[a]; 1]; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for (y, z) in [] { let mut e = ([y], 1); e = loop { if c { break z; } let _: ([&[i32]; 1], i32) = z; break ([a; 1], 1); }; } }"
      ] `shouldBe` replicate 11 accepted

  test "what the code before the first break decides reaches the parts of the break value, also in a block and beside an earlier array element" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for y in [] { let mut e = (y, 1); e = loop { e = (s, 1); if c { break (a, 1); } break (a, 1); }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut e = (y, 1); e = loop { let _: &[i32] = e.0; break (a, 1); }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for y in [] { let mut e = [y]; e = loop { e = [s]; break [a]; }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for y in [] { let mut e = (y, 1); e = loop { if c { break return; } e = (s, 1); break (a, 1); }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for y in [] { let mut e = (y, 1); e = loop { e = (s, 1); break { if c { break (a, 1); } (a, 1) }; }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for y in [] { let mut e = (y, 1); let t = [e, loop { e = (s, 1); break (a, 1); }]; } }"
      ] `shouldBe` replicate 6 accepted

  test "a later break value that does not fit what other code decided is a mismatch, and so is a repetition inside another one, which takes nothing from a type that was open when the loop began" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for (y, z) in [] { let mut e = (y, 1); e = loop { if c { break z; } let _: (&[i32; 2], i32) = z; break (s, 1); }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for y in [] { let mut e = (y, 1); e = loop { e = (a, 1); break (s, 1); }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for (y, z) in [] { let mut e = (y, 1); let p = (a, 1); e = loop { if c { break z; } let _: (&[i32], i32) = z; break p; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for (y, z) in [] { let mut e = [y]; e = loop { if c { break z; } let _: [[&[i32]; 1]; 1] = z; break [[a; 1]; 1]; }; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 146))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 106))
      , rejectedWith (TypeMismatch (tuple [ref (slice i32), i32]) (tuple [ref (array i32 2), i32]) (spanAt 1 147))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 1) (array (ref (array i32 2)) 1) (spanAt 1 132))
      ]

  test "functions are joined after a break value of open type and after an assignment in the loop, unless an annotation decides the effect" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, k: classical fn(), h: fn()) { for (y, z) in [] { let mut e = (y, 1); e = loop { if c { break z; } if c { break (k, 1); } break (h, 1); }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for (y, z) in [] { let mut e = (y, 1); e = loop { if c { break z; } let _: (fn(), i32) = z; break (k, 1); }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let mut e = (y, 1); e = loop { e = (h, 1); break (k, 1); }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn(), a: &[i32; 2]) { for (y, z) in [] { for w in [] { let mut e = (y, w); e = loop { if c { break z; } let _: &[i32] = e.1; if c { break (k, a); } break (h, a); }; } } }"
      , "fn f(c: bool, h: fn()) { for (y, z) in [] { let mut e = (y, 1); e = loop { if c { break z; } let _: (classical fn(), i32) = z; break (h, 1); }; } }"
      ] `shouldBe`
      [ accepted
      , accepted
      , accepted
      , accepted
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 135))
      ]

-- A tuple or an array type with an open part that is expected of an `if`, a `loop` or a borrow. As in
-- Rust, the first value decides the part while its own parts are checked, so what an earlier part
-- decides reaches a later one.
openPartsDecidedByPartsOfFirstValueTests : List TestResult
openPartsDecidedByPartsOfFirstValueTests = Test.do
  test "the first branch of an if, the first break value, the operand of a borrow and the branches of a later array element decide an open part for the parts after it" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = if c { (i, &[1]) } else { (i, &[1, 2]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = loop { break (i, &[1]); }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = &(k, b[k]); t = &(i, &[1]); } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let t = [(i, b[k]), if c { (k, &[1]) } else { (k, &[1]) }]; } }"
      ] `shouldBe`
      [ Right ["[usize; 0]", "(usize, &[i32])", "usize", "[&[i32]; 1]", "&[i32]", "usize", "(usize, &[i32])", "(usize, &[i32])", "bool", "(usize, &[i32])", "usize", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "(usize, &[i32])", "usize", "&[i32; 2] (ArrayToSlice 2)", "[i32; 2]", "i32", "i32"]
      , Right ["[usize; 0]", "(usize, &[i32])", "usize", "[&[i32]; 1]", "&[i32]", "usize", "(usize, &[i32])", "(usize, &[i32])", "!", "(usize, &[i32])", "usize", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[usize; 0]", "&(usize, &[i32])", "(usize, &[i32])", "usize", "[&[i32]; 1]", "&[i32]", "usize", "&(usize, &[i32])", "&(usize, &[i32])", "(usize, &[i32])", "usize", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      , Right ["[usize; 0]", "[(usize, &[i32]); 2]", "(usize, &[i32])", "usize", "[&[i32]; 1]", "&[i32]", "usize", "(usize, &[i32])", "bool", "(usize, &[i32])", "usize", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32", "(usize, &[i32])", "usize", "&[i32; 1] (ArrayToSlice 1)", "[i32; 1]", "i32"]
      ]

  test "an open part is decided beside a function, where it stands twice in the type and behind a reference" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, b: [&[i32]; 1], i: usize, h: fn()) { for k in [] { let t = [(h, k, b[k]), if c { (h, i, &[1]) } else { (h, i, &[1, 2]) }]; } }"
      , "fn f(c: bool, h: fn(), s: &[i32]) { for y in [] { let t = [(h, y, y), if c { (h, s, &[1]) } else { (h, s, &[1]) }]; } }"
      , "fn f(c: bool, s: &[i32]) { for y in [] { let mut t = (y, y); t = if c { (s, &[1]) } else { (&[1], s) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let t = [&(i, b[k]), &(k, &[1])]; } }"
      ] `shouldBe` replicate 4 accepted

  test "an open part is decided in a block, a nested if, an if chain, several break values, a borrow of each and a borrowed array expected to be a slice" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = if c { { (i, &[1]) } } else { (i, &[1, 2]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = if c { if c { (i, &[1]) } else { (i, &[1]) } } else { (i, &[1, 2]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = if c { (i, &[1]) } else if c { (i, &[1, 2]) } else { (i, b[0]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = loop { if c { break (i, &[1]); } break (i, &[1, 2]); }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = loop { break { (i, &[1]) }; }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = loop { break if c { (i, &[1]) } else { (i, &[1, 2]) }; }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = &(k, b[k]); t = &{ (i, &[1]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = &(k, b[k]); t = &if c { (i, &[1]) } else { (i, &[1, 2]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = &(k, b[k]); t = &loop { break (i, &[1]); }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = &[(k, b[k])][0..1]; t = &[(i, &[1])]; } }"
      ] `shouldBe` replicate 10 accepted

  test "an array, a repetition, a tuple and a variable that holds one decide an open part inside them, and the part after them may be inside an array" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = ([k], b[k]); t = if c { ([i], &[1]) } else { ([i], &[1, 2]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = ([k], b[k]); t = if c { ([i; 1], &[1]) } else { ([i; 1], &[1, 2]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let p = [i]; let mut t = ([k], b[k]); t = if c { (p, &[1]) } else { (p, &[1, 2]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = ((k, 1), b[k]); t = if c { ((i, 1), &[1]) } else { ((i, 1), &[1, 2]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let p = (i, 1); let mut t = ((k, 1), b[k]); t = if c { (p, &[1]) } else { (p, &[1, 2]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let p = [i]; let mut t = ([k], b[k]); t = if c { ({ p }, &[1]) } else { ({ p }, &[1, 2]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = [(k, b[k])]; t = if c { [(i, &[1])] } else { [(i, &[1, 2])] }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = [(k, b[k])]; t = if c { [(i, &[1]); 1] } else { [(i, &[1, 2]); 1] }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, [b[k]]); t = if c { (i, [&[1]]) } else { (i, [&[1, 2]]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, [b[k]]); t = if c { (i, [&[1]; 1]) } else { (i, [&[1, 2]; 1]) }; } }"
      ] `shouldBe` replicate 10 accepted

  test "a branch or a break value that never finishes or has an open type leaves the open parts to the next one" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, b: [&[i32]; 1], i: usize, a: &[i32; 2]) { for k in [] { let mut t = ([k], b[k]); t = if c { return } else { ([i], a) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize, a: &[i32; 2]) { for k in [] { let mut t = ([k], b[k]); t = if c { if c { return } else { ([i], a) } } else { ([i], b[k]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = loop { if c { break return; } break (i, &[1]); }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let v = []; let mut t = (k, b[k]); t = if c { (v[i], return) } else { (i, &[1]) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for (k, v) in [] { let mut t = (k, b[k]); t = loop { if c { break v; } break (i, &[1]); }; } }"
      ] `shouldBe` replicate 5 accepted

  test "the first branch decides the open part for the code inside the next one, also where it is a variable, a block or the first part of a block" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2]) { for y in [] { let p = [a]; let mut t = [y]; t = if c { p } else { let w: &[i32] = t[0]; p }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let p = (a, 1); let mut t = (y, 1); t = if c { p } else { let w: &[i32] = t.0; p }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let p = (a, 1); let mut t = (y, 1); t = if c { { p } } else { let w: &[i32] = t.0; p }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let p = (a, 1); let mut t = (y, 1); t = { if c { p } else { let w: &[i32] = t.0; (a, 1) } }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut t = (y, 1); t = if c { (a, 1) } else { let w: &[i32] = t.0; (a, 1) }; } }"
      ] `shouldBe` replicate 5 accepted

  test "the first break value of a borrowed loop decides a referenced type that is open as a whole, unless it is a function" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut t = &y; t = &loop { if c { break a; } let w: &[i32] = *t; break a; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut t = &y; t = &loop { if c { break (a, 1); } let w: &[i32] = t.0; break (a, 1); }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut t = (&y, 1); t = (&loop { if c { break a; } let w: &[i32] = *(t.0); break a; }, 1); } }"
      , "fn f(c: bool) { for y in [] { let mut t = &y; let v = [&y, &loop { t = &(&[1, 2][0..1]); break &[1, 2]; }]; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let mut t = &y; t = &loop { if c { break k; } break h; }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let mut t = &y; t = &{ if c { k } else { h } }; } }"
      ] `shouldBe` replicate 6 accepted

  test "what other code decides of a first break value of open type decides the open part for the next one, in a loop that is borrowed, in an if, in a block, in a break value, a part of a tuple and a later array element" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { for (y, z) in [] { let mut e = &[y]; e = &loop { if c { break z; } let _: [&[i32]; 1] = z; break [&[1]]; }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = &(y, 1); e = &loop { if c { break z; } let _: (&[i32], i32) = z; break (&[1], 1); }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = [y]; e = if c { loop { if c { break z; } let _: [&[i32]; 1] = z; break [&[1]]; } } else { [&[1]] }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = [y]; e = if c { return } else { loop { if c { break z; } let _: [&[i32]; 1] = z; break [&[1]]; } }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = &[y]; e = &if c { loop { if c { break z; } let _: [&[i32]; 1] = z; break [&[1]]; } } else { [&[1, 2]] }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = &[y]; e = &{ loop { if c { break z; } let _: [&[i32]; 1] = z; break [&[1]]; } }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = ([y], 1); e = if c { (loop { if c { break z; } let _: [&[i32]; 1] = z; break [&[1]]; }, 1) } else { ([&[1]], 1) }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = [y]; e = loop { break loop { if c { break z; } let _: [&[i32]; 1] = z; break [&[1]]; }; }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = &[y]; e = &loop { break loop { if c { break z; } let _: [&[i32]; 1] = z; break [&[1]]; }; }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let t = [&[y], &loop { if c { break z; } let _: [&[i32]; 1] = z; break [&[1]]; }]; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = &[y]; e = &loop { if c { break { z }; } let _: [&[i32]; 1] = z; break [&[1]]; }; } }"
      ] `shouldBe` replicate 11 accepted

  test "what other code decides of the open part itself, or of a part of the first break value, reaches the next one in the same way" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { for (y, z) in [] { let mut e = &[y]; e = &loop { if c { break z; } let _: &[i32] = y; break [&[1]]; }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = &[y]; e = &loop { if c { break z; } e = &[&[1, 2][0..1]]; break [&[1]]; }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = &[y]; e = &loop { if c { break z; } let _: [&[i32]; 1] = z; let w: &[i32] = y; break [&[1]]; }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = &(y, 1); e = &loop { if c { break (z, 1); } let _: &[i32] = z; break (&[1], 1); }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = (y, 1); e = if c { loop { if c { break (z, 1); } let _: &[i32] = z; break (&[1], 1); } } else { (&[1], 1) }; } }"
      ] `shouldBe` replicate 5 accepted

  test "a break value must fit what other code decided of an earlier one of open type, and other code must fit what the break value decided" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { for (y, z) in [] { let mut e = &[y]; e = &loop { if c { break z; } let _: [&[i32; 2]; 1] = z; break [&[1]]; }; } }"
      , "fn f(c: bool) { for (y, z) in [] { let mut e = &[y]; e = &loop { if c { break z; } if c { break [&[1]]; } let _: [&[i32]; 1] = z; break [&[1]]; }; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (array i32 2)) (ref (array i32 1)) (spanAt 1 118))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 1) (array (ref (array i32 1)) 1) (spanAt 1 128))
      ]

  test "functions are joined after a break value of open type in a borrowed loop, also where an annotation decides its type" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, k: classical fn()) { for (y, z) in [] { let mut e = &[y]; e = &loop { if c { break z; } let _: [fn(); 1] = z; break [k]; }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for (y, z) in [] { let mut e = &(y, 1); e = &loop { if c { break z; } if c { break (k, 1); } break (h, 1); }; } }"
      ] `shouldBe` replicate 2 accepted

  test "a later break value of a borrowed loop must fit the referenced type that the first one decided" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for y in [] { let mut t = &y; t = &loop { if c { break a; } break s; }; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (ref (array i32 2))) (ref (ref (slice i32))) (spanAt 1 76))
      ]

  test "a break value of a partly known type decides the open parts for the code after it, also as an array literal, a variable, a nested loop, a branch or an array element" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut t = &[y]; t = &loop { if c { break [a]; } let _: &[i32] = t[0]; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut t = &[y]; t = &loop { if c { break [a; 1]; } let _: &[i32] = t[0]; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut t = &[y]; t = &loop { if c { break { [a] }; } let _: &[i32] = t[0]; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let p = [a]; let mut t = &[y]; t = &loop { if c { break p; } let _: &[i32] = t[0]; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let p = (a, 1); let mut t = &(y, 1); t = &loop { if c { break p; } let _: &[i32] = t.0; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut t = &[[y]]; t = &loop { if c { break [[a]]; } let _: &[i32] = t[0][0]; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut t = &[y]; t = &loop { if c { break loop { break [a]; }; } let _: &[i32] = t[0]; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut t = [y]; t = loop { break loop { if c { break [a]; } let _: &[i32] = t[0]; }; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut t = [y]; t = if c { loop { if c { break [a]; } let _: &[i32] = t[0]; } } else { [a] }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let t = [&[y], &loop { if c { break [a]; } let _: &[i32] = y; }]; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut t = [&[y]]; t = [&loop { if c { break [a]; } let _: &[i32] = t[0][0]; }]; } }"
      ] `shouldBe` replicate 11 accepted

  test "a later break value decides the open parts that the earlier ones left open" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut t = &[y]; t = &loop { if c { break [a]; } if c { break [a]; } let _: &[i32] = t[0]; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut t = &[y]; t = &loop { if c { break return; } if c { break [a]; } let _: &[i32] = t[0]; }; } }"
      , "fn f(c: bool, a: &[i32; 2]) { for y in [] { let mut t = &[y]; t = &loop { if c { break [return]; } if c { break [a]; } let _: &[i32] = t[0]; }; } }"
      ] `shouldBe` replicate 3 accepted

  test "a later break value and an assignment must fit what an array literal or a variable in a break value decided" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for y in [] { let mut t = &[y]; t = &loop { if c { break [a]; } break [s]; }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for y in [] { let mut t = &[y]; t = &loop { if c { break [a]; } t = &[s]; break [a]; }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for y in [] { let p = [a]; let mut t = &[y]; t = &loop { if c { break p; } break [s]; }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for y in [] { let p = [a, a]; let mut t = [y]; t = loop { if c { break p; } let _: &[i32] = t[0]; }; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 113))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 112))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 124))
      , rejectedWith (TypeMismatch (array unknown 1) (array (ref (array i32 2)) 2) (spanAt 1 113))
      ]

  -- Rust joins no function effects here, so it rejects all of these but the third one.
  test "a break value in an array, in a variable or after an earlier one leaves a function to the join with the later values" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let mut t = &[y]; t = &loop { if c { break [k]; } break [h]; }; } }"
      , "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let p = [k]; let mut t = &[y]; t = &loop { if c { break p; } break [h]; }; } }"
      , "fn f(c: bool, h: fn(), k: classical fn()) { for (x, y) in [] { let mut t = (h, y, y); t = loop { if c { break (k, h, k); } if c { break (k, k, x); } break (k, k, h); }; let _: fn() = x; } }"
      , "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let mut t = (y, 1); t = if c { loop { if c { break (k, 1); } break (return, 1); } } else { (h, 1) }; } }"
      ] `shouldBe` replicate 4 accepted

  test "a later branch is coerced to the types that the first one gave the open parts" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, b: [&[i32]; 1], i: usize, s: &[i32], a: &[i32; 2]) { for k in [] { let mut t = ([k], b[k]); t = if c { ([i], a) } else { ([i], s) }; } }"
      , "fn f(c: bool, s: &[i32], a: &[i32; 2]) { for y in [] { let mut t = (y, y); t = if c { (s, a) } else { (a, s) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize, s: &[i32], a: &[i32; 2]) { for k in [] { let mut t = (k, b[k]); t = if c { (i, a) } else { (i, if c { &[1] } else { s }) }; } }"
      , "fn f(c: bool, s: &[i32], a: &[i32; 2]) { for y in [] { let mut t = (y, 1); t = if c { (s, 1) } else { (a, 1) }; } }"
      , "fn f(c: bool, s: &[i32], a: &[i32; 2]) { for y in [] { let mut t = (y, y); t = if c { ([s], [a]) } else { ([s], [a]) }; } }"
      ] `shouldBe` replicate 5 accepted

  test "a part that does not fit the type which an earlier part, the first branch or the code before decided is a mismatch at that part" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, s: &[i32], a: &[i32; 2]) { for y in [] { let mut t = (y, y); t = if c { (a, s) } else { (a, s) }; } }"
      , "fn f(c: bool, s: &[i32], a: &[i32; 2]) { for y in [] { let mut t = (y, y); t = if c { (a, a) } else { (s, a) }; } }"
      , "fn f(c: bool, s: &[i32], a: &[i32; 2]) { for y in [] { let mut t = (y, y); t = if c { ([s], [a; 1]) } else { ([s], [a; 1]) }; } }"
      , "fn f(c: bool, i: usize) { for y in [] { let mut t = (y, y); t = if c { (i, true) } else { (i, i) }; } }"
      , "fn f(c: bool, i: usize) { for y in [] { let mut t = (y, y); t = loop { break (i, true); }; } }"
      , "fn f(c: bool, i: usize) { for y in [] { let mut t = &(y, y); t = &(i, true); } }"
      , "fn f(c: bool, i: usize) { for y in [] { let p = [i]; let mut t = ([y], y); t = if c { (p, true) } else { (p, i) }; } }"
      , "fn f(c: bool, m: &mut i32, r: &i32) { for y in [] { let mut t = (y, 1); t = if c { (m, 1) } else { (r, 1) }; } }"
      , "fn f(c: bool, b: [&[i32]; 1], i: usize) { for k in [] { let mut t = (k, b[k]); t = loop { if c { break (return, &[1]); } break (i, &[1, 2]); }; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 91))
      , rejectedWith (TypeMismatch (ref (array i32 2)) (ref (slice i32)) (spanAt 1 104))
      , rejectedWith (TypeMismatch (array (ref (slice i32)) 1) (array (ref (array i32 2)) 1) (spanAt 1 93))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 76))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 82))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 71))
      , rejectedWith (TypeMismatch usize bool (spanAt 1 91))
      , rejectedWith (TypeMismatch (refMut i32) (ref i32) (spanAt 1 101))
      , rejectedWith (TypeMismatch (ref (array i32 1)) (ref (slice i32)) (spanAt 1 73))
      ]

  -- Unlike in Rust, functions are joined to the least effect that allows them all.
  test "a function leaves its open part to the join with the later values, also beside a part that the first value decides and in an array of open element type" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let mut t = (y, 1); t = if c { (k, 1) } else { (h, 1) }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let mut t = (y, 1); t = loop { if c { break (k, 1); } break (h, 1); }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let mut t = &(y, 1); t = &if c { (k, 1) } else { (h, 1) }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let mut t = [y]; t = if c { [k; 1] } else { [h; 1] }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let mut t = (y, y); t = if c { (k, k) } else { (h, h) }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let mut t = ([y], 1); t = if c { ([k], 1) } else { ([h], 1) }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn(), b: [&[i32]; 1], i: usize) { for (y, n) in [] { let mut t = (y, n, b[n]); t = if c { (k, i, &[1]) } else { (h, i, &[1, 2]) }; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let t = [(h, []), if c { (h, [k; 0]) } else { (h, [h; 0]) }]; }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { let t = [(h, []), loop { if c { break (h, [k; 0]); } break (h, [h; 0]); }]; }"
      ] `shouldBe` replicate 9 accepted

  -- The parts share one type, and functions are joined only with those of another value.
  test "two functions of different effects do not fit two parts of the same open type, in a later value or in an assigned tuple" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let t = [(h, y, y), (h, k, h)]; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let t = [(h, (y, y)), (h, (k, h))]; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let mut t = (y, y); t = (k, h); } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 86))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 89))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 87))
      ]

  test "a later part of an open type that the first value repeats may have a smaller effect than the part which decided it, also in a tuple, an array, an if, a block, a break value and a third element" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let t = [(h, y, y), (h, h, k)]; } }"
      , "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let t = [(h, y, y, y), (h, h, k, k)]; } }"
      , "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let t = [(h, y, [y]), (h, h, [k])]; } }"
      , "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let t = [(h, [y], y), (h, [h], k)]; } }"
      , "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let t = [(h, (y, y)), (h, (h, k))]; } }"
      , "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let t = [(h, y, y), (h, (h, 1), (k, 1))]; } }"
      , "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let t = [(h, y, y), (h, [h], [k])]; } }"
      , "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let t = [(h, y, y), if c { (h, h, k) } else { (h, h, k) }]; } }"
      , "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let t = [(h, y, y), { (h, h, k) }]; } }"
      , "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let t = [(h, y, y), (h, h, k), (h, k, k)]; } }"
      , "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let t = loop { if c { break (h, y, y); } break (h, h, k); }; } }"
      , "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let t = [(h, y, y), (h, h, k)]; (t[0].2)(); } }"
      ] `shouldBe` replicate 12 accepted

  test "such a part may not have a greater effect, also in a tuple or an array" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let t = [(h, y, y), (h, (k, 1), (h, 1))]; } }"
      , "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let t = [(h, y, [y]), (h, k, [h])]; } }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 92))
      , rejectedWith (TypeMismatch (fnType EffectClassical [] unit) (fnType EffectGeneral [] unit) (spanAt 1 89))
      ]

  -- The parts of a variable are typed before, so the two values are joined. Rust rejects all three programs.
  test "a variable that holds functions of different effects is joined with a first value that repeats an open type" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let p = (h, h, k); let t = [(h, y, y), p]; } }"
      , "fn f(c: bool, h: fn(), k: classical fn()) { for y in [] { let p = (h, k); let t = [(y, y), p]; } }"
      , "fn f(c: bool, k: classical fn(), h: fn()) { for y in [] { let p = (h, k, h); let t = [(h, y, y), p]; } }"
      ] `shouldBe` replicate 3 accepted

  test "a branch whose part never finishes or has an open type leaves the part to the join of the functions in the later branches" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, h: fn(), k: classical fn(), i: usize) { for y in [] { let v = []; let mut t = (y, 1); t = if c { (v[i], 1) } else if c { (k, 1) } else { (h, 1) }; } }"
      , "fn f(c: bool, h: fn(), k: classical fn(), i: usize) { for y in [] { let mut t = (y, 1); t = if c { (return, 1) } else if c { (k, 1) } else { (h, 1) }; } }"
      , "fn f(c: bool, h: fn(), k: classical fn(), i: usize) { for y in [] { let mut t = (y, 1); t = if c { (return, 1) } else if c { (h, 1) } else { (k, 1) }; } }"
      ] `shouldBe` replicate 3 accepted

  test "an owned qubit fits an open part of an expected type, and the parts beside it are coerced" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { for k in [] { let q = qalloc(); let mut t = &(k, 1); t = &(q, 1); } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for k in [] { let q = qalloc(); let mut t = &(k, s); t = &(q, a); } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for k in [] { let q = qalloc(); let p = qalloc(); let mut t = &(k, s); t = &if c { (q, a) } else { (p, &[1]) }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for k in [] { let q = qalloc(); let p = qalloc(); let mut t = (k, s); t = if c { (q, a) } else { (p, &[1]) }; } }"
      , "fn f(c: bool, a: &[i32; 2], s: &[i32]) { for k in [] { let q = qalloc(); let p = qalloc(); let mut t = (k, s); t = loop { if c { break (q, a); } break (p, &[1]); }; } }"
      ] `shouldBe` replicate 5 accepted

-- The type of a first value that holds neither a reference nor an open part. Nothing coerces to
-- such a type, but, as in Rust, a later value takes it, so it may decide an open type in that
-- value, and an error is reported at the part that does not fit.
firstValueWithoutReferencesTests : List TestResult
firstValueWithoutReferencesTests = Test.do
  test "the type of the first value decides the operand of a - or a ! in a later value" $
    map typesAndCoercionsInBody
      [ "fn f(i: usize) { let w = []; let t = [1i32, { -{ w[i] } }]; }"
      , "fn f(i: usize) { let w = []; let t = [1i32, loop { break -{ w[i] }; }]; }"
      , "fn f(c: bool, i: usize) { let w = []; let t = [true, if c { !{ w[i] } } else { c }]; }"
      , "fn f(i: usize) { let w = []; let t = [(1i32, 1), (-{ w[i] }, 1)]; }"
      , "fn f(i: usize) { let w = []; let t = [[1i32, 2], [-{ w[i] }, 2]]; }"
      , "fn f(c: bool, i: usize) { let w = []; let t = loop { if c { break 1i32; } break -{ w[i] }; }; }"
      ] `shouldBe`
      [ Right ["[i32; 0]", "[i32; 2]", "i32", "i32", "i32", "i32", "[i32; 0]", "i32", "usize"]
      , Right ["[i32; 0]", "[i32; 2]", "i32", "i32", "!", "i32", "i32", "[i32; 0]", "i32", "usize"]
      , Right ["[bool; 0]", "[bool; 2]", "bool", "bool", "bool", "bool", "bool", "[bool; 0]", "bool", "usize", "bool"]
      , Right ["[i32; 0]", "[(i32, i32); 2]", "(i32, i32)", "i32", "i32", "(i32, i32)", "i32", "i32", "[i32; 0]", "i32", "usize", "i32"]
      , Right ["[i32; 0]", "[[i32; 2]; 2]", "[i32; 2]", "i32", "i32", "[i32; 2]", "i32", "i32", "[i32; 0]", "i32", "usize", "i32"]
      , Right ["[i32; 0]", "i32", "()", "()", "bool", "!", "i32", "!", "i32", "i32", "[i32; 0]", "i32", "usize"]
      ]

  test "the type of the first value decides the angle type of a call of turns in a part of a later value" $
    map typesAndCoercionsInBody
      [ "fn f(x: angle64) { let t = [x, { turns(1, 4) }]; }"
      , "fn f(x: angle64) { let t = [x, loop { break turns(1, 4); }]; }"
      , "fn f(x: angle64, c: bool) { let t = [x, if c { turns(1, 4) } else { x }]; }"
      , "fn f(x: angle64) { let t = [(x, 1), (turns(1, 4), 1)]; }"
      , "fn f(x: angle64) { let t = [x, -{ turns(1, 4) }]; }"
      ] `shouldBe`
      [ Right ["[angle64; 2]", "angle64", "angle64", "classical fn(i64, i64) -> angle64", "angle64", "i64", "i64"]
      , Right ["[angle64; 2]", "angle64", "angle64", "!", "classical fn(i64, i64) -> angle64", "angle64", "i64", "i64"]
      , Right ["[angle64; 2]", "angle64", "angle64", "bool", "classical fn(i64, i64) -> angle64", "angle64", "i64", "i64", "angle64"]
      , Right ["[(angle64, i32); 2]", "(angle64, i32)", "angle64", "i32", "(angle64, i32)", "classical fn(i64, i64) -> angle64", "angle64", "i64", "i64", "i32"]
      , Right ["[angle64; 2]", "angle64", "angle64", "angle64", "classical fn(i64, i64) -> angle64", "angle64", "i64", "i64"]
      ]

  test "a call of turns that is itself a later value takes the angle type of the first value" $
    map typesAndCoercionsInBody
      [ "fn f(x: angle64) { let t = [x, turns(1, 4)]; }"
      , "fn f(x: angle64) { let t = [return, x, turns(1, 4)]; }"
      , "fn f(x: angle64, c: bool) { let t = loop { if c { break x; } break turns(1, 4); }; }"
      , "fn f(x: angle32) { let t = [x, turns(1, 4)]; }"
      ] `shouldBe`
      [ Right ["[angle64; 2]", "angle64", "classical fn(i64, i64) -> angle64", "angle64", "i64", "i64"]
      , Right ["[angle64; 3]", "!", "()", "angle64", "classical fn(i64, i64) -> angle64", "angle64", "i64", "i64"]
      , Right ["angle64", "()", "()", "bool", "!", "angle64", "!", "classical fn(i64, i64) -> angle64", "angle64", "i64", "i64"]
      , Right ["[angle32; 2]", "angle32", "classical fn(i64, i64) -> angle32", "angle32", "i64", "i64"]
      ]

  test "a call of turns behind a borrow or a -, before the angle, in a let or in a repetition stays an angle32" $
    map signaturesAndBodiesOutcome
      [ "fn f(x: angle64) { let t = [x, &turns(1, 4)]; }"
      , "fn f(x: angle64) { let t = [&x, &turns(1, 4)]; }"
      , "fn f(x: angle64) { let t = [x, -turns(1, 4)]; }"
      , "fn f(x: angle64) { let t = [turns(1, 4), x]; }"
      , "fn f(x: angle64) { let t = [x, { let y = turns(1, 4); y }]; }"
      , "fn f(x: angle64) { let t = [[x; 2], [turns(1, 4); 2]]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch angle64 (ref angle32) (spanAt 1 32))
      , rejectedWith (TypeMismatch (ref angle64) (ref angle32) (spanAt 1 33))
      , rejectedWith (TypeMismatch angle64 angle32 (spanAt 1 32))
      , rejectedWith (TypeMismatch angle32 angle64 (spanAt 1 42))
      , rejectedWith (TypeMismatch angle64 angle32 (spanAt 1 55))
      , rejectedWith (TypeMismatch (array angle64 2) (array angle32 2) (spanAt 1 37))
      ]

  test "the type of the first value reaches the branches of an if under a - or a !, which then cannot be references" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, r: &bool) { let t = [true, !if c { r } else { r }]; }"
      , "fn f(c: bool, r: &i32) { let t = [1, -if c { r } else { r }]; }"
      , "fn f(c: bool, r: &bool) { let t = [true, { !if c { r } else { r } }]; }"
      , "fn f(c: bool, r: &bool) { let t = [(true, 1), (!if c { r } else { r }, 1)]; }"
      , "fn f(c: bool, r: &bool) { let t = [true, loop { break !if c { r } else { r }; }]; }"
      , "fn f(c: bool, r: &bool) { let t = loop { if c { break true; } break !if c { r } else { r }; }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 50))
      , rejectedWith (TypeMismatch i32 (ref i32) (spanAt 1 46))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 52))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 56))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 63))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 77))
      ]

  test "a - or a ! in a later value reads through a reference in its own operand, and through one in an if that comes first or follows a value that never finishes" $
    map typesAndCoercionsInBody
      [ "fn f(c: bool, r: &bool) { let t = [true, !r]; }"
      , "fn f(c: bool, r: &bool) { let t = [true, !if c { *r } else { *r }]; }"
      , "fn f(c: bool, r: &bool) { let t = [!if c { r } else { r }, true]; }"
      , "fn f(c: bool, r: &bool) { let t = [return, !if c { r } else { r }]; }"
      , "fn f(c: bool, r: &bool) { let t = [{ return }, !if c { r } else { r }]; }"
      , "fn f(c: bool, r: &bool) { let t = loop { if c { break !if c { r } else { r }; } break true; }; }"
      ] `shouldBe`
      [ Right ["[bool; 2]", "bool", "bool", "&bool"]
      , Right ["[bool; 2]", "bool", "bool", "bool", "bool", "bool", "&bool", "bool", "&bool"]
      , Right ["[bool; 2]", "bool", "&bool", "bool", "&bool", "&bool", "bool"]
      , Right ["[bool; 2]", "!", "()", "bool", "&bool", "bool", "&bool", "&bool"]
      , Right ["[bool; 2]", "bool", "!", "()", "bool", "&bool", "bool", "&bool", "&bool"]
      , Right ["bool", "()", "()", "bool", "!", "bool", "&bool", "bool", "&bool", "&bool", "!", "bool"]
      ]

  test "a slice in a part of a later value is a mismatch with the type of the first value, and a later value that is a slice is an unsized value" $
    map signaturesAndBodiesOutcome
      [ "fn f(b: [i32; 5]) { let t = [1, { b[1..3] }]; }"
      , "fn f(b: [i32; 5], c: bool) { let t = [1, if c { b[1..3] } else { 2 }]; }"
      , "fn f(b: [i32; 5]) { let t = [1, b[1..3]]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 (slice i32) (spanAt 1 35))
      , rejectedWith (TypeMismatch i32 (slice i32) (spanAt 1 49))
      , rejectedWith (UnsizedValue (slice i32) (spanAt 1 33))
      ]

  test "functions are joined beside a part that the type of the first value decides" $
    map typesAndCoercionsInBody
      [ "fn f(k: classical fn(), h: fn(), i: usize) { let w = []; let t = [(k, 1i32), (h, { -{ w[i] } })]; }"
      , "fn f(k: classical fn(), h: fn(), c: bool) { let t = loop { if c { break (k, 1); } break (h, 2u8); }; }"
      , "fn f(k: classical fn(), h: fn()) { let t = [k, { h }]; }"
      ] `shouldBe`
      [ Right ["[i32; 0]", "[(general fn() -> (), i32); 2]", "(classical fn() -> (), i32)", "classical fn() -> ()", "i32", "(general fn() -> (), i32)", "general fn() -> ()", "i32", "i32", "i32", "[i32; 0]", "i32", "usize"]
      , Right ["(general fn() -> (), u8)", "()", "()", "bool", "!", "(classical fn() -> (), u8)", "classical fn() -> ()", "u8", "!", "(general fn() -> (), u8)", "general fn() -> ()", "u8"]
      , Right ["[general fn() -> (); 2]", "classical fn() -> ()", "general fn() -> ()", "general fn() -> ()"]
      ]

  test "a part beside a function that does not fit the type of the first value is a mismatch at that part" $
    map signaturesAndBodiesOutcome
      [ "fn f(h: fn()) { let t = [(h, 1i32), (h, { 2i64 })]; }"
      , "fn f(h: fn(), c: bool, r: &bool) { let t = [(h, true), (h, !if c { r } else { r })]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 i64 (spanAt 1 43))
      , rejectedWith (TypeMismatch bool (ref bool) (spanAt 1 68))
      ]

  test "a later value decides the type of a number literal in the first value" $
    map typesAndCoercionsInBody
      [ "fn f() { let t = [1, { 2u8 }, { 3 }]; }"
      , "fn f(c: bool) { let t = [1.5, if c { 2.5f32 } else { 3.5 }]; }"
      , "fn f() { let t = [(1, 2), (1u8, 2i64), (1, 2)]; }"
      , "fn f(c: bool) { let t = loop { if c { break 1; } break { 2u8 }; }; }"
      ] `shouldBe`
      [ Right ["[u8; 3]", "u8", "u8", "u8", "u8", "u8"]
      , Right ["[f32; 2]", "f32", "f32", "bool", "f32", "f32"]
      , Right ["[(u8, i64); 3]", "(u8, i64)", "u8", "i64", "(u8, i64)", "u8", "i64", "(u8, i64)", "u8", "i64"]
      , Right ["u8", "()", "()", "bool", "!", "u8", "!", "u8", "u8"]
      ]

  test "a later value that does not fit the type of the first value is a mismatch at the innermost value" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let t = [1i32, -{ true }]; }"
      , "fn f() { let t = [1i32, -loop { break 2i64; }]; }"
      , "fn f(c: bool) { let t = loop { if c { break 1i32; } break { 2i64 }; }; }"
      , "fn f(c: bool) { let t = loop { if c { break (1i32, 1); } break (2i64, 1); }; }"
      , "fn f(c: bool) { let t = [1i32, { if c { 2 } else { { 3i64 } } }]; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 bool (spanAt 1 28))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 39))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 61))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 65))
      , rejectedWith (TypeMismatch i32 i64 (spanAt 1 54))
      ]

reborrowTests : List TestResult
reborrowTests = Test.do
  test "a mutable reference is reborrowed where a reference is expected" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn inc(x: &mut i32) {} fn f(m: &mut i32) { inc(m); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn read(x: &i32) {} fn f(m: &mut i32) { read(m); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut i32) { let r: &mut i32 = m; let s: &i32 = n; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32) { let r: &mut i32; r = m; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32) -> &mut i32 { m }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut i32, o: &mut i32) { let t: (&mut i32, i32) = (m, 1); let a: [&mut i32; 2] = [n, o]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32, o: &mut i32) { let r: &mut i32 = { m }; let s: &mut i32 = if c { n } else { o }; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32) { let r: &mut i32 = loop { if c { break m; } break n; }; }")
    ) `shouldBe` (Right ["m"], Right ["m"], Right ["m", "n"], Right ["m"], Right ["m"], Right ["m", "n", "o"], Right ["m", "n", "o"], Right ["m", "n"])

  test "a mutable reference is moved where no type is expected" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32) { let r = m; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32) { let r = { m }; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32) { let t = (m, 1); }")
    ) `shouldBe` (Right [], Right [], Right [])

  test "a mutable reference is moved while the expected type or its own type is open" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut i32) { let mut r; r = m; r = n; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32) { let x; let r: &mut i32 = x; x = m; }")
    ) `shouldBe` (Right ["n"], Right ["m"])

  test "a function's argument in a place whose type is open when it is typed is moved" $
    ( bimap show numberOfReborrows (signaturesAndBodiesTables "fn g(x: &qbit, y: &qbit) {} fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); g(qs[!j], r); let _: &usize = j; }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn g(x: &qbit, y: &qbit) {} fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); g({ qs[!j] }, r); let _: &usize = j; }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn g(x: &qbit, y: &qbit) {} fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); g(if c { qs[!j] } else { q }, r); let _: &usize = j; }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn g(x: &qbit, y: &qbit) {} fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); g(loop { if c { break qs[!j]; } break q; }, r); let _: &usize = j; }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn g(x: &qbit, y: &qbit) {} fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); g(qs[!j], { let _: &usize = j; r }); }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn g(x: &qbit, y: &qbit) {} fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let v; v = q; g(v, r); }")
    ) `shouldBe` (Right 1, Right 1, Right 2, Right 2, Right 1, Right 2)

  test "an array reborrows the elements that a join coerces and the later ones" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut i32, o: &mut i32) { let a = [m, n, o]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut i32, s: &i32) { let a = [m, s]; let b = [s, n]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut i32, s: &i32) { let a = [m, n, s]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut [i32; 2], n: &mut [i32]) { let a = [m, n]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut [i32; 2], n: &mut [i32]) { let a = [n, m]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut &mut i32) { let a = [m, n]; }")
    ) `shouldBe` (Right ["n", "o"], Right ["m", "n"], Right ["m", "n"], Right ["m"], Right ["m"], Right ["n"])

  test "a part of a later array element is reborrowed" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut i32) { let a = [m, { n }]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32, o: &mut i32) { let a = [m, if c { n } else { o }]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut i32) { let a = [(m, 1), (n, 2)]; }")
    ) `shouldBe` (Right ["n"], Right ["n", "o"], Right ["n"])

  test "the branches of an if without an expected type are moved, also when they are coerced" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32) { let r = if c { m } else { n }; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, s: &i32) { let r = if c { m } else { s }; let t = if c { s } else { m }; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut [i32; 2], n: &mut [i32], o: &mut [i32]) { let r = if c { m } else if c { n } else { o }; }")
    ) `shouldBe` (Right [], Right [], Right [])

  test "every branch of an if is reborrowed where a reference is expected of it, also in a chain and when it is coerced" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32, o: &mut i32) { let r: &mut i32 = if c { m } else if c { n } else { o }; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut [i32; 2], n: &mut [i32], s: &[i32]) { let r: &[i32] = if c { m } else if c { s } else { n }; }")
    ) `shouldBe` (Right ["m", "n", "o"], Right ["m", "n"])

  test "a loop without an expected type reborrows every break value but the first" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32, o: &mut i32) { let r = loop { if c { break m; } if c { break n; } break o; }; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, s: &i32) { let r = loop { if c { break s; } break m; }; }")
    ) `shouldBe` (Right ["n", "o"], Right ["m"])

  test "a loop that is joined with earlier values also reborrows its first break value, unless those are all of type !" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32, o: &mut i32) { let r = [m, loop { if c { break n; } break o; }]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32, s: &i32) { let r = [m, loop { if c { break n; } break s; }]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32) { let r = [return, loop { if c { break m; } break n; }]; }")
    ) `shouldBe` (Right ["n", "o"], Right ["m", "n"], Right ["n"])

  test "a place that a break value gives through a block, an if or another loop is reborrowed once where a reference is expected of the loop" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32) { let r: &mut i32 = loop { break { m }; }; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32) { let r: &mut i32 = loop { break if c { m } else { n }; }; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32) { let r: &i32 = loop { if c { break m; } break loop { break n; }; }; }")
    ) `shouldBe` (Right ["m"], Right ["m", "n"], Right ["m", "n"])

  test "a qbit reference is reborrowed as a mutable one is, and a shared classical one is copied" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn h(q: &qbit) {} fn f(q: &qbit) { h(q); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(p: &qbit, q: &[&qbit; 2], r: &qbit) { let a = [p, r]; let b: &[&qbit] = q; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn read(x: &i32) {} fn f(s: &i32) { read(s); let t: &i32 = s; let a = [s, s]; }")
    ) `shouldBe` (Right ["q"], Right ["q", "r"], Right [])

  test "a reference whose referent is open when it is reborrowed may reach a qubit" $
    bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(w: &[qbit]) { let mut s = &[][0..0]; let mut t = &[][0..0]; t = s; s = w; }")
      `shouldBe` Right ["w", "s"]

  test "a reborrow comes before the coercions of the new reference" $
    bimap show elementsRecordAReborrowBeforeTheirCoercions (signaturesAndBodiesTables "fn f(xs: &mut [&mut [i32; 2]], s: &[i32]) { let r: &[i32] = xs[0]; let a = [xs[1], s]; }")
      `shouldBe` Right True

  test "a place of open expected type is moved, so it may be behind a shared reference for pass B" $
    signaturesAndBodiesOutcome "fn f(rs: &[&mut i32]) { let mut r; r = rs[0]; }" `shouldBe` accepted

-- The denominator of turns(n, d), which must be in 1..2^62 when it is constant
turnsDenominatorTests : List TestResult
turnsDenominatorTests = Test.do
  test "a constant turns denominator must be in 1..2^62" $
    map signaturesAndBodiesOutcome
      [ "fn f() { turns(1, 0); }"
      , "fn f() { turns(1, 4611686018427387905i64); }"
      , "const D: i32 = 0; fn f() { turns(1, D); }"
      , "fn f() { turns(1, 4611686018427387904i64); }"
      , "fn f() { turns(1, 1); }" ]
      `shouldBe`
      [ rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 19))
      , rejectedWith (TurnsDenominatorOutOfRange 4611686018427387905 (spanAt 1 19))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 37))
      , accepted
      , accepted ]

  test "a constant turns denominator is checked on a path that never runs" $
    map signaturesAndBodiesOutcome
      [ "fn f() { if false { turns(1, 0); } }"
      , "const A: angle32 = if false { turns(1, 0) } else { 0.5 };"
      , "const fn f() -> i32 { return 1; turns(1, 0); 2 }"
      , "const fn g(n: i32) -> i32 { if n == 0 { return 0; } turns(1, g(0)); 2 }" ]
      `shouldBe`
      [ rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 30))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 40))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 42))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 62)) ]

  test "a turns denominator that is not constant is only type checked" $
    map signaturesAndBodiesOutcome
      [ "fn f(d: i32) { turns(1, d); }"
      , "const fn f(d: i32) -> angle32 { turns(1, d) }"
      , "fn f() { turns(1, return); }"
      , "fn f() { loop { turns(1, { if true { break; } 0 }); } }" ]
      `shouldBe` replicate 4 accepted

  test "a turns denominator of any integer type must be in 1..2^62" $
    map signaturesAndBodiesOutcome
      [ "fn f() { turns(1, -4); }"
      , "fn f() { turns(1, 0u8); }"
      , "fn f() { turns(1, 170141183460469231731687303715884105728u128); }"
      , "fn f() { turns(1, 4611686018427387904u128); }" ]
      `shouldBe`
      [ rejectedWith (TurnsDenominatorOutOfRange (-4) (spanAt 1 19))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 19))
      , rejectedWith (TurnsDenominatorOutOfRange 170141183460469231731687303715884105728 (spanAt 1 19))
      , accepted ]

  test "a turns denominator may name a constant or a const function that is declared later" $
    map signaturesAndBodiesOutcome
      [ "fn f() { turns(1, D); } const D: i32 = 0;"
      , "fn f() { turns(1, none()); } const fn none() -> i32 { 0 }"
      , "fn f() { turns(1, D); } const D: i32 = 4;" ]
      `shouldBe`
      [ rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 19))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 19))
      , accepted ]

  test "a constant turns denominator is checked wherever the call is written" $
    map signaturesAndBodiesOutcome
      [ "const A: angle32 = turns(1, 0);"
      , "fn f() { let a: angle64 = turns(1, 0); }"
      , "fn f() -> angle64 { turns(1, 0) }"
      , "fn f(q: &qbit) { RX(turns(1, 0), q); }"
      , "fn f() { let a = [turns(1, 0); 2]; }"
      , "fn f() { turns(return, 0); }" ]
      `shouldBe`
      [ rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 29))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 36))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 30))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 30))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 28))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 24)) ]

  -- Evaluating these lengths never reaches the call of turns, so the check of all denominators reports it.
  test "a constant turns denominator inside an array length or a repeat count is checked" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let a = [0; { if false { turns(1, 0); } 3 }]; }"
      , "fn f() { let a: [i32; { if false { turns(1, 0); } 3 }] = [0; 3]; }"
      , "fn f(a: [i32; { if false { turns(1, 0); } 3 }]) { }" ]
      `shouldBe`
      [ rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 44))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 45))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 37)) ]

  test "the turns denominators of a body that waits for a constant are checked" $
    map signaturesAndBodiesOutcome
      [ "fn f() { turns(1, 0); let a: [i32; N] = [0; 1]; } const N: usize = 1;"
      , "fn f() { let a: [i32; N] = [0; 1]; turns(1, 0); } const N: usize = 1;"
      , "fn f() { let a = [0; { if false { turns(1, 0); } N }]; } const N: usize = 3;" ]
      `shouldBe`
      [ rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 19))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 45))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 44)) ]

  test "the other errors of all bodies are reported before a turns denominator out of range" $
    map signaturesAndBodiesOutcome
      [ "fn f() { turns(1, 0); let v = []; }"
      , "fn f() { turns(1, 0); } fn g() { let x: bool = 1; }" ]
      `shouldBe`
      [ rejectedWith (CannotInferType (spanAt 1 27))
      , rejectedWith (TypeMismatch bool i32 (spanAt 1 48)) ]

  test "the error for a turns denominator out of range names the range and the value" $
    signaturesAndBodiesOutcome "fn f() { turns(1, -4); }"
      `shouldBe` Left "Type error at test-fixture.rs:1:19: The denominator of 'turns' must be between 1 and 2^62, but is -4."

  test "of several turns denominators the first one that is checked is reported" $
    signaturesAndBodiesOutcome "fn f() { turns(1, { turns(1, 0); 5 }); turns(1, -1); }"
      `shouldBe` rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 30))

  test "a turns denominator is constant when it is computed from constants and calls of const functions" $
    map signaturesAndBodiesOutcome
      [ "const D: i32 = 4; fn f() { turns(1, (D - 4) as i64); }"
      , "const fn none() -> u8 { 0 } fn f() { turns(1, none()); }"
      , "fn f() { turns(1, { let d = 4; d - 4 }); }"
      , "fn f() { turns(1, loop { break 0; }); }"
      , "fn f() { turns(1, [4, 0][1]); }" ]
      `shouldBe`
      [ rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 37))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 47))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 19))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 19))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 19)) ]

  test "a turns denominator that reads or writes a local declared outside it is not constant" $
    map signaturesAndBodiesOutcome
      [ "fn f(d: i32) { turns(1, d - d); }"
      , "fn f(d: &i32) { turns(1, *d); }"
      , "fn f(d: i32) { turns(1, *&d); }"
      , "fn f(d: [i32; 2]) { turns(1, d[1]); }"
      , "fn f(d: (i32, i32)) { turns(1, d.0); }"
      , "fn f() { let d = 0; turns(1, d); }"
      , "fn f() { let mut d = 4; turns(1, { d = 0; d }); }"
      , "fn f() { let mut d = 4; turns(1, { d -= 4; d }); }" ]
      `shouldBe` replicate 8 accepted

  test "a turns denominator that jumps out of itself is not constant" $
    map signaturesAndBodiesOutcome
      [ "fn f() { turns(1, { return; 0 }); }"
      , "fn f(c: bool) { turns(1, if c { return } else { 0 }); }"
      , "fn f() { turns(1, { if true { return; } 0 }); }" ]
      `shouldBe` replicate 3 accepted

  test "a turns denominator is constant when the locals and jumps that it holds are never reached" $
    map signaturesAndBodiesOutcome
      [ "fn f(d: i32) { turns(1, if true { 0 } else { d }); }"
      , "fn f() { turns(1, { if false { return; } 0 }); }" ]
      `shouldBe`
      [ rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 25))
      , rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 19)) ]

  test "a turns denominator that constant evaluation rejects is not constant" $
    map signaturesAndBodiesOutcome
      [ "fn none() -> i32 { 0 } fn f() { turns(1, none()); }"
      , "fn f() { turns(1, { for i in 0..3 { } 0 }); }"
      , "fn f() { turns(1, 1 / 0); }"
      , "fn f() { turns(1, 2147483647i32 + 1); }"
      , "fn f() { turns(1, { let d: i32; d }); }" ]
      `shouldBe` replicate 5 accepted

  test "a turns denominator whose evaluation does not end is not constant" $
    signaturesAndBodiesOutcome "fn f() { turns(1, loop { }); }" `shouldBe` accepted

  test "a turns denominator out of range is reported after one that is not constant" $
    signaturesAndBodiesOutcome "fn f(d: i32) { turns(1, d); turns(1, 0); } fn g() { turns(1, -1); }"
      `shouldBe` rejectedWith (TurnsDenominatorOutOfRange 0 (spanAt 1 38))

-- Runtime prelude overloads (spec §6, §14, §65)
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
-- satisfies a required one when classical ≤ uncompsafe ≤ unitary ≤
-- {isometry, coisometry} ≤ general, and a join takes the least common effect.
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

-- Function components are invariant even where an ordinary call or return
-- permits a coercion (spec §9, §51, §53).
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

-- Each call of a gate held by a value chooses the type of each of its angle parameters
-- anew, independently of the other parameters.
aliasedAngleTests : List TestResult
aliasedAngleTests = Test.do
  test "a rotation alias independently accepts angle32 and angle64 calls" $
    signaturesAndBodiesOutcome "fn f(q: &qbit, a: angle32, b: angle64) { let rotate = RX; rotate(a, q); rotate(b, q); }"
      `shouldBe` accepted

  test "each angle of U3 can have a different representation" $
    signaturesAndBodiesOutcome "fn f(q: &qbit, a: angle32, p: param) { U3(a, 0.5, p, q); }"
      `shouldBe` accepted

  test "a U3 alias can change each angle representation at its next call" $
    signaturesAndBodiesOutcome "fn f(q: &qbit, a: angle32, p: param) { let rotate = U3; rotate(a, 0.5, p, q); rotate(p, a, 0.5, q); }"
      `shouldBe` accepted

-- As in Rust, every break takes part in its loop's type, whether or not it is
-- reachable. It also lets the loop finish, even after a statement that diverges,
-- unless its own value never finishes. A body that ends in a loop that no break
-- lets finish needs no result value, and is accepted.
unreachableBreakTests : List TestResult
unreachableBreakTests = Test.do
  test "a break after return is checked against the loop's expected type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { loop { return 1; break true; } }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 40))

  test "a break after continue is checked against the loop's expected type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { loop { continue; break true; } }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 40))

  test "a break after a break is checked against the loop's expected type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { loop { break 1; break true; } }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 39))

  test "an unreachable break still checks its operand's operators" $
    signaturesAndBodiesOutcome "fn f() -> i32 { loop { return 1; break true + false; } }"
      `shouldBe` rejectedWith (InvalidBinaryOperands "+" bool bool (spanAt 1 40))

  test "a break whose value never finishes is checked against the loop's expected type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { loop { break (break 1, true); } }"
      `shouldBe` rejectedWith (TypeMismatch i32 (tuple [never, bool]) (spanAt 1 30))

  -- The constant in this test and the next is cyclic, so waiting for it would be
  -- reported as CyclicDeclaration instead of the mismatch.
  test "a break value that never finishes is a mismatch before it waits for a constant declared later" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x: (i32, i32) = loop { break (5u8, { let a: [i32; N] = [0; N]; return 1 }); }; 0 } const N: usize = N;"
      `shouldBe` rejectedWith (TypeMismatch i32 u8 (spanAt 1 51))

  test "a break value that finishes is a mismatch before it waits for a constant declared later" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x: (i32, i32) = loop { break (5u8, { let a: [i32; N] = [0; N]; 1 }); }; 0 } const N: usize = N;"
      `shouldBe` rejectedWith (TypeMismatch i32 u8 (spanAt 1 51))

  test "a break in a block after continue determines the loop's type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let r = loop { continue; { break false; }; }; r }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 63))

  test "a break in a block after continue is checked against the loop's expected type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { loop { continue; let x: () = { break false; }; } }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 54))

  test "a break in an assigned value lets the loop finish even when the target returns" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let mut a = [0]; let x = loop { a[{ return 0; 0 }] = { break 1; }; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "a break in a compound-assigned value lets the loop finish even when the target returns" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let mut a = [0]; let x = loop { a[{ return 0; 0 }] += { break 1; 0 }; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "a break in an assignment's target lets the loop finish even when the value returns" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let mut a = [0]; let x = loop { a[{ break 1; 0 }] = { return 2; 1 }; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "a break in a compound assignment's target lets the loop finish even when the value returns" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let mut a = [0]; let x = loop { a[{ break 1; 0 }] += { return 2; 1 }; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "a break in an assignment's target lets a loop with an expected type finish even when the value returns" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let mut a = [0]; let x: i32 = loop { a[{ break 1; 0 }] = { return 2; 1 }; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "a break in a compound assignment's target lets the loop finish even when the value is a reference that returns" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let mut a = [0]; let x = loop { a[{ break 1; 0 }] += &{ return 2; 1 }; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "a break in an assignment's target lets the loop finish when the value may return" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let mut a = [0]; let x = loop { a[{ break 1; 0 }] = { if c { return 2; } 1 }; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 22))

  test "an earlier break lets the loop finish even when a later break's value never finishes" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let x = loop { if c { break 1; } break return 2; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 22))

  test "a break in the target of an assignment whose value returns takes part in its loop's type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let mut a = [0]; let x = loop { break 1; a[{ break true; 0 }] = { return 2; 1 }; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 68))

  test "a break of an inner loop does not let the outer loop finish" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x = loop { let y = loop { break 1; }; break return 2; }; }" `shouldBe` accepted

  test "a break of an inner loop with an expected type does not let the outer loop finish" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x = loop { let y: i32 = loop { break 1; }; break return 2; }; }" `shouldBe` accepted

  test "an earlier break lets the outer loop finish even when an inner loop never finishes" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let x = loop { if c { break 1; } let y = loop { return 2; }; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 22))

  test "an earlier break lets the outer loop finish even when an inner loop with an expected type never finishes" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let x = loop { if c { break 1; } let y: i32 = loop { return 2; }; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 22))

  test "an earlier break lets the outer loop finish even when an inner loop joined with an earlier value never finishes" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { loop { if c { break; } let a = [1, loop { return 1; }]; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 22))

  test "an earlier break of the outer loop does not let an inner loop finish whose only break value never finishes" $
    ( signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { loop { if c { break; } let y: i32 = { let x = loop { break return 1; }; }; } 2 }"
    , signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { loop { if c { break; } let y: i32 = { let a = [1, loop { break return 1; }]; }; } 2 }"
    , signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { loop { if c { break; } let y: i32 = { let x: i32 = loop { break return 1; }; }; } 2 }"
    ) `shouldBe` (accepted, accepted, accepted)

  test "a borrowed block, if or loop whose value never finishes takes the type that later code decides" $
    ( signaturesAndBodiesOutcome "fn f() { let r = &{ return }; let x: &i32 = r; }"
    , signaturesAndBodiesOutcome "fn f(c: bool) { let r = &if c { return; } else { return; }; let x: &i32 = r; }"
    , signaturesAndBodiesOutcome "fn f() { let r = &loop { break return; }; let x: &i32 = r; }"
    , signaturesAndBodiesOutcome "fn f() { let r = &return; let x: &i32 = r; }"
    ) `shouldBe`
      ( accepted
      , accepted
      , accepted
      , rejectedWith (TypeMismatch (ref i32) (ref never) (spanAt 1 41))
      )

  test "a loop is recorded as ! where a type is expected of it only when it has no break" $
    ( bimap show (\typeTables => length (filter (== i32) (values typeTables.expressionTypes)))
        (signaturesAndBodiesTables "fn f() { let x: i32 = loop { return; }; }")
    , bimap show (\typeTables => length (filter (== i32) (values typeTables.expressionTypes)))
        (signaturesAndBodiesTables "fn f() { let x: i32 = loop { break return; }; }")
    ) `shouldBe` (Right 0, Right 1)

  -- The 5 and the loop are the only expressions that can have the type i32.
  test "a loop between a value that never finishes and an integer takes the integer's type" $
    bimap show (\typeTables => length (filter (== i32) (values typeTables.expressionTypes)))
      (signaturesAndBodiesTables "fn f() { let a = [return, loop { break return; }, 5]; }")
      `shouldBe` Right 2

  test "a break in a reference compound-assigned after a target that diverges is checked against the loop's expected type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let mut a = [0]; loop { a[{ return 0; 0 }] += &{ break true; 0 }; } }"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 72))

  test "a break in a reference compound-assigned to a target that finishes lets the loop finish" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let mut a = [0]; let x = loop { a[0] += &{ break 1; 0 }; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  -- The constant is cyclic, so waiting for it would be reported as CyclicDeclaration.
  test "a break in a reference compound-assigned after a target that diverges is a mismatch before its value waits for a constant declared later" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let mut a = [0]; loop { a[{ return 0; 0 }] += &{ break true; let b: [i32; N] = [0; N]; 0 }; } } const N: usize = N;"
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 72))

  test "an unreachable break gives its loop the type of its value" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x = loop { return 1; break 2u8; }; let y: bool = x; 3 }"
      `shouldBe` rejectedWith (TypeMismatch bool u8 (spanAt 1 70))

  test "an unreachable bare break contributes unit to its loop's type" $
    signaturesAndBodiesOutcome "fn f() -> i32 { loop { return 1; break; } }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 34))

  test "an unreachable break value may be coerced to the loop's expected type" $
    signaturesAndBodiesOutcome "fn f(a: &[i32; 2]) -> i32 { let s: &[i32] = loop { return 1; break a; }; 2 }" `shouldBe` accepted

  test "an unreachable break lets its loop finish" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x = loop { return 1; break 2; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "an unreachable bare break lets its loop finish" $
    signaturesAndBodiesOutcome "fn f() -> i32 { loop { return 1; break; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "an unreachable break in a nested block lets its loop finish" $
    signaturesAndBodiesOutcome "fn f() -> i32 { loop { return 1; { break; } }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "an unreachable break lets a loop with an expected type finish" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x: i32 = loop { return 1; break 2; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "an unreachable break lets a loop joined with an earlier value finish" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x = [&1, loop { return 1; break &2; }]; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "a break whose value never finishes does not let its loop finish" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x = loop { break { return 1; 2 }; }; }" `shouldBe` accepted

  test "an unreachable break whose value never finishes does not let its loop finish" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x = loop { return 1; break return 2; }; }" `shouldBe` accepted

  test "a break whose value never finishes does not let a loop with an expected type finish" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x: i32 = loop { return 1; break { return 2; 3 }; }; }" `shouldBe` accepted

  test "a break whose value never finishes does not let a loop joined with an earlier value finish" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x = [&1, loop { return 1; break { return 2; &3 }; }]; }" `shouldBe` accepted

  test "a break whose value is a loop that finishes lets its loop finish" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x = loop { break loop { return 1; break 2; }; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "a break inside the value of another break that never finishes lets their loop finish" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let x = loop { break { if c { break 2; } return 1; }; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 22))

  test "a break inside the value of another break that never finishes lets their loop with an expected type finish" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let x: i32 = loop { break { if c { break 2; } return 1; }; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 22))

  test "a break inside the value of another break that never finishes lets their loop joined with an earlier value finish" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let x = [&1, loop { break { if c { break &2; } return 1; }; }]; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 22))

  test "a loop with an expected type and only unreachable breaks is recorded with that type" $
    bimap show (\typeTables => length (filter (== u8) (values typeTables.expressionTypes)))
      (signaturesAndBodiesTables "fn f() -> i32 { let x: u8 = loop { return 1; break 2; }; 3 }")
      `shouldBe` Right 2

  test "a break in a reference compound-assigned lets the loop finish even when the target returns" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let mut a = [0]; let x = loop { a[{ return 0; 0 }] += &{ break 1; 0 }; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "a break in a reference compound-assigned lets a loop with an expected type finish even when the target returns" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let mut a = [0]; let x: i32 = loop { a[{ return 0; 0 }] += &{ break 1; 0 }; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 15))

  test "an earlier break lets a loop with an expected type finish even when a later break's value never finishes" $
    signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { let x: i32 = loop { if c { break 1; } break return 2; }; }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 22))

  test "a later break lets the loop finish even when an earlier break's value never finishes" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) -> i32 { let x = loop { if c { break return 1; } break 2; }; }"
      , "fn f(c: bool) -> i32 { let x: i32 = loop { if c { break return 1; } break 2; }; }"
      , "fn f(c: bool) -> i32 { let x = [&1, loop { if c { break return 1; } break &2; }]; }"
      , "fn f(c: bool) -> i32 { if loop { if c { break return 1; } break true; } { }; }"
      , "fn f(c: bool) -> i32 { let x = loop { if c { break return 1; } break { if c { break 2; } return 3; }; }; }"
      ] `shouldBe` replicate 5 (rejectedWith (TypeMismatch i32 unit (spanAt 1 22)))

  test "several breaks whose values never finish do not let their loop finish" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) -> i32 { let x = loop { if c { break return 1; } break return 2; }; }"
      , "fn f(c: bool) -> i32 { let x: i32 = loop { if c { break return 1; } break return 2; }; }"
      , "fn f(c: bool) -> i32 { let x = [&1, loop { if c { break return 1; } break return 2; }]; }"
      , "fn f(c: bool) -> i32 { if loop { if c { break return 1; } break return 2; } { }; }"
      ] `shouldBe` replicate 4 accepted

  test "a loop in a condition finishes only when the value of one of its breaks does" $
    map signaturesAndBodiesOutcome
      [ "fn f() -> i32 { if loop { break return 1; } { }; }"
      , "fn f() -> i32 { if loop { return 1; break true; } { }; }"
      , "fn f(c: bool) -> i32 { if loop { break { if c { break true; } return 1; }; } { }; }"
      , "fn f(c: bool) -> i32 { if loop { if c { break true; } break return 1; } { }; }"
      , "fn f(c: bool) -> i32 { if !loop { if c { break true; } break return 1; } { }; }"
      ] `shouldBe`
      [ accepted
      , rejectedWith (TypeMismatch i32 unit (spanAt 1 15))
      , rejectedWith (TypeMismatch i32 unit (spanAt 1 22))
      , rejectedWith (TypeMismatch i32 unit (spanAt 1 22))
      , rejectedWith (TypeMismatch i32 unit (spanAt 1 22))
      ]

  test "a break of a while or a for does not let the loop around it finish" $
    ( signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { loop { while c { break; } }; }"
    , signaturesAndBodiesOutcome "fn f() -> i32 { loop { for i in 0..3 { break; } }; }"
    , signaturesAndBodiesOutcome "fn f(c: bool) -> i32 { loop { while c { loop { break; } } }; }"
    ) `shouldBe` (accepted, accepted, accepted)

  test "a break of the loop around a while or a for lets it finish, also from the value that the for iterates" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) -> i32 { loop { if c { break; } while c { break; } }; }"
      , "fn f(c: bool) -> i32 { loop { if c { break; } for i in 0..3 { break; } }; }"
      , "fn f(c: bool) -> i32 { loop { while c { } if c { break; } }; }"
      , "fn f() -> i32 { loop { for i in { break; 0..3 } { } }; }"
      ] `shouldBe`
      [ rejectedWith (TypeMismatch i32 unit (spanAt 1 22))
      , rejectedWith (TypeMismatch i32 unit (spanAt 1 22))
      , rejectedWith (TypeMismatch i32 unit (spanAt 1 22))
      , rejectedWith (TypeMismatch i32 unit (spanAt 1 15))
      ]

  test "a reference compound-assigned after a target that diverges may wait for a constant declared later" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let mut a = [0]; loop { a[{ return 0; 0 }] += &{ break 1; let b: [i32; N] = [0; N]; 0 }; } } const N: usize = 2;"
      `shouldBe` accepted

  test "a loop whose only break follows a compound assignment that diverges has the break's type" $
    signaturesAndBodiesOutcome "fn f() { let mut a = [0]; a[{ return; 0 }] += loop { a[{ return; 0 }] += 1; break 1; }; }" `shouldBe` accepted

  -- Each value is typed once. Typing it twice at every level would not finish at this depth.
  test "compound assignments nested in their own values are checked in one pass" $
    signaturesAndBodiesOutcome
      ("fn f(c: bool) { let mut a = [0]; let x = loop { "
        ++ concat (replicate 40 "a[{ return; 0 }] += { if c { break 1; } loop { ")
        ++ concat (replicate 40 "break 1; } }; ")
        ++ "break 1; }; }")
      `shouldBe` accepted

  test "a mismatch in loops nested in their own break values is found in one pass" $
    signaturesAndBodiesOutcome
      ("fn f(y: i32) { "
        ++ concat (replicate 40 "let x: i32 = loop { break { ")
        ++ "let z: i32 = true; "
        ++ concat (replicate 40 "y }; }; ")
        ++ "}")
      `shouldBe` rejectedWith (TypeMismatch i32 bool (spanAt 1 1149))

-- Indexing uses a range value, not only the range expression's syntax, and
-- an exclusive slice endpoint may equal the array length (spec §9).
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

invalidIterationOperandTests : List TestResult
invalidIterationOperandTests = Test.do
  test "a for loop over a value that is not iterable is rejected" $
    signaturesAndBodiesOutcome "fn f() { for i in 5 { } }"
      `shouldBe` rejectedWith (NotIterable i32 (spanAt 1 19))

  test "rev requires a range operand" $
    signaturesAndBodiesOutcome "fn f() { let r = rev(5); }"
      `shouldBe` rejectedWith (NotARange i32 (spanAt 1 22))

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
runBodyCheckTests : IO Bool
runBodyCheckTests =
  runTests $ concat
    [ literalTests
    , paramAndStringTests
    , excludedConstructTests
    , nameTests
    , letBindingTests
    , typeComparisonTests
    , blockTests
    , quantumUsageTests
    , operatorTests
    , operationWaitingForOperandTypeTests
    , assignmentTargetTests
    , compoundAssignmentTests
    , castTests
    , conditionalTests
    , loopTests
    , unreachableBreakTests
    , tupleTests
    , arrayTests
    , rangeTests
    , sliceTests
    , storedRangeIndexTests
    , patternTests
    , forLoopTests
    , invalidIterationOperandTests
    , constantInitializerTests
    , inferenceOccursCheckTests
    , referenceTests
    , dereferenceTests
    , coercionBoundaryTests
    , referenceJoinTests
    , constructSituationTests
    , partlyKnownExpectedTypeTests
    , expectedTypeWithHolesTests
    , openPartsDecidedByBreakValuesTests
    , openPartsDecidedByPartsOfFirstValueTests
    , firstValueWithoutReferencesTests
    , reborrowTests
    , callTests
    , functionValueTests
    , gateTypeTests
    , gateTests
    , functionJoinTests
    , effectOrderTests
    , callableComponentTests
    , memberTests
    , arrayLengthTypeTests
    , isolatedConstContextTests
    , turnsDenominatorTests
    , mathPreludeTests
    , gateAliasTests
    , contextualInferenceTests
    , aliasedAngleTests
    , controlTests
    , qubitAllocationTests
    , builtinTests
    , usizeTests
    ]
