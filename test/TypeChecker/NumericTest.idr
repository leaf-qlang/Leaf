module TypeChecker.NumericTest

import Data.Bits
import Data.List
import Data.Maybe
import Text.Bounds
import TestFramework

import Compiler.Frontend.Lexer.Error
import Compiler.Frontend.Lexer.Lexer
import Compiler.Frontend.Prelude
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.PreludeSignatures
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token

%default total

numericTestSpan : SourceSpan
numericTestSpan = MkSourceSpan "numeric-test.rs" (MkSourcePos 1 1) (MkSourcePos 1 2)

-- Whether the lexer reads the whole spelling as one float literal token.
lexesAsOneFloatLiteral : String -> Bool
lexesAsOneFloatLiteral spelling =
  case lexFile spelling of
    Right boundedTokens => map val boundedTokens == [TokFloatLitRaw spelling, TokEOF]
    Left _ => False

showingError : Either TypeError a -> Either String a
showingError (Left typeError) = Left (show typeError)
showingError (Right resultValue) = Right resultValue

integerResult : Either TypeError ConstValue -> Either String Integer
integerResult (Left typeError) = Left (show typeError)
integerResult (Right (ConstInteger resultValue)) = Right resultValue
integerResult (Right _) = Left "Expected integer constant"

booleanResult : Either TypeError ConstValue -> Either String Bool
booleanResult (Left typeError) = Left (show typeError)
booleanResult (Right (ConstBool resultValue)) = Right resultValue
booleanResult (Right _) = Left "Expected boolean constant"

usizeBinary : BinaryOperator -> Integer -> Integer -> Either String Integer
usizeBinary binaryOperator leftValue rightValue = integerResult (evalIntegerBinaryOperation binaryOperator TypPrimUsize leftValue TypPrimUsize rightValue numericTestSpan)

usizeOverflowError : Either String Integer
usizeOverflowError = Left (show (ArithmeticOverflow (LeafPrimitiveType TypPrimUsize) numericTestSpan))

mathClasses : String -> Maybe (List TypPrimName)
mathClasses mathFunctionName =
  case preludeSignature mathFunctionName of
    Just (MathSignature numericClasses _) => Just (map numericClassPrimitive numericClasses)
    _ => Nothing

-- the numeric classes c whose overload f(c) of a one-argument prelude function is const
constSingleArgumentClasses : String -> List TypPrimName
constSingleArgumentClasses preludeName =
  map numericClassPrimitive
    (filter (\argumentClass => isJust (constOperationOfPreludeFunCall preludeName [argumentClass]))
            everyNumericClass)

-- the numeric classes c whose overload f(c, c) of a two-argument prelude function is const
constSameClassPairClasses : String -> List TypPrimName
constSameClassPairClasses preludeName =
  map numericClassPrimitive
    (filter (\argumentClass => isJust (constOperationOfPreludeFunCall preludeName [argumentClass, argumentClass]))
            everyNumericClass)

-- every list of one or two numeric argument classes, in order
everyOneOrTwoArgumentClasses : List (List NumericClass)
everyOneOrTwoArgumentClasses =
  map (\argumentClass => [argumentClass]) everyNumericClass
    ++ concatMap (\leftClass => map (\rightClass => [leftClass, rightClass]) everyNumericClass) everyNumericClass

layoutResult : Either ArrayLayoutError Nat -> Either String Nat
layoutResult (Left (LayoutCountTooLarge _)) = Left "count"
layoutResult (Left (LayoutSizeTooLarge _)) = Left "size"
layoutResult (Right byteSize) = Right byteSize

export
runNumericTests : IO Bool
runNumericTests = runTests $ Test.do

  test "usize has the fixed 64-bit target range" $
    (integerBitWidth TypPrimUsize, integerBounds TypPrimUsize) `shouldBe`
      (Just 64, Just (0, 18446744073709551615))

  test "the usize maximum is the largest value of its bit width" $
    Just (the Integer (cast usizeMaximum)) `shouldBe` map snd (integerBounds TypPrimUsize)

  test "usize and u64 remain distinct types despite equal widths" $
    (LeafPrimitiveType TypPrimUsize == LeafPrimitiveType TypPrimU64) `shouldBe` False

  test "unconstrained integer literals keep the i32 default" $
    showingError (inferIntegerLiteral Nothing "42" numericTestSpan) `shouldBe` Right (TypPrimI32, 42)

  test "an expected usize type accepts literals beyond i32 and u32" $
    showingError (inferIntegerLiteral (Just TypPrimUsize) "4294967296" numericTestSpan) `shouldBe`
      Right (TypPrimUsize, 4294967296)

  test "a usize suffix accepts its maximum independently of context" $
    showingError (inferIntegerLiteral Nothing "18446744073709551615usize" numericTestSpan) `shouldBe`
      Right (TypPrimUsize, 18446744073709551615)

  test "the same large unsuffixed literal overflows the default i32" $
    showingError (inferIntegerLiteral Nothing "4294967296" numericTestSpan) `shouldBe`
      Left (show (IntegerLiteralOutOfRange 4294967296 (LeafPrimitiveType TypPrimI32) numericTestSpan))

  test "usize literal overflow identifies usize rather than object size" $
    showingError (inferIntegerLiteral Nothing "18446744073709551616usize" numericTestSpan) `shouldBe`
      Left (show (IntegerLiteralOutOfRange 18446744073709551616 (LeafPrimitiveType TypPrimUsize) numericTestSpan))

  test "a u64 suffix cannot be implicitly changed by usize context" $
    showingError (inferIntegerLiteral (Just TypPrimUsize) "3u64" numericTestSpan) `shouldBe`
      Left (show (TypeMismatch (LeafPrimitiveType TypPrimUsize) (LeafPrimitiveType TypPrimU64) numericTestSpan))

  test "a noninteger context does not become the integer literal type" $
    showingError (inferIntegerLiteral (Just TypPrimBool) "1" numericTestSpan) `shouldBe`
      Left (show (TypeMismatch (LeafPrimitiveType TypPrimBool) (LeafPrimitiveType TypPrimI32) numericTestSpan))

  test "an unsuffixed literal takes the bit type from its context" $
    (showingError (inferIntegerLiteral (Just TypPrimBit) "0" numericTestSpan),
     showingError (inferIntegerLiteral (Just TypPrimBit) "1" numericTestSpan)) `shouldBe`
      (Right (TypPrimBit, 0), Right (TypPrimBit, 1))

  test "a bit literal other than 0 and 1 is out of range" $
    showingError (inferIntegerLiteral (Just TypPrimBit) "2" numericTestSpan) `shouldBe`
      Left (show (IntegerLiteralOutOfRange 2 (LeafPrimitiveType TypPrimBit) numericTestSpan))

  test "an integer suffix does not become a bit" $
    showingError (inferIntegerLiteral (Just TypPrimBit) "1u8" numericTestSpan) `shouldBe`
      Left (show (TypeMismatch (LeafPrimitiveType TypPrimBit) (LeafPrimitiveType TypPrimU8) numericTestSpan))

  test "a negated literal is one signed number, so -128i8 is in range" $
    showingError (inferNegatedIntegerLiteral Nothing "128i8" numericTestSpan) `shouldBe` Right (TypPrimI8, -128)

  test "a negated literal in a signed context takes that type" $
    showingError (inferNegatedIntegerLiteral (Just TypPrimI8) "128" numericTestSpan) `shouldBe` Right (TypPrimI8, -128)

  test "128i8 without negation is out of range" $
    showingError (inferIntegerLiteral Nothing "128i8" numericTestSpan) `shouldBe`
      Left (show (IntegerLiteralOutOfRange 128 (LeafPrimitiveType TypPrimI8) numericTestSpan))

  test "a negated literal below the signed minimum is out of range" $
    showingError (inferNegatedIntegerLiteral Nothing "129i8" numericTestSpan) `shouldBe`
      Left (show (IntegerLiteralOutOfRange (-129) (LeafPrimitiveType TypPrimI8) numericTestSpan))

  test "an unconstrained negated literal is an i32" $
    showingError (inferNegatedIntegerLiteral Nothing "7" numericTestSpan) `shouldBe` Right (TypPrimI32, -7)

  test "negating an unsigned or bit literal is invalid even for zero" $
    (showingError (inferNegatedIntegerLiteral (Just TypPrimUsize) "0" numericTestSpan),
     showingError (inferNegatedIntegerLiteral Nothing "1u8" numericTestSpan),
     showingError (inferNegatedIntegerLiteral (Just TypPrimBit) "1" numericTestSpan)) `shouldBe`
      (Left (show (InvalidUnaryOperand "-" (LeafPrimitiveType TypPrimUsize) numericTestSpan)),
       Left (show (InvalidUnaryOperand "-" (LeafPrimitiveType TypPrimU8) numericTestSpan)),
       Left (show (InvalidUnaryOperand "-" (LeafPrimitiveType TypPrimBit) numericTestSpan)))

  test "abs exists only for signed integers and floats" $
    mathClasses "abs" `shouldBe`
      Just [TypPrimI8, TypPrimI16, TypPrimI32, TypPrimI64, TypPrimI128, TypPrimF32, TypPrimF64]

  test "min and max include usize" $
    (map (elem TypPrimUsize) (mathClasses "min"), map (elem TypPrimUsize) (mathClasses "max")) `shouldBe`
      (Just True, Just True)

  test "the other math functions are overloaded over f32 and f64 only" $
    all (\mathFunctionName => mathClasses mathFunctionName == Just [TypPrimF32, TypPrimF64])
      ["sin", "cos", "tan", "asin", "acos", "atan", "exp", "ln", "log2", "log10", "sqrt", "floor", "ceil", "round"]
      `shouldBe` True

  test "turns accepts a numerator and a denominator of any integer type" $
    (case preludeSignature "turns" of
       Just (TurnsSignature numericClasses) => Just (map numericClassPrimitive numericClasses)
       _ => Nothing)
      `shouldBe` Just [ TypPrimI8, TypPrimI16, TypPrimI32, TypPrimI64, TypPrimI128
                      , TypPrimU8, TypPrimU16, TypPrimU32, TypPrimU64, TypPrimU128, TypPrimUsize ]

  test "every prelude name has a signature except phase, which is excluded with qstate" $
    filter (isNothing . preludeSignature) preludeFunctionNames `shouldBe` ["phase"]

  test "abs, floor, ceil and round are const for exactly the overloads they have" $
    map (\mathFunctionName => Just (constSingleArgumentClasses mathFunctionName)) ["abs", "floor", "ceil", "round"]
      `shouldBe` map mathClasses ["abs", "floor", "ceil", "round"]

  test "min and max are const for exactly the overloads they have, both arguments of one class" $
    map (\mathFunctionName => Just (constSameClassPairClasses mathFunctionName)) ["min", "max"]
      `shouldBe` map mathClasses ["min", "max"]

  test "min and max of two different classes have no const overload" $
    (constOperationOfPreludeFunCall "min" [NumericI32, NumericI64],
     constOperationOfPreludeFunCall "max" [NumericU8, NumericF32]) `shouldBe`
      (Nothing, Nothing)

  test "turns is const for a numerator and a denominator of any two integer classes" $
    all (\argumentClasses => isJust (constOperationOfPreludeFunCall "turns" argumentClasses))
      (concatMap (\numeratorClass => map (\denominatorClass => [numeratorClass, denominatorClass]) integerNumericClasses)
                 integerNumericClasses)
      `shouldBe` True

  test "turns with a float numerator or denominator has no const overload" $
    (constOperationOfPreludeFunCall "turns" [NumericF64, NumericI32],
     constOperationOfPreludeFunCall "turns" [NumericI32, NumericF32]) `shouldBe`
      (Nothing, Nothing)

  test "a wrong argument count has no const overload" $
    [ constOperationOfPreludeFunCall "abs" []
    , constOperationOfPreludeFunCall "abs" [NumericI32, NumericI32]
    , constOperationOfPreludeFunCall "min" [NumericI32]
    , constOperationOfPreludeFunCall "turns" [NumericI32]
    , constOperationOfPreludeFunCall "turns" [NumericF64]
    , constOperationOfPreludeFunCall "turns" [NumericI32, NumericI32, NumericI32] ] `shouldBe`
      [Nothing, Nothing, Nothing, Nothing, Nothing, Nothing]

  test "each const prelude function names its own operation" $
    [ constOperationOfPreludeFunCall "abs" [NumericI32]
    , constOperationOfPreludeFunCall "min" [NumericUsize, NumericUsize]
    , constOperationOfPreludeFunCall "max" [NumericF32, NumericF32]
    , constOperationOfPreludeFunCall "floor" [NumericF64]
    , constOperationOfPreludeFunCall "ceil" [NumericF32]
    , constOperationOfPreludeFunCall "round" [NumericF64]
    , constOperationOfPreludeFunCall "turns" [NumericU8, NumericI64] ] `shouldBe`
      [ Just ConstOperationAbs, Just ConstOperationMin, Just ConstOperationMax, Just ConstOperationFloor
      , Just ConstOperationCeil, Just ConstOperationRound, Just ConstOperationTurns ]

  test "the transcendental functions, Param and the gates are never const" $
    filter (\preludeName => any (\argumentClasses => isJust (constOperationOfPreludeFunCall preludeName argumentClasses))
                               everyOneOrTwoArgumentClasses)
      preludeFunctionNames `shouldBe`
      ["abs", "ceil", "floor", "max", "min", "round", "turns"]

  test "len is const in its only form" $
    constOperationOfBuiltinCall BuiltinLen NoOverload `shouldBe` Just ConstOperationLen

  test "len is the only const builtin" $
    filter (\builtin => any (\builtinForm => isJust (constOperationOfBuiltinCall builtin builtinForm))
                            [SingleQbit, SelectedQbits 2, QbitArray 2, NoOverload])
      [ BuiltinBarrier, BuiltinCtrl, BuiltinOn, BuiltinApply, BuiltinBasis, BuiltinClean, BuiltinDiscard
      , BuiltinIsolated, BuiltinLen, BuiltinMeasr, BuiltinProduct, BuiltinQAlloc, BuiltinReset, BuiltinRev
      , BuiltinTensor, BuiltinSeparable, BuiltinStabilized, BuiltinUncompute, BuiltinWeaken ]
      `shouldBe` [BuiltinLen]

  test "a u64 constant is not a valid usize count" $
    showingError (checkArrayLength (LeafPrimitiveType TypPrimU64) 3 numericTestSpan) `shouldBe`
      Left (show (IncorrectArrayLengthType (LeafPrimitiveType TypPrimU64) numericTestSpan))

  test "usize maximum is a valid count before object layout" $
    showingError (checkArrayLength (LeafPrimitiveType TypPrimUsize) 18446744073709551615 numericTestSpan) `shouldBe`
      Right 18446744073709551615

  test "negative evaluated counts are rejected" $
    showingError (checkArrayLength (LeafPrimitiveType TypPrimUsize) (-1) numericTestSpan) `shouldBe`
      Left (show (ArrayLengthTooLarge (-1) numericTestSpan))

  test "evaluated count overflow has a count diagnostic" $
    showingError (checkArrayLength (LeafPrimitiveType TypPrimUsize) 18446744073709551616 numericTestSpan) `shouldBe`
      Left (show (ArrayLengthTooLarge 18446744073709551616 numericTestSpan))

  test "usize arithmetic keeps all 64 bits" $
    usizeBinary BinaryAdd 4294967296 1 `shouldBe` Right 4294967297

  test "constant usize addition overflow is rejected" $
    usizeBinary BinaryAdd 18446744073709551615 1 `shouldBe` usizeOverflowError

  test "constant usize subtraction underflow is rejected" $
    usizeBinary BinarySubtract 0 1 `shouldBe` usizeOverflowError

  test "constant usize multiplication overflow is rejected" $
    usizeBinary BinaryMultiply 9223372036854775808 2 `shouldBe` usizeOverflowError

  test "usize division and remainder preserve unsigned values" $
    (usizeBinary BinaryDivide 18446744073709551615 2,
     usizeBinary BinaryRemainder 18446744073709551615 2) `shouldBe`
      (Right 9223372036854775807, Right 1)

  test "division by zero is reported" $
    usizeBinary BinaryDivide 5 0 `shouldBe` Left (show (DivisionByZeroInConstant numericTestSpan))

  test "remainder by zero is reported" $
    usizeBinary BinaryRemainder 5 0 `shouldBe` Left (show (DivisionByZeroInConstant numericTestSpan))

  test "signed division truncates toward zero and remainder retains dividend sign" $
    (integerResult (evalIntegerBinaryOperation BinaryDivide TypPrimI32 (-7) TypPrimI32 3 numericTestSpan),
     integerResult (evalIntegerBinaryOperation BinaryRemainder TypPrimI32 (-7) TypPrimI32 3 numericTestSpan)) `shouldBe`
      (Right (-2), Right (-1))

  test "signed minimum divided or remaindered by minus one overflows" $
    (integerResult (evalIntegerBinaryOperation BinaryDivide TypPrimI8 (-128) TypPrimI8 (-1) numericTestSpan),
     integerResult (evalIntegerBinaryOperation BinaryRemainder TypPrimI8 (-128) TypPrimI8 (-1) numericTestSpan)) `shouldBe`
      (Left (show (ArithmeticOverflow (LeafPrimitiveType TypPrimI8) numericTestSpan)),
       Left (show (ArithmeticOverflow (LeafPrimitiveType TypPrimI8) numericTestSpan)))

  test "usize unary negation is invalid even for zero" $
    integerResult (evalIntegerUnary UnaryNegate TypPrimUsize 0 numericTestSpan) `shouldBe`
      Left (show (InvalidUnaryOperand "-" (LeafPrimitiveType TypPrimUsize) numericTestSpan))

  test "usize complement is restricted to 64 bits" $
    integerResult (evalIntegerUnary UnaryLogicalNot TypPrimUsize 0 numericTestSpan) `shouldBe`
      Right 18446744073709551615

  test "logical not flips a bit" $
    (integerResult (evalIntegerUnary UnaryLogicalNot TypPrimBit 0 numericTestSpan),
     integerResult (evalIntegerUnary UnaryLogicalNot TypPrimBit 1 numericTestSpan)) `shouldBe`
      (Right 1, Right 0)

  test "logical not rejects a bit value outside 0 and 1" $
    integerResult (evalIntegerUnary UnaryLogicalNot TypPrimBit 2 numericTestSpan) `shouldBe`
      Left (show (InvalidUnaryOperand "!" (LeafPrimitiveType TypPrimBit) numericTestSpan))

  test "negating a bit is invalid" $
    integerResult (evalIntegerUnary UnaryNegate TypPrimBit 1 numericTestSpan) `shouldBe`
      Left (show (InvalidUnaryOperand "-" (LeafPrimitiveType TypPrimBit) numericTestSpan))

  test "usize bitwise operators retain the high bit" $
    (usizeBinary BinaryBitAnd 18446744073709551615 9223372036854775808,
     usizeBinary BinaryBitOr 9223372036854775808 1,
     usizeBinary BinaryBitXor 18446744073709551615 9223372036854775808) `shouldBe`
      (Right 9223372036854775808, Right 9223372036854775809, Right 9223372036854775807)

  test "usize right shift is logical and permits a differently typed shift count" $
    integerResult (evalIntegerBinaryOperation BinaryShiftRight TypPrimUsize 18446744073709551615 TypPrimI32 1 numericTestSpan) `shouldBe`
      Right 9223372036854775807

  test "left shifts discard high bits instead of overflowing on the result" $
    usizeBinary BinaryShiftLeft 9223372036854775808 1 `shouldBe` Right 0

  test "a shift by the target width overflows" $
    usizeBinary BinaryShiftLeft 1 64 `shouldBe` usizeOverflowError

  test "negative shift counts are rejected" $
    integerResult (evalIntegerBinaryOperation BinaryShiftRight TypPrimUsize 1 TypPrimI32 (-1) numericTestSpan) `shouldBe` usizeOverflowError

  test "ordinary usize arithmetic does not coerce u64 operands" $
    integerResult (evalIntegerBinaryOperation BinaryAdd TypPrimUsize 1 TypPrimU64 2 numericTestSpan) `shouldBe`
      Left (show (InvalidBinaryOperands "+" (LeafPrimitiveType TypPrimUsize) (LeafPrimitiveType TypPrimU64) numericTestSpan))

  test "usize ordering compares the full unsigned range" $
    booleanResult (evalIntegerBinaryOperation BinaryGreater TypPrimUsize 18446744073709551615 TypPrimUsize 9223372036854775807 numericTestSpan) `shouldBe`
      Right True

  test "narrowing usize casts truncate high bits" $
    showingError (castInteger TypPrimUsize TypPrimU8 257 numericTestSpan) `shouldBe` Right 1

  test "widening unsigned casts zero extend" $
    showingError (castInteger TypPrimU8 TypPrimUsize 255 numericTestSpan) `shouldBe` Right 255

  test "negative signed casts to usize sign extend before reinterpretation" $
    showingError (castInteger TypPrimI8 TypPrimUsize (-1) numericTestSpan) `shouldBe` Right 18446744073709551615

  test "same-width signed casts reinterpret the high bit" $
    showingError (castInteger TypPrimUsize TypPrimI64 18446744073709551615 numericTestSpan) `shouldBe` Right (-1)

  test "u128 to usize casts truncate to the target width" $
    showingError (castInteger TypPrimU128 TypPrimUsize 18446744073709551617 numericTestSpan) `shouldBe` Right 1

  test "float casts truncate toward zero" $
    showingError (castFloatToInteger TypPrimF64 TypPrimUsize 3.9 numericTestSpan) `shouldBe` Right 3

  test "negative floats saturate at usize minimum" $
    showingError (castFloatToInteger TypPrimF64 TypPrimUsize (-3.9) numericTestSpan) `shouldBe` Right 0

  test "out-of-range floats saturate at usize maximum" $
    showingError (castFloatToInteger TypPrimF64 TypPrimUsize 18446744073709551616.0 numericTestSpan) `shouldBe`
      Right 18446744073709551615

  test "the largest f64 below usize maximum is converted without saturation" $
    showingError (castFloatToInteger TypPrimF64 TypPrimUsize 18446744073709549568.0 numericTestSpan) `shouldBe`
      Right 18446744073709549568

  test "NaN casts to zero" $
    showingError (castFloatToInteger TypPrimF64 TypPrimUsize (0.0 / 0.0) numericTestSpan) `shouldBe` Right 0

  test "floating infinities saturate without host integer conversion" $
    (showingError (castFloatToInteger TypPrimF64 TypPrimUsize (1.0 / 0.0) numericTestSpan),
     showingError (castFloatToInteger TypPrimF64 TypPrimUsize (-1.0 / 0.0) numericTestSpan)) `shouldBe`
      (Right 18446744073709551615, Right 0)

  test "signed float casts truncate negative values toward zero" $
    showingError (castFloatToInteger TypPrimF64 TypPrimI32 (-3.9) numericTestSpan) `shouldBe` Right (-3)

  test "nonzero array layout is bounded in bytes by signed pointer maximum" $
    layoutResult (arrayLayoutSize 1 9223372036854775807) `shouldBe` Right 9223372036854775807

  test "a representable count may still exceed the object size bound" $
    layoutResult (arrayLayoutSize 1 9223372036854775808) `shouldBe` Left "size"

  test "element byte size contributes to array layout overflow" $
    layoutResult (arrayLayoutSize 8 1152921504606846976) `shouldBe` Left "size"

  test "zero-sized element arrays may have usize maximum elements" $
    layoutResult (arrayLayoutSize 0 18446744073709551615) `shouldBe` Right 0

  test "zero-sized arrays still require a representable count" $
    layoutResult (arrayLayoutSize 0 18446744073709551616) `shouldBe` Left "count"

  test "a float literal's value ignores digit separators and its type suffix" $
    map floatLiteralValue ["1_000.5", "1.5_f32", "5f32", "12E+99_f64"] `shouldBe`
      [Just 1000.5, Just 1.5, Just 5.0, Just 1.2e100]

  test "a float literal's exponent may be signed and contain separators" $
    map floatLiteralValue ["1.0e-3", "2E3", "2e+3", "1e_5"] `shouldBe`
      [Just 0.001, Just 2000.0, Just 2000.0, Just 100000.0]

  test "a float literal's digit separators may end a digit run and follow an exponent's sign" $
    map floatLiteralValue ["1_.5", "1.5_", "1__0.5", "1_e5", "1e+_5", "1e5_"] `shouldBe`
      [Just 1.5, Just 1.5, Just 10.5, Just 100000.0, Just 100000.0, Just 100000.0]

  test "a float literal rounds to the nearest f64, ties to even" $
    map floatLiteralValue ["9007199254740993f64", "9007199254740995f64"] `shouldBe`
      [Just 9007199254740992.0, Just 9007199254740996.0]

  test "a float literal beyond the f64 range is infinite and one below it is zero" $
    map floatLiteralValue ["1e400", "1e-400"] `shouldBe` [Just (1.0 / 0.0), Just 0.0]

  test "a spelling the lexer does not accept as a float literal has no value" $
    map floatLiteralValue ["5", "1.", ".5", "1e", "1e+", "1.5f16", "1.0.0", "0x1.0", ""] `shouldBe`
      [Nothing, Nothing, Nothing, Nothing, Nothing, Nothing, Nothing, Nothing, Nothing]

  test "a float literal's exact value is an unreduced significand and decimal exponent" $
    map floatLiteralExactValue ["1_000.5", "1.50", "12E+99_f64", "5f32", "1.0e-3", "0.5", "2.5e_1_0", "1_.5_", "1e-_5_"] `shouldBe`
      [Just (10005, -1), Just (150, -2), Just (12, 99), Just (5, 0), Just (10, -4), Just (5, -1), Just (25, 9), Just (15, -1), Just (1, -5)]

  test "a float literal's exact value keeps an exponent beyond every float range" $
    map floatLiteralExactValue ["1e99999999999999999999", "1e-400"] `shouldBe`
      [Just (1, 99999999999999999999), Just (1, -400)]

  test "a digit separator where the lexer allows none makes a float literal malformed" $
    let spellings = ["1.0f_32", "1e_+2", "1._5", "_1.0", "1.0f3_2", "1.0f32_", "1e_"]
    in (map floatLiteralValue spellings, map floatLiteralExactValue spellings) `shouldBe`
         ([Nothing, Nothing, Nothing, Nothing, Nothing, Nothing, Nothing], [Nothing, Nothing, Nothing, Nothing, Nothing, Nothing, Nothing])

  test "the float literal helpers accept exactly the spellings the lexer reads as one float literal" $
    let spellings = ["1.0", "1_000.5", "1_.5", "1__0.5", "1.5_", "1.5_f32", "5f32", "10_f64", "2E3", "1e_5",
                     "1e+_5", "1e5_", "1_e5", "1e5_f32", "1.0e-3", "12E+99_f64",
                     "1.0f_32", "1e_+2", "1._5", "_1.0", "1.0f3_2", "1.0f32_", "1e_", "5", "1.", ".5", "1e",
                     "1e+", "1.e5", "1.5f16", "1.0.0", "0x1.0", "1f64e5", ""]
        lexerAcceptance = map lexesAsOneFloatLiteral spellings
    in (map (isJust . floatLiteralValue) spellings, map (isJust . floatLiteralExactValue) spellings) `shouldBe`
         (lexerAcceptance, lexerAcceptance)

  test "an f32 literal rounds once from its exact decimal value, unlike a rounding through f64" $
    ( map (uncurry roundDecimalToFloat32) (floatLiteralExactValue "1.000000059604644785390625f32")
    , map roundDoubleToFloat32 (floatLiteralValue "1.000000059604644785390625") ) `shouldBe`
      (Just 1.00000011920928955078125, Just 1.0)

  test "an integer rounds once to f32, unlike a rounding through f64" $
    ( roundFractionToFloat32 1152921573326323713 1
    , roundDoubleToFloat32 (cast (the Integer 1152921573326323713)) ) `shouldBe`
      (1152921642045800448.0, 1152921504606846976.0)

  test "a value halfway between two f32 values rounds to the even one" $
    map (\numerator => roundFractionToFloat32 numerator 16777216) [16777217, 16777219] `shouldBe`
      [1.0, 1.0000002384185791015625]

  test "f32 subnormals reach 2^-149 and half of it rounds to zero" $
    [ roundFractionToFloat32 1 (1 `shiftL` 149)
    , roundFractionToFloat32 3 (1 `shiftL` 151)
    , roundFractionToFloat32 1 (1 `shiftL` 150) ] `shouldBe`
      [1.401298464324817e-45, 1.401298464324817e-45, 0.0]

  test "an f32 magnitude of 2^128 - 2^103 or more is infinite" $
    [ roundFractionToFloat32 ((1 `shiftL` 128) - (1 `shiftL` 103) - 1) 1
    , roundFractionToFloat32 ((1 `shiftL` 128) - (1 `shiftL` 103)) 1
    , roundFractionToFloat32 (negate ((1 `shiftL` 128) - (1 `shiftL` 103))) 1 ] `shouldBe`
      [3.4028234663852886e38, 1.0 / 0.0, negate (1.0 / 0.0)]

  test "a negative value that rounds to f32 zero is -0.0" $
    [ 1.0 / roundFractionToFloat32 (-1) (1 `shiftL` 200)
    , 1.0 / roundDoubleToFloat32 (roundFractionToFloat32 (-1) (1 `shiftL` 200))
    , 1.0 / roundDecimalToFloat32 (-1) (-99999999999999999999) ] `shouldBe`
      [negate (1.0 / 0.0), negate (1.0 / 0.0), negate (1.0 / 0.0)]

  test "an f32 literal far beyond the f32 range is infinite or zero" $
    ( map (uncurry roundDecimalToFloat32) (floatLiteralExactValue "1e99999999999999999999f32")
    , map (uncurry roundDecimalToFloat32) (floatLiteralExactValue "1e-99999999999999999999f32")
    , map (uncurry roundDecimalToFloat32) (floatLiteralExactValue "3.4028235e38f32")
    , map (uncurry roundDecimalToFloat32) (floatLiteralExactValue "3.4028236e38f32") ) `shouldBe`
      (Just (1.0 / 0.0), Just 0.0, Just 3.4028234663852886e38, Just (1.0 / 0.0))

  -- 340282356779733661637539395458142568448 is 2^128 - 2^103.
  test "a float literal that rounds to an infinity of its type is out of range, and one that rounds to zero is not" $
    ( map (\spelling => mapFst show (checkFloatLiteralRange TypPrimF32 spelling numericTestSpan))
          ["340282356779733661637539395458142568447.9", "340282356779733661637539395458142568448.0", "1e-99999999999999999999"]
    , map (\spelling => mapFst show (checkFloatLiteralRange TypPrimF64 spelling numericTestSpan))
          ["1.7976931348623158e308", "1.7976931348623159e308", "1e-99999999999999999999"] ) `shouldBe`
      ( [Right (), Left (show (FloatLiteralOutOfRange "340282356779733661637539395458142568448.0" (LeafPrimitiveType TypPrimF32) numericTestSpan)), Right ()]
      , [Right (), Left (show (FloatLiteralOutOfRange "1.7976931348623159e308" (LeafPrimitiveType TypPrimF64) numericTestSpan)), Right ()] )

  test "a long float literal near 1 has its exact value and rounds to 1.0 in f32" $
    let fractionDigits = pack (replicate 29999 '0') ++ "1"
        literalText = "1." ++ fractionDigits
    in ( floatLiteralExactValue literalText
       , map (uncurry roundDecimalToFloat32) (floatLiteralExactValue literalText) ) `shouldBe`
         ( Just (cast ("1" ++ fractionDigits), -30000)
         , Just 1.0 )

  test "an f64 value rounds to the nearest f32 and NaN and infinities pass through" $
    let nan = 0.0 / 0.0
        roundedNan = roundDoubleToFloat32 nan
    in ( map roundDoubleToFloat32 [0.1, 16777217.0, 1.0e300, negate 1.0e-300, 1.0 / 0.0]
       , roundedNan == roundedNan ) `shouldBe`
         ([0.10000000149011612, 16777216.0, 1.0 / 0.0, 0.0, 1.0 / 0.0], False)

  test "a float remainder has the dividend's sign, even when it is zero" $
    ( map (uncurry floatRemainder) [(5.5, 2.0), (-5.5, 2.0), (5.5, -2.0)]
    , 1.0 / floatRemainder (-4.0) 2.0 ) `shouldBe`
      ([1.5, -1.5, 1.5], negate (1.0 / 0.0))

  -- dividend - divisor * trunc(dividend / divisor) makes the first 0.0, and
  -- the next two NaN, as their quotients overflow.
  test "a float remainder is exact, however far apart the operands' magnitudes are" $
    map (uncurry floatRemainder) [(0.1, 0.01), (1.0e308, 1.0e-300), (1.0, 5.0e-324), (1.5e-323, 1.0e-323)] `shouldBe`
      [3.469446951953614e-18, 3.0195000970293847e-301, 0.0, 5.0e-324]

  test "a float remainder is NaN for a NaN operand, an infinite dividend or a zero divisor, and the dividend for an infinite divisor" $
    let infinity = 1.0 / 0.0
        nan = 0.0 / 0.0
        negativeZero = floatRemainder (-4.0) 2.0
    in ( map (\(dividend, divisor) => let remainder = floatRemainder dividend divisor in remainder /= remainder)
             [(nan, 1.0), (1.0, nan), (infinity, 1.0), (negate infinity, 1.0), (1.0, 0.0), (1.0, negativeZero)]
       , floatRemainder 1.5 (negate infinity)
       , 1.0 / floatRemainder negativeZero 3.0 ) `shouldBe`
         ([True, True, True, True, True, True], 1.5, negate infinity)

  -- 1.0 divided by a zero shows the zero's sign.
  test "a float's absolute value drops the sign, that of -0.0 too, and keeps NaN" $
    let magnitudeOfNan = floatAbsoluteValue (0.0 / 0.0)
    in ( map floatAbsoluteValue [-1.75, 0.25, negate (1.0 / 0.0)]
       , 1.0 / floatAbsoluteValue (negate 0.0)
       , magnitudeOfNan == magnitudeOfNan ) `shouldBe`
         ([1.75, 0.25, 1.0 / 0.0], 1.0 / 0.0, False)

  test "the smaller and the larger of two floats ignore a NaN next to a number" $
    let nan = 0.0 / 0.0
        smallerOfNans = floatMinimum nan nan
        largerOfNans = floatMaximum nan nan
        operandPairs = [(-1.5, 2.0), (2.0, -1.5), (nan, 1.0), (1.0, nan), (negate (1.0 / 0.0), 3.0)]
    in ( map (uncurry floatMinimum) operandPairs
       , map (uncurry floatMaximum) operandPairs
       , smallerOfNans == smallerOfNans || largerOfNans == largerOfNans ) `shouldBe`
         ([-1.5, -1.5, 1.0, 1.0, negate (1.0 / 0.0)], [2.0, 2.0, 1.0, 1.0, 3.0], False)

  test "the smaller and the larger of 0.0 and -0.0 are the left operand" $
    let zeroPairs = [(0.0, negate 0.0), (negate 0.0, 0.0)]
    in (map (\zeros => 1.0 / uncurry floatMinimum zeros) zeroPairs, map (\zeros => 1.0 / uncurry floatMaximum zeros) zeroPairs) `shouldBe`
         ([1.0 / 0.0, negate (1.0 / 0.0)], [1.0 / 0.0, negate (1.0 / 0.0)])

  -- floor (x + 0.5) makes the sixth 1.0 and the seventh 4503599627370498.0.
  test "rounding goes to the nearest integral float, halfway cases away from zero" $
    map roundHalfAwayFromZero [1.25, 1.75, -1.75, 2.5, -2.5, 0.49999999999999994, 4503599627370497.0, 8388607.5] `shouldBe`
      [1.0, 2.0, -2.0, 3.0, -3.0, 0.0, 4503599627370497.0, 8388608.0]

  test "rounding keeps the sign of a negative value that rounds to zero, NaN and the infinities" $
    let roundedNan = roundHalfAwayFromZero (0.0 / 0.0)
    in ( map (\value => 1.0 / roundHalfAwayFromZero value) [-0.4, negate 0.0, 0.4]
       , map roundHalfAwayFromZero [1.0 / 0.0, negate (1.0 / 0.0)]
       , roundedNan == roundedNan ) `shouldBe`
         ([negate (1.0 / 0.0), negate (1.0 / 0.0), 1.0 / 0.0], [1.0 / 0.0, negate (1.0 / 0.0)], False)

  test "an angle is reduced modulo 4 pi into [-2 pi, 2 pi) and to lowest terms" $
    map (uncurry (angleFromFractionOfPi TypPrimAngle64)) [(2, 7), (6, 21), (2, 1), (-2, 1), (4, 1), (7, 2), (-7, 2), (0, 5)] `shouldBe`
      [(2, 7), (2, 7), (-2, 1), (-2, 1), (0, 1), (-1, 2), (1, 2), (0, 1)]

  -- The third fraction is 1/3 + 1/2^62, whose denominator is 3 * 2^62.
  test "an angle is exact for a denominator up to 2^62 in lowest terms, and then rounded to a step of its type" $
    let fractionsOfPi = [(1, 1 `shiftL` 62), (1 `shiftL` 62, 3 * (1 `shiftL` 62)), ((1 `shiftL` 62) + 3, 3 * (1 `shiftL` 62)), (2 * ((1 `shiftL` 62) + 1) - 1, (1 `shiftL` 62) + 1)]
    in (map (uncurry (angleFromFractionOfPi TypPrimAngle32)) fractionsOfPi, map (uncurry (angleFromFractionOfPi TypPrimAngle64)) fractionsOfPi) `shouldBe`
         ( [(1, 4611686018427387904), (1, 3), (715827883, 2147483648), (-2, 1)]
         , [(1, 4611686018427387904), (1, 3), (768614336404564651, 2305843009213693952), (9223372036854775807, 4611686018427387904)] )

  test "turns(n, d) is the exact fraction n / d of 2 pi, reduced modulo 4 pi" $
    map (\(numerator, denominator) => mapFst show (angleOfTurns TypPrimAngle32 numerator denominator numericTestSpan))
        [(1, 4), (-1, 4), (5, 4), (1, 1), (2, 1), (1, 7), (1, 4611686018427387904)] `shouldBe`
      map Right [(1, 2), (-1, 2), (-3, 2), (-2, 1), (0, 1), (2, 7), (1, 2305843009213693952)]

  test "the denominator of turns must be in 1..2^62" $
    map (\denominator => mapFst show (angleOfTurns TypPrimAngle64 1 denominator numericTestSpan)) [0, -4, 4611686018427387905] `shouldBe`
      map (\denominator => Left (show (TurnsDenominatorOutOfRange denominator numericTestSpan))) [0, -4, 4611686018427387905]

  test "an angle64 literal is rounded once from its exact decimal value, unlike a rounding through f64" $
    ( floatLiteralExactValue "1.07" >>= uncurry (roundDecimalToAngle TypPrimAngle64)
    , floatLiteralValue "1.07" >>= roundDoubleToAngle TypPrimAngle64 ) `shouldBe`
      (Just (24542209675872979, 72057594037927936), Just (1570701419255870747, 4611686018427387904))

  -- f64::MAX is about 2^1084 steps of pi / 2^62, so rounding it takes at least
  -- 1085 bits of pi. The second number's step count is the nearest of any f64 to
  -- the middle between two steps, about 2^-62.5 of a step away.
  test "an f64 of any magnitude is reduced modulo 4 pi and rounded to the nearest step" $
    ( map (roundDoubleToAngle TypPrimAngle64) [1.7976931348623157e308, -1.1534550763151215e237, 5.0e-324]
    , map (roundDoubleToAngle TypPrimAngle32) [1.7976931348623157e308, -1.1534550763151215e237, 5.0e-324] ) `shouldBe`
      ( [Just (143887565955188409, 144115188075855872), Just (-1530963283397269211, 4611686018427387904), Just (0, 1)]
      , [Just (1072045907, 1073741824), Just (-712910333, 2147483648), Just (0, 1)] )

  test "NaN and the infinities have no angle" $
    map (roundDoubleToAngle TypPrimAngle64) [0.0 / 0.0, 1.0 / 0.0, negate (1.0 / 0.0)] `shouldBe` [Nothing, Nothing, Nothing]

  -- Half a step of pi / 2^62 is about 3.406e-19.
  test "an angle literal below half a step is zero, however small" $
    map (\spelling => floatLiteralExactValue spelling >>= uncurry (roundDecimalToAngle TypPrimAngle64))
        ["3.4e-19", "3.5e-19", "9.9e-20", "1e-99999999999999999999", "0.0e99999999999999999999"] `shouldBe`
      [Just (0, 1), Just (1, 4611686018427387904), Just (0, 1), Just (0, 1), Just (0, 1)]

  test "an angle literal of 10^309 or more has no angle" $
    map (\spelling => floatLiteralExactValue spelling >>= uncurry (roundDecimalToAngle TypPrimAngle64))
        ["9.99e308", "1e309", "1e99999999999999999999"] `shouldBe`
      [Just (1145904474818601245, 1152921504606846976), Nothing, Nothing]

  -- Each literal and the same one with its last digit one greater lie on the two
  -- sides of the middle between the last step below 2 pi and 2 pi itself, which is
  -- -2 pi. The angle32 literal takes more than 1280 bits of pi to round, and the
  -- angle64 literal more than 2560.
  test "an angle literal next to the middle between two steps is rounded to the nearer one, however many digits that takes" $
    let angle32LiteralWithoutLastDigit =
               "6.28318530644812743729170692603333686623944265022382961490147977549892493245080498130303525565166371"
            ++ "2093455814482854741349849068893761708232687702959354530676053028818354191785957671318613071083180557"
            ++ "0128116698369554385936825601386056638191523914148974035507724958962057591090921082304134258309106430"
            ++ "7494383057002833480712164317581003270671585322220225583981063823552599090516919726990049"
        angle64LiteralWithoutLastDigit =
               "6.28318530717958647658467460855035030946081917916105417027149155378607810524050546102538026293759719"
            ++ "6248436495444125411157031359195982580826468605585859495731396634861904192621308052531061461214847183"
            ++ "6314209604377882014299081416916670851586712400559299822593921598899974877181859658929804266252854996"
            ++ "7945704508199138471627692882521178353878020450467344867711027945771847682370700169929119760104412231"
            ++ "6090992791436836664403257363809992849084366285835252451980178794827172659621050883480764207684869697"
            ++ "3333819460745142269388906674825531385957731476887494427375556247209281870819955473001766049047532949"
            ++ "2992996880508319764663957814948393053635396127037432901008382500225357911487723979472159457176845404"
            ++ "47786365173327169396691640300805233778560808326810758112551988748305565964321181060453539795143638987"
    in ( map (\lastDigit => floatLiteralExactValue (angle32LiteralWithoutLastDigit ++ lastDigit) >>= uncurry (roundDecimalToAngle TypPrimAngle32)) ["8", "9"]
       , map (\lastDigit => floatLiteralExactValue (angle64LiteralWithoutLastDigit ++ lastDigit) >>= uncurry (roundDecimalToAngle TypPrimAngle64)) ["4", "5"] ) `shouldBe`
         ( [Just (4294967295, 2147483648), Just (-2, 1)]
         , [Just (9223372036854775807, 4611686018427387904), Just (-2, 1)] )
