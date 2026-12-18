module Compiler.Frontend.Syntax.Literal

import Data.List
import Data.Maybe
import Compiler.Frontend.Token
import Compiler.Frontend.ASTPhases

%default total

--------------------------------------------------------------------------------
-- Literals in the AST
--------------------------------------------------------------------------------
-- One node family for every literal form in Leaf source:
--
--   1000  1_000  0xff_u8  0b1111_0000i64      -- integer literals
--   1.0  1.0e-3  12E+99_f64  5f32             -- float literals
--   "Hello"                                   -- string literals
--   b'a'  b'\n'  b'\x41'                      -- byte literals
--   b"hello"  b"ABC\x41"                      -- byte-string literals
--   bs"10+-iI"                                -- basis-string literals
--   true  false                               -- boolean literals
--   ()                                        -- unit literal
--   zero one plus minus plusi minusi          -- quantum state literals
--
--   * Numeric, string, byte, byte-string, and basis-string literals preserve
--     their RAW SOURCE SPELLING, exactly as the lexer captured it: quotes,
--     prefixes (0x/0o/0b/b/bs), digit separators (1_000), exponents, and
--     type suffixes (0xff_u8, 5f32) all included.
--------------------------------------------------------------------------------

public export
data LiteralNode
  = LiteralIntegerRaw     String          -- e.g. "1_000", "0xff_u8", "0b1010"
  | LiteralFloatRaw       String          -- e.g. "1.0e-3", "12E+99_f64", "5f32"
  | LiteralStringRaw      String          -- raw spelling including quotes
  | LiteralByteRaw        String          -- e.g. "b'a'", "b'\\x41'"
  | LiteralByteStringRaw  String          -- e.g. "b\"hello\""
  | LiteralBasisStringRaw String          -- e.g. "bs\"10+-iI\""
  | LiteralBoolean        Bool            -- true / false, already decoded
  | LiteralUnit                           -- ()
  | LiteralQuantumState   BasisStateName  -- zero / one / plus / minus / plusi / minusi

--------------------------------------------------------------------------------
-- Phase wrappers
--------------------------------------------------------------------------------

public export
Literal : AstPhase -> Type
Literal phase = AstNode phase LiteralNode

public export
SurfaceLiteral : Type
SurfaceLiteral = Literal SurfaceAstPhase

public export
CanonicalLiteral : Type
CanonicalLiteral = Literal CanonicalAstPhase

public export
ResolvedLiteral : Type
ResolvedLiteral = Literal ResolvedAstPhase

public export
TypedLiteral : Type
TypedLiteral = Literal TypedAstPhase

--------------------------------------------------------------------------------
-- Integer literal values and suffixes
--------------------------------------------------------------------------------

||| Value of a well-formed integer literal's raw spelling: digit separators, a
||| 0x/0o/0b prefix and an integer type suffix are accepted, e.g. "1_000",
||| "0xff_u8", "0xFF". The lexer rejects uppercase prefixes such as "0XFF".
public export
integerLiteralValue : String -> Maybe Nat
integerLiteralValue rawLiteralText =
  let (numberBase, digitsAndSuffix) = splitBase (filter (/= '_') (unpack rawLiteralText))
      (digitCharacters, suffixCharacters) = span (isDigitInBase numberBase) digitsAndSuffix
  in if null digitCharacters || not (validSuffix suffixCharacters)
       then Nothing
       else Just $ foldl (\accumulatedValue, digitCharacter => accumulatedValue * numberBase + fromMaybe 0 (digitValue digitCharacter)) 0 digitCharacters
  where
    splitBase : List Char -> (Nat, List Char)
    splitBase literalCharacters@('0' :: baseMarker :: charactersAfterPrefix) =
      case toLower baseMarker of
        'x' => (16, charactersAfterPrefix)
        'o' => (8, charactersAfterPrefix)
        'b' => (2, charactersAfterPrefix)
        _ => (10, literalCharacters)
    splitBase literalCharacters = (10, literalCharacters)

    digitValue : Char -> Maybe Nat
    digitValue character =
      if isDigit character
        then Just (cast (ord character - ord '0'))
        else let lowercaseCharacter = toLower character in
          if lowercaseCharacter >= 'a' && lowercaseCharacter <= 'f' then Just (cast (ord lowercaseCharacter - ord 'a' + 10)) else Nothing

    isDigitInBase : Nat -> Char -> Bool
    isDigitInBase numberBase character = maybe False (< numberBase) (digitValue character)

    validSuffix : List Char -> Bool
    validSuffix [] = True
    validSuffix suffixCharacters = pack suffixCharacters `elem` ["i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32", "u64", "u128", "usize"]

||| The integer type named by the suffix of a well-formed integer literal's raw
||| spelling, if one was written: "0xff_u8" names u8, "1_000" none. No digit
||| or base prefix contains `i` or `u`, so the suffix starts at the first one.
public export
integerLiteralSuffixType : String -> Maybe TypPrimName
integerLiteralSuffixType rawLiteralText =
  case break (\character => character == 'i' || character == 'u') (unpack rawLiteralText) of
    (_, []) => Nothing
    (_, suffixCharacters) => typeFromString (pack suffixCharacters)

||| The float type named by the suffix of a well-formed float literal's raw
||| spelling, if one was written: "12E+99_f64" names f64, "5f32" f32, "1.0e-3"
||| none. Float literals are decimal and their exponent marker is `e` or `E`, so
||| the suffix starts at the first `f`.
public export
floatLiteralSuffixType : String -> Maybe TypPrimName
floatLiteralSuffixType rawLiteralText =
  case break (== 'f') (unpack rawLiteralText) of
    (_, []) => Nothing
    (_, suffixCharacters) => typeFromString (pack suffixCharacters)

||| Value of a well-formed float literal's raw spelling, rounded to the nearest
||| f64, e.g. "1_000.5", "1.0e-3", "12E+99_f64", "5f32". The spelling follows
||| the lexer: digits with a fraction, digits with an exponent, or digits with a
||| suffix. The integer and fraction digits start with a digit and may then mix
||| digits and the separator `_`; the exponent digits, after an optional sign,
||| mix digits and `_` with at least one digit; the suffix is exactly f32 or
||| f64. Any other spelling, such as "1.0f_32" or "1e_+2", has no value.
||| The backend's number reader does the decimal rounding, so a literal beyond
||| the f64 range is infinite and one below it is zero. The suffix does not
||| change the value. An f32 literal is rounded to f32 from
||| `floatLiteralExactValue`: rounding this f64 again is wrong in rare cases.
public export
floatLiteralValue : String -> Maybe Double
floatLiteralValue rawLiteralText =
  let literalCharacters = unpack rawLiteralText
  in do
       afterIntegerPart <- afterDigitRun literalCharacters
       (hasFraction, afterFractionPart) <- afterFraction afterIntegerPart
       (hasExponent, typeSuffixCharacters) <- afterExponent afterFractionPart
       let hasTypeSuffix = typeSuffixCharacters == unpack "f32" || typeSuffixCharacters == unpack "f64"
       if (null typeSuffixCharacters || hasTypeSuffix) && (hasFraction || hasExponent || hasTypeSuffix)
         then
           let numberCharacters = take (minus (length literalCharacters) (length typeSuffixCharacters)) literalCharacters
           in Just (cast (pack (filter (/= '_') numberCharacters)))
         else Nothing
  where
    -- The characters after a digit run: a digit, then any mix of digits and `_`.
    afterDigitRun : List Char -> Maybe (List Char)
    afterDigitRun (firstCharacter :: charactersAfterFirst) =
      if isDigit firstCharacter
        then Just (snd (span (\character => isDigit character || character == '_') charactersAfterFirst))
        else Nothing
    afterDigitRun [] = Nothing

    -- Whether a fraction was written, and the characters after it.
    afterFraction : List Char -> Maybe (Bool, List Char)
    afterFraction ('.' :: charactersAfterDot) = map (\remainingCharacters => (True, remainingCharacters)) (afterDigitRun charactersAfterDot)
    afterFraction characters = Just (False, characters)

    -- Whether an exponent was written, and the characters after it. After an
    -- optional sign, its digits mix digits and `_` with at least one digit.
    afterExponent : List Char -> Maybe (Bool, List Char)
    afterExponent (exponentMarker :: charactersAfterMarker) =
      if exponentMarker == 'e' || exponentMarker == 'E'
        then
          let charactersAfterSign = case charactersAfterMarker of
                                      ('+' :: remainingCharacters) => remainingCharacters
                                      ('-' :: remainingCharacters) => remainingCharacters
                                      remainingCharacters => remainingCharacters
              (exponentDigitRun, remainingCharacters) = span (\character => isDigit character || character == '_') charactersAfterSign
          in if any isDigit exponentDigitRun then Just (True, remainingCharacters) else Nothing
        else Just (False, exponentMarker :: charactersAfterMarker)
    afterExponent [] = Just (False, [])

||| Exact value of a well-formed float literal's raw spelling, as a significand
||| and a decimal exponent: the value is significand * 10^exponent. Digit
||| separators and a float type suffix are dropped and the pair is not reduced,
||| so "1_000.5" is (10005, -1), "1.50" is (150, -2), "12E+99_f64" is (12, 99)
||| and "5f32" is (5, 0). It accepts exactly the spellings `floatLiteralValue`
||| accepts. 10^exponent is never computed: the exponent of
||| "1e99999999999999999999" is bounded only by the literal's length, so a
||| caller bounds it first.
public export
floatLiteralExactValue : String -> Maybe (Integer, Integer)
floatLiteralExactValue rawLiteralText =
  do
    (integerDigits, afterIntegerPart) <- digitRun (unpack rawLiteralText)
    (fractionDigits, afterFractionPart) <- fractionPart afterIntegerPart
    (writtenExponent, typeSuffixCharacters) <- exponentPart afterFractionPart
    let hasTypeSuffix = typeSuffixCharacters == unpack "f32" || typeSuffixCharacters == unpack "f64"
    if (null typeSuffixCharacters || hasTypeSuffix) && (not (null fractionDigits) || isJust writtenExponent || hasTypeSuffix)
      then Just (digitsValue (integerDigits ++ fractionDigits), fromMaybe 0 writtenExponent - cast (length fractionDigits))
      else Nothing
  where
    -- 10^exponent by squaring.
    powerOfTen : (exponent : Integer) -> Integer
    powerOfTen exponent =
      if exponent <= 0 then 1
      else let halfPower = assert_total (powerOfTen (exponent `div` 2))
           in if exponent `mod` 2 == 0 then halfPower * halfPower else 10 * halfPower * halfPower

    -- The value of a list of decimal digits from its two halves, high * 10^(digits
    -- in low) + low, so a long literal takes a few large multiplications instead
    -- of one per digit, whose total time grows with the square of its length.
    digitsValue : List Char -> Integer
    digitsValue [] = 0
    digitsValue [digitCharacter] = cast (ord digitCharacter - ord '0')
    digitsValue digitCharacters =
      let digitCount = the Integer (cast (length digitCharacters))
          (highDigits, lowDigits) = splitAt (cast (digitCount `div` 2)) digitCharacters
      in assert_total (digitsValue highDigits) * powerOfTen (digitCount - digitCount `div` 2) + assert_total (digitsValue lowDigits)

    -- The digits of a digit run, a digit then any mix of digits and `_`, with
    -- its `_` dropped, and the characters after the run.
    digitRun : List Char -> Maybe (List Char, List Char)
    digitRun (firstCharacter :: charactersAfterFirst) =
      if isDigit firstCharacter
        then
          let (restOfDigitRun, remainingCharacters) = span (\character => isDigit character || character == '_') charactersAfterFirst
          in Just (firstCharacter :: filter isDigit restOfDigitRun, remainingCharacters)
        else Nothing
    digitRun [] = Nothing

    -- The fraction digits, empty if no fraction was written, and the characters after them.
    fractionPart : List Char -> Maybe (List Char, List Char)
    fractionPart ('.' :: charactersAfterDot) = digitRun charactersAfterDot
    fractionPart characters = Just ([], characters)

    -- The signed exponent, if one was written, and the characters after it.
    -- After an optional sign, its digits mix digits and `_` with at least one digit.
    exponentPart : List Char -> Maybe (Maybe Integer, List Char)
    exponentPart (exponentMarker :: charactersAfterMarker) =
      if exponentMarker == 'e' || exponentMarker == 'E'
        then
          let (isNegativeExponent, charactersAfterSign) =
                case charactersAfterMarker of
                  ('+' :: remainingCharacters) => (False, remainingCharacters)
                  ('-' :: remainingCharacters) => (True, remainingCharacters)
                  remainingCharacters => (False, remainingCharacters)
              (exponentDigitRun, remainingCharacters) = span (\character => isDigit character || character == '_') charactersAfterSign
              exponentMagnitude = digitsValue (filter isDigit exponentDigitRun)
          in if any isDigit exponentDigitRun
               then Just (Just (if isNegativeExponent then negate exponentMagnitude else exponentMagnitude), remainingCharacters)
               else Nothing
        else Just (Nothing, exponentMarker :: charactersAfterMarker)
    exponentPart [] = Just (Nothing, [])

||| The current target uses 64-bit pointers, independently of the compiler host.
public export
usizeBitWidth : Nat
usizeBitWidth = 64

||| Largest representable count or index. Object layout imposes a separate
||| byte-size limit; not every array of this length can be allocated.
public export
usizeMaximum : Nat
usizeMaximum = 18446744073709551615

public export
data ArrayLengthProblem
  = NonUsizeLengthSuffix TypPrimName                -- `3i8`, `3u64`
  | LengthExceedsSuffixType TypPrimName Nat       -- a suffixed usize literal beyond its maximum

||| The problem with an integer literal's raw spelling as an array length, if any.
public export
arrayLengthProblem : String -> Maybe ArrayLengthProblem
arrayLengthProblem rawLiteralText = do
  suffixType <- integerLiteralSuffixType rawLiteralText
  if suffixType /= TypPrimUsize
    then Just (NonUsizeLengthSuffix suffixType)
    else if maybe False (> usizeMaximum) (integerLiteralValue rawLiteralText)
      then Just (LengthExceedsSuffixType TypPrimUsize usizeMaximum)
      else Nothing
