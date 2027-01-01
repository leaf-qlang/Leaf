module TypeChecker.Phases.TurnsDenominatorsCheckTest

import Data.String

import TestFramework

import Compiler.Frontend.TypeChecker.TypeError
import TypeChecker.Helper

%default total

--------------------------------------------------------------------------------
-- The range of the constant denominators of `turns`
--------------------------------------------------------------------------------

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

export
runTurnsDenominatorsCheckTests : IO Bool
runTurnsDenominatorsCheckTests = runTests turnsDenominatorTests
