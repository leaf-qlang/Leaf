module TypeChecker.Phases.BodyCheck.PendingOperationTest

import TestFramework

import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator
import TypeChecker.Helper
import TypeChecker.Phases.BodyCheck.Helper

%default total

--------------------------------------------------------------------------------
-- Pass B: operations whose operand types later code decides
--------------------------------------------------------------------------------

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

export
runPendingOperationTests : IO Bool
runPendingOperationTests = runTests operationWaitingForOperandTypeTests
