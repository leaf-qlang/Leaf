module TypeChecker.Phases.BodyCheck.BindingTest

import Data.SortedMap

import TestFramework

import Compiler.Frontend.ASTData
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.TypeError
import TypeChecker.Helper

%default total

--------------------------------------------------------------------------------
-- Pass B: bindings, patterns and assignment targets
--------------------------------------------------------------------------------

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

-- Qubit quantum usage qualifiers (spec section 12)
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

export
runBindingTests : IO Bool
runBindingTests =
  runTests $ concat
    [ letBindingTests
    , assignmentTargetTests
    , patternTests
    , constantInitializerTests
    , quantumUsageTests
    ]
