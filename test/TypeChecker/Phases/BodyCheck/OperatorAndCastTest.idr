module TypeChecker.Phases.BodyCheck.OperatorAndCastTest

import Data.SortedMap
import Data.String

import TestFramework

import Compiler.Frontend.ASTData
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator
import TypeChecker.Helper
import TypeChecker.Phases.BodyCheck.Helper

%default total

--------------------------------------------------------------------------------
-- Pass B: operators and casts
--------------------------------------------------------------------------------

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

-- Compound assignment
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

export
runOperatorAndCastTests : IO Bool
runOperatorAndCastTests =
  runTests $ concat
    [ operatorTests
    , compoundAssignmentTests
    , castTests
    ]
