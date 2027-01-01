module TypeChecker.Phases.BodyCheck.ControlFlowTest

import Data.SortedMap
import Data.String

import TestFramework

import Compiler.Frontend.ASTData
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Syntax.Operator
import TypeChecker.Helper
import TypeChecker.Phases.BodyCheck.Helper

%default total

--------------------------------------------------------------------------------
-- Pass B: blocks, conditionals and loops
--------------------------------------------------------------------------------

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

-- for loops (spec section 32)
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

invalidIterationOperandTests : List TestResult
invalidIterationOperandTests = Test.do
  test "a for loop over a value that is not iterable is rejected" $
    signaturesAndBodiesOutcome "fn f() { for i in 5 { } }"
      `shouldBe` rejectedWith (NotIterable i32 (spanAt 1 19))

  test "rev requires a range operand" $
    signaturesAndBodiesOutcome "fn f() { let r = rev(5); }"
      `shouldBe` rejectedWith (NotARange i32 (spanAt 1 22))

export
runControlFlowTests : IO Bool
runControlFlowTests =
  runTests $ concat
    [ conditionalTests
    , loopTests
    , forLoopTests
    , blockTests
    , unreachableBreakTests
    , invalidIterationOperandTests
    ]
