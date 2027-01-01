module TypeChecker.Phases.BodyCheck.TypeExpectationTest

import Data.String

import TestFramework

import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Syntax.Common
import TypeChecker.Helper
import TypeChecker.Phases.BodyCheck.Helper

%default total

--------------------------------------------------------------------------------
-- Pass B: types expected of the parts of an expression
--------------------------------------------------------------------------------

-- Context propagation and delayed writeback (spec sections 6, 7, 48)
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
      ] `shouldBe` replicate 7 accepted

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

export
runTypeExpectationTests : IO Bool
runTypeExpectationTests =
  runTests $ concat
    [ contextualInferenceTests
    , partlyKnownExpectedTypeTests
    , expectedTypeWithHolesTests
    , openPartsDecidedByBreakValuesTests
    , openPartsDecidedByPartsOfFirstValueTests
    , firstValueWithoutReferencesTests
    ]
