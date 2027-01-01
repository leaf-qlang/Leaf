module TypeChecker.Phases.BodyCheck.ConstructSituationTest

import Data.String

import TestFramework

import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Syntax.Common
import TypeChecker.Helper
import TypeChecker.Phases.BodyCheck.Helper

%default total

--------------------------------------------------------------------------------
-- Pass B: each construct with and without an expected type
--------------------------------------------------------------------------------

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

export
runConstructSituationTests : IO Bool
runConstructSituationTests = runTests constructSituationTests
