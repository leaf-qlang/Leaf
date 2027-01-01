module TypeChecker.Phases.BodyCheck.JoinTest

import Data.SortedMap
import Data.String

import TestFramework

import Compiler.Frontend.ASTData
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Syntax.Common
import TypeChecker.Helper
import TypeChecker.Phases.BodyCheck.Helper

%default total

--------------------------------------------------------------------------------
-- Pass B: joins of functions and references
--------------------------------------------------------------------------------

-- Joined callable types and schemes (spec sections 53, 61)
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

export
runJoinTests : IO Bool
runJoinTests =
  runTests $ concat
    [ functionJoinTests
    , referenceJoinTests
    ]
