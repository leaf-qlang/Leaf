module TypeChecker.Phases.BodyCheck.ReferenceTest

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
-- Pass B: references, coercions and reborrows
--------------------------------------------------------------------------------

-- References
referenceTests : List TestResult
referenceTests = Test.do
  test "shared and mutable references to classical values" $
    signaturesAndBodiesOutcome "fn f() { let x = 10; let r: &i32 = &x; let mut y = 10; let s: &mut i32 = &mut y; }"
      `shouldBe` accepted

  test "a mutable reference to a qubit is rejected" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> qbit { let r = &mut q; q }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 33))

  test "a mutable reference to an aggregate holding a qubit is rejected" $
    signaturesAndBodiesOutcome "fn f(p: (i32, qbit)) -> (i32, qbit) { let r = &mut p; p }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 47))

  -- Qbit references are mutable by default, and a reference to a qbit reference is a qbit
  -- reference, so `&mut` is rejected on qubits behind references too.
  test "a mutable borrow of a qbit reference is rejected" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let r = &mut q; }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 26))

  test "a mutable borrow of an array of qbit references is rejected" $
    signaturesAndBodiesOutcome "fn f(a: [&qbit; 2]) { let r = &mut a; }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 31))

  test "a mutable borrow of a tuple holding a qbit reference is rejected" $
    signaturesAndBodiesOutcome "fn f(p: (i32, &qbit)) { let r = &mut p; }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 33))

  test "a mutable borrow of a classical component beside a qbit reference is accepted" $
    signaturesAndBodiesOutcome "fn f(p: (i32, &qbit)) { let r = &mut p.0; }" `shouldBe` accepted

  test "a mutable borrow of a reference to a qbit reference is rejected" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let r = &q; let m = &mut r; }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 38))

  test "a mutable borrow of a reference to a classical reference is accepted" $
    signaturesAndBodiesOutcome "fn f(x: i32) { let r = &x; let s = &r; let m = &mut s; }" `shouldBe` accepted

  test "a mutable borrow of a qbit reference to a qubit returned by a call is rejected" $
    signaturesAndBodiesOutcome "fn g(q: qbit) -> qbit { q } fn f(p: qbit) -> qbit { let q = g(p); let r = &q; let m = &mut r; q }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 87))

  test "a mutable borrow of a qbit reference to a qubit in a tuple field is rejected" $
    signaturesAndBodiesOutcome "fn f(p: (qbit, i32)) -> (qbit, i32) { let t = p; let r = &t.0; let m = &mut r; t }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 72))

  test "a mutable borrow is rejected when an inferred element type becomes a qbit reference" $
    signaturesAndBodiesOutcome "fn f() { let mut e = []; let r = &mut e; let b: [&qbit; 0] = e; }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 34))

  test "a borrow of a linear qubit has the unqualified type &qbit" $
    bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f(q: qbit) -> qbit { let r = &q; q }")
      `shouldBe` Right [qbitRef]

  test "a borrow drops a qualifier that inference adds to its referent after the borrow" $
    bimap show (localBindingTypes "r") (signaturesAndBodiesTables "fn f() { let e = []; let r = &e; let b: [qbit; 0] = e; }")
      `shouldBe` Right [ref (array bareQbit 0)]

  test "a qualifier that inference adds behind a reference does not keep the reference from fitting an unqualified type" $
    ( signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e; let b: [qbit; 0] = e; let rr = &r; let s: & &[qbit; 0] = rr; }"
    , signaturesAndBodiesOutcome "fn f(q: &[qbit; 0]) { let e = []; let mut r = &e; let b: [qbit; 0] = e; r = q; }"
    ) `shouldBe` (accepted, accepted)

  test "a reference annotation leaves the qubits in the borrowed value's tuples, arrays and slices linear" $
    ( bimap show (localBindingTypes "e") (signaturesAndBodiesTables "fn f() { let e = []; let r: &[(qbit, i32); 0] = &e; let b: [(qbit, i32); 0] = e; }")
    , bimap show (localBindingTypes "e") (signaturesAndBodiesTables "fn f() { let e = []; let r: &[[qbit; 2]; 0] = &e; let b: [[qbit; 2]; 0] = e; }")
    , signaturesAndBodiesOutcome "fn f(y: [qbit; 3]) { let mut a = return; let r: &[qbit] = &y[a]; a = 0..2; }"
    ) `shouldBe`
      ( Right [array (tuple [linearQbit, i32]) 0]
      , Right [array (array linearQbit 2) 0]
      , accepted
      )

  -- In the next four tests, moving the qubit out through the reference is MoveOutOfBorrow in pass C.
  test "a component of an element that a for takes from a borrowed array or slice is a linear qubit" $
    ( signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e; let b: [(qbit, i32); 0] = e; for p in r { let u: qbit = p.0; } }"
    , signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e[..]; let b: [(qbit, i32); 0] = e; for p in r { let u: qbit = p.0; } }"
    ) `shouldBe`
      (accepted, accepted)

  test "an index through a reference gives a linear qubit, wherever inference decides the type of the qubits" $
    ( signaturesAndBodiesOutcome "fn f(q: [qbit; 3]) { let x; let r = &x; x = q; let u: qbit = r[0]; }"
    , signaturesAndBodiesOutcome "fn f(q: [qbit; 3]) { let x; let r = &x; let s = &r; x = q; let u: qbit = s[0]; }"
    , signaturesAndBodiesOutcome "fn f(q: [(qbit, i32); 3]) { let x; let r = &x; x = q; let u: qbit = r[0].0; }"
    , signaturesAndBodiesOutcome "fn f(q: [qbit; 3]) { let x; let r = &x; x = q; let u: qbit = r[..][0]; }"
    , signaturesAndBodiesOutcome "fn f(i: usize) { let e = []; let r = &e[..]; let b: [qbit; 0] = e; let u: qbit = r[i]; }"
    , signaturesAndBodiesOutcome "fn f() { let r = &[[]]; let x = r[0]; let s: &[[qbit; 0]; 1] = r; let y = [x, r[0]]; }"
    , signaturesAndBodiesOutcome "fn f() { let r = &[[]]; let s: &[[qbit; 0]; 1] = r; let x = r[0]; let y = [x, r[0]]; }"
    , bimap show (localBindingTypes "u") (signaturesAndBodiesTables "fn f(r: &[qbit; 3]) { let u = r[0]; }")
    ) `shouldBe`
      (accepted, accepted, accepted, accepted, accepted, accepted, accepted, Right [linearQbit])

  test "an index through a reference that waits for the index's type gives a linear qubit too" $
    signaturesAndBodiesOutcome "fn f(q: [qbit; 3]) { let x; let r = &x; x = q; let mut a = return; let u: qbit = r[a]; a = 0; }"
      `shouldBe` accepted

  test "a tuple index through a reference gives a linear qubit, wherever inference decides the type of the qubit" $
    ( signaturesAndBodiesOutcome "fn f(t: (qbit, i32)) { let x; let r = &x; x = t; let u: qbit = r.0; }"
    , signaturesAndBodiesOutcome "fn f(t: (qbit, i32)) { let x; let r = &x; let s = &r; x = t; let u: qbit = s.0; }"
    , signaturesAndBodiesOutcome "fn f(t: ([qbit; 2], i32)) { let x; let r = &x; x = t; let u: qbit = r.0[1]; }"
    , signaturesAndBodiesOutcome "fn f() { let r = &([], 1); let x = r.0; let s: &([qbit; 0], i32) = r; let y = [x, r.0]; }"
    , signaturesAndBodiesOutcome "fn f() { let r = &([], 1); let s: &([qbit; 0], i32) = r; let x = r.0; let y = [x, r.0]; }"
    , bimap show (localBindingTypes "u") (signaturesAndBodiesTables "fn f(r: &(qbit, i32)) { let u = r.0; }")
    ) `shouldBe`
      (accepted, accepted, accepted, accepted, accepted, Right [linearQbit])

  test "a qubit reached through a reference can be borrowed, and a classical component read, when inference makes the qubit linear after the borrow" $
    ( signaturesAndBodiesOutcome "fn f(q: [qbit; 3]) { let x; let r = &x; x = q; let u: &qbit = &r[0]; let v: &[qbit] = &r[1..]; }"
    , signaturesAndBodiesOutcome "fn f(t: (qbit, i32)) { let x; let r = &x; x = t; let u: &qbit = &r.0; let n: i32 = r.1; }"
    ) `shouldBe` (accepted, accepted)

  test "an index or a tuple index of a borrowed array or tuple itself still gives a linear qubit" $
    ( signaturesAndBodiesOutcome "fn f(q: [qbit; 3]) { let x; let r = &x; x = q; let u: qbit = x[0]; }"
    , signaturesAndBodiesOutcome "fn f(t: (qbit, i32)) { let x; let r = &x; x = t; let u: qbit = x.0; }"
    ) `shouldBe` (accepted, accepted)

  test "a reference annotation that types the borrowed array's qubits leaves them linear" $
    signaturesAndBodiesOutcome "fn f() -> [qbit; 0] { let a = []; let r: &[qbit; 0] = &a; a }" `shouldBe` accepted

  test "qubits typed only by a reference annotation default to linear in the borrowed array" $
    bimap show (localBindingTypes "a") (signaturesAndBodiesTables "fn f() { let a = []; let r: &[qbit; 0] = &a; }")
      `shouldBe` Right [array linearQbit 0]

  test "an unqualified reference annotation matches a borrow whose array's qubits became linear" $
    signaturesAndBodiesOutcome "fn f() { let a = []; let r = &a; let b: [qbit; 0] = a; let s: &[qbit; 0] = r; }" `shouldBe` accepted

  test "a type mismatch shows a referenced type without qualifiers" $
    signaturesAndBodiesOutcome "fn f() { let a = []; let r = &a; let b: [qbit; 0] = a; let s: &[i32; 0] = r; }"
      `shouldBe` rejectedWith (TypeMismatch (ref (array i32 0)) (ref (array bareQbit 0)) (spanAt 1 75))

  test "a borrow of a range drops the qualifier of its qubit endpoint" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let a = q..; let r: &i32 = &a; }"
      `shouldBe` rejectedWith (TypeMismatch (ref i32) (ref (range FromRange bareQbit)) (spanAt 1 44))

  test "a mutable borrow is rejected when an inferred element type becomes a qubit" $
    signaturesAndBodiesOutcome "fn f() { let mut e = []; let r = &mut e; let b: [qbit; 0] = e; }"
      `shouldBe` rejectedWith (InvalidQbitReference (spanAt 1 34))

  test "a mutable borrow is accepted when an inferred element type becomes classical" $
    signaturesAndBodiesOutcome "fn f() { let mut e = []; let r = &mut e; let b: [i32; 0] = e; }" `shouldBe` accepted

  test "a write reached through a tuple component of a shared reference is rejected" $
    signaturesAndBodiesOutcome "fn f(p: &([i32; 2], i32)) { p.0[1] = 5; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 29))

  test "a write through a dereferenced shared reference is rejected" $
    signaturesAndBodiesOutcome "fn f(r: & &mut [i32]) { (*r)[0] = 1; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 25))

  -- A reference to qbit references is a qbit reference: only quantum operations go
  -- through it, so its slots cannot be replaced.
  test "a slot of a shared slice of qubit references cannot be replaced" $
    signaturesAndBodiesOutcome "fn f(a: &[&qbit], q: &qbit) { a[0] = q; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 31))

  test "a classical component behind a qbit reference cannot be assigned" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, i32)) { p.1 = 5; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 25))

  test "a classical component behind a qbit reference cannot be compound-assigned" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, i32)) { p.1 += 1; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 25))

  test "a classical component behind a qbit reference cannot be mutably borrowed" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, i32)) { let m = &mut p.1; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 33))

  test "a component of an element behind a qbit reference cannot be assigned" $
    signaturesAndBodiesOutcome "fn f(ps: &[(qbit, i32)]) { ps[0].1 = 5; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 28))

  test "a qubit component behind a qbit reference cannot be replaced" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, i32), q: qbit) { p.0 = q; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 34))

  test "a qubit element behind a qbit reference cannot be replaced" $
    signaturesAndBodiesOutcome "fn f(qs: &[qbit], q: qbit) { qs[0] = q; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 30))

  test "a classical component behind a qbit reference can be read" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, i32)) -> i32 { let n = p.1; n }" `shouldBe` accepted

  test "a classical component behind a reference to a qbit reference cannot be assigned" $
    signaturesAndBodiesOutcome "fn f(p: &(&qbit, i32)) { p.1 = 5; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 26))

  test "a classical component behind a reference to a qbit reference cannot be mutably borrowed" $
    signaturesAndBodiesOutcome "fn f(p: &(&qbit, i32)) { let m = &mut p.1; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 34))

  test "a classical component behind a reference to a qbit reference can be read" $
    signaturesAndBodiesOutcome "fn f(p: &(&qbit, i32)) -> i32 { p.1 }" `shouldBe` accepted

  test "a write through a reference to a qbit reference is a write through a qbit reference" $
    signaturesAndBodiesOutcome "fn f(rr: & &(qbit, i32)) { rr.1 = 5; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 28))

  -- A shared reference that reaches a qubit is a qbit reference, so a shared reference on
  -- the path can only be one behind the qbit reference.
  test "a write through both a shared and a qbit reference is a write through a qbit reference" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, &i32)) { *p.1 = 5; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 26))

  test "a write is through a qbit reference when an inferred referent type later holds a qubit" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let mut x; let e = (x, 1); let r = &e; r.1 = 2; x = q; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 56))

  test "a write is through a qbit reference when an inferred referent type later holds a qbit reference" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let mut x; let e = (x, 1); let r = &e; r.1 = 2; x = q; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 57))

  test "a mutable borrow is through a qbit reference when an inferred referent type later holds a qubit" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let mut x; let e = (x, 1); let r = &e; let m = &mut r.1; x = q; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 64))

  test "a component behind a shared reference cannot be borrowed mutably" $
    signaturesAndBodiesOutcome "fn f(r: &(i32, i32)) { let m = &mut r.0; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 32))

  test "an element of a shared slice cannot be borrowed mutably" $
    signaturesAndBodiesOutcome "fn f(s: &[i32]) { let m = &mut s[0]; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 27))

  test "a place behind a mutable reference reached through a shared one cannot be borrowed mutably" $
    signaturesAndBodiesOutcome "fn f(rr: & &mut i32) { let m = &mut **rr; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 32))

  test "a type mismatch after a write, a mutable borrow or a reborrow through a shared reference is reported first" $
    ( signaturesAndBodiesOutcome "fn f(r: &(i32, i32)) { r.0 = 5; let c: i32 = true; }"
    , signaturesAndBodiesOutcome "fn f(r: &(i32, i32)) { let m = &mut r.0; let c: i32 = true; }"
    , signaturesAndBodiesOutcome "fn inc(r: &mut i32) {} fn f(rs: &[&mut i32]) { inc(rs[0]); let c: i32 = true; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch i32 bool (spanAt 1 46))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 55))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 73))
      )

  test "a type mismatch after a coercion to a mutable reference that passes a shared one is reported first" $
    ( signaturesAndBodiesOutcome "fn f(x: &mut &i32) { let r: &mut i32 = x; let c: i32 = true; }"
    , signaturesAndBodiesOutcome "fn inc(r: &mut i32) {} fn f(x: &mut &i32) { inc(x); let c: i32 = true; }"
    , signaturesAndBodiesOutcome "fn f(x: &mut &i32, m: &mut i32) { let a: [&mut i32; 2] = [m, x]; let c: i32 = true; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch i32 bool (spanAt 1 56))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 66))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 79))
      )

  test "a write through a shared reference before a coercion to a mutable reference that passes a shared one is reported first" $
    signaturesAndBodiesOutcome "fn f(s: &i32, x: &mut &i32) { *s = 1; let r: &mut i32 = x; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 31))

  test "an invalid cast or a repeated element that cannot be copied is reported before a write or a mutable borrow through a shared reference" $
    ( signaturesAndBodiesOutcome "fn f(r: &(f64, i32), b: bool) { r.0 = b as f64; }"
    , signaturesAndBodiesOutcome "fn f(r: &([&mut i32; 2], i32), m: &mut i32) { r.0 = [m; 2]; }"
    , signaturesAndBodiesOutcome "fn f(r: &i32, b: bool) { *r = 1; let x = b as f64; }"
    , signaturesAndBodiesOutcome "fn f(r: &(f64, i32), b: bool) { let m = &mut r.1; let x = b as f64; }"
    ) `shouldBe`
      ( rejectedWith (InvalidCast bool f64 (spanAt 1 39))
      , rejectedWith (RepeatedElementNotCopyable (refMut i32) (spanAt 1 54))
      , rejectedWith (InvalidCast bool f64 (spanAt 1 42))
      , rejectedWith (InvalidCast bool f64 (spanAt 1 59))
      )

  test "places reached through mutable references can be borrowed mutably" $
    signaturesAndBodiesOutcome "fn f(r: &mut (i32, i32), rr: &mut &mut i32) { let m = &mut r.0; let n = &mut **rr; }" `shouldBe` accepted

  test "a mutable borrow through a shared reference is reported once an inferred referent type becomes classical" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let e = []; let r = &e; let m = &mut r[i]; let b: [i32; 0] = e; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 50))

  test "a mutable reference is accepted where a shared one is expected" $
    signaturesAndBodiesOutcome "classical fn read(x: &i32) -> i32 { x + 0 } fn f() -> i32 { let mut v = 5; let r = &mut v; read(r) }"
      `shouldBe` accepted

  test "a shared reference is not accepted where a mutable one is expected" $
    signaturesAndBodiesOutcome "classical fn bump(x: &mut [i32]) { x[0] = 1; } fn f() { let a = [1, 2]; bump(&a); }"
      `shouldBe` rejectedWith (TypeMismatch (refMut (slice i32)) (ref (array i32 2)) (spanAt 1 78))

  test "of two writes, mutable borrows or reborrows through shared references, the one that is written first is reported" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, r: &i32, rs: &[&mut i32], m: &mut i32) { let a: &mut i32 = loop { if c { break rs[0]; } let z = &mut *r; break m; }; }"
      , "fn f(c: bool, r: &i32, rs: &[&mut i32], m: &mut i32, n: &mut i32) { let a = [n, loop { if c { break rs[0]; } let z = &mut *r; break m; }]; }"
      , "fn f(r: &i32, rs: &[&mut i32], m: &mut i32, n: &mut i32) { let a = [n, rs[0], { let z = &mut *r; m }]; }"
      , "fn f(r: &i32, t: &[i32; 2]) { t[{ let z = &mut *r; 0 }] = 1; }"
      , "fn f(r: &i32, t: &(i32, i32)) { t.0 = { let z = &mut *r; 1 }; }"
      , "fn f(r: &i32, t: &(i32, i32)) {\n  let z = &mut *r;\nt.0 = 1; }"
      ] `shouldBe`
      [ rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 94))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 101))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 72))
      , rejectedWith (AssignmentThroughSharedReference (spanAt 1 31))
      , rejectedWith (AssignmentThroughSharedReference (spanAt 1 33))
      , rejectedWith (MutableBorrowThroughSharedReference (spanAt 2 11))
      ]

  -- As in Rust, a place checked against an expected `&mut T` at a coercion site is
  -- implicitly reborrowed, `rs[0]` as `&mut *rs[0]`, so the explicit borrow's rule applies
  -- to it at every such site: moving a write into a helper cannot change the outcome.
  test "a mutable reference argument reached through a shared slice cannot be reborrowed" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) { *r += 1; } fn f(rs: &[&mut i32]) { inc(rs[0]); }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 62))

  test "a mutable reference argument of a function value reached through a shared slice cannot be reborrowed" $
    signaturesAndBodiesOutcome "fn f(g: fn(r: &mut i32), rs: &[&mut i32]) { g(rs[0]); }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 47))

  test "an annotated let cannot reborrow a mutable reference reached through a shared slice" $
    signaturesAndBodiesOutcome "fn f(rs: &[&mut i32]) { let r: &mut i32 = rs[0]; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 43))

  test "an assignment cannot reborrow a mutable reference reached through a shared slice" $
    signaturesAndBodiesOutcome "fn f(rs: &[&mut i32], m: &mut i32) { let mut n = m; n = rs[0]; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 57))

  test "a returned value cannot reborrow a mutable reference reached through a shared reference" $
    signaturesAndBodiesOutcome "fn f(m: &mut i32) -> &mut i32 { let ms = [m]; let s = &ms; s[0] }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 60))

  test "a tuple field at a call cannot reborrow a mutable reference reached through a shared slice" $
    signaturesAndBodiesOutcome "fn g(p: (&mut i32, i32)) {} fn f(rs: &[&mut i32]) { g((rs[0], 2)); }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 56))

  test "an array element at an annotated let cannot reborrow a mutable reference reached through a shared slice" $
    signaturesAndBodiesOutcome "fn f(rs: &[&mut i32]) { let a: [&mut i32; 1] = [rs[0]]; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 49))

  test "an if branch at an annotated let cannot reborrow a mutable reference reached through a shared slice" $
    signaturesAndBodiesOutcome "fn f(c: bool, rs: &[&mut i32], m: &mut i32) { let r: &mut i32 = if c { rs[0] } else { m }; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 72))

  -- As in Rust, each branch moves its value out, and a move out of a place behind a reference is reported by pass C.
  test "a mutable reference reached through a shared slice is not reborrowed by an if that joins its branches" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, m: &mut i32, rs: &[&mut i32]) { let r = if c { m } else { rs[0] }; }"
      , "fn f(c: bool, m: &mut i32, rs: &[&mut i32]) { let r = if c { rs[0] } else { m }; }"
      , "fn f(c: bool, m: &mut i32, rs: &[&mut i32]) { let r = if c { m } else if c { m } else { rs[0] }; }"
      ] `shouldBe` replicate 3 accepted

  test "a block tail at an annotated let cannot reborrow a mutable reference reached through a shared slice" $
    signaturesAndBodiesOutcome "fn f(rs: &[&mut i32]) { let r: &mut i32 = { rs[0] }; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 45))

  test "a break value at an annotated let cannot reborrow a mutable reference reached through a shared slice" $
    signaturesAndBodiesOutcome "fn f(rs: &[&mut i32]) { let r: &mut i32 = loop { break rs[0]; }; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 56))

  test "a mutable reference argument in a tuple behind a shared reference cannot be reborrowed" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) { *r += 1; } fn f(t: &(&mut i32, i32)) { inc(t.0); }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 66))

  test "a dereferenced mutable reference argument behind a shared reference cannot be reborrowed" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) { *r += 1; } fn f(rr: & &mut i32) { inc(*rr); }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 61))

  test "a mutable array reference argument reached through a shared slice cannot be reborrowed as a mutable slice" $
    signaturesAndBodiesOutcome "fn set(xs: &mut [i32]) { xs[0] = 1; } fn f(rs: &[&mut [i32; 2]]) { set(rs[0]); }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 72))

  test "a mutable reference argument behind a qbit reference cannot be reborrowed" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) { *r += 1; } fn f(p: &(qbit, &mut i32)) { inc(p.1); }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 67))

  test "a mutable reference argument behind a reference to a qbit reference cannot be reborrowed" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) { *r += 1; } fn f(p: &(&qbit, &mut i32)) { inc(p.1); }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 68))

  test "a reborrow through a shared reference is reported once an inferred referent type becomes classical" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) {} fn f(m: &mut i32) { let mut x; let e = (m, x); let r = &e; inc(r.0); x = 1; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 87))

  test "a reborrow is through a qbit reference when an inferred referent type later holds a qubit" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) {} fn f(m: &mut i32, q: qbit) { let mut x; let e = (m, x); let r = &e; inc(r.0); x = q; }"
      `shouldBe` rejectedWith (AssignmentThroughQbitReference (spanAt 1 96))

  test "a mutable reference parameter can be reborrowed for each call" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) { *r += 1; } fn f(r: &mut i32) { inc(r); inc(r); }" `shouldBe` accepted

  test "a mutable reference reached through mutable references can be reborrowed" $
    signaturesAndBodiesOutcome "fn inc(r: &mut i32) { *r += 1; } fn f(rs: &mut [&mut i32], rr: &mut &mut i32) { inc(rs[0]); inc(*rr); }" `shouldBe` accepted

  test "of two array elements that cannot be reborrowed mutably, the first is reported" $
    signaturesAndBodiesOutcome "fn f(m: &mut i32, rs: &[&mut i32]) { let a = [m, rs[0], rs[1]]; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 50))

  test "a later break value cannot reach the type of the earlier ones mutably through a shared reference inside it" $
    signaturesAndBodiesOutcome "fn f(c: bool, m: &mut i32, x: &mut &i32) { let a = loop { if c { break m; } break x; }; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 83))

  test "a tuple field at a call can reborrow a mutable reference reached through a mutable slice" $
    signaturesAndBodiesOutcome "fn g(p: (&mut i32, i32)) {} fn f(rs: &mut [&mut i32]) { g((rs[0], 2)); }" `shouldBe` accepted

  test "a returned value can reborrow a mutable reference reached through a mutable reference" $
    signaturesAndBodiesOutcome "fn f(m: &mut i32) -> &mut i32 { let mut ms = [m]; let s = &mut ms; s[0] }" `shouldBe` accepted

  test "a mutable reference reached through a shared slice can be passed where a shared reference is expected" $
    signaturesAndBodiesOutcome "fn read(r: &i32) -> i32 { *r } fn f(rs: &[&mut i32]) -> i32 { read(rs[0]) }" `shouldBe` accepted

  -- A reference to qbit references is a qbit reference, so it is exclusive and the qbit
  -- references it reaches can be reborrowed.
  test "a qbit reference argument reached through a reference to qbit references can be reborrowed" $
    signaturesAndBodiesOutcome "fn h(q: &qbit) {} fn f(rs: &[&qbit]) { h(rs[0]); }" `shouldBe` accepted

  test "an annotated let can reborrow a qbit reference reached through a reference to qbit references" $
    signaturesAndBodiesOutcome "fn f(rs: &[&qbit]) { let r: &qbit = rs[0]; }" `shouldBe` accepted

-- Dereference
dereferenceTests : List TestResult
dereferenceTests = Test.do
  test "a dereference of a shared or mutable reference reads its referent" $
    signaturesAndBodiesOutcome "fn f(r: &i32, m: &mut i32) -> i32 { let x: i32 = *r; let y: i32 = *m; x + y }" `shouldBe` accepted

  test "a dereferenced mutable reference can be assigned" $
    signaturesAndBodiesOutcome "fn f(r: &mut i32) { *r = 5; }" `shouldBe` accepted

  test "a dereferenced mutable reference can be compound-assigned" $
    signaturesAndBodiesOutcome "fn f(r: &mut i32) { *r += 1; }" `shouldBe` accepted

  test "a dereferenced shared reference cannot be assigned" $
    signaturesAndBodiesOutcome "fn f(r: &i32) { *r = 5; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 17))

  test "a dereferenced shared reference cannot be compound-assigned" $
    signaturesAndBodiesOutcome "fn f(r: &i32) { *r += 1; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 17))

  test "a double dereference reads through two references" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let x = 5; let r = &x; let rr = &r; **rr }" `shouldBe` accepted

  test "a borrow of a dereference reborrows the referent" $
    signaturesAndBodiesOutcome "fn f(r: &i32, m: &mut i32) { let s: &i32 = &*r; let t: &mut i32 = &mut *m; }" `shouldBe` accepted

  test "a dereferenced shared reference cannot be reborrowed mutably" $
    signaturesAndBodiesOutcome "fn f(r: &i32) { let m = &mut *r; }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 25))

  test "a dereferenced slice reference can be indexed and sliced" $
    signaturesAndBodiesOutcome "fn f(s: &[i32]) -> i32 { let t: &[i32] = &(*s)[1..]; (*s)[0] + t[0] }" `shouldBe` accepted

  test "a dereferenced slice reference cannot be used by value" $
    signaturesAndBodiesOutcome "fn f(s: &[i32]) { let t = *s; }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 27))

  test "a value that is not a reference cannot be dereferenced" $
    signaturesAndBodiesOutcome "fn f(x: i32) { let y = *x; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "*" i32 (spanAt 1 24))

  test "an unsuffixed integer literal cannot be dereferenced" $
    signaturesAndBodiesOutcome "fn f() { let y = *5; }"
      `shouldBe` rejectedWith (InvalidUnaryOperand "*" i32 (spanAt 1 18))

  test "a dereference of a value whose type nothing fixes is reported where it was created" $
    signaturesAndBodiesOutcome "fn f() { let x; let y = *x; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 14))

  test "a qbit reference cannot be dereferenced" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let x = *q; }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 26))

  test "a dereferenced qbit reference cannot be a gate argument" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { H(*q); }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 20))

  test "a dereferenced qbit reference cannot be assigned" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { *q = qalloc(); }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 18))

  test "a reference to an aggregate holding a qubit cannot be dereferenced" $
    signaturesAndBodiesOutcome "fn f(p: &(qbit, i32)) { let n = *p; }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 33))

  test "a reference to a qbit reference cannot be dereferenced" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let r = &q; let s = *r; }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 38))

  test "a dereference is rejected when an inferred referent type becomes a qubit" $
    signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e; let s = &*r; let b: [qbit; 0] = e; }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 43))

  test "a dereference is accepted when an inferred referent type becomes classical" $
    signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e; let s = &*r; let b: [i32; 0] = e; }" `shouldBe` accepted

  test "a dereference target is rejected when an inferred referent type becomes a qubit" $
    signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e; *r = []; let b: [qbit; 0] = e; }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 34))

  test "a write through a dereferenced shared reference is reported once an inferred referent type becomes classical" $
    signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e; *r = []; let b: [i32; 0] = e; }"
      `shouldBe` rejectedWith (AssignmentThroughSharedReference (spanAt 1 34))

  test "a dereference target is rejected when the assigned value makes its referent a qubit array" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let xs = []; let r = &xs; *r = [q; 0]; }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 43))

  test "a dereference on a target's path is rejected when the assigned value makes its referent hold a qubit" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let mut x; let e = (x, 1); let r = &e; (*r).0 = q; }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 56))

  test "a dereference target is rejected when the assigned value puts a qubit behind its referent" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { let mut x; let e = (&x, 1); let r = &e; *r = (&q, 2); }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 57))

  test "a dereferenced slice used by value is first checked for a qubit once its element type is known" $
    signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e[..]; *r; let b: [qbit; 0] = e; }"
      `shouldBe` rejectedWith (DereferenceOfQbitReference (spanAt 1 38))

  test "a dereferenced slice used by value is reported as unsized once its element type is known" $
    signaturesAndBodiesOutcome "fn f() { let e = []; let r = &e[..]; *r; let b: [i32; 0] = e; }"
      `shouldBe` rejectedWith (UnsizedValue (slice i32) (spanAt 1 38))

-- Directional coercions at checked boundaries (spec sections 9, 51, 61)
mutableArrayBorrowRecordsBothReferenceCoercionsInOrder : TypeTables -> Bool
mutableArrayBorrowRecordsBothReferenceCoercionsInOrder typeTables =
  case Data.SortedMap.toList typeTables.coercions of
    [(coercedNodeId, [MutableToSharedReference, ArrayToSlice 2])] =>
      lookup coercedNodeId typeTables.expressionTypes == Just (refMut (array i32 2))
    _ => False

referenceToMutableReferenceRecordsBothCoercionsInOrder : TypeTables -> Bool
referenceToMutableReferenceRecordsBothCoercionsInOrder typeTables =
  case values typeTables.coercions of
    [[ReferenceToInnerReference, MutableToSharedReference]] => True
    _ => False

coercionBoundaryTests : List TestResult
coercionBoundaryTests = Test.do
  test "a returned array reference coerces to a slice reference" $
    signaturesAndBodiesOutcome "fn f(xs: &[i32; 3]) -> &[i32] { xs }"
      `shouldBe` accepted

  test "an assigned array reference coerces to a slice reference" $
    signaturesAndBodiesOutcome "fn f(a: &[i32; 2], s: &[i32]) { let mut t = s; t = a; }"
      `shouldBe` accepted

  test "a mutable array reference can reborrow as a shared slice argument" $
    signaturesAndBodiesOutcome "fn first(xs: &[i32]) -> i32 { xs[0] } fn f() -> i32 { let mut xs = [1, 2]; first(&mut xs) }"
      `shouldBe` accepted

  test "a mutable array reference coerces to a mutable slice argument" $
    signaturesAndBodiesOutcome "fn replace(xs: &mut [i32]) { xs[0] = 7; } fn f() -> i32 { let mut xs = [1, 2]; replace(&mut xs); xs[0] }"
      `shouldBe` accepted

  test "a gate specializes to a borrowed function-typed parameter" $
    signaturesAndBodiesOutcome "fn apply_gate(g: unitary fn(q: &qbit), q: &qbit) { g(q); } fn f(q: &qbit) { apply_gate(H, q); }"
      `shouldBe` accepted

  test "an ordinary call cannot widen a concrete f32 to f64" $
    signaturesAndBodiesOutcome "fn take(x: f64) {} fn f(x: f32) { take(x); }"
      `shouldBe` rejectedWith (TypeMismatch f64 f32 (spanAt 1 40))

  test "an expected tuple type coerces an array reference component to a slice" $
    signaturesAndBodiesOutcome "fn f(a: &[i32; 2]) -> i32 { let t: (&[i32], i32) = (a, 1); t.1 }" `shouldBe` accepted

  test "a mutable array reference coerces to a shared slice reference, recording both coercions in order" $
    bimap show mutableArrayBorrowRecordsBothReferenceCoercionsInOrder (signaturesAndBodiesTables "fn f() { let mut a = [1, 2]; let s: &[i32] = &mut a; }")
      `shouldBe` Right True

  test "a shared array reference does not coerce to a mutable slice reference" $
    signaturesAndBodiesOutcome "fn f() { let a = [1, 2]; let s: &mut [i32] = &a; }"
      `shouldBe` rejectedWith (TypeMismatch (refMut (slice i32)) (ref (array i32 2)) (spanAt 1 46))

  test "a reference to a reference coerces to the reference it reaches" $
    signaturesAndBodiesOutcome "fn g(x: &i32) -> i32 { *x } fn f(xs: &[i32]) -> i32 { let mut s = 0; for x in xs { s += g(&x) + g(& &x); } s }"
      `shouldBe` accepted

  test "a reference to a mutable reference coerces to a shared reference, and to a mutable one when it is mutable itself" $
    signaturesAndBodiesOutcome "fn g(x: &i32) {} fn h(x: &mut i32) {} fn f(r: &mut i32) { let mut m = r; g(&m); g(&mut m); h(&mut m); h(&mut &mut m); }"
      `shouldBe` accepted

  test "a reference to a slice reference coerces to the slice reference" $
    signaturesAndBodiesOutcome "fn g(xs: &[i32]) {} fn h(xs: &mut [i32]) {} fn f(s: &[i32], m: &mut [i32]) { g(&s); g(&m); let mut n = m; h(&mut n); }"
      `shouldBe` accepted

  test "a reference to a qbit reference coerces to the qbit reference" $
    signaturesAndBodiesOutcome "fn g(q: &qbit) {} fn h(qs: &[qbit]) {} fn f(qs: &[qbit]) { for q in qs { g(&q); } h(&qs); }"
      `shouldBe` accepted

  test "removing an outer reference and sharing the inner one are recorded in that order" $
    bimap show referenceToMutableReferenceRecordsBothCoercionsInOrder (signaturesAndBodiesTables "fn g(x: &i32) {} fn f(r: & &mut i32) { g(r); }")
      `shouldBe` Right True

  test "a reference to an array reference does not coerce to a slice reference" $
    signaturesAndBodiesOutcome "fn g(xs: &[i32]) {} fn f(a: &[i32; 2]) { g(&a); }"
      `shouldBe` rejectedWith (TypeMismatch (ref (slice i32)) (ref (ref (array i32 2))) (spanAt 1 44))

  test "a shared reference to a mutable reference does not coerce to a mutable reference" $
    signaturesAndBodiesOutcome "fn g(x: &mut i32) {} fn f(r: & &mut i32) { g(r); }"
      `shouldBe` rejectedWith (TypeMismatch (refMut i32) (ref (refMut i32)) (spanAt 1 46))

  test "a mutable reference cannot be reached through a shared reference inside a mutable one" $
    signaturesAndBodiesOutcome "fn g(x: &mut i32) {} fn f(r: &i32) { let mut s = r; g(&mut s); }"
      `shouldBe` rejectedWith (MutableBorrowThroughSharedReference (spanAt 1 55))

  test "a reference does not coerce to a reference to a reference" $
    signaturesAndBodiesOutcome "fn g(x: & &i32) {} fn f(r: &i32) { g(r); }"
      `shouldBe` rejectedWith (TypeMismatch (ref (ref i32)) (ref i32) (spanAt 1 38))

  test "a reference to a reference to another type is a mismatch of the whole types" $
    signaturesAndBodiesOutcome "fn g(x: &u8) {} fn f(r: &i32) { g(&r); }"
      `shouldBe` rejectedWith (TypeMismatch (ref u8) (ref (ref i32)) (spanAt 1 35))

  test "each element of a borrowed array coerces to the element type of the expected slice or array" $
    signaturesAndBodiesOutcome "fn g(xs: &[&[i32]]) {} fn f() { let a: &[&[i32]] = &[&[1, 2], &[3]]; let b: &[&[i32]; 2] = &[&[1, 2], &[3]]; let c: &mut [&[i32]] = &mut [&[1, 2], &[3]]; let d: &[&[&[i32]]] = &[&[&[1, 2], &[3]], &[&[4]]]; g(&[&[1, 2], &[3]]); }"
      `shouldBe` accepted

  test "each component of a borrowed tuple coerces to its expected component type" $
    signaturesAndBodiesOutcome "fn f() { let a: &(&[i32], i32) = &(&[1, 2], 3); let b: &[(&[i32], u8)] = &[(&[1, 2], 1), (&[3], 2)]; }"
      `shouldBe` accepted

  test "a borrowed repetition, block, if or loop passes on the expected referenced type" $
    signaturesAndBodiesOutcome "fn f(c: bool, r: &[i32; 2]) { let a: &[&[i32]; 3] = &[&[1, 2]; 3]; let b: & &[i32] = &{ r }; let d: &[&[i32]; 2] = &if c { [&[1, 2], &[3]] } else { [&[1], &[]] }; let e: &[&[i32]; 2] = &loop { break [&[1, 2], &[3]]; }; }"
      `shouldBe` accepted

  test "a borrow of a borrow passes on the expected type, but the inner borrow does not coerce" $
    ( signaturesAndBodiesOutcome "fn f() { let a: & &[&[i32]; 2] = & &[&[1, 2], &[3]]; let b: & &(&[i32], i32) = & &(&[1, 2], 3); }"
    , signaturesAndBodiesOutcome "fn f() { let a: & &[i32] = & &[1, 2]; }"
    ) `shouldBe` (accepted, rejectedWith (TypeMismatch (ref (ref (slice i32))) (ref (ref (array i32 2))) (spanAt 1 28)))

  test "the elements of a borrowed local array do not coerce" $
    signaturesAndBodiesOutcome "fn f() { let a = [&[1, 2], &[3, 4]]; let s: &[&[i32]] = &a; }"
      `shouldBe` rejectedWith (TypeMismatch (ref (slice (ref (slice i32)))) (ref (array (ref (array i32 2)) 2)) (spanAt 1 57))

  -- As in Rust, which passes no element type from a slice to a repetition.
  test "the element of a borrowed repetition does not coerce to the element type of an expected slice" $
    signaturesAndBodiesOutcome "fn f() { let s: &[&[i32]] = &[&[1, 2]; 3]; }"
      `shouldBe` rejectedWith (TypeMismatch (ref (slice (ref (slice i32)))) (ref (array (ref (array i32 2)) 3)) (spanAt 1 29))

  test "a borrowed array reports a wrong element at the element, and a wrong length at the borrow" $
    ( signaturesAndBodiesOutcome "fn f() { let s: &[i32] = &[true]; }"
    , signaturesAndBodiesOutcome "fn f() { let s: &[&[i32]; 3] = &[&[1, 2], &[3]]; }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch i32 bool (spanAt 1 28))
      , rejectedWith (TypeMismatch (ref (array (ref (slice i32)) 3)) (ref (array (ref (slice i32)) 2)) (spanAt 1 32)) )

  -- The expected type of a reference states no quantum usage for the qubits it borrows.
  test "owned qubits can be borrowed as parts of a new tuple, array or block value" $
    signaturesAndBodiesOutcome "fn f(p: qbit, q: qbit, r: qbit, s: qbit, t: qbit) { let a: &(qbit, qbit) = &(p, q); let b: &[qbit] = &[r, s]; let c: &qbit = &{ t }; }"
      `shouldBe` accepted

  -- Checking the elements in turn would fix the open element type to a's type.
  test "the elements of a borrowed array assigned where the element type is open are joined" $
    signaturesAndBodiesOutcome "classical fn a(x: u32) -> u32 { x } fn b(x: u32) -> u32 { x } fn f() { let mut s = &[][0..0]; s = &[a, b]; }"
      `shouldBe` accepted

-- Reborrows (spec section 51). An exclusive reference that is not reborrowed is moved. As in Rust, the
-- place a value is used in decides which, not its type.
elementsRecordAReborrowBeforeTheirCoercions : TypeTables -> Bool
elementsRecordAReborrowBeforeTheirCoercions typeTables =
  case values typeTables.coercions of
    [[Reborrow, MutableToSharedReference, ArrayToSlice 2], [Reborrow, MutableToSharedReference, ArrayToSlice 2]] => True
    _ => False

reborrowTests : List TestResult
reborrowTests = Test.do
  test "a mutable reference is reborrowed where a reference is expected" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn inc(x: &mut i32) {} fn f(m: &mut i32) { inc(m); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn read(x: &i32) {} fn f(m: &mut i32) { read(m); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut i32) { let r: &mut i32 = m; let s: &i32 = n; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32) { let r: &mut i32; r = m; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32) -> &mut i32 { m }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut i32, o: &mut i32) { let t: (&mut i32, i32) = (m, 1); let a: [&mut i32; 2] = [n, o]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32, o: &mut i32) { let r: &mut i32 = { m }; let s: &mut i32 = if c { n } else { o }; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32) { let r: &mut i32 = loop { if c { break m; } break n; }; }")
    ) `shouldBe` (Right ["m"], Right ["m"], Right ["m", "n"], Right ["m"], Right ["m"], Right ["m", "n", "o"], Right ["m", "n", "o"], Right ["m", "n"])

  test "a mutable reference is moved where no type is expected" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32) { let r = m; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32) { let r = { m }; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32) { let t = (m, 1); }")
    ) `shouldBe` (Right [], Right [], Right [])

  test "a mutable reference is moved while the expected type or its own type is open" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut i32) { let mut r; r = m; r = n; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32) { let x; let r: &mut i32 = x; x = m; }")
    ) `shouldBe` (Right ["n"], Right ["m"])

  test "a function's argument in a place whose type is open when it is typed is moved" $
    ( bimap show numberOfReborrows (signaturesAndBodiesTables "fn g(x: &qbit, y: &qbit) {} fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); g(qs[!j], r); let _: &usize = j; }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn g(x: &qbit, y: &qbit) {} fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); g({ qs[!j] }, r); let _: &usize = j; }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn g(x: &qbit, y: &qbit) {} fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); g(if c { qs[!j] } else { q }, r); let _: &usize = j; }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn g(x: &qbit, y: &qbit) {} fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); g(loop { if c { break qs[!j]; } break q; }, r); let _: &usize = j; }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn g(x: &qbit, y: &qbit) {} fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); g(qs[!j], { let _: &usize = j; r }); }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn g(x: &qbit, y: &qbit) {} fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let v; v = q; g(v, r); }")
    ) `shouldBe` (Right 1, Right 1, Right 2, Right 2, Right 1, Right 2)

  test "an array reborrows the elements that a join coerces and the later ones" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut i32, o: &mut i32) { let a = [m, n, o]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut i32, s: &i32) { let a = [m, s]; let b = [s, n]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut i32, s: &i32) { let a = [m, n, s]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut [i32; 2], n: &mut [i32]) { let a = [m, n]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut [i32; 2], n: &mut [i32]) { let a = [n, m]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut &mut i32) { let a = [m, n]; }")
    ) `shouldBe` (Right ["n", "o"], Right ["m", "n"], Right ["m", "n"], Right ["m"], Right ["m"], Right ["n"])

  test "a part of a later array element is reborrowed" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut i32) { let a = [m, { n }]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32, o: &mut i32) { let a = [m, if c { n } else { o }]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32, n: &mut i32) { let a = [(m, 1), (n, 2)]; }")
    ) `shouldBe` (Right ["n"], Right ["n", "o"], Right ["n"])

  test "the branches of an if without an expected type are moved, also when they are coerced" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32) { let r = if c { m } else { n }; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, s: &i32) { let r = if c { m } else { s }; let t = if c { s } else { m }; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut [i32; 2], n: &mut [i32], o: &mut [i32]) { let r = if c { m } else if c { n } else { o }; }")
    ) `shouldBe` (Right [], Right [], Right [])

  test "every branch of an if is reborrowed where a reference is expected of it, also in a chain and when it is coerced" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32, o: &mut i32) { let r: &mut i32 = if c { m } else if c { n } else { o }; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut [i32; 2], n: &mut [i32], s: &[i32]) { let r: &[i32] = if c { m } else if c { s } else { n }; }")
    ) `shouldBe` (Right ["m", "n", "o"], Right ["m", "n"])

  test "a loop without an expected type reborrows every break value but the first" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32, o: &mut i32) { let r = loop { if c { break m; } if c { break n; } break o; }; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, s: &i32) { let r = loop { if c { break s; } break m; }; }")
    ) `shouldBe` (Right ["n", "o"], Right ["m"])

  test "a loop that is joined with earlier values also reborrows its first break value, unless those are all of type !" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32, o: &mut i32) { let r = [m, loop { if c { break n; } break o; }]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32, s: &i32) { let r = [m, loop { if c { break n; } break s; }]; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32) { let r = [return, loop { if c { break m; } break n; }]; }")
    ) `shouldBe` (Right ["n", "o"], Right ["m", "n"], Right ["n"])

  test "a place that a break value gives through a block, an if or another loop is reborrowed once where a reference is expected of the loop" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(m: &mut i32) { let r: &mut i32 = loop { break { m }; }; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32) { let r: &mut i32 = loop { break if c { m } else { n }; }; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, m: &mut i32, n: &mut i32) { let r: &i32 = loop { if c { break m; } break loop { break n; }; }; }")
    ) `shouldBe` (Right ["m"], Right ["m", "n"], Right ["m", "n"])

  test "a qbit reference is reborrowed as a mutable one is, and a shared classical one is copied" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn h(q: &qbit) {} fn f(q: &qbit) { h(q); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(p: &qbit, q: &[&qbit; 2], r: &qbit) { let a = [p, r]; let b: &[&qbit] = q; }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn read(x: &i32) {} fn f(s: &i32) { read(s); let t: &i32 = s; let a = [s, s]; }")
    ) `shouldBe` (Right ["q"], Right ["q", "r"], Right [])

  test "a reference whose referent is open when it is reborrowed may reach a qubit" $
    bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(w: &[qbit]) { let mut s = &[][0..0]; let mut t = &[][0..0]; t = s; s = w; }")
      `shouldBe` Right ["w", "s"]

  test "a reborrow comes before the coercions of the new reference" $
    bimap show elementsRecordAReborrowBeforeTheirCoercions (signaturesAndBodiesTables "fn f(xs: &mut [&mut [i32; 2]], s: &[i32]) { let r: &[i32] = xs[0]; let a = [xs[1], s]; }")
      `shouldBe` Right True

  test "a place of open expected type is moved, so it may be behind a shared reference for pass B" $
    signaturesAndBodiesOutcome "fn f(rs: &[&mut i32]) { let mut r; r = rs[0]; }" `shouldBe` accepted

export
runReferenceTests : IO Bool
runReferenceTests =
  runTests $ concat
    [ referenceTests
    , dereferenceTests
    , coercionBoundaryTests
    , reborrowTests
    ]
