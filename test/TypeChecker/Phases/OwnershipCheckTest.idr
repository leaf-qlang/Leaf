module TypeChecker.Phases.OwnershipCheckTest

import Data.List
import TestFramework

import Compiler.Frontend.TypeChecker.TypeError
import TypeChecker.Helper

%default total

--------------------------------------------------------------------------------
-- Pass C, part 2: ownership, initialization and cleanup
--------------------------------------------------------------------------------
-- OwnershipCheck interprets the recorded events over control flow: definite
-- initialization and mutability, linearity and affine drops,
-- partial moves, exclusive loans with non-lexical lifetimes, reference
-- lifetimes, and the proofs behind scratch, `:=`, uncompute and transformed
-- blocks. An initialization or mutability error points at the offending read
-- or write; a loan conflict at the conflicting access; an unconsumed or
-- unreclaimable qubit at the binding that introduced it.
--------------------------------------------------------------------------------

-- Initialization and mutability
initializationTests : List TestResult
initializationTests = Test.do
  test "a local may be initialized once after its declaration" $
    typeCheckOutcome "fn f() -> i32 { let x: i32; x = 1; x }" `shouldBe` accepted

  test "reading an uninitialized local is rejected" $
    typeCheckOutcome "fn f() -> i32 { let x: i32; x }"
      `shouldBe` rejectedWith (UninitializedPlace "x" (spanAt 1 29))

  test "a local initialized in one branch only is not definitely initialized" $
    typeCheckOutcome "fn f(c: bool) -> i32 { let x: i32; if c { x = 1; } x }"
      `shouldBe` rejectedWith (UninitializedPlace "x" (spanAt 1 52))

  test "a local initialized in both branches is definitely initialized" $
    typeCheckOutcome "fn f(c: bool) -> i32 { let x: i32; if c { x = 1; } else { x = 2; } x }"
      `shouldBe` accepted

  test "an uninitialized local in a const fn is rejected" $
    typeCheckOutcome "const fn f() -> u32 { let x: u32; x }"
      `shouldBe` rejectedWith (UninitializedPlace "x" (spanAt 1 35))

  test "a compound assignment needs an initialized target" $
    typeCheckOutcome "fn f() { let mut x: i32; x += 1; }"
      `shouldBe` rejectedWith (UninitializedPlace "x" (spanAt 1 26))

  test "a second assignment needs mut" $
    typeCheckOutcome "fn f() { let x: i32; x = 1; x = 2; }"
      `shouldBe` rejectedWith (ImmutableAssignment "x" (spanAt 1 29))

  test "an initialized immutable local cannot be reassigned" $
    typeCheckOutcome "fn f() { let x = 1; x = 2; }"
      `shouldBe` rejectedWith (ImmutableAssignment "x" (spanAt 1 21))

  test "a mutable local can be reassigned" $
    typeCheckOutcome "fn f() -> i32 { let mut x = 1; x = 2; x }" `shouldBe` accepted

  test "an element of an immutable array cannot be assigned" $
    typeCheckOutcome "fn f() { let a = [1, 2]; a[0] = 3; }"
      `shouldBe` rejectedWith (ImmutableAssignment "a" (spanAt 1 26))

  test "a field of an immutable tuple cannot be assigned" $
    typeCheckOutcome "fn f() { let t = (0, 0.0); t.0 = 3; }"
      `shouldBe` rejectedWith (ImmutableAssignment "t" (spanAt 1 28))

  test "elements of mutable arrays and tuples can be assigned" $
    typeCheckOutcome "fn f() { let mut x: [i32; 2] = [0, 0]; x[0] = 10; let mut t: (i32, f64) = (0, 0.0); t.0 = 3; }"
      `shouldBe` accepted

  test "a mutable borrow needs a mutable place" $
    typeCheckOutcome "fn f() { let x = 10; let r = &mut x; }"
      `shouldBe` rejectedWith (MutableBorrowOfImmutable "x" (spanAt 1 30))

  test "a qubit can be moved and replaced in place" $
    typeCheckOutcome "fn f() -> qbit { let mut q = qalloc(); q = H(q); q }" `shouldBe` accepted

  test "replacing a live linear qubit loses it" $
    typeCheckOutcome "fn f() -> qbit { let mut q = qalloc(); q = qalloc(); q }"
      `shouldBe` rejectedWith (LinearQbitNotConsumed (spanAt 1 40))

  test "a loop body runs before its break" $
    typeCheckOutcome "fn f() -> i32 { let x: i32; loop { x = 1; break; } x }" `shouldBe` accepted

  test "an immutable local assigned in a loop is assigned twice" $
    typeCheckOutcome "fn f() { let x: i32; loop { x = 1; } }"
      `shouldBe` rejectedWith (ImmutableAssignment "x" (spanAt 1 29))

  test "an immutable parameter cannot be assigned" $
    typeCheckOutcome "fn f(x: i32) { x = 1; }"
      `shouldBe` rejectedWith (ImmutableAssignment "x" (spanAt 1 16))

  test "a compound assignment needs a mutable target" $
    typeCheckOutcome "fn f() { let x = 1; x += 1; }"
      `shouldBe` rejectedWith (ImmutableAssignment "x" (spanAt 1 21))

  -- Pass B already rejects it (step 8).
  test "a constant cannot be assigned" $
    typeCheckOutcome "const N: i32 = 1; fn f() { N = 2; }"
      `shouldBe` rejectedWith (InvalidAssignmentTarget "constant" "N" (spanAt 1 28))

-- Linearity
linearityTests : List TestResult
linearityTests = Test.do
  test "a linear qubit must be consumed" $
    typeCheckOutcome "fn f() { let q = qalloc(); }"
      `shouldBe` rejectedWith (LinearQbitNotConsumed (spanAt 1 14))

  test "a linear qubit parameter must be consumed" $
    typeCheckOutcome "fn f(q: qbit) {}"
      `shouldBe` rejectedWith (LinearQbitNotConsumed (spanAt 1 6))

  test "returning a qubit consumes it" $
    typeCheckOutcome "fn f() -> qbit { qalloc() }" `shouldBe` accepted

  test "a qubit consumed on one path only is not consumed" $
    typeCheckOutcome "fn f(c: bool) { let q = qalloc(); if c { discard(q); } }"
      `shouldBe` rejectedWith (LinearQbitNotConsumed (spanAt 1 21))

  test "a qubit consumed on every path is consumed" $
    typeCheckOutcome "fn f(c: bool) { let q = qalloc(); if c { discard(q); } else { let b = measr(q); } }"
      `shouldBe` accepted

  test "a qubit consumed only inside a loop that may not run is not consumed" $
    typeCheckOutcome "fn f(n: u32) { let q = qalloc(); for i in 0..n { discard(q); break; } }"
      `shouldBe` rejectedWith (LinearQbitNotConsumed (spanAt 1 20))

-- Partial moves
partialMoveTests : List TestResult
partialMoveTests = Test.do
  test "tuple components can be moved separately" $
    typeCheckOutcome "fn f() { let p = (qalloc(), qalloc()); discard(p.0); discard(p.1); }"
      `shouldBe` accepted

  test "a partially moved tuple cannot be used whole" $
    typeCheckOutcome "fn f() -> (qbit, qbit) { let p = (qalloc(), qalloc()); discard(p.0); p }"
      `shouldBe` rejectedWith (UseAfterMove "p" (spanAt 1 70))

  test "array elements at constant indexes can be moved separately" $
    typeCheckOutcome "fn f() -> [bit; 2] { let qs = qalloc(3); let (b0, b1) = measr(qs[0], qs[1]); discard(qs[2]); [b0, b1] }"
      `shouldBe` accepted

  test "an array with a moved element cannot be used whole" $
    typeCheckOutcome "fn f() { let qs = qalloc(2); discard(qs[0]); discard(qs); }"
      `shouldBe` rejectedWith (UseAfterMove "qs" (spanAt 1 54))

  test "the remaining elements of a partially moved array must be consumed" $
    typeCheckOutcome "fn f() { let qs = qalloc(2); discard(qs[0]); }"
      `shouldBe` rejectedWith (LinearQbitNotConsumed (spanAt 1 14))

  test "a move through a dynamic index is not tracked" $
    typeCheckOutcome "fn f(i: usize) { let qs = qalloc(2); discard(qs[i]); discard(qs[1 - i]); }"
      `shouldBe` rejectedWith (UntrackedElementMove (spanAt 1 46))

  test "a borrow through a dynamic index stays usable" $
    typeCheckOutcome "fn f(i: usize) { let qs = qalloc(4); H(&qs[i]); discard(qs); }" `shouldBe` accepted

  test "an owned qubit cannot be moved out through a reference" $
    typeCheckOutcome "fn f(qs: &[qbit]) { discard(qs[0]); }"
      `shouldBe` rejectedWith (MoveOutOfBorrow (spanAt 1 29))

  test "an array of qubits cannot be moved out through a reference, wherever inference decides its type" $
    ( typeCheckOutcome "fn f() { let r = &[[]]; let x = r[0]; let _: &[[qbit; 0]; 1] = r; let y = [x, r[0]]; }"
    , typeCheckOutcome "fn f() { let r = &[[]]; let _: &[[qbit; 0]; 1] = r; let x = r[0]; let y = [x, r[0]]; }"
    ) `shouldBe`
      ( rejectedWith (MoveOutOfBorrow (spanAt 1 33))
      , rejectedWith (MoveOutOfBorrow (spanAt 1 61))
      )

  test "a tuple component that holds qubits cannot be moved out through a reference, wherever inference decides its type" $
    ( typeCheckOutcome "fn f() { let r = &([], 1); let x = r.0; let _: &([qbit; 0], i32) = r; let y = [x, r.0]; }"
    , typeCheckOutcome "fn f() { let r = &([], 1); let _: &([qbit; 0], i32) = r; let x = r.0; let y = [x, r.0]; }"
    ) `shouldBe`
      ( rejectedWith (MoveOutOfBorrow (spanAt 1 36))
      , rejectedWith (MoveOutOfBorrow (spanAt 1 66))
      )

  test "a moved array element can be replaced at a constant index" $
    typeCheckOutcome "fn f() { let mut qs = qalloc(2); discard(qs[0]); qs[0] = qalloc(); discard(qs); }"
      `shouldBe` accepted

-- Exclusive loans and non-lexical lifetimes
loanTests : List TestResult
loanTests = Test.do
  test "a qubit cannot be borrowed twice in one call" $
    typeCheckOutcome "fn f(q: &qbit) { CX(q, q); }"
      `shouldBe` rejectedWith (OverlappingBorrow (spanAt 1 24))

  test "two different qubits can be borrowed in one call" $
    typeCheckOutcome "fn f(a: &qbit, b: &qbit) { CX(a, b); }" `shouldBe` accepted

  test "disjoint elements of a qubit slice can be borrowed together" $
    typeCheckOutcome "fn f() { let qs: [qbit; 4] = qalloc(4); let qv: &[qbit] = &qs[..]; CX(&qv[1], &qv[2]); discard(qs); }"
      `shouldBe` accepted

  test "the same element of a qubit slice cannot be borrowed twice" $
    typeCheckOutcome "fn f() { let qs: [qbit; 4] = qalloc(4); let qv: &[qbit] = &qs[..]; CX(&qv[1], &qv[1]); discard(qs); }"
      `shouldBe` rejectedWith (OverlappingBorrow (spanAt 1 79))

  test "overlapping qubit slices cannot be live together" $
    typeCheckOutcome "fn f() { let qs: [qbit; 4] = qalloc(4); let a = &qs[0..2]; let b = &qs[1..3]; H(&a[0]); H(&b[0]); discard(qs); }"
      `shouldBe` rejectedWith (OverlappingBorrow (spanAt 1 68))

  test "a loan ends at its last use" $
    typeCheckOutcome "fn f() { let mut a = [1, 2]; let r1 = &mut a; r1[0] = 3; let r2 = &mut a; r2[0] = 4; }"
      `shouldBe` accepted

  test "two live mutable loans of one place conflict" $
    typeCheckOutcome "fn f() { let mut a = [1, 2]; let r1 = &mut a; let r2 = &mut a; r1[0] = 3; r2[0] = 4; }"
      `shouldBe` rejectedWith (OverlappingBorrow (spanAt 1 56))

  test "shared classical loans can coexist" $
    typeCheckOutcome "fn f() -> i32 { let a = [1, 2]; let r1 = &a; let r2 = &a; r1[0] + r2[1] }"
      `shouldBe` accepted

  test "a place cannot be read while it is mutably borrowed" $
    typeCheckOutcome "fn f() { let mut a = [1, 2]; let r = &mut a; let y = a[0]; r[0] = 1; }"
      `shouldBe` rejectedWith (OverlappingBorrow (spanAt 1 54))

  test "a borrowed qubit cannot be moved while the loan is live" $
    typeCheckOutcome "fn f() { let q = qalloc(); let r = &q; discard(q); H(r); }"
      `shouldBe` rejectedWith (OverlappingBorrow (spanAt 1 48))

  test "a loop index that cannot reach the target does not overlap it" $
    typeCheckOutcome "unitary fn f(qs: [qbit; 5]) -> [qbit; 5] { for i in 0..4 { ctrl(&qs[i]).apply(X)(&qs[4]); } qs }"
      `shouldBe` accepted

  test "a loop index that can reach the target overlaps it" $
    typeCheckOutcome "unitary fn f(qs: [qbit; 5]) -> [qbit; 5] { for i in 0..5 { ctrl(&qs[i]).apply(X)(&qs[4]); } qs }"
      `shouldBe` rejectedWith (OverlappingBorrow (spanAt 1 82))

  test "dynamic indexes are not proven disjoint" $
    typeCheckOutcome "fn f(qs: &[qbit], i: usize, j: usize) { CX(&qs[i], &qs[j]); }"
      `shouldBe` rejectedWith (OverlappingBorrow (spanAt 1 52))

  test "a loan used again on the next iteration stays live" $
    typeCheckOutcome "fn f(qs: &[qbit]) { let r = &qs[0]; for i in 0..2 { H(r); H(&qs[0]); } }"
      `shouldBe` rejectedWith (OverlappingBorrow (spanAt 1 61))

  test "a place cannot be written while it is shared-borrowed" $
    typeCheckOutcome "fn f() { let mut a = [1, 2]; let r = &a; a[0] = 3; let y = r[0]; }"
      `shouldBe` rejectedWith (OverlappingBorrow (spanAt 1 42))

  test "a place cannot be mutably borrowed twice in one call" $
    typeCheckOutcome "fn g(a: &mut [i32], b: &mut [i32]) {} fn f() { let mut x = [1]; g(&mut x, &mut x); }"
      `shouldBe` rejectedWith (OverlappingBorrow (spanAt 1 75))

  test "a place can be shared-borrowed twice in one call" $
    typeCheckOutcome "fn g(a: &[i32], b: &[i32]) {} fn f() { let x = [1]; g(&x, &x); }" `shouldBe` accepted

-- One qubit used twice in a call. The controls and the qbit arguments of one call are all
-- different qubits, however each is written. A second use of an owned qubit is a use after
-- its move, and a second use of a borrowed one overlaps the loan that lasts for the call.
-- A user function has no `ctrl` support, so every controlled callable here is a gate.
repeatedQubitTests : List TestResult
repeatedQubitTests = Test.do
  test "no two-qubit gate takes one owned qubit twice" $
    map typeCheckOutcome
      [ "fn f(q: qbit) -> (qbit, qbit) { CNOT(q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CX(q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CY(q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CZ(q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CH(q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CS(q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CSDG(q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CT(q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CTDG(q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CSX(q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CSXDG(q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { SWAP(q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CRX(0.5, q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CRY(0.5, q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CRZ(0.5, q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CU1(0.5, q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CP(0.5, q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { RXX(0.5, q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { RYY(0.5, q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { RZZ(0.5, q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { RZX(0.5, q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CU2(0.5, 0.5, q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CU3(0.5, 0.5, 0.5, q, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CU(0.5, 0.5, 0.5, 0.5, q, q) }" ]
      `shouldBe`
      [ rejectedWith (UseAfterMove "q" (spanAt 1 41)), rejectedWith (UseAfterMove "q" (spanAt 1 39))
      , rejectedWith (UseAfterMove "q" (spanAt 1 39)), rejectedWith (UseAfterMove "q" (spanAt 1 39))
      , rejectedWith (UseAfterMove "q" (spanAt 1 39)), rejectedWith (UseAfterMove "q" (spanAt 1 39))
      , rejectedWith (UseAfterMove "q" (spanAt 1 41)), rejectedWith (UseAfterMove "q" (spanAt 1 39))
      , rejectedWith (UseAfterMove "q" (spanAt 1 41)), rejectedWith (UseAfterMove "q" (spanAt 1 40))
      , rejectedWith (UseAfterMove "q" (spanAt 1 42)), rejectedWith (UseAfterMove "q" (spanAt 1 41))
      , rejectedWith (UseAfterMove "q" (spanAt 1 45)), rejectedWith (UseAfterMove "q" (spanAt 1 45))
      , rejectedWith (UseAfterMove "q" (spanAt 1 45)), rejectedWith (UseAfterMove "q" (spanAt 1 45))
      , rejectedWith (UseAfterMove "q" (spanAt 1 44)), rejectedWith (UseAfterMove "q" (spanAt 1 45))
      , rejectedWith (UseAfterMove "q" (spanAt 1 45)), rejectedWith (UseAfterMove "q" (spanAt 1 45))
      , rejectedWith (UseAfterMove "q" (spanAt 1 45)), rejectedWith (UseAfterMove "q" (spanAt 1 50))
      , rejectedWith (UseAfterMove "q" (spanAt 1 55)), rejectedWith (UseAfterMove "q" (spanAt 1 59)) ]

  test "no two-qubit gate takes one borrowed qubit twice" $
    map typeCheckOutcome
      [ "fn f(q: &qbit) { CNOT(q, q); }"
      , "fn f(q: &qbit) { CX(q, q); }"
      , "fn f(q: &qbit) { CY(q, q); }"
      , "fn f(q: &qbit) { CZ(q, q); }"
      , "fn f(q: &qbit) { CH(q, q); }"
      , "fn f(q: &qbit) { CS(q, q); }"
      , "fn f(q: &qbit) { CSDG(q, q); }"
      , "fn f(q: &qbit) { CT(q, q); }"
      , "fn f(q: &qbit) { CTDG(q, q); }"
      , "fn f(q: &qbit) { CSX(q, q); }"
      , "fn f(q: &qbit) { CSXDG(q, q); }"
      , "fn f(q: &qbit) { SWAP(q, q); }"
      , "fn f(q: &qbit) { CRX(0.5, q, q); }"
      , "fn f(q: &qbit) { CRY(0.5, q, q); }"
      , "fn f(q: &qbit) { CRZ(0.5, q, q); }"
      , "fn f(q: &qbit) { CU1(0.5, q, q); }"
      , "fn f(q: &qbit) { CP(0.5, q, q); }"
      , "fn f(q: &qbit) { RXX(0.5, q, q); }"
      , "fn f(q: &qbit) { RYY(0.5, q, q); }"
      , "fn f(q: &qbit) { RZZ(0.5, q, q); }"
      , "fn f(q: &qbit) { RZX(0.5, q, q); }"
      , "fn f(q: &qbit) { CU2(0.5, 0.5, q, q); }"
      , "fn f(q: &qbit) { CU3(0.5, 0.5, 0.5, q, q); }"
      , "fn f(q: &qbit) { CU(0.5, 0.5, 0.5, 0.5, q, q); }" ]
      `shouldBe`
      [ rejectedWith (OverlappingBorrow (spanAt 1 26)), rejectedWith (OverlappingBorrow (spanAt 1 24))
      , rejectedWith (OverlappingBorrow (spanAt 1 24)), rejectedWith (OverlappingBorrow (spanAt 1 24))
      , rejectedWith (OverlappingBorrow (spanAt 1 24)), rejectedWith (OverlappingBorrow (spanAt 1 24))
      , rejectedWith (OverlappingBorrow (spanAt 1 26)), rejectedWith (OverlappingBorrow (spanAt 1 24))
      , rejectedWith (OverlappingBorrow (spanAt 1 26)), rejectedWith (OverlappingBorrow (spanAt 1 25))
      , rejectedWith (OverlappingBorrow (spanAt 1 27)), rejectedWith (OverlappingBorrow (spanAt 1 26))
      , rejectedWith (OverlappingBorrow (spanAt 1 30)), rejectedWith (OverlappingBorrow (spanAt 1 30))
      , rejectedWith (OverlappingBorrow (spanAt 1 30)), rejectedWith (OverlappingBorrow (spanAt 1 30))
      , rejectedWith (OverlappingBorrow (spanAt 1 29)), rejectedWith (OverlappingBorrow (spanAt 1 30))
      , rejectedWith (OverlappingBorrow (spanAt 1 30)), rejectedWith (OverlappingBorrow (spanAt 1 30))
      , rejectedWith (OverlappingBorrow (spanAt 1 30)), rejectedWith (OverlappingBorrow (spanAt 1 35))
      , rejectedWith (OverlappingBorrow (spanAt 1 40)), rejectedWith (OverlappingBorrow (spanAt 1 44)) ]

  test "a three-qubit gate takes no owned qubit twice, in any two positions" $
    map typeCheckOutcome
      [ "fn f(a: qbit, b: qbit) -> (qbit, qbit, qbit) { CCX(a, a, b) }"
      , "fn f(a: qbit, b: qbit) -> (qbit, qbit, qbit) { CCX(a, b, a) }"
      , "fn f(a: qbit, b: qbit) -> (qbit, qbit, qbit) { CCX(b, a, a) }"
      , "fn f(a: qbit, b: qbit) -> (qbit, qbit, qbit) { CSWAP(a, a, b) }"
      , "fn f(a: qbit, b: qbit) -> (qbit, qbit, qbit) { CSWAP(a, b, a) }"
      , "fn f(a: qbit, b: qbit) -> (qbit, qbit, qbit) { CSWAP(b, a, a) }" ]
      `shouldBe`
      [ rejectedWith (UseAfterMove "a" (spanAt 1 55)), rejectedWith (UseAfterMove "a" (spanAt 1 58))
      , rejectedWith (UseAfterMove "a" (spanAt 1 58)), rejectedWith (UseAfterMove "a" (spanAt 1 57))
      , rejectedWith (UseAfterMove "a" (spanAt 1 60)), rejectedWith (UseAfterMove "a" (spanAt 1 60)) ]

  test "a three-qubit gate takes no borrowed qubit twice, in any two positions" $
    map typeCheckOutcome
      [ "fn f(a: &qbit, b: &qbit) { CCX(a, a, b); }"
      , "fn f(a: &qbit, b: &qbit) { CCX(a, b, a); }"
      , "fn f(a: &qbit, b: &qbit) { CCX(b, a, a); }"
      , "fn f(a: &qbit, b: &qbit) { CSWAP(a, a, b); }"
      , "fn f(a: &qbit, b: &qbit) { CSWAP(a, b, a); }"
      , "fn f(a: &qbit, b: &qbit) { CSWAP(b, a, a); }" ]
      `shouldBe`
      [ rejectedWith (OverlappingBorrow (spanAt 1 35)), rejectedWith (OverlappingBorrow (spanAt 1 38))
      , rejectedWith (OverlappingBorrow (spanAt 1 38)), rejectedWith (OverlappingBorrow (spanAt 1 37))
      , rejectedWith (OverlappingBorrow (spanAt 1 40)), rejectedWith (OverlappingBorrow (spanAt 1 40)) ]

  test "two owned controls are different qubits" $
    map typeCheckOutcome
      [ "fn f(a: qbit, t: qbit) -> (qbit, qbit, qbit) { ctrl(a, a).apply(X)(t) }"
      , "fn f(a: qbit, b: qbit, t: qbit) -> (qbit, qbit, qbit, qbit) { ctrl(a, b, a).apply(X)(t) }"
      , "fn f(a: qbit, b: qbit, t: qbit) -> (qbit, qbit, qbit, qbit) { ctrl(b, a, a).apply(X)(t) }"
      , "fn f(a: qbit, t: qbit) -> (qbit, qbit, qbit) { ctrl(a, a).on(bs\"10\").apply(X)(t) }"
      , "fn f(a: qbit) -> (qbit, qbit) { ctrl(a, a).apply(GPHASE)(0.5) }" ]
      `shouldBe`
      [ rejectedWith (UseAfterMove "a" (spanAt 1 56)), rejectedWith (UseAfterMove "a" (spanAt 1 74))
      , rejectedWith (UseAfterMove "a" (spanAt 1 74)), rejectedWith (UseAfterMove "a" (spanAt 1 56))
      , rejectedWith (UseAfterMove "a" (spanAt 1 41)) ]

  test "two borrowed controls are different qubits" $
    map typeCheckOutcome
      [ "fn f(a: &qbit, t: &qbit) { ctrl(a, a).apply(X)(t); }"
      , "fn f(a: &qbit, b: &qbit, t: &qbit) { ctrl(a, b, a).apply(X)(t); }"
      , "fn f(a: &qbit, b: &qbit, t: &qbit) { ctrl(b, a, a).apply(X)(t); }"
      , "fn f(a: &qbit, t: &qbit) { ctrl(a, a).on(bs\"10\").apply(X)(t); }"
      , "fn f(a: &qbit) { ctrl(a, a).apply(GPHASE)(0.5); }" ]
      `shouldBe`
      [ rejectedWith (OverlappingBorrow (spanAt 1 36)), rejectedWith (OverlappingBorrow (spanAt 1 49))
      , rejectedWith (OverlappingBorrow (spanAt 1 49)), rejectedWith (OverlappingBorrow (spanAt 1 36))
      , rejectedWith (OverlappingBorrow (spanAt 1 26)) ]

  test "an owned control is not a target" $
    map typeCheckOutcome
      [ "fn f(a: qbit) -> (qbit, qbit) { ctrl(a).apply(X)(a) }"
      , "fn f(a: qbit, b: qbit) -> (qbit, qbit, qbit) { ctrl(a, b).apply(X)(a) }"
      , "fn f(a: qbit, b: qbit) -> (qbit, qbit, qbit) { ctrl(b, a).apply(X)(a) }"
      , "fn f(a: qbit) -> (qbit, qbit) { ctrl(a).on(bs\"0\").apply(X)(a) }"
      , "fn f(a: qbit) -> (qbit, qbit) { ctrl(a).apply(RX)(0.5, a) }"
      , "fn f(a: qbit, t: qbit) -> (qbit, qbit, qbit) { ctrl(a).apply(CX)(a, t) }"
      , "fn f(a: qbit, t: qbit) -> (qbit, qbit, qbit) { ctrl(a).apply(CX)(t, a) }"
      , "fn f(a: qbit, t: qbit) -> (qbit, qbit, qbit) { ctrl(a).apply(CRX)(0.5, t, a) }"
      , "fn f(a: qbit, t: qbit, u: qbit) -> (qbit, qbit, qbit, qbit) { ctrl(a).apply(CCX)(t, u, a) }" ]
      `shouldBe`
      [ rejectedWith (UseAfterMove "a" (spanAt 1 50)), rejectedWith (UseAfterMove "a" (spanAt 1 68))
      , rejectedWith (UseAfterMove "a" (spanAt 1 68)), rejectedWith (UseAfterMove "a" (spanAt 1 60))
      , rejectedWith (UseAfterMove "a" (spanAt 1 56)), rejectedWith (UseAfterMove "a" (spanAt 1 66))
      , rejectedWith (UseAfterMove "a" (spanAt 1 69)), rejectedWith (UseAfterMove "a" (spanAt 1 75))
      , rejectedWith (UseAfterMove "a" (spanAt 1 88)) ]

  test "a borrowed control is not a target" $
    map typeCheckOutcome
      [ "fn f(a: &qbit) { ctrl(a).apply(X)(a); }"
      , "fn f(a: &qbit, b: &qbit) { ctrl(a, b).apply(X)(a); }"
      , "fn f(a: &qbit, b: &qbit) { ctrl(b, a).apply(X)(a); }"
      , "fn f(a: &qbit) { ctrl(a).on(bs\"0\").apply(X)(a); }"
      , "fn f(a: &qbit) { ctrl(a).apply(RX)(0.5, a); }"
      , "fn f(a: &qbit, t: &qbit) { ctrl(a).apply(CX)(a, t); }"
      , "fn f(a: &qbit, t: &qbit) { ctrl(a).apply(CX)(t, a); }"
      , "fn f(a: &qbit, t: &qbit) { ctrl(a).apply(CRX)(0.5, t, a); }"
      , "fn f(a: &qbit, t: &qbit, u: &qbit) { ctrl(a).apply(CCX)(t, u, a); }" ]
      `shouldBe`
      [ rejectedWith (OverlappingBorrow (spanAt 1 35)), rejectedWith (OverlappingBorrow (spanAt 1 48))
      , rejectedWith (OverlappingBorrow (spanAt 1 48)), rejectedWith (OverlappingBorrow (spanAt 1 45))
      , rejectedWith (OverlappingBorrow (spanAt 1 41)), rejectedWith (OverlappingBorrow (spanAt 1 46))
      , rejectedWith (OverlappingBorrow (spanAt 1 49)), rejectedWith (OverlappingBorrow (spanAt 1 55))
      , rejectedWith (OverlappingBorrow (spanAt 1 63)) ]

  test "two owned targets of a controlled gate are different qubits" $
    map typeCheckOutcome
      [ "fn f(c: qbit, a: qbit) -> (qbit, qbit, qbit) { ctrl(c).apply(CX)(a, a) }"
      , "fn f(c: qbit, a: qbit) -> (qbit, qbit, qbit) { ctrl(c).on(bs\"0\").apply(SWAP)(a, a) }"
      , "fn f(c: qbit, a: qbit) -> (qbit, qbit, qbit) { ctrl(c).apply(CRX)(0.5, a, a) }"
      , "fn f(c: qbit, a: qbit, t: qbit) -> (qbit, qbit, qbit, qbit) { ctrl(c).apply(CCX)(a, a, t) }"
      , "fn f(c: qbit, a: qbit, t: qbit) -> (qbit, qbit, qbit, qbit) { ctrl(c).apply(CCX)(a, t, a) }"
      , "fn f(c: qbit, a: qbit, t: qbit) -> (qbit, qbit, qbit, qbit) { ctrl(c).apply(CCX)(t, a, a) }" ]
      `shouldBe`
      [ rejectedWith (UseAfterMove "a" (spanAt 1 69)), rejectedWith (UseAfterMove "a" (spanAt 1 81))
      , rejectedWith (UseAfterMove "a" (spanAt 1 75)), rejectedWith (UseAfterMove "a" (spanAt 1 85))
      , rejectedWith (UseAfterMove "a" (spanAt 1 88)), rejectedWith (UseAfterMove "a" (spanAt 1 88)) ]

  test "two borrowed targets of a controlled gate are different qubits" $
    map typeCheckOutcome
      [ "fn f(c: &qbit, a: &qbit) { ctrl(c).apply(CX)(a, a); }"
      , "fn f(c: &qbit, a: &qbit) { ctrl(c).on(bs\"0\").apply(SWAP)(a, a); }"
      , "fn f(c: &qbit, a: &qbit) { ctrl(c).apply(CRX)(0.5, a, a); }"
      , "fn f(c: &qbit, a: &qbit, t: &qbit) { ctrl(c).apply(CCX)(a, a, t); }"
      , "fn f(c: &qbit, a: &qbit, t: &qbit) { ctrl(c).apply(CCX)(a, t, a); }"
      , "fn f(c: &qbit, a: &qbit, t: &qbit) { ctrl(c).apply(CCX)(t, a, a); }" ]
      `shouldBe`
      [ rejectedWith (OverlappingBorrow (spanAt 1 49)), rejectedWith (OverlappingBorrow (spanAt 1 61))
      , rejectedWith (OverlappingBorrow (spanAt 1 55)), rejectedWith (OverlappingBorrow (spanAt 1 60))
      , rejectedWith (OverlappingBorrow (spanAt 1 63)), rejectedWith (OverlappingBorrow (spanAt 1 63)) ]

  test "a gate held by a value or behind a reference takes no qubit twice" $
    map typeCheckOutcome
      [ "fn f(q: qbit) -> (qbit, qbit) { let g = CX; g(q, q) }"
      , "fn f(q: &qbit) { let g = CX; g(q, q); }"
      , "fn f(q: &qbit) { (&CX)(q, q); }"
      , "fn f(c: qbit) -> (qbit, qbit) { let g = X; ctrl(c).apply(g)(c) }"
      , "fn f(c: &qbit) { let g = X; ctrl(c).apply(g)(c); }" ]
      `shouldBe`
      [ rejectedWith (UseAfterMove "q" (spanAt 1 50)), rejectedWith (OverlappingBorrow (spanAt 1 35))
      , rejectedWith (OverlappingBorrow (spanAt 1 27)), rejectedWith (UseAfterMove "c" (spanAt 1 61))
      , rejectedWith (OverlappingBorrow (spanAt 1 46)) ]

  test "two borrows of one local in a call overlap" $
    map typeCheckOutcome
      [ "fn f(q: qbit) -> qbit { CX(&q, &q); q }"
      , "fn f(q: qbit) -> qbit { ctrl(&q).apply(X)(&q); q }"
      , "fn f(q: qbit, t: &qbit) -> qbit { ctrl(&q, &q).apply(X)(t); q }"
      , "fn f(q: &qbit) { CX(q, &q); }"
      , "fn f(q: &qbit) { ctrl(q).apply(X)(&q); }" ]
      `shouldBe`
      [ rejectedWith (OverlappingBorrow (spanAt 1 32)), rejectedWith (OverlappingBorrow (spanAt 1 43))
      , rejectedWith (OverlappingBorrow (spanAt 1 44)), rejectedWith (OverlappingBorrow (spanAt 1 24))
      , rejectedWith (OverlappingBorrow (spanAt 1 35)) ]

  -- The reference is live until the call, so a borrow before its use overlaps it too.
  test "a reference held by a local overlaps another borrow of its qubit" $
    map typeCheckOutcome
      [ "fn f(q: qbit) -> qbit { let r = &q; CX(r, &q); q }"
      , "fn f(q: qbit) -> qbit { let r = &q; CX(&q, r); q }"
      , "fn f(q: qbit) -> qbit { let r = &q; let s = &q; CX(r, s); q }"
      , "fn f(q: qbit) -> qbit { let r = &q; ctrl(r).apply(X)(&q); q }"
      , "fn f(q: qbit) -> qbit { let r = &q; ctrl(&q).apply(X)(r); q }"
      , "fn f(q: &qbit) { let r: &qbit = q; CX(q, r); }"
      , "fn f(q: &qbit) { let r: &qbit = q; ctrl(r).apply(X)(q); }" ]
      `shouldBe`
      [ rejectedWith (OverlappingBorrow (spanAt 1 43)), rejectedWith (OverlappingBorrow (spanAt 1 40))
      , rejectedWith (OverlappingBorrow (spanAt 1 45)), rejectedWith (OverlappingBorrow (spanAt 1 54))
      , rejectedWith (OverlappingBorrow (spanAt 1 42)), rejectedWith (OverlappingBorrow (spanAt 1 39))
      , rejectedWith (OverlappingBorrow (spanAt 1 53)) ]

  test "a qubit or a reference that was given a second name is not used by its first one" $
    map typeCheckOutcome
      [ "fn f(q: qbit) -> (qbit, qbit) { let r = q; CX(r, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { let r = q; ctrl(q).apply(X)(r) }"
      , "fn f(q: &qbit) { let r = q; CX(q, r); }"
      , "fn f(q: &qbit) { let r = q; ctrl(r).apply(X)(q); }" ]
      `shouldBe`
      [ rejectedWith (UseAfterMove "q" (spanAt 1 50)), rejectedWith (UseAfterMove "q" (spanAt 1 49))
      , rejectedWith (UseAfterMove "q" (spanAt 1 32)), rejectedWith (UseAfterMove "q" (spanAt 1 46)) ]

  test "a tuple or an array holds no qubit twice for a later call" $
    map typeCheckOutcome
      [ "fn f(q: qbit) -> (qbit, qbit) { let p = (q, q); CX(p.0, p.1) }"
      , "fn f(q: qbit) -> qbit { let p = (&q, &q); CX(p.0, p.1); q }"
      , "fn f(q: &qbit) { let p = [q, q]; ctrl(p[0]).apply(X)(p[1]); }" ]
      `shouldBe`
      [ rejectedWith (UseAfterMove "q" (spanAt 1 45)), rejectedWith (OverlappingBorrow (spanAt 1 38))
      , rejectedWith (UseAfterMove "q" (spanAt 1 30)) ]

  test "two borrows of one array element in a call overlap" $
    map typeCheckOutcome
      [ "fn f(qs: &[qbit]) { CX(&qs[1], &qs[1]); }"
      , "fn f(qs: &[qbit]) { ctrl(&qs[1]).apply(X)(&qs[1]); }"
      , "fn f(qs: &[qbit]) { ctrl(&qs[0], &qs[0]).apply(X)(&qs[1]); }"
      , "fn f(qs: &[qbit]) { ctrl(&qs[2]).apply(CX)(&qs[0], &qs[0]); }"
      , "const LAST: usize = 1; fn f(qs: &[qbit]) { CX(&qs[LAST], &qs[2 - 1]); }"
      , "fn f(qs: &[qbit], i: usize) { CX(&qs[i], &qs[i]); }"
      , "fn f(qs: &[qbit], i: usize) { ctrl(&qs[0]).apply(X)(&qs[i]); }"
      , "fn f(qs: &[qbit]) { for i in 0..2 { ctrl(&qs[i]).apply(X)(&qs[i]); } }" ]
      `shouldBe`
      [ rejectedWith (OverlappingBorrow (spanAt 1 32)), rejectedWith (OverlappingBorrow (spanAt 1 43))
      , rejectedWith (OverlappingBorrow (spanAt 1 34)), rejectedWith (OverlappingBorrow (spanAt 1 52))
      , rejectedWith (OverlappingBorrow (spanAt 1 58)), rejectedWith (OverlappingBorrow (spanAt 1 42))
      , rejectedWith (OverlappingBorrow (spanAt 1 53)), rejectedWith (OverlappingBorrow (spanAt 1 59)) ]

  test "one tuple component or owned array element is not used twice in a call" $
    map typeCheckOutcome
      [ "fn f(t: (qbit, i32)) -> (qbit, qbit) { CX(t.0, t.0) }"
      , "fn f(t: (qbit, i32)) -> (qbit, i32) { CX(&t.0, &t.0); t }"
      , "fn f(t: (qbit, i32)) -> (qbit, i32) { ctrl(&t.0).apply(X)(&t.0); t }"
      , "fn f(qs: [qbit; 1]) -> (qbit, qbit) { CX(qs[0], qs[0]) }"
      , "fn f(qs: [qbit; 1]) -> (qbit, qbit) { ctrl(qs[0]).apply(X)(qs[0]) }" ]
      `shouldBe`
      [ rejectedWith (UseAfterMove "t" (spanAt 1 48)), rejectedWith (OverlappingBorrow (spanAt 1 48))
      , rejectedWith (OverlappingBorrow (spanAt 1 59)), rejectedWith (UseAfterMove "qs" (spanAt 1 49))
      , rejectedWith (UseAfterMove "qs" (spanAt 1 60)) ]

  test "one element reached through two slices overlaps" $
    map typeCheckOutcome
      [ "fn f(qs: &[qbit]) { let a = &qs[0..2]; let b = &qs[1..3]; CX(&a[1], &b[0]); }"
      , "fn f(qs: &[qbit]) { let a = &qs[1..]; ctrl(&a[0]).apply(X)(&qs[1]); }"
      , "fn f(qs: &[qbit]) { let a = &qs[1..]; ctrl(&qs[1]).apply(X)(&a[0]); }" ]
      `shouldBe`
      [ rejectedWith (OverlappingBorrow (spanAt 1 48)), rejectedWith (OverlappingBorrow (spanAt 1 60))
      , rejectedWith (OverlappingBorrow (spanAt 1 44)) ]

  test "an element bound by a pattern or a for loop overlaps another borrow of it" $
    map typeCheckOutcome
      [ "fn f(qs: &[qbit; 2]) { let [a, b] = qs; CX(a, &qs[0]); H(b); }"
      , "fn f(qs: [qbit; 2]) -> [qbit; 2] { for q in &qs { CX(q, &qs[0]); } qs }"
      , "fn f(qs: [qbit; 2]) -> [qbit; 2] { for q in &qs { ctrl(q).apply(X)(&qs[1]); } qs }" ]
      `shouldBe`
      [ rejectedWith (OverlappingBorrow (spanAt 1 47)), rejectedWith (OverlappingBorrow (spanAt 1 57))
      , rejectedWith (OverlappingBorrow (spanAt 1 68)) ]

  test "a qubit used inside an operand is not used by the next one" $
    map typeCheckOutcome
      [ "fn f(q: qbit) -> (qbit, qbit) { CX({ q }, q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CX(X(q), q) }"
      , "fn f(q: qbit) -> (qbit, qbit) { CX(q, X(q)) }"
      , "fn f(q: qbit) -> (qbit, qbit) { ctrl(X(q)).apply(X)(q) }"
      , "fn f(q: &qbit) { CX({ q }, q); }"
      , "fn f(q: qbit) -> qbit { CX(&q, { &q }); q }" ]
      `shouldBe`
      [ rejectedWith (UseAfterMove "q" (spanAt 1 43)), rejectedWith (UseAfterMove "q" (spanAt 1 42))
      , rejectedWith (UseAfterMove "q" (spanAt 1 41)), rejectedWith (UseAfterMove "q" (spanAt 1 53))
      , rejectedWith (OverlappingBorrow (spanAt 1 28)), rejectedWith (OverlappingBorrow (spanAt 1 34)) ]

  test "an operand stays borrowed while the later operands run" $
    map typeCheckOutcome
      [ "fn f(q: qbit, r: &qbit) -> qbit { CX(&q, { H(&q); r }); q }"
      , "fn f(q: qbit, r: &qbit) -> qbit { ctrl(&q).apply(X)({ H(&q); r }); q }" ]
      `shouldBe`
      [ rejectedWith (OverlappingBorrow (spanAt 1 46)), rejectedWith (OverlappingBorrow (spanAt 1 57)) ]

  test "a qubit that is an operand on one branch only is not another operand" $
    map typeCheckOutcome
      [ "fn f(b: bool, q: qbit) -> (qbit, qbit) { CX(q, if b { q } else { loop {} }) }"
      , "fn f(b: bool, q: &qbit, r: &qbit) { CX(q, if b { q } else { r }); }"
      , "fn f(b: bool, q: &qbit, r: &qbit) { ctrl(if b { &q } else { &r }).apply(X)(&r); }" ]
      `shouldBe`
      [ rejectedWith (UseAfterMove "q" (spanAt 1 55)), rejectedWith (OverlappingBorrow (spanAt 1 50))
      , rejectedWith (OverlappingBorrow (spanAt 1 76)) ]

  test "a reference returned by a function overlaps another borrow of its qubit" $
    map typeCheckOutcome
      [ "fn same(q: &qbit) -> &qbit { q } fn f(q: &qbit) { CX(same(q), q); }"
      , "fn same(q: &qbit) -> &qbit { q } fn f(q: &qbit) { CX(q, same(q)); }"
      , "fn same(q: &qbit) -> &qbit { q } fn f(q: &qbit) { ctrl(q).apply(X)(same(q)); }" ]
      `shouldBe`
      [ rejectedWith (OverlappingBorrow (spanAt 1 63)), rejectedWith (OverlappingBorrow (spanAt 1 62))
      , rejectedWith (OverlappingBorrow (spanAt 1 73)) ]

  test "a call of a user function takes no qubit twice, so its parameters are different qubits" $
    map typeCheckOutcome
      [ "fn g(a: qbit, b: qbit) -> (qbit, qbit) { CX(a, b) } fn f(q: qbit) -> (qbit, qbit) { g(q, q) }"
      , "fn g(a: &qbit, b: &qbit) { CX(a, b); } fn f(q: &qbit) { g(q, q); }"
      , "fn g(a: &qbit, b: &qbit) { ctrl(a).apply(X)(b); } fn f(qs: &[qbit]) { g(&qs[0], &qs[0]); }"
      , "fn g(q: &qbit, qs: &[qbit]) { CX(q, &qs[0]); } fn f(qs: &[qbit]) { g(&qs[0], qs); }"
      , "fn g(a: &qbit, b: qbit) -> qbit { CX(a, &b); b } fn f(q: qbit) -> qbit { g(&q, q) }"
      , "fn g(a: qbit, b: &qbit) -> qbit { CX(&a, b); a } fn f(q: qbit) -> qbit { g(q, &q) }" ]
      `shouldBe`
      [ rejectedWith (UseAfterMove "q" (spanAt 1 90)), rejectedWith (OverlappingBorrow (spanAt 1 62))
      , rejectedWith (OverlappingBorrow (spanAt 1 81)), rejectedWith (OverlappingBorrow (spanAt 1 78))
      , rejectedWith (OverlappingBorrow (spanAt 1 80)), rejectedWith (UseAfterMove "q" (spanAt 1 79)) ]

  -- Pass B already rejects it (step 11).
  test "one qubit cannot be an owned and a borrowed operand of a call" $
    map typeCheckOutcome
      [ "fn f(q: qbit) -> qbit { CX(q, &q); q }"
      , "fn f(q: qbit) -> qbit { CX(&q, q); q }"
      , "fn f(q: qbit) -> qbit { ctrl(q).apply(X)(&q); q }"
      , "fn f(q: qbit) -> qbit { ctrl(&q).apply(X)(q); q }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 31)), rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 32))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 42)), rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 43)) ]

  test "a call takes different qubits, and later calls may take them in other positions" $
    map typeCheckOutcome
      [ "fn f(a: &qbit, b: &qbit, c: &qbit, d: &qbit) { CX(a, b); CX(b, a); CCX(a, b, c); ctrl(a, b).apply(CX)(c, d); ctrl(d, c).apply(CX)(b, a); }"
      , "fn f(a: qbit, b: qbit) -> (qbit, qbit) { let (a, b) = CX(a, b); let (b, a) = ctrl(b).apply(X)(a); CX(&a, &b); (a, b) }"
      , "fn f(q: qbit, r: &qbit) -> qbit { let s = &q; CX(s, r); ctrl(&q).apply(X)(r); q }" ]
      `shouldBe` replicate 3 accepted

  test "different tuple components and elements bound by one pattern are different qubits" $
    map typeCheckOutcome
      [ "fn f(t: (qbit, qbit)) -> (qbit, qbit) { CX(&t.0, &t.1); ctrl(t.1).apply(X)(t.0) }"
      , "fn f(qs: &[qbit; 2]) { let [a, b] = qs; ctrl(a).apply(X)(b); }" ]
      `shouldBe` replicate 2 accepted

  test "array elements whose indexes are known to differ are different qubits" $
    map typeCheckOutcome
      [ "fn f(qs: &[qbit; 4]) { ctrl(&qs[0], &qs[1]).apply(CX)(&qs[2], &qs[3]); }"
      , "fn f(qs: [qbit; 3]) -> (qbit, qbit, qbit) { ctrl(qs[0]).apply(CX)(qs[1], qs[2]) }"
      , "fn f(qs: &[qbit]) { let (a, b) = (&qs[..2], &qs[2..]); ctrl(&a[1]).apply(X)(&b[0]); }"
      , "fn f(qs: &[qbit; 5]) { for q in &qs[0..4] { ctrl(q).apply(X)(&qs[4]); } }" ]
      `shouldBe` replicate 4 accepted

-- Reference lifetimes
referenceLifetimeTests : List TestResult
referenceLifetimeTests = Test.do
  test "a reference into a parameter may be returned" $
    typeCheckOutcome "fn first(xs: &[i32]) -> &i32 { &xs[0] }" `shouldBe` accepted

  test "a reference to a local cannot be returned" $
    typeCheckOutcome "fn f() -> &i32 { let x = 5; &x }"
      `shouldBe` rejectedWith (EscapingReference (spanAt 1 29))

  test "a const fn cannot return a reference to its local" $
    typeCheckOutcome "const fn r() -> &u32 { let x = 5; &x }"
      `shouldBe` rejectedWith (EscapingReference (spanAt 1 35))

  test "a reference to a local cannot escape inside a tuple" $
    typeCheckOutcome "fn f(a: &i32) -> (i32, &i32) { let x = 1; (x, &x) }"
      `shouldBe` rejectedWith (EscapingReference (spanAt 1 47))

  test "a block cannot return a reference to its own local" $
    typeCheckOutcome "fn f() -> i32 { let r = { let x = 1; &x }; r + 1 }"
      `shouldBe` rejectedWith (EscapingReference (spanAt 1 38))

  test "a reference to a constant may be returned without reference parameters" $
    typeCheckOutcome "const A: [i32; 2] = [1, 2]; fn f() -> &[i32] { &A }" `shouldBe` accepted

-- Joins and reference provenance (spec §9).
provenanceAndFlowTests : List TestResult
provenanceAndFlowTests = Test.do
  test "a divergent branch does not invalidate initialization on the continuing branch" $
    typeCheckOutcome "fn f(c: bool) -> i32 { let x: i32; if c { return 0; } else { x = 1; } x }" `shouldBe` accepted

  test "a while body may execute zero times when establishing initialization" $
    typeCheckOutcome "fn f(c: bool) -> i32 { let x: i32; while c { x = 1; break; } x }"
      `shouldBe` rejectedWith (UninitializedPlace "x" (spanAt 1 62))

  test "a borrow also requires a definitely initialized referent" $
    typeCheckOutcome "fn f() { let x: i32; let r = &x; let y = r + 1; }"
      `shouldBe` rejectedWith (UninitializedPlace "x" (spanAt 1 30))

  test "a mutable moved local may receive a fresh resource" $
    typeCheckOutcome "fn f() { let mut q = qalloc(); discard(q); q = qalloc(); discard(q); }" `shouldBe` accepted

  test "replacing a moved tuple component restores whole-value usability" $
    typeCheckOutcome "fn f() -> (qbit, qbit) { let mut p = (qalloc(), qalloc()); discard(p.0); p.0 = qalloc(); p }"
      `shouldBe` accepted

  test "disjoint qubit subslices may be live together" $
    typeCheckOutcome "fn f() { let qs = qalloc(4); let a = &qs[..2]; let b = &qs[2..]; CX(&a[1], &b[0]); discard(qs); }" `shouldBe` accepted

  test "a child reborrow ends before the parent is used again" $
    typeCheckOutcome "fn f(qs: &[qbit]) { let r = &qs[0]; H(r); H(&qs[0]); }" `shouldBe` accepted

  -- As in Rust, a field of a tuple literal at a coercion site is itself a coercion site.
  test "a reference written into a tuple literal at a call is reborrowed" $
    typeCheckOutcome "fn g(p: (&mut i32, i32)) { *p.0 += p.1; } fn f() { let mut v = 1; let r = &mut v; g((r, 2)); *r += 1; }" `shouldBe` accepted

  test "a reference stored in a tuple built without an expected type is moved" $
    typeCheckOutcome "fn g(p: (&mut i32, i32)) { *p.0 += p.1; } fn f() { let mut v = 1; let r = &mut v; let t = (r, 2); g(t); *r += 1; }"
      `shouldBe` rejectedWith (UseAfterMove "r" (spanAt 1 106))

  test "a live child reborrow suspends conflicting parent access" $
    typeCheckOutcome "fn f(qs: &[qbit]) { let r = &qs[0]; H(&qs[0]); H(r); }"
      `shouldBe` rejectedWith (OverlappingBorrow (spanAt 1 39))

  test "nested slice offsets are normalized when checking aliases" $
    typeCheckOutcome "fn f() { let qs = qalloc(4); let tail = &qs[1..]; CX(&tail[0], &qs[1]); discard(qs); }"
      `shouldBe` rejectedWith (OverlappingBorrow (spanAt 1 64))

  test "conditional quantum aliases remain usable until their last use" $
    typeCheckOutcome "fn f(c: bool) { let qs = qalloc(2); let r = if c { &qs[0] } else { &qs[1] }; H(r); discard(qs); }" `shouldBe` accepted

  test "a conditional alias reserves every possible origin while live" $
    typeCheckOutcome "fn f(c: bool) { let qs = qalloc(2); let r = if c { &qs[0] } else { &qs[1] }; H(&qs[0]); H(r); discard(qs); }"
      `shouldBe` rejectedWith (OverlappingBorrow (spanAt 1 80))

  test "a mutable reference binding can change its referent" $
    typeCheckOutcome "fn f() { let mut a = [1]; let mut b = [2]; let mut r = &mut a; r[0] = 3; r = &mut b; r[0] = 4; a[0] = 5; }" `shouldBe` accepted

  test "a reference returned by a function retains its input origin" $
    typeCheckOutcome "fn identity(x: &i32) -> &i32 { x } fn f() -> i32 { let x = 1; let r = identity(&x); r + 1 }" `shouldBe` accepted

  test "a reference to a local cannot escape inside an array" $
    typeCheckOutcome "fn f() -> [&i32; 1] { let x = 1; [&x] }"
      `shouldBe` rejectedWith (EscapingReference (spanAt 1 35))

  test "a parameter-origin reference may be returned inside an array" $
    typeCheckOutcome "fn f(x: &i32) -> [&i32; 1] { [x] }" `shouldBe` accepted

-- A returned loan keeps its origin and lifetime across the call boundary
-- (spec §9, §51). Ambiguous lifetime elision is AmbiguousReturnedReference at the
-- result type, reported by pass A (step 9) before this pass runs.
returnedReferenceTests : List TestResult
returnedReferenceTests = Test.do
  test "a returned qubit reference conflicts with access to its original element" $
    typeCheckOutcome "fn first(qs: &[qbit]) -> &qbit { &qs[0] } fn f(qs: &[qbit]) { let r = first(qs); H(&qs[0]); H(r); }"
      `shouldBe` rejectedWith (OverlappingBorrow (spanAt 1 84))

  test "the original qubit becomes available after the returned reference's last use" $
    typeCheckOutcome "fn first(qs: &[qbit]) -> &qbit { &qs[0] } fn f(qs: &[qbit]) { let r = first(qs); H(r); H(&qs[0]); }"
      `shouldBe` accepted

  test "a returned mutable slice keeps the original array exclusively borrowed" $
    typeCheckOutcome "fn identity(xs: &mut [i32]) -> &mut [i32] { xs } fn f() { let mut a = [1, 2]; let r = identity(&mut a); a[0] = 3; r[0] = 4; }"
      `shouldBe` rejectedWith (OverlappingBorrow (spanAt 1 105))

  test "the original array is writable after a returned mutable slice's last use" $
    typeCheckOutcome "fn identity(xs: &mut [i32]) -> &mut [i32] { xs } fn f() { let mut a = [1, 2]; let r = identity(&mut a); r[0] = 4; a[0] = 3; }"
      `shouldBe` accepted

  test "a reference to a local cannot escape through a function result" $
    typeCheckOutcome "fn identity(x: &i32) -> &i32 { x } fn f() -> &i32 { let x = 1; identity(&x) }"
      `shouldBe` rejectedWith (EscapingReference (spanAt 1 64))

  test "a reference to a constant may escape through a function result" $
    typeCheckOutcome "const N: i32 = 1; fn identity(x: &i32) -> &i32 { x } fn f() -> &i32 { identity(&N) }"
      `shouldBe` accepted

  test "a return lifetime cannot be elided between two reference parameters" $
    typeCheckOutcome "fn choose(c: bool, a: &i32, b: &i32) -> &i32 { if c { a } else { b } }"
      `shouldBe` rejectedWith (AmbiguousReturnedReference (spanAt 1 41))

export
runOwnershipCheckTests : IO Bool
runOwnershipCheckTests =
  runTests $ concat
    [ initializationTests
    , linearityTests
    , partialMoveTests
    , loanTests
    , repeatedQubitTests
    , referenceLifetimeTests
    , provenanceAndFlowTests
    , returnedReferenceTests
    ]
