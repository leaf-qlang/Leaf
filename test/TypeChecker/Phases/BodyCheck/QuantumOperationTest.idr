module TypeChecker.Phases.BodyCheck.QuantumOperationTest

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
-- Pass B: qubit allocation, builtins, gates and controls
--------------------------------------------------------------------------------

-- Allocation and measurement (spec sections 10, 43)
qubitAllocationTests : List TestResult
qubitAllocationTests = Test.do
  test "qalloc returns a qubit and qalloc(n) an array of qubits" $
    signaturesAndBodiesOutcome "fn f() { let q: qbit = qalloc(); let qs: [qbit; 3] = qalloc(3); let r = qalloc(); let rs = qalloc(2); discard(q); discard(qs); discard(r); discard(rs); }"
      `shouldBe` accepted

  test "a qalloc count must equal the annotated length" $
    signaturesAndBodiesOutcome "fn f() { let qs: [qbit; 2] = qalloc(3); discard(qs); }"
      `shouldBe` rejectedWith (TypeMismatch (array linearQbit 2) (array linearQbit 3) (spanAt 1 30))

  test "a constant may be a qalloc count" $
    signaturesAndBodiesOutcome "const N: u32 = 2; fn f() { let qs: [qbit; 2] = qalloc(N as usize); discard(qs); }"
      `shouldBe` accepted

  test "a qalloc count must have type usize" $
    signaturesAndBodiesOutcome "const N: i64 = 2; fn f() { let qs = qalloc(N); discard(qs); }"
      `shouldBe` rejectedWith (IncorrectArrayLengthType i64 (spanAt 1 44))

  test "a qalloc count of another type is reported at the count" $
    map signaturesAndBodiesOutcome
      [ "fn f() { qalloc(3u8); }"
      , "fn f() { qalloc(true); }" ]
      `shouldBe`
      [ rejectedWith (IncorrectArrayLengthType u8 (spanAt 1 17))
      , rejectedWith (IncorrectArrayLengthType bool (spanAt 1 17)) ]

  test "a qalloc count may be any constant expression" $
    map signaturesAndBodiesOutcome
      [ "const N: usize = 2; fn f() { let qs: [qbit; 5] = qalloc(N * 2 + 1); }"
      , "fn f() { let qs: [qbit; 2] = qalloc(len([7, 8])); }"
      , "fn f() { let qs: [qbit; 0] = qalloc(0); }" ]
      `shouldBe` replicate 3 accepted

  test "a qalloc count may use a constant or call a const fn declared later" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let qs: [qbit; 3] = qalloc(N); } const N: usize = 3;"
      , "fn f() { let qs: [qbit; 4] = qalloc(two() + 2); } const fn two() -> usize { 2 }" ]
      `shouldBe` replicate 2 accepted

  test "break, continue and return cannot leave a qalloc count" $
    map signaturesAndBodiesOutcome
      [ "fn f() { loop { let qs = qalloc({ break; 3 }); } }"
      , "fn f() { loop { let qs = qalloc({ continue; 3 }); } }"
      , "fn f() { let qs = qalloc({ return; 3 }); }" ]
      `shouldBe`
      [ rejectedWith (InvalidConstantControlFlow "break" (spanAt 1 35))
      , rejectedWith (InvalidConstantControlFlow "continue" (spanAt 1 35))
      , rejectedWith (InvalidConstantControlFlow "return" (spanAt 1 28)) ]

  test "a qalloc call records its form and how its count is passed" $
    map (\program => bimap show describeCallResolutions (signaturesAndBodiesTables program))
      [ "fn f() { qalloc(); }"
      , "fn f() { qalloc(1 + 2); }" ]
      `shouldBe`
      [ Right ["builtin on one qubit, arguments []"]
      , Right ["builtin on an array of 3 qubits, arguments [\"by value\"]"] ]

  test "measr consumes or borrows a qubit and returns a bit" $
    signaturesAndBodiesOutcome "fn f() -> (bit, bit) { let q = qalloc(); let r = qalloc(); let b: bit = measr(&q); let c: bit = measr(q); let d = measr(r); (b, c) }"
      `shouldBe` accepted

  test "measr of several qubits returns a tuple of bits" $
    signaturesAndBodiesOutcome "fn f() -> (bit, bit, bit) { let q1 = qalloc(); let q2 = qalloc(); let q3 = qalloc(); measr(q1, q2, q3) }"
      `shouldBe` accepted

  test "measr of a qubit array returns an array of bits" $
    signaturesAndBodiesOutcome "fn f() -> [bit; 3] { let qs: [qbit; 3] = qalloc(3); let bs: [bit; 3] = measr(&qs); measr(qs) }"
      `shouldBe` accepted

  test "several qubits give a tuple, which is not an array, and an array of qubits gives an array" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: qbit, b: qbit, c: qbit) { let (x, y, z): (bit, bit, bit) = measr(&a, &b, &c); }"
      , "fn f(a: qbit, b: qbit, c: qbit) { let bs: [bit; 3] = measr(&a, &b, &c); }"
      , "fn f(qs: [qbit; 2]) { let bs: (bit, bit) = measr(qs); }"
      , "fn f(a: qbit, b: qbit) { let qs: [qbit; 2] = reset(a, b); }"
      , "fn f(qs: [qbit; 2]) { let (a, b): (qbit, qbit) = reset(qs); }" ]
      `shouldBe`
      [ accepted
      , rejectedWith (TypeMismatch (array bit 3) (tuple [bit, bit, bit]) (spanAt 1 54))
      , rejectedWith (TypeMismatch (tuple [bit, bit]) (array bit 2) (spanAt 1 44))
      , rejectedWith (TypeMismatch (array linearQbit 2) (tuple [linearQbit, linearQbit]) (spanAt 1 46))
      , rejectedWith (TypeMismatch (tuple [linearQbit, linearQbit]) (array linearQbit 2) (spanAt 1 50)) ]

  test "an array pattern can split measured bits" $
    signaturesAndBodiesOutcome "fn f() -> bit { let qs = qalloc(3); let [b0, b1, b2]: [bit; 3] = measr(qs); b0 }"
      `shouldBe` accepted

  test "a measurement is a bit, not a bool" $
    signaturesAndBodiesOutcome "fn f() -> bool { let q = qalloc(); measr(q) }"
      `shouldBe` rejectedWith (TypeMismatch bool bit (spanAt 1 36))

  test "measr's qubit arguments are all owned or all borrowed" $
    signaturesAndBodiesOutcome "fn f(a: qbit, b: &qbit) { let (x, y) = measr(a, b); }"
      `shouldBe` rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 49))

||| Whether the only coercions recorded are one `Reborrow` at each of two nodes.
twoNodesRecordOneReborrowEach : TypeTables -> Bool
twoNodesRecordOneReborrowEach typeTables =
  case values typeTables.coercions of
    [[Reborrow], [Reborrow]] => True
    _ => False

-- Gates (spec sections 13, 14)
gateTests : List TestResult
gateTests = Test.do
  test "an owned gate call returns its qubit" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> qbit { let q: qbit = H(q); let linear q: qbit = H(q); let q = H(q); q }"
      `shouldBe` accepted

  test "a borrowed gate call returns unit" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let u: () = H(q); }" `shouldBe` accepted

  test "every single-qubit gate has owned and borrowed forms" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> qbit { let q = I(q); let q = X(q); let q = Y(q); let q = Z(q); let q = H(q); let q = S(q); let q = SDG(q); let q = T(q); let q = TDG(q); let q = SX(q); let q = SXDG(q); I(&q); X(&q); Y(&q); Z(&q); H(&q); S(&q); SDG(&q); T(&q); TDG(&q); SX(&q); SXDG(&q); q }"
      `shouldBe` accepted

  test "parametric single-qubit gates take their angles before the qubit" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> qbit { let q = RX(1.0, q); let q = RY(1.0, q); let q = RZ(1.0, q); let q = U(1.0, 2.0, 3.0, q); let q = U1(1.0, q); let q = U2(1.0, 2.0, q); let q = U3(1.0, 2.0, 3.0, q); let q = P(1.0, q); U3(1.0, 2.0, 3.0, &q); q }"
      `shouldBe` accepted

  test "two-qubit gates return both qubits" $
    signaturesAndBodiesOutcome "fn f(q0: qbit, q1: qbit) -> (qbit, qbit) { let (q0, q1) = CNOT(q0, q1); let (q0, q1) = CX(q0, q1); let (q0, q1) = CY(q0, q1); let (q0, q1) = CZ(q0, q1); let (q0, q1) = CH(q0, q1); let (q0, q1) = CS(q0, q1); let (q0, q1) = CSDG(q0, q1); let (q0, q1) = CT(q0, q1); let (q0, q1) = CTDG(q0, q1); let (q0, q1) = CSX(q0, q1); let (q0, q1) = CSXDG(q0, q1); let (q0, q1) = SWAP(q0, q1); CX(&q0, &q1); (q0, q1) }"
      `shouldBe` accepted

  test "parametric two-qubit gates take their angles first" $
    signaturesAndBodiesOutcome "fn f(q0: qbit, q1: qbit) -> (qbit, qbit) { let (q0, q1) = CRX(1.0, q0, q1); let (q0, q1) = CRY(1.0, q0, q1); let (q0, q1) = CRZ(1.0, q0, q1); let (q0, q1) = CU1(1.0, q0, q1); let (q0, q1) = CU2(1.0, 2.0, q0, q1); let (q0, q1) = CU3(1.0, 2.0, 3.0, q0, q1); let (q0, q1) = CU(1.0, 2.0, 3.0, 4.0, q0, q1); let (q0, q1) = CP(1.0, q0, q1); let (q0, q1) = RXX(1.0, q0, q1); let (q0, q1) = RYY(1.0, q0, q1); let (q0, q1) = RZZ(1.0, q0, q1); let (q0, q1) = RZX(1.0, q0, q1); (q0, q1) }"
      `shouldBe` accepted

  test "three-qubit gates return all three qubits" $
    signaturesAndBodiesOutcome "fn f(q0: qbit, q1: qbit, q2: qbit) -> (qbit, qbit, qbit) { let (q0, q1, q2) = CCX(q0, q1, q2); let (q0, q1, q2) = CSWAP(q0, q1, q2); CCX(&q0, &q1, &q2); (q0, q1, q2) }"
      `shouldBe` accepted

  test "the global phase gate takes only an angle and returns unit" $
    signaturesAndBodiesOutcome "fn f() { let u: () = GPHASE(1.0); GPHASE(turns(1, 4)); }"
      `shouldBe` accepted

  test "the global phase gate takes no qubit" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { GPHASE(1.0, q); }"
      `shouldBe` rejectedWith (WrongArgumentCount 1 2 (spanAt 1 18))

  test "a gate takes its declared number of qubits" $
    signaturesAndBodiesOutcome "fn f(q0: qbit, q1: qbit) -> qbit { H(q0, q1) }"
      `shouldBe` rejectedWith (WrongArgumentCount 1 2 (spanAt 1 36))

  test "a gate's qubit arguments are all owned or all borrowed" $
    signaturesAndBodiesOutcome "fn f(q0: &qbit, q1: qbit) -> qbit { CX(q0, q1); q1 }"
      `shouldBe` rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 44))

  test "a qubit reference selects the borrowed form" $
    signaturesAndBodiesOutcome "fn apply_gate(q: &qbit) { H(q); }" `shouldBe` accepted

  test "a gate does not accept a classical argument" $
    signaturesAndBodiesOutcome "fn f(x: &i32) { H(x); }"
      `shouldBe` rejectedWith (TypeMismatch qbitRef (ref i32) (spanAt 1 19))

  test "a gate angle cannot be a boolean" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { RX(true, q); }"
      `shouldBe` rejectedWith (TypeMismatch angle64 bool (spanAt 1 21))

  test "a gate angle cannot be an integer literal" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { RX(1, q); }"
      `shouldBe` rejectedWith (TypeMismatch angle64 i32 (spanAt 1 21))

  test "parametric single-qubit gates have borrowed forms" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { RX(1.0, q); RY(1.0, q); RZ(1.0, q); U1(1.0, q); U2(1.0, 2.0, q); U3(1.0, 2.0, 3.0, q); P(1.0, q); }"
      `shouldBe` accepted

  test "two-qubit gates have borrowed forms" $
    signaturesAndBodiesOutcome "fn f(a: &qbit, b: &qbit) { CNOT(a, b); CX(a, b); CY(a, b); CZ(a, b); CH(a, b); CS(a, b); CSDG(a, b); CT(a, b); CTDG(a, b); CSX(a, b); CSXDG(a, b); SWAP(a, b); }"
      `shouldBe` accepted

  test "parametric two-qubit gates have borrowed forms" $
    signaturesAndBodiesOutcome "fn f(a: &qbit, b: &qbit) { CRX(1.0, a, b); CRY(1.0, a, b); CRZ(1.0, a, b); CU1(1.0, a, b); CU2(1.0, 2.0, a, b); CU3(1.0, 2.0, 3.0, a, b); CU(1.0, 2.0, 3.0, 4.0, a, b); CP(1.0, a, b); RXX(1.0, a, b); RYY(1.0, a, b); RZZ(1.0, a, b); RZX(1.0, a, b); }"
      `shouldBe` accepted

  test "a gate angle may be a float literal, an angle, a converted float, a turns call or a param" $
    signaturesAndBodiesOutcome "fn f(q: &qbit, a32: angle32, a64: angle64, x: f32, y: f64) { RX(a32, q); RX(a64, q); RX(0.5, q); RX(-a64, q); RX(x as angle32, q); RX(y as angle64, q); RX(turns(1, 4), q); let theta = Param(\"theta\"); U1(theta, q); }"
      `shouldBe` accepted

  test "a turns call that is a gate angle is an angle32" $
    bimap show callableTypesOfExpressions (signaturesAndBodiesTables "fn f(q: &qbit) { RX(turns(1, 4), q); }")
      `shouldBe` Right [fnType EffectUnitary [angle32, qbitRef] unit, fnType EffectClassical [i64, i64] angle32]

  test "a gate does not convert an f32 or f64 value to an angle" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit, x: f32) { RX(x, q); }"
      , "fn f(q: &qbit, x: f64) { RX(x, q); }"
      , "fn f(q: &qbit) { RX(0.5f32, q); }"
      , "fn f(q: &qbit, x: &angle64) { RX(x, q); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch angle64 f32 (spanAt 1 29)), rejectedWith (TypeMismatch angle64 f64 (spanAt 1 29)), rejectedWith (TypeMismatch angle64 f32 (spanAt 1 21))
      , rejectedWith (TypeMismatch angle64 (ref angle64) (spanAt 1 34)) ]

  test "a type is expected of a gate angle, so a negated block may not hold a reference" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit, a: &angle64) { RX(-a, q); RX(-{ *a }, q); }"
      , "fn f(q: &qbit, a: &angle64) { RX(-{ a }, q); }" ]
      `shouldBe`
      [ accepted, rejectedWith (TypeMismatch (ref angle64) angle64 (spanAt 1 34)) ]

  test "an open float argument becomes angle64 at the gate call" $
    bimap show (localBindingTypes "a") (signaturesAndBodiesTables "fn f(q: &qbit) { let a = 0.5; RX(a, q); }")
      `shouldBe` Right [angle64]

  test "a negated literal, a sum of literals and a block are angle64 angles of a gate" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit) { RX(-0.5, q); }"
      , "fn f(q: &qbit) { RX(0.5 + 0.25, q); }"
      , "fn f(q: &qbit) { RX({ 0.5 }, q); }" ]
      `shouldBe` replicate 3 (Right [fnType EffectUnitary [angle64, qbitRef] unit])

  test "a gate angle whose type is open waits for later code to decide it" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit, xs: &[angle32]) { let j = &(!0); RX(xs[!j], q); let _: &usize = j; }"
      , "fn f(q: &qbit, xs: &[param]) { let j = &(!0); RX(xs[!j], q); let _: &usize = j; }"
      , "fn f(q: &qbit, xs: &[angle64]) { let j = &(!0); RX(xs[!j], q); let _: &usize = j; }"
      , "fn f(q: &qbit, xs: &[angle32], a: angle32) { let j = &(!0); RX(xs[!j] + a, q); let _: &usize = j; }"
      , "fn f(q: &qbit, a: param, i: usize) { let mut v = []; RX(v[i], q); v = [a; 0]; }"
      , "fn f(q: &qbit, a: angle32) { let theta; RX(theta, q); theta = a; }"
      , "fn f(p: &qbit, q: &qbit, xs: &[angle32]) { let j = &(!0); let g = CU3; g(xs[!j], 0.5, 0.25, p, q); let _: &usize = j; }" ]
      `shouldBe` replicate 7 accepted

  test "the angle parameter of a gate has the type that later code gives the argument" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit, xs: &[angle32]) { let j = &(!0); RX(xs[!j], q); let _: &usize = j; }"
      , "fn f(q: &qbit, xs: &[param]) { let j = &(!0); RX(xs[!j], q); let _: &usize = j; }"
      , "fn f(q: &qbit, i: usize) { let mut v = []; RX(v[i], q); v = [0.5; 0]; }"
      , "fn f(q: &qbit) { let v = return; RX(v, q); }" ]
      `shouldBe`
      [ Right [fnType EffectUnitary [angle32, qbitRef] unit]
      , Right [fnType EffectUnitary [param, qbitRef] unit]
      , Right [fnType EffectUnitary [angle64, qbitRef] unit]
      , Right [fnType EffectUnitary [angle64, qbitRef] unit] ]

  test "a gate angle that later code gives another type is a mismatch at the argument" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit, xs: &[f64]) { let j = &(!0); RX(xs[!j], q); let _: &usize = j; }"
      , "fn f(q: &qbit, xs: &[&angle32]) { let j = &(!0); RX(xs[!j], q); let _: &usize = j; }"
      , "fn f(q: &qbit, i: usize) { let mut v = []; RX(v[i], q); v = [true; 0]; }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch angle64 f64 (spanAt 1 48))
      , rejectedWith (TypeMismatch angle64 (ref angle32) (spanAt 1 53))
      , rejectedWith (TypeMismatch angle64 bool (spanAt 1 47)) ]

  test "a gate angle whose type nothing decides cannot be inferred" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit, i: usize) { let v = []; RX(v[i], q); }"
      , "fn f(q: &qbit) { let theta; RX(theta, q); }" ]
      `shouldBe` [rejectedWith (CannotInferType (spanAt 1 32)), rejectedWith (CannotInferType (spanAt 1 22))]

  test "the callee of a gate call has the function type of that call" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit) { H(q); }"
      , "fn f(q: qbit) -> qbit { H(q) }"
      , "fn f(a: qbit, b: qbit) -> (qbit, qbit) { CX(a, b) }"
      , "fn f(q: &qbit, a: angle32, p: param) { U3(a, 0.5, p, q); }"
      , "fn f(p: param) { let u: () = GPHASE(p); }" ]
      `shouldBe`
      [ Right [fnType EffectUnitary [qbitRef] unit], Right [fnType EffectUnitary [linearQbit] linearQbit]
      , Right [fnType EffectUncompsafe [linearQbit, linearQbit] (tuple [linearQbit, linearQbit])], Right [fnType EffectUnitary [angle32, angle64, param, qbitRef] unit]
      , Right [fnType EffectUnitary [param] unit] ]

  test "a gate call records the gate and how each argument is passed" $
    map (\program => bimap show describeCallResolutions (signaturesAndBodiesTables program))
      [ "fn f(q: qbit) -> qbit { H(q) }"
      , "fn f(q: qbit) -> qbit { H(&q); q }"
      , "fn f(a: &qbit, b: &qbit) { CU1(0.5, a, b); }"
      , "fn f(q: &qbit) { let h = H; h(q); }" ]
      `shouldBe`
      [ Right ["function H, arguments [\"by value\"]"], Right ["function H, arguments [\"threaded\"]"]
      , Right ["function CU1, arguments [\"by value\", \"threaded\", \"threaded\"]"], Right ["function value, arguments [\"threaded\"]"] ]

  test "a gate held by a value takes the form that each call selects and keeps its gate type" $
    bimap show (\typeTables => (localBindingTypes "g" typeTables, callableTypesOfExpressions typeTables))
      (signaturesAndBodiesTables "fn f(q: qbit) -> qbit { let g = X; g(&q); g(q) }")
      `shouldBe` Right
        ( [gateType 0 1 EffectUncompsafe]
        , [gateType 0 1 EffectUncompsafe, fnType EffectUncompsafe [qbitRef] unit, fnType EffectUncompsafe [linearQbit] linearQbit] )

  test "a gate can be called from a block, a tuple, an array and a loop" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit) { let u: () = { H }(q); }"
      , "fn f(q: &qbit) { let t = (H, 1); t.0(q); }"
      , "fn f(q: &qbit) { for g in [H, X, Y] { g(q); } }"
      , "fn f(q: &qbit) { let g = loop { break RX; }; g(0.5, q); }" ]
      `shouldBe` replicate 4 accepted

  test "a gate behind references can be called, and its callee keeps the references" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit) { (&H)(q); }"
      , "fn f(q: qbit) -> qbit { let g = H; let r = &g; let s = &r; s(q) }" ]
      `shouldBe`
      [ Right [ref (fnType EffectUnitary [qbitRef] unit), gateType 0 1 EffectUnitary]
      , Right [gateType 0 1 EffectUnitary, ref (gateType 0 1 EffectUnitary), gateType 0 1 EffectUnitary, ref (ref (gateType 0 1 EffectUnitary)), ref (gateType 0 1 EffectUnitary), ref (ref (fnType EffectUnitary [linearQbit] linearQbit))] ]

  test "the callee of a gate call behind a mutable reference keeps that reference" $
    bimap show callableTypesOfExpressions (signaturesAndBodiesTables "fn f(q: &qbit) { let mut g = H; let r = &mut g; r(q); }")
      `shouldBe` Right [gateType 0 1 EffectUnitary, refMut (gateType 0 1 EffectUnitary), gateType 0 1 EffectUnitary, refMut (fnType EffectUnitary [qbitRef] unit)]

  test "a gate's angles count as arguments, and their number is checked before their types" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit) { RX(q); }"
      , "fn f(q: &qbit) { let g = CU1; g(true, q); }"
      , "fn f() { H(); }" ]
      `shouldBe`
      [ rejectedWith (WrongArgumentCount 2 1 (spanAt 1 18)), rejectedWith (WrongArgumentCount 3 2 (spanAt 1 31)), rejectedWith (WrongArgumentCount 1 0 (spanAt 1 10)) ]

  test "the arguments of a gate are checked in order" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit) { CU2(true, 1, 5, q); }"
      , "fn f(q: &qbit) { CU2(0.5, 1, 5, q); }"
      , "fn f(q: &qbit) { CU2(0.5, 0.5, 5, q); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch angle64 bool (spanAt 1 22)), rejectedWith (TypeMismatch angle64 i32 (spanAt 1 27)), rejectedWith (TypeMismatch linearQbit i32 (spanAt 1 32)) ]

  test "the first qubit argument selects the form that the later ones must have" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: qbit, b: &qbit) { CX(a, b); }"
      , "fn f(a: &qbit, b: &qbit, c: qbit) { CCX(a, b, c); }"
      , "fn f(a: qbit, b: qbit, c: qbit) { CCX(a, &b, c); }"
      , "fn f(c: bool, a: &qbit, b: &qbit, d: qbit) { CX(a, if c { b } else { d }); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 33)), rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 47))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 42)), rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 70)) ]

  test "the form that the first qubit argument selects is expected of each branch of a later one" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: qbit, b: qbit, d: &qbit) { CX(a, if c { d } else { b }); }"
      , "fn f(c: bool, a: &qbit, b: &qbit, d: qbit) { CX(a, if c { d } else { b }); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 58))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 59)) ]

  test "a negated block that is a gate's qubit argument may not hold a reference" $
    signaturesAndBodiesOutcome "fn f(q: &qbit, r: &i32) { H(-{ r }); }"
      `shouldBe` rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 29))

  test "a gate takes a qubit of an array or a tuple by reference, and a reference to a qubit reference" $
    map signaturesAndBodiesOutcome
      [ "fn f(qs: [qbit; 2]) { H(&qs[0]); CX(&qs[0], &qs[1]); }"
      , "fn f(t: (qbit, i32)) { H(&t.0); }"
      , "fn f(p: & &qbit, q: &qbit) { H(p); CX(p, q); CX(q, p); }"
      , "fn f(a: qbit, b: &qbit) { CX(&a, b); CX(b, &a); }" ]
      `shouldBe` replicate 4 accepted

  test "a gate takes the qubit that an owned gate call returns, and not the unit of a borrowed one" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: qbit) -> qbit { H(X(q)) }"
      , "fn f(q: qbit) -> qbit { H(X(&q)); q }" ]
      `shouldBe`
      [ accepted, rejectedWith (TypeMismatch linearQbit unit (spanAt 1 27)) ]

  test "a gate takes neither an array nor a slice of qubits" $
    map signaturesAndBodiesOutcome
      [ "fn f(qs: [qbit; 2]) { H(qs); }"
      , "fn f(qs: &[qbit]) { H(qs); }"
      , "fn f(qs: &[qbit]) { H(qs[0..1]); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit (array linearQbit 2) (spanAt 1 25)), rejectedWith (TypeMismatch qbitRef (ref (slice bareQbit)) (spanAt 1 23))
      , rejectedWith (TypeMismatch linearQbit (slice linearQbit) (spanAt 1 23)) ]

  test "an argument of type ! selects no form, and a gate call without any other qubit argument is owned" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit) { CX(return, q); }"
      , "fn f(q: qbit) { CX(return, q); }"
      , "fn f() { H(return); }"
      , "fn f(q: &qbit) { RX(return, q); }" ]
      `shouldBe`
      [ Right [fnType EffectUncompsafe [qbitRef, qbitRef] unit], Right [fnType EffectUncompsafe [linearQbit, linearQbit] (tuple [linearQbit, linearQbit])]
      , Right [fnType EffectUnitary [linearQbit] linearQbit], Right [fnType EffectUnitary [angle64, qbitRef] unit] ]

  test "a gate call needs a qubit argument whose type is known" $
    map signaturesAndBodiesOutcome
      [ "fn f(r: qbit) { let q; H(q); q = r; }"
      , "fn f(r: &qbit) { let q; CX(q, return); q = r; }"
      , "fn f(i: usize) { let v = []; let w = []; CX(w[i], v[i]); }" ]
      `shouldBe`
      [ rejectedWith (CannotInferType (spanAt 1 21)), rejectedWith (CannotInferType (spanAt 1 22)), rejectedWith (CannotInferType (spanAt 1 34)) ]

  test "a qubit argument whose type is open takes the form that another one selects" $
    map (\program => bimap show (localBindingTypes "v") (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit, i: usize) { let v = []; CX(v[i], q); }"
      , "fn f(q: &qbit, i: usize) { let v = []; CX(q, v[i]); }"
      , "fn f(q: qbit) { let v; CX(v, q); v = return; }" ]
      `shouldBe`
      [ Right [array qbitRef 0], Right [array qbitRef 0], Right [linearQbit] ]

  test "once a qubit argument has selected the borrowed form, a later loop's breaks may come in any order" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { CX(r, loop { if c { break p; } break q; }); }"
      , "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { CX(r, loop { if c { break q; } break p; }); }"
      , "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { CX(return, r); CCX(r, p, loop { if c { break p; } break q; }); }"
      , "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { let g = CX; g(r, loop { if c { break p; } break q; }); }" ]
      `shouldBe` replicate 4 accepted

  test "a borrowed qubit argument of a gate is reborrowed, wherever its value is written" $
    map (\program => bimap show namesOfReborrowedReferences (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit) { H(q); H(q); }"
      , "fn f(q: &qbit, r: &qbit) { CX(q, r); }"
      , "fn f(c: bool, q: &qbit, r: &qbit) { H({ q }); H(if c { q } else { r }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit, s: &qbit) { CX(loop { if c { break q; } break r; }, loop { if c { break r; } break s; }); }"
      , "fn f(q: &qbit) { CX(return, q); CX(q, return); }" ]
      `shouldBe`
      [ Right ["q", "q"], Right ["q", "r"], Right ["q", "q", "r"], Right ["q", "r", "r", "s"], Right ["q", "q"] ]

  test "every break value of the loop that is a gate's qubit argument is reborrowed, wherever the break is written" $
    map (\program => bimap show namesOfReborrowedReferences (signaturesAndBodiesTables program))
      [ "fn f(c: bool, q: &qbit, r: &qbit) { H(loop { if c { break return; } if c { break q; } break r; }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit) { H(loop { break { if c { break q; } r }; }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit) { H(loop { if c { } else if c { break q; } break r; }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit) { H(loop { let t = (1, [if c { break q; } else { 2 }, 3]); break r; }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit) { H(loop { let a = [1, 2]; let n = a[if c { break q; } else { 0 }] + 1; break r; }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit) { H(loop { let mut n = 0; n = if c { break q; } else { 1 }; break r; }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit) { H(loop { for i in 0..(if c { break q; } else { 3 }) { } break r; }); }"
      , "fn take(n: i32) {} fn f(c: bool, q: &qbit, r: &qbit) { H(loop { take(if c { break q; } else { 1 }); break r; }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit) -> i32 { H(loop { if c { return if c { break q; } else { 1 }; } break r; }); 0 }" ]
      `shouldBe` replicate 9 (Right ["q", "r"])

  test "the break values of a loop nested in a gate's qubit argument are not values of that argument" $
    map (\program => bimap show namesOfReborrowedReferences (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit, r: &qbit) { H(loop { let x = loop { break r; }; break q; }); }"
      , "fn f(q: &qbit) { H(loop { break loop { break q; }; }); }" ]
      `shouldBe` replicate 2 (Right ["q"])

  test "every branch of an else-if chain that is a gate's qubit argument is reborrowed" $
    bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit, s: &qbit) { H(if c { q } else if c { r } else { { s } }); }")
      `shouldBe` Right ["q", "r", "s"]

  test "a break value that a join has already reborrowed for a gate is recorded once" $
    bimap show twoNodesRecordOneReborrowEach (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { H(loop { if c { break q; } break r; }); }")
      `shouldBe` Right True

  test "a borrowed qubit argument of a gate in a place whose type is open when it is typed is moved" $
    map (\program => bimap show numberOfReborrows (signaturesAndBodiesTables program))
      [ "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); CX(qs[!j], r); let _: &usize = j; }"
      , "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); CX({ qs[!j] }, r); let _: &usize = j; }"
      , "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); CX(if c { qs[!j] } else { q }, r); let _: &usize = j; }"
      , "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); CX(loop { if c { break qs[!j]; } break q; }, r); let _: &usize = j; }"
      , "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); CX(qs[!j], { let _: &usize = j; r }); }"
      , "fn f(q: &qbit, r: &qbit) { let v; v = q; CX(v, r); }" ]
      `shouldBe` [Right 1, Right 1, Right 2, Right 2, Right 1, Right 2]

  test "an owned qubit argument of a gate is moved" $
    bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: qbit, r: qbit) { H({ q }); X(if c { r } else { return }); }")
      `shouldBe` Right []

  test "a gate reborrows a qubit reference that an array reference holds" $
    bimap show numberOfReborrows (signaturesAndBodiesTables "fn f(rs: &[&qbit]) { H(rs[0]); CX(rs[0], rs[1]); }")
      `shouldBe` Right 3

  test "a gate can be applied to each borrowed qubit of a slice" $
    signaturesAndBodiesOutcome "fn f(qs: &[qbit]) { for q in qs { H(q); } }"
      `shouldBe` accepted

-- Builtins (spec sections 38 to 44)
builtinTests : List TestResult
builtinTests = Test.do
  test "reset consumes and returns or borrows its qubits" $
    signaturesAndBodiesOutcome "fn f() { let q: qbit = qalloc(); let q = reset(q); reset(&q); let qs: [qbit; 3] = qalloc(3); let qs = reset(qs); reset(&qs); let q1 = qalloc(); let q2 = qalloc(); let (q1, q2) = reset(q1, q2); discard(q); discard(qs); discard(q1, q2); }"
      `shouldBe` accepted

  test "measr returns a bit for each of several qubits, and reset returns them only when it owns them" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: &qbit, b: &qbit) -> (bit, bit) { let u: () = reset(a, b); measr(a, b) }"
      , "fn f(a: qbit, b: qbit) -> (bit, bit) { let u: () = reset(&a, &b); measr(&a, &b) }"
      , "fn f(a: qbit, b: qbit, c: qbit) -> (qbit, qbit, qbit) { reset(a, b, c) }" ]
      `shouldBe` replicate 3 accepted

  test "discard accepts one qubit, several qubits or an array" $
    signaturesAndBodiesOutcome "fn f() { let q = qalloc(); discard(q); let q1 = qalloc(); let q2 = qalloc(); discard(q1, q2); let qs = qalloc(3); discard(qs); }"
      `shouldBe` accepted

  test "discard returns unit" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let q = qalloc(); discard(q) }"
      `shouldBe` rejectedWith (TypeMismatch i32 unit (spanAt 1 35))

  test "barrier accepts no qubits or borrowed qubits" $
    signaturesAndBodiesOutcome "fn f() { barrier(); let q0 = qalloc(); let q1 = qalloc(); barrier(&q0, &q1); let qs = qalloc(2); barrier(&qs); discard(q0, q1); discard(qs); }"
      `shouldBe` accepted

  test "barrier does not accept an owned qubit" $
    signaturesAndBodiesOutcome "fn f(q: qbit) { barrier(q); discard(q); }"
      `shouldBe` rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 25))

  test "borrowed builtins accept a qubit slice" $
    signaturesAndBodiesOutcome "fn f(qs: &[qbit]) { reset(qs); barrier(qs); }" `shouldBe` accepted

  test "measuring a qubit slice has no fixed-size result" $
    map signaturesAndBodiesOutcome
      [ "fn f(qs: &[qbit]) { let bs = measr(qs); }"
      , "fn f(qs: &[qbit]) { measr(qs); }"
      , "fn f(qs: &[qbit]) -> usize { len(measr(qs)) }" ]
      `shouldBe`
      [ rejectedWith (UnsizedValue (slice bit) (spanAt 1 30))
      , rejectedWith (UnsizedValue (slice bit) (spanAt 1 21))
      , rejectedWith (UnsizedValue (slice bit) (spanAt 1 34)) ]

  test "len returns usize for arrays and slices" $
    signaturesAndBodiesOutcome "fn f(xs: &[i32]) -> usize { let a = [1, 2, 3]; let n: usize = len(a); len(xs) + n }"
      `shouldBe` accepted

  test "len does not return i32" $
    signaturesAndBodiesOutcome "fn f() -> i32 { let a = [1, 2]; len(a) }"
      `shouldBe` rejectedWith (TypeMismatch i32 usize (spanAt 1 33))

  test "len does not return u32" $
    signaturesAndBodiesOutcome "fn f() -> u32 { let a = [1, 2]; len(a) }"
      `shouldBe` rejectedWith (TypeMismatch u32 usize (spanAt 1 33))

  test "len accepts mutable slices and array references" $
    signaturesAndBodiesOutcome "fn f(xs: &mut [i32], a: &[i32; 3]) -> usize { len(xs) + len(a) }" `shouldBe` accepted

  test "len takes exactly one argument" $
    map signaturesAndBodiesOutcome
      [ "fn f() -> usize { let a = [1, 2]; len(a, a) }"
      , "fn f() { len(); }" ]
      `shouldBe`
      [ rejectedWith (WrongArgumentCount 1 2 (spanAt 1 35))
      , rejectedWith (WrongArgumentCount 1 0 (spanAt 1 10)) ]

  test "measr, reset and discard need an argument, and qalloc takes at most one" $
    ( signaturesAndBodiesOutcome "fn f() { measr(); }"
    , signaturesAndBodiesOutcome "fn f() { reset(); }"
    , signaturesAndBodiesOutcome "fn f() { discard(); }"
    , signaturesAndBodiesOutcome "fn f() { qalloc(1, 2); }"
    ) `shouldBe`
      ( rejectedWith (WrongArgumentCount 1 0 (spanAt 1 10))
      , rejectedWith (WrongArgumentCount 1 0 (spanAt 1 10))
      , rejectedWith (WrongArgumentCount 1 0 (spanAt 1 10))
      , rejectedWith (WrongArgumentCount 1 2 (spanAt 1 10))
      )

  test "rev takes exactly one argument" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let r = rev(0..3, 0..3); }"
      , "fn f() { rev(); }" ]
      `shouldBe`
      [ rejectedWith (WrongArgumentCount 1 2 (spanAt 1 18))
      , rejectedWith (WrongArgumentCount 1 0 (spanAt 1 10)) ]

  test "the count of a builtin's arguments is checked before the arguments, which are checked in order" $
    map signaturesAndBodiesOutcome
      [ "fn f(b: bool) { len(b + b, b); }"
      , "fn f(b: bool) { qalloc(true + true, true); }"
      , "fn f(b: bool) { measr(b + b, 1); }"
      , "fn f(b: bool) { measr(b, b + b); }"
      , "fn f(b: bool) { barrier(b, b + b); }" ]
      `shouldBe`
      [ rejectedWith (WrongArgumentCount 1 2 (spanAt 1 17))
      , rejectedWith (WrongArgumentCount 1 2 (spanAt 1 17))
      , rejectedWith (InvalidBinaryOperands "+" bool bool (spanAt 1 23))
      , rejectedWith (TypeMismatch linearQbit bool (spanAt 1 23))
      , rejectedWith (TypeMismatch qbitRef bool (spanAt 1 25)) ]

  test "several qubit arguments are all passed in the form that the builtin or the first of them selects" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: qbit, b: &qbit) { measr(b, a); }"
      , "fn f(a: qbit, b: &qbit) { reset(a, b); }"
      , "fn f(a: qbit, b: &qbit) { barrier(b, a); }"
      , "fn f(a: qbit, b: &qbit) { barrier(a, b); }"
      , "fn f(a: qbit, b: &qbit) { discard(a, b); }"
      , "fn f(a: qbit, b: &qbit) { discard(b, a); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 36))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 36))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 38))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 35))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 38))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 35)) ]

  test "the form of several qubit arguments is expected of each branch of an if" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, q: &qbit, r: &qbit, d: qbit) { barrier(if c { d } else { r }, q); }"
      , "fn f(c: bool, q: qbit, r: qbit, d: &qbit) { discard(if c { d } else { r }, q); }"
      , "fn f(c: bool, q: qbit, r: qbit, d: &qbit) { measr(q, if c { d } else { r }); }"
      , "fn f(c: bool, q: &qbit, r: &qbit, d: qbit) { reset(q, if c { d } else { r }); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 61))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 60))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 61))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 62)) ]

  test "a negated block that is a builtin's argument may not hold a reference" $
    map signaturesAndBodiesOutcome
      [ "fn f(r: &i32) { measr(-{ r }); }"
      , "fn f(r: &i32) { len(-{ r }); }"
      , "fn f(r: &i32) { rev(-{ r }); }"
      , "fn f(q: &qbit, r: &i32) { measr(q, -{ r }); }"
      , "fn f(q: &qbit, r: &i32) { barrier(-{ r }, q); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 23))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 21))
      , rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 21))
      , rejectedWith (TypeMismatch qbitRef (ref i32) (spanAt 1 39))
      , rejectedWith (TypeMismatch qbitRef (ref i32) (spanAt 1 38)) ]

  test "each of several borrowed arguments is a single qubit" $
    map signaturesAndBodiesOutcome
      [ "fn f(qs: &[qbit], q: &qbit) { barrier(qs, q); }"
      , "fn f(qs: &[qbit; 2], q: &qbit) { measr(q, qs); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch qbitRef (ref (slice bareQbit)) (spanAt 1 39))
      , rejectedWith (TypeMismatch qbitRef (ref (array bareQbit 2)) (spanAt 1 43)) ]

  test "a slice of qubits that is not behind a reference cannot be passed" $
    map signaturesAndBodiesOutcome
      [ "fn f(qs: [qbit; 4]) { discard(qs[1..3]); }"
      , "fn f(qs: [qbit; 4]) { measr(qs[1..3]); }"
      , "fn f(qs: &[qbit; 4]) { reset(qs[1..3]); }"
      , "fn f(qs: [qbit; 4]) { barrier(qs[1..3]); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit (slice linearQbit) (spanAt 1 31))
      , rejectedWith (TypeMismatch linearQbit (slice linearQbit) (spanAt 1 29))
      , rejectedWith (TypeMismatch linearQbit (slice bareQbit) (spanAt 1 30))
      , rejectedWith (TypeMismatch (ref (slice bareQbit)) (slice linearQbit) (spanAt 1 31)) ]

  test "a reference to a reference to qubits is dereferenced to the one that a builtin borrows" $
    map signaturesAndBodiesOutcome
      [ "fn f(p: & &qbit, q: &qbit) { let b: bit = measr(p); reset(p); barrier(p); barrier(p, q); let (a, b) = measr(p, q); reset(q, p); }"
      , "fn f(ps: & &[qbit], pa: & &[qbit; 2]) { reset(ps); barrier(ps); let b: [bit; 2] = measr(pa); }" ]
      `shouldBe` replicate 2 accepted

  test "each of several qubit arguments is a single qubit" $
    signaturesAndBodiesOutcome "fn f(q: qbit, qs: [qbit; 2]) { discard(q, qs); }"
      `shouldBe` rejectedWith (TypeMismatch linearQbit (array linearQbit 2) (spanAt 1 43))

  test "barrier does not accept an owned qubit array" $
    signaturesAndBodiesOutcome "fn f(qs: [qbit; 2]) { barrier(qs); discard(qs); }"
      `shouldBe` rejectedWith (TypeMismatch (ref (array bareQbit 2)) (array linearQbit 2) (spanAt 1 31))

  test "discard does not accept a borrowed qubit array or slice" $
    map signaturesAndBodiesOutcome
      [ "fn f(qs: [qbit; 2]) { discard(&qs); }"
      , "fn f(qs: &[qbit]) { discard(qs); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (array linearQbit 2) (ref (array linearQbit 2)) (spanAt 1 31))
      , rejectedWith (TypeMismatch linearQbit (ref (slice bareQbit)) (spanAt 1 29)) ]

  test "an array or a slice whose elements are not single qubits cannot be passed" $
    map signaturesAndBodiesOutcome
      [ "fn f() { discard([1, 2]); }"
      , "fn f(a: [[qbit; 2]; 2]) { measr(a); }"
      , "fn f(a: &[i32; 2]) { barrier(a); }"
      , "fn f(a: &[[qbit; 2]]) { reset(a); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (array linearQbit 2) (array i32 2) (spanAt 1 18))
      , rejectedWith (TypeMismatch (array linearQbit 2) (array (array linearQbit 2) 2) (spanAt 1 33))
      , rejectedWith (TypeMismatch (ref (array bareQbit 2)) (ref (array i32 2)) (spanAt 1 30))
      , rejectedWith (TypeMismatch (ref (slice bareQbit)) (ref (slice (array bareQbit 2))) (spanAt 1 31)) ]

  test "a qubit operation does not accept a classical argument" $
    ( signaturesAndBodiesOutcome "fn f() { measr(5); }"
    , signaturesAndBodiesOutcome "fn f(x: &i32) { reset(x); }"
    ) `shouldBe`
      ( rejectedWith (TypeMismatch linearQbit i32 (spanAt 1 16))
      , rejectedWith (TypeMismatch qbitRef (ref i32) (spanAt 1 23))
      )

  test "a qubit operation needs an argument whose type is known" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let q; measr(q); q = qalloc(); }"
      , "fn f() { let q; discard(q); q = qalloc(); }"
      , "fn f() { let q; barrier(q); q = qalloc(); }"
      , "fn f() { let q; measr(&q); q = qalloc(); }"
      , "fn f() { let q; barrier(&q); q = qalloc(); }" ]
      `shouldBe` replicate 5 (rejectedWith (CannotInferType (spanAt 1 14)))

  test "an argument whose type an earlier assignment decides selects the form of that type" $
    map (\program => bimap show describeCallResolutions (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit) { let v; v = q; measr(v); }"
      , "fn f(qs: [qbit; 2]) { let v; v = qs; measr(v); }"
      , "fn f(qs: [qbit; 2]) { let v; v = qs; barrier(&v); }"
      , "fn f(qs: &[qbit]) { let v; v = qs; reset(v); }" ]
      `shouldBe`
      [ Right ["builtin on one qubit, arguments [\"threaded\"]"]
      , Right ["builtin on an array of 2 qubits, arguments [\"by value\"]"]
      , Right ["builtin on an array of 2 qubits, arguments [\"threaded\"]"]
      , Right ["builtin on a slice of qubits, arguments [\"threaded\"]"] ]

  test "several qubit arguments whose types are open take the form of the builtin or of a later argument" $
    map (\program => bimap show (localBindingTypes "v") (signaturesAndBodiesTables program))
      [ "fn f(i: usize) { let v = []; barrier(v[i], v[i]); }"
      , "fn f(i: usize) { let v = []; discard(v[i], v[i]); }"
      , "fn f(i: usize, q: &qbit) { let v = []; measr(v[i], q); }"
      , "fn f(i: usize, q: qbit) { let v = []; reset(v[i], q); }" ]
      `shouldBe`
      [ Right [array qbitRef 0]
      , Right [array linearQbit 0]
      , Right [array qbitRef 0]
      , Right [array linearQbit 0] ]

  test "measr of several qubits needs one whose type is known" $
    signaturesAndBodiesOutcome "fn f(i: usize) { let v; measr(v, v); }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 22))

  test "the callee of a builtin's call has the function type of that call" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f() { qalloc(); qalloc(3); }"
      , "fn f(q: qbit) { measr(&q); measr(q); }"
      , "fn f(a: &qbit, b: &qbit) { measr(a, b); reset(a, b); }"
      , "fn f(qs: [qbit; 2]) { reset(&qs); reset(qs); }"
      , "fn f(a: qbit, b: qbit) { barrier(); barrier(&a, &b); discard(a, b); }"
      , "fn f(xs: &[i32]) { len(xs); rev(0..3); }"
      , "fn f() { discard(return, return); measr(return, return); }" ]
      `shouldBe`
      [ Right [fnType EffectUncompsafe [] linearQbit, fnType EffectUncompsafe [usize] (array linearQbit 3)]
      , Right [fnType EffectGeneral [qbitRef] bit, fnType EffectGeneral [linearQbit] bit]
      , Right [fnType EffectGeneral [qbitRef, qbitRef] (tuple [bit, bit]), fnType EffectGeneral [qbitRef, qbitRef] unit]
      , Right [fnType EffectGeneral [ref (array bareQbit 2)] unit, fnType EffectGeneral [array linearQbit 2] (array linearQbit 2)]
      , Right [fnType EffectClassical [] unit, fnType EffectClassical [qbitRef, qbitRef] unit, fnType EffectGeneral [linearQbit, linearQbit] unit]
      , Right [fnType EffectClassical [ref (slice i32)] usize, fnType EffectClassical [range (BoundedRange RangeExclusive) i32] (range (ReversedRange RangeExclusive) i32)]
      , Right [fnType EffectGeneral [linearQbit, linearQbit] unit, fnType EffectGeneral [linearQbit, linearQbit] (tuple [bit, bit])] ]

  test "a call records the form its qubit arguments select and how each one is passed" $
    ( bimap show describeCallResolutions (signaturesAndBodiesTables "fn f(q: qbit, r: &qbit) { measr(r); measr(q); }")
    , bimap show describeCallResolutions (signaturesAndBodiesTables "fn f(q: qbit, p: qbit, r: &qbit, s: &qbit) { measr(q, p); barrier(r, s); }")
    , bimap show describeCallResolutions (signaturesAndBodiesTables "fn f(qs: [qbit; 2], rs: &[qbit; 3]) { discard(qs); reset(rs); }")
    , bimap show describeCallResolutions (signaturesAndBodiesTables "fn f(rs: &[qbit]) { reset(rs); barrier(); }")
    , bimap show describeCallResolutions (signaturesAndBodiesTables "fn f(a: &[i32]) { len(a); rev(0..3); }")
    ) `shouldBe`
      ( Right ["builtin on one qubit, arguments [\"threaded\"]", "builtin on one qubit, arguments [\"by value\"]"]
      , Right ["builtin on 2 selected qubits, arguments [\"by value\", \"by value\"]", "builtin on 2 selected qubits, arguments [\"threaded\", \"threaded\"]"]
      , Right ["builtin on an array of 2 qubits, arguments [\"by value\"]", "builtin on an array of 3 qubits, arguments [\"threaded\"]"]
      , Right ["builtin on a slice of qubits, arguments [\"threaded\"]", "builtin on one qubit, arguments []"]
      , Right ["builtin without overloads, arguments [\"by value\"]", "builtin without overloads, arguments [\"by value\"]"]
      )

  test "a call on several qubits records how many there are and passes all of them in one way" $
    map (\program => bimap show describeCallResolutions (signaturesAndBodiesTables program))
      [ "fn f(a: qbit, b: qbit, c: qbit) { measr(a, b, c); }"
      , "fn f(a: &qbit, b: &qbit, c: &qbit) { barrier(a, b, c); }"
      , "fn f(a: qbit, b: qbit, c: qbit, d: qbit) { discard(a, b, c, d); }"
      , "fn f(q: &qbit) { reset(return, return, q); }" ]
      `shouldBe`
      [ Right ["builtin on 3 selected qubits, arguments [\"by value\", \"by value\", \"by value\"]"]
      , Right ["builtin on 3 selected qubits, arguments [\"threaded\", \"threaded\", \"threaded\"]"]
      , Right ["builtin on 4 selected qubits, arguments [\"by value\", \"by value\", \"by value\", \"by value\"]"]
      , Right ["builtin on 3 selected qubits, arguments [\"threaded\", \"threaded\", \"threaded\"]"] ]

  test "an array of one qubit is an array, not a single qubit" $
    map (\program => bimap show (\typeTables => (describeCallResolutions typeTables, localBindingTypes "r" typeTables)) (signaturesAndBodiesTables program))
      [ "fn f(qs: [qbit; 1]) { let r = measr(qs); }"
      , "fn f(qs: &[qbit; 1]) { let r = measr(qs); }"
      , "fn f() { let r = qalloc(1); }" ]
      `shouldBe`
      [ Right (["builtin on an array of 1 qubits, arguments [\"by value\"]"], [array bit 1])
      , Right (["builtin on an array of 1 qubits, arguments [\"threaded\"]"], [array bit 1])
      , Right (["builtin on an array of 1 qubits, arguments [\"by value\"]"], [array linearQbit 1]) ]

  test "an argument of type ! fits a qubit operation, but len cannot measure it" $
    ( signaturesAndBodiesOutcome "fn f() -> i32 { measr(return 1); }"
    , signaturesAndBodiesOutcome "fn f(q: &qbit) -> i32 { measr(return 1, q); }"
    , signaturesAndBodiesOutcome "fn f() -> i32 { len(return 1); }"
    ) `shouldBe`
      ( accepted
      , accepted
      , rejectedWith (NotAnArrayOrSlice never (spanAt 1 21))
      )

  test "len measures a bare slice" $
    bimap show (localBindingTypes "n") (signaturesAndBodiesTables "fn f(a: [i32; 5]) { let n = len(a[1..3]); }")
      `shouldBe` Right [usize]

  test "len measures an array or a slice behind any number of references" $
    signaturesAndBodiesOutcome "fn f(a: & &[i32], b: &[i32; 3]) { len(a); len(&a); len(&b); }"
      `shouldBe` accepted

  test "len only reads its operand, also one behind an exclusive reference" $
    bimap show describeCallResolutions (signaturesAndBodiesTables "fn f(a: &mut [i32]) { len(a); }")
      `shouldBe` Right ["builtin without overloads, arguments [\"by value\"]"]

  test "len and rev accept an operand whose type an earlier assignment decides" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let v; v = [1]; len(v); len(&v); }"
      , "fn f() { let r; r = 0..3; rev(r); }" ]
      `shouldBe` replicate 2 accepted

  test "len measures an array whose element type later code decides" $
    signaturesAndBodiesOutcome "fn f() { let v = []; let n = len(v); let w: [bool; 0] = v; }"
      `shouldBe` accepted

  test "len needs an operand whose type is not wholly open" $
    signaturesAndBodiesOutcome "fn f() { let v; len(v); v = [1]; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 14))

  test "len accepts only arrays and slices" $
    ( signaturesAndBodiesOutcome "fn f() { len(5); }"
    , signaturesAndBodiesOutcome "fn f() { len((1, 2)); }"
    , signaturesAndBodiesOutcome "fn f(x: &i32) { len(x); }"
    , signaturesAndBodiesOutcome "fn f() { let v = []; len((v, 1)); }"
    ) `shouldBe`
      ( rejectedWith (NotAnArrayOrSlice i32 (spanAt 1 14))
      , rejectedWith (NotAnArrayOrSlice (tuple [i32, i32]) (spanAt 1 14))
      , rejectedWith (NotAnArrayOrSlice (ref i32) (spanAt 1 21))
      , rejectedWith (NotAnArrayOrSlice (tuple [array unknown 0, i32]) (spanAt 1 26))
      )

  test "rev accepts a range stored in a local, also one whose end is a len" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let r = 0..3; let s = rev(r); for i in s { } }"
      , "fn f(xs: &[i32]) -> i32 { let mut sum = 0; for i in rev(0..len(xs)) { sum += xs[i]; } sum }" ]
      `shouldBe` replicate 2 accepted

  test "reversing a range twice gives a range that can index an array again" $
    bimap show (\typeTables => (localBindingTypes "r" typeTables, localBindingTypes "s" typeTables, localBindingTypes "t" typeTables, localBindingTypes "u" typeTables))
      (signaturesAndBodiesTables "fn f(a: [i32; 5]) { let r = rev(rev(0..3)); let s = rev(rev(0..=3)); let t = rev(rev(rev(0..=3))); let u = &a[rev(rev(1..3))]; }")
      `shouldBe` Right ([range (BoundedRange RangeExclusive) i32], [range (BoundedRange RangeInclusive) i32], [range (ReversedRange RangeInclusive) i32], [ref (slice i32)])

  test "rev does not accept a range without a start" $
    ( signaturesAndBodiesOutcome "fn f() { rev(..); }"
    , signaturesAndBodiesOutcome "fn f() { rev(..3); }"
    , signaturesAndBodiesOutcome "fn f() { rev(..=3); }"
    ) `shouldBe`
      ( rejectedWith (MissingRangeEndpoint "rev" (spanAt 1 14))
      , rejectedWith (MissingRangeEndpoint "rev" (spanAt 1 14))
      , rejectedWith (MissingRangeEndpoint "rev" (spanAt 1 14))
      )

  test "rev does not accept a reference to a range" $
    signaturesAndBodiesOutcome "fn f() { let r = 0..3; rev(&r); }"
      `shouldBe` rejectedWith (NotARange (ref (range (BoundedRange RangeExclusive) i32)) (spanAt 1 28))

  test "rev does not accept an operand that is no range, even while a part of its type is open" $
    ( signaturesAndBodiesOutcome "fn f() { let a = []; let x = rev(a); let b: [i32; 0] = a; }"
    , signaturesAndBodiesOutcome "fn f() { rev([]); }"
    , signaturesAndBodiesOutcome "fn f() { rev(&[]); }"
    , signaturesAndBodiesOutcome "fn f() { let v = []; rev((v, 1)); }"
    , signaturesAndBodiesOutcome "fn f() { rev(return); }"
    ) `shouldBe`
      ( rejectedWith (NotARange (array unknown 0) (spanAt 1 34))
      , rejectedWith (NotARange (array unknown 0) (spanAt 1 14))
      , rejectedWith (NotARange (ref (array unknown 0)) (spanAt 1 14))
      , rejectedWith (NotARange (tuple [array unknown 0, i32]) (spanAt 1 26))
      , rejectedWith (NotARange never (spanAt 1 14))
      )

  test "rev needs an operand whose type is not wholly open" $
    signaturesAndBodiesOutcome "fn f() { let r; rev(r); r = 0..3; }"
      `shouldBe` rejectedWith (CannotInferType (spanAt 1 14))

  test "a borrowed argument is reborrowed, also in a block, in the branches of an if and in a loop's break" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(q: &qbit) { barrier(q); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(q: &qbit) { barrier({ q }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(q: &qbit) { measr({ q }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(q: &qbit) { reset({ q }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { barrier(if c { q } else { r }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit, s: &qbit) { barrier(if c { q } else if c { r } else { { s } }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(q: &qbit) { barrier(loop { break q; }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit, s: &qbit) { barrier(if c { q } else { r }, { s }); barrier(q, r); }")
    ) `shouldBe`
      ( Right ["q"]
      , Right ["q"]
      , Right ["q"]
      , Right ["q"]
      , Right ["q", "r"]
      , Right ["q", "r", "s"]
      , Right ["q"]
      , Right ["q", "q", "r", "r", "s"]
      )

  test "a borrowed argument that is an element of an array or a tuple is reborrowed" $
    map (\program => bimap show numberOfReborrows (signaturesAndBodiesTables program))
      [ "fn f(rs: &[&qbit]) { measr(rs[0]); }"
      , "fn f(rs: &[&qbit]) { barrier(rs[1], rs[2]); }"
      , "fn f(t: (&qbit, i32)) { reset(t.0); }" ]
      `shouldBe`
      [ Right 1
      , Right 2
      , Right 1 ]

  test "every break value of the argument's own loop is reborrowed, wherever the break is written" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { barrier(loop { if c { break return; } if c { break q; } break r; }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { barrier(loop { break { if c { break q; } r }; }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { barrier(loop { let t = (1, [if c { break q; } else { 2 }, 3]); break r; }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { barrier(loop { let a = [1, 2]; let n = a[if c { break q; } else { 0 }] + 1; break r; }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { barrier(loop { let mut n = 0; n = if c { break q; } else { 1 }; break r; }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { barrier(loop { for i in 0..(if c { break q; } else { 3 }) { } break r; }); }")
    ) `shouldBe`
      ( Right ["q", "r"]
      , Right ["q", "r"]
      , Right ["q", "r"]
      , Right ["q", "r"]
      , Right ["q", "r"]
      , Right ["q", "r"]
      )

  test "the break values of a nested loop are not the argument's values" $
    ( bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(q: &qbit, r: &qbit) { barrier(loop { let x = loop { break r; }; break q; }); }")
    , bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(q: &qbit) { barrier(loop { break loop { break q; }; }); }")
    ) `shouldBe`
      ( Right ["q"]
      , Right ["q"]
      )

  test "a break value that a join has already reborrowed is recorded once" $
    bimap show twoNodesRecordOneReborrowEach (signaturesAndBodiesTables "fn f(c: bool, q: &qbit, r: &qbit) { barrier(loop { if c { break q; } break r; }); }")
      `shouldBe` Right True

  test "a borrowed argument in a place whose type is open when it is typed is moved" $
    ( bimap show numberOfReborrows (signaturesAndBodiesTables "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); barrier(qs[!j], r); let _: &usize = j; }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); barrier({ qs[!j] }, r); let _: &usize = j; }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); barrier(if c { qs[!j] } else { q }, r); let _: &usize = j; }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); barrier(loop { if c { break qs[!j]; } break q; }, r); let _: &usize = j; }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let j = &(!0); barrier(qs[!j], { let _: &usize = j; r }); }")
    , bimap show numberOfReborrows (signaturesAndBodiesTables "fn f(c: bool, qs: &[&qbit], q: &qbit, r: &qbit) { let v; v = q; barrier(v, r); }")
    ) `shouldBe` (Right 1, Right 1, Right 2, Right 2, Right 1, Right 2)

  test "an argument whose type is known before it is typed accepts a loop's breaks in any order" $
    ( signaturesAndBodiesOutcome "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { barrier(loop { if c { break p; } break q; }, r); }"
    , signaturesAndBodiesOutcome "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { barrier(loop { if c { break q; } break p; }, r); }"
    , signaturesAndBodiesOutcome "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { barrier(r, loop { if c { break p; } break q; }); }"
    , signaturesAndBodiesOutcome "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { measr(r, loop { if c { break p; } break q; }); }"
    , signaturesAndBodiesOutcome "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { measr(r, loop { if c { break q; } break p; }); }"
    , signaturesAndBodiesOutcome "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { reset(r, loop { if c { break p; } break q; }); }"
    , signaturesAndBodiesOutcome "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit) { reset(r, loop { if c { break q; } break p; }); }"
    ) `shouldBe` (accepted, accepted, accepted, accepted, accepted, accepted, accepted)

  test "each of several borrowed arguments is reborrowed once" $
    map (\program => bimap show numberOfReborrows (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit, r: &qbit) { barrier(q, r); }"
      , "fn f(q: &qbit, r: &qbit) { measr(q, r); }"
      , "fn f(q: &qbit, r: &qbit) { reset({ q }, { r }); }" ]
      `shouldBe`
      [ Right 2
      , Right 2
      , Right 2 ]

  test "an owned argument is moved" $
    bimap show namesOfReborrowedReferences (signaturesAndBodiesTables "fn f(c: bool, q: qbit, r: qbit) { discard({ q }); measr(if c { r } else { return }); }")
      `shouldBe` Right []

-- ctrl (spec section 15)
controlTests : List TestResult
controlTests = Test.do
  test "owned controls are returned before the target's results" $
    signaturesAndBodiesOutcome "fn f(q0: qbit, q1: qbit, q2: qbit) -> (qbit, qbit, qbit) { let (q0, q1, q2): (qbit, qbit, qbit) = ctrl(q0, q1).apply(H)(q2); (q0, q1, q2) }"
      `shouldBe` accepted

  test "borrowed controls and targets give a unit result" $
    signaturesAndBodiesOutcome "fn f(q0: &qbit, q1: &qbit, q2: &qbit) { let u: () = ctrl(q0, q1).apply(H)(q2); }"
      `shouldBe` accepted

  test "a control selector keeps the result shape" $
    signaturesAndBodiesOutcome "fn f(q0: qbit, q1: qbit, q2: qbit) -> (qbit, qbit, qbit) { let (q0, q1, q2) = ctrl(q0, q1).on(bs\"10\").apply(H)(q2); (q0, q1, q2) }"
      `shouldBe` accepted

  test "controls and targets use one form" $
    signaturesAndBodiesOutcome "fn f(q0: &qbit, q1: qbit) -> qbit { ctrl(q0).apply(X)(q1) }"
      `shouldBe` rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 55))

  test "an owned controlled gate returns the controls and the target" $
    signaturesAndBodiesOutcome "fn f(c: qbit, t: qbit) { let (c, t, x) = ctrl(c).apply(X)(t); }"
      `shouldBe` rejectedWith (WrongPatternArity 2 3 (spanAt 1 30))

  test "a stored controlled callable with owned controls is an implementation limit" $
    signaturesAndBodiesOutcome "fn f(q0: qbit, q1: qbit) -> (qbit, qbit) { let g = ctrl(q0).apply(X); g(q1) }"
      `shouldBe` rejectedWith (UnsupportedFeature "stored controlled callable" (spanAt 1 52))

  test "owned controls are prepended to a multi-qubit target's results" $
    signaturesAndBodiesOutcome "fn f(c: qbit, a: qbit, b: qbit) -> (qbit, qbit, qbit) { let (c, a, b) = ctrl(c).apply(CX)(a, b); (c, a, b) }"
      `shouldBe` accepted

  test "a controlled rotation keeps its angle parameter" $
    signaturesAndBodiesOutcome "fn f(c: qbit, q: qbit) -> (qbit, qbit) { ctrl(c).apply(RX)(0.5, q) }"
      `shouldBe` accepted

  test "written references and reference-typed values both select the borrowed form" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: qbit, b: &qbit, t: qbit) { let u: () = ctrl(&a, b).apply(H)(&t); let u: () = ctrl(b).apply(H)(&t); }"
      , "fn f(qs: [qbit; 3]) { for i in 0..2 { ctrl(&qs[i]).on(bs\"0\").apply(X)(&qs[2]); } }"
      , "fn f(qs: &[qbit], t: &qbit) { for q in qs { ctrl(q).apply(X)(t); } }"
      , "fn f(p: & &qbit, q: &qbit) { ctrl(p).apply(X)(q); ctrl(q).apply(X)(p); }" ]
      `shouldBe` replicate 4 accepted

  test "the first control selects the form of the later controls and of a gate's targets" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: qbit, t: qbit) { ctrl(a).apply(X)(&t); }"
      , "fn f(a: &qbit, b: qbit, t: &qbit) { ctrl(a, b).apply(X)(t); }"
      , "fn f(a: qbit, b: &qbit, t: qbit) { ctrl(a, b).apply(X)(t); }"
      , "fn f(c: &qbit, a: &qbit, b: qbit) { ctrl(c).apply(CX)(a, b); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 43))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 45))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 44))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 58)) ]

  test "once a control or the function has selected the borrowed form, a later loop's breaks may come in any order" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(r, loop { if c { break p; } break q; }).apply(X)(t); }"
      , "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(r).apply(CX)(loop { if c { break p; } break q; }, t); }"
      , "fn g(a: &qbit) {} fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(r, loop { if c { break p; } break q; }).apply(g)(t); }"
      , "fn g(a: &qbit) {} fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(loop { if c { break p; } break q; }).apply(g)(t); }"
      , "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(r, loop { if c { break q; } break p; }).apply(X)(t); }"
      , "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(r).apply(CX)(loop { if c { break q; } break p; }, t); }"
      , "fn g(a: &qbit) {} fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(r, loop { if c { break q; } break p; }).apply(g)(t); }"
      , "fn g(a: &qbit) {} fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(loop { if c { break q; } break p; }).apply(g)(t); }"
      , "fn f(c: bool, p: & &qbit, q: &qbit, r: &qbit, t: &qbit) { ctrl(return, r, loop { if c { break p; } break q; }).apply(X)(t); }" ]
      `shouldBe` replicate 9 accepted

  test "the form that a control or the function has selected is expected of each branch of a later control" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool, a: qbit, b: qbit, d: &qbit, t: qbit) { ctrl(a, if c { d } else { b }).apply(X)(t); }"
      , "fn f(c: bool, a: &qbit, b: &qbit, d: qbit, t: &qbit) { ctrl(a, if c { d } else { b }).apply(X)(t); }"
      , "fn g(q: &qbit) {} fn f(c: bool, b: &qbit, d: qbit, t: &qbit) { ctrl(if c { d } else { b }).apply(g)(t); }"
      , "fn g(q: qbit) -> qbit { q } fn f(c: bool, b: qbit, d: &qbit, t: qbit) { ctrl(if c { d } else { b }).apply(g)(t); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 69))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 71))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 76))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 85)) ]

  test "a control is a single qbit" $
    map signaturesAndBodiesOutcome
      [ "fn f(b: bit, t: qbit) { ctrl(b).apply(X)(t); }"
      , "fn f(b: &bit, t: &qbit) { ctrl(b).apply(X)(t); }"
      , "fn f(qs: [qbit; 2], t: qbit) { ctrl(qs).apply(X)(t); }"
      , "fn f(qs: &[qbit], t: &qbit) { ctrl(qs).apply(X)(t); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit bit (spanAt 1 30))
      , rejectedWith (TypeMismatch qbitRef (ref bit) (spanAt 1 32))
      , rejectedWith (TypeMismatch linearQbit (array linearQbit 2) (spanAt 1 37))
      , rejectedWith (TypeMismatch qbitRef (ref (slice bareQbit)) (spanAt 1 36)) ]

  test "a negated block that is a control may not hold a reference" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit, r: &i32) { ctrl(-{ r }).apply(X)(q); }"
      , "fn f(q: &qbit, r: &i32) { ctrl(q, -{ r }).apply(X)(q); }"
      , "fn g(q: &qbit) {} fn f(q: &qbit, r: &i32) { ctrl(-{ r }).apply(g)(q); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (ref i32) i32 (spanAt 1 32))
      , rejectedWith (TypeMismatch qbitRef (ref i32) (spanAt 1 38))
      , rejectedWith (TypeMismatch qbitRef (ref i32) (spanAt 1 53)) ]

  test "a controlled global phase takes only its angle and gives back the owned controls" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: qbit) -> qbit { let c: qbit = ctrl(c).apply(GPHASE)(0.5); c }"
      , "fn f(a: qbit, b: qbit) -> (qbit, qbit) { ctrl(a, b).apply(GPHASE)(turns(1, 4)) }"
      , "fn f(c: &qbit) { let u: () = ctrl(c).apply(GPHASE)(0.5); }" ]
      `shouldBe` replicate 3 accepted

  test "the qubits that a controlled gate returns can be controls and targets again" $
    signaturesAndBodiesOutcome "fn f(a: qbit, b: qbit) -> (qbit, qbit) { let (a, b) = ctrl(X(a)).apply(H)(Z(b)); ctrl(a).on(bs\"0\").apply(X)(b) }" `shouldBe` accepted

  test "the arguments of a controlled callable are those of the callable, without the controls" $
    map signaturesAndBodiesOutcome
      [ "fn f(a: qbit, t: qbit) { ctrl(a).apply(X)(); }"
      , "fn f(a: qbit, t: qbit) { ctrl(a).apply(X)(a, t); }"
      , "fn f(a: &qbit, t: &qbit) { ctrl(a).apply(RX)(t); }"
      , "fn g(q: &qbit) {} fn f(a: &qbit, t: &qbit) { ctrl(a).apply(g)(a, t); }" ]
      `shouldBe`
      [ rejectedWith (WrongArgumentCount 1 0 (spanAt 1 26))
      , rejectedWith (WrongArgumentCount 1 2 (spanAt 1 26))
      , rejectedWith (WrongArgumentCount 2 1 (spanAt 1 28))
      , rejectedWith (WrongArgumentCount 1 2 (spanAt 1 46)) ]

  test "the callable is checked first, then the number of arguments, the controls and the arguments" $
    map signaturesAndBodiesOutcome
      [ "fn f(b: bool, q: &qbit) { ctrl(b + b).apply(5)(q, q); }"
      , "fn f(b: bool, q: &qbit) { ctrl(b + b).apply(X)(b + b, q); }"
      , "fn f(b: bool, q: &qbit) { ctrl(b + b).apply(X)(!q); }"
      , "fn f(b: bool, q: &qbit) { ctrl(b).apply(RX)(true, b + b); }"
      , "fn g(q: &qbit) {} fn f(b: bool, q: &qbit) { ctrl(b).apply(g)(b + b); }"
      , "fn f(b: bool, q: &qbit) { ctrl(q).apply(X)(b + b); }" ]
      `shouldBe`
      [ rejectedWith (NotCallable i32 (spanAt 1 45))
      , rejectedWith (WrongArgumentCount 1 2 (spanAt 1 27))
      , rejectedWith (InvalidBinaryOperands "+" bool bool (spanAt 1 32))
      , rejectedWith (TypeMismatch linearQbit bool (spanAt 1 32))
      , rejectedWith (TypeMismatch qbitRef bool (spanAt 1 50))
      , rejectedWith (InvalidBinaryOperands "+" bool bool (spanAt 1 44)) ]

  test "a controlled callable is a function or a gate whose type is known" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit) { ctrl(q).apply((H, X))(q); }"
      , "fn f(q: &qbit) { ctrl(q).apply(q)(q); }"
      , "fn f(q: &qbit) { ctrl(q).apply(return)(q); }"
      , "fn f(q: &qbit) { let g; ctrl(q).apply(g)(q); g = X; }"
      , "fn f(q: &qbit) { ctrl(q).apply(measr)(q); }"
      , "fn f(q: &qbit) { ctrl(q).apply(adjoint(S))(q); }" ]
      `shouldBe`
      [ rejectedWith (NotCallable (tuple [gateType 0 1 EffectUnitary, gateType 0 1 EffectUncompsafe]) (spanAt 1 32))
      , rejectedWith (NotCallable qbitRef (spanAt 1 32))
      , rejectedWith (NotCallable never (spanAt 1 32))
      , rejectedWith (CannotInferType (spanAt 1 22))
      , rejectedWith (InvalidBuiltinContext "measr" (spanAt 1 32))
      , rejectedWith (UnsupportedFeature "adjoint" (spanAt 1 32)) ]

  test "each angle of a controlled gate gives its own parameter type" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(c: qbit, q: qbit, p: param, a: angle32) -> (qbit, qbit) { ctrl(c).apply(U3)(0.5, a, p, q) }"
      , "fn f(c: &qbit, q: &qbit, a: angle32, i: usize) { let mut v = []; ctrl(c).apply(RX)(v[i], q); v = [a; 0]; }" ]
      `shouldBe`
      [ Right [fnType EffectUnitary [angle64, angle32, param, linearQbit] (tuple [linearQbit, linearQbit]), gateType 3 1 EffectUnitary]
      , Right [fnType EffectUnitary [angle32, qbitRef] unit, gateType 1 1 EffectUnitary] ]

  test "each angle of a controlled gate is checked" $
    signaturesAndBodiesOutcome "fn f(c: &qbit, a: &qbit, b: &qbit) { ctrl(c).apply(CU2)(0.5, true, a, b); }"
      `shouldBe` rejectedWith (TypeMismatch angle64 bool (spanAt 1 62))

  test "the arguments of a controlled callable are checked against its parameters" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: qbit, q: qbit) { ctrl(c).apply(RX)(true, q); }"
      , "fn g(n: i32, q: &qbit) {} fn f(c: &qbit, q: &qbit) { ctrl(c).apply(g)(true, q); }"
      , "fn g(q: &qbit) {} fn f(c: &qbit, q: qbit) { ctrl(c).apply(g)(q); }"
      , "fn g(q: qbit) -> qbit { q } fn f(c: qbit, q: qbit) { ctrl(c).apply(g)(&q); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch angle64 bool (spanAt 1 44))
      , rejectedWith (TypeMismatch i32 bool (spanAt 1 71))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 62))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 71)) ]

  test "a controlled function that borrows its qbits gives its own result" $
    map signaturesAndBodiesOutcome
      [ "fn g(a: &qbit, b: &qbit) {} fn f(c: &qbit, d: &qbit, a: &qbit, b: &qbit) { let u: () = ctrl(c, d).apply(g)(a, b); }"
      , "fn g(q: &qbit) -> i32 { 1 } fn f(c: &qbit, q: &qbit) -> i32 { ctrl(c).apply(g)(q) }"
      , "fn g(q: &qbit) -> (bool, i32) { (true, 1) } fn f(c: &qbit, q: &qbit) -> (bool, i32) { ctrl(c).apply(g)(q) }" ]
      `shouldBe` replicate 3 accepted

  test "a controlled function that owns its qbits gives the controls and then each of its results" $
    map signaturesAndBodiesOutcome
      [ "fn g(q: qbit) -> qbit { q } fn f(c: qbit, q: qbit) -> (qbit, qbit) { ctrl(c).apply(g)(q) }"
      , "fn g(a: qbit, b: qbit) -> (qbit, qbit) { (a, b) } fn f(c: qbit, d: qbit, a: qbit, b: qbit) -> (qbit, qbit, qbit, qbit) { let (c, d, a, b): (qbit, qbit, qbit, qbit) = ctrl(c, d).apply(g)(a, b); (c, d, a, b) }"
      , "fn g(q: qbit, n: i32) -> (qbit, i32) { (q, n) } fn f(c: qbit, q: qbit) -> (qbit, qbit, i32) { ctrl(c).apply(g)(q, 1) }"
      , "fn g(qs: [qbit; 2]) -> [qbit; 2] { qs } fn f(c: qbit, qs: [qbit; 2]) -> (qbit, [qbit; 2]) { ctrl(c).apply(g)(qs) }"
      , "fn g(a: qbit, b: (qbit, bool)) -> (qbit, (qbit, bool)) { (a, b) } fn f(c: qbit, a: qbit, b: (qbit, bool)) -> (qbit, qbit, (qbit, bool)) { ctrl(c).apply(g)(a, b) }" ]
      `shouldBe` replicate 5 accepted

  test "each component of a controlled function's result tuple follows the controls, also a () or the only one" $
    map signaturesAndBodiesOutcome
      [ "fn g(q: qbit) -> (qbit, ()) { (q, ()) } fn f(c: qbit, q: qbit) -> (qbit, qbit, ()) { ctrl(c).apply(g)(q) }"
      , "fn g(q: qbit) -> (qbit,) { (q,) } fn f(c: qbit, q: qbit) -> (qbit, qbit) { ctrl(c).apply(g)(q) }" ]
      `shouldBe` replicate 2 accepted

  test "a controlled function that owns its qbits and returns nothing gives only the controls" $
    map signaturesAndBodiesOutcome
      [ "fn g(q: qbit) {} fn f(c: qbit, q: qbit) -> qbit { ctrl(c).apply(g)(q) }"
      , "fn g(q: qbit) {} fn f(c: qbit, d: qbit, q: qbit) -> (qbit, qbit) { ctrl(c, d).apply(g)(q) }" ]
      `shouldBe` replicate 2 accepted

  test "the parameters of a controlled function decide the form of its controls" $
    map signaturesAndBodiesOutcome
      [ "fn g(q: &qbit) {} fn f(c: qbit, q: &qbit) { ctrl(c).apply(g)(q); }"
      , "fn g(q: qbit) -> qbit { q } fn f(c: &qbit, q: qbit) { ctrl(c).apply(g)(q); }"
      , "fn g(q: &qbit) {} fn f(c: &qbit, d: qbit, q: &qbit) { ctrl(c, d).apply(g)(q); }"
      , "fn g(n: i32, qs: &[qbit]) {} fn f(c: qbit, qs: &[qbit]) { ctrl(c).apply(g)(1, qs); }"
      , "fn g(p: (&qbit, i32)) {} fn f(c: qbit, q: &qbit) { ctrl(c).apply(g)((q, 1)); }"
      , "fn g(p: (i32, qbit)) -> qbit { p.1 } fn f(c: &qbit, q: qbit) { ctrl(c).apply(g)((1, q)); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 50))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 60))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 63))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 64))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 57))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 69)) ]

  test "a function takes borrowed or owned qbits also inside arrays, tuples and references" $
    map signaturesAndBodiesOutcome
      [ "fn g(rs: [&qbit; 1]) {} fn f(c: qbit, q: &qbit) { ctrl(c).apply(g)([q]); }"
      , "fn g(qs: &[qbit; 2]) {} fn f(c: qbit, qs: &[qbit; 2]) { ctrl(c).apply(g)(qs); }"
      , "fn g(p: &(i32, qbit)) {} fn f(c: qbit, p: &(i32, qbit)) { ctrl(c).apply(g)(p); }"
      , "fn g(p: & &qbit) {} fn f(c: qbit, p: & &qbit) { ctrl(c).apply(g)(p); }"
      , "fn g(qs: [qbit; 2]) {} fn f(c: &qbit, qs: [qbit; 2]) { ctrl(c).apply(g)(qs); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 56))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 62))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 64))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 54))
      , rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 61)) ]

  test "a parameter that is a function holds none of the qbits that this function takes" $
    map signaturesAndBodiesOutcome
      [ "fn g(h: unitary fn(q: &qbit)) {} fn f(c: qbit) -> qbit { ctrl(c).apply(g)(H) }"
      , "fn g(h: unitary fn(q: qbit) -> qbit) {} fn f(c: &qbit) { let u: () = ctrl(c).apply(g)(H); }" ]
      `shouldBe` replicate 2 accepted

  test "a controlled function coerces its arguments as an ordinary call does" $
    map signaturesAndBodiesOutcome
      [ "fn g(qs: &[qbit]) {} fn f(c: &qbit, qs: [qbit; 2]) { ctrl(c).apply(g)(&qs); }"
      , "fn g(p: (&qbit, i32)) {} fn f(c: &qbit, q: &qbit) { ctrl(c).apply(g)((q, 1)); }" ]
      `shouldBe` replicate 2 accepted

  test "the controls decide their own form when the function takes no qbit" $
    map signaturesAndBodiesOutcome
      [ "fn g(n: i32) -> i32 { n } fn f(c: qbit) -> (qbit, i32) { ctrl(c).apply(g)(1) }"
      , "fn g(n: &mut i32) {} fn f(c: qbit, n: &mut i32) -> qbit { ctrl(c).apply(g)(n) }"
      , "fn g(n: i32) -> i32 { n } fn f(c: &qbit) -> i32 { ctrl(c).apply(g)(1) }"
      , "fn g() {} fn f(c: qbit) -> qbit { ctrl(c).apply(g)() }" ]
      `shouldBe` replicate 4 accepted

  test "the first control selects the form of the later ones when the function takes no qbit" $
    map signaturesAndBodiesOutcome
      [ "fn g() {} fn f(c: qbit, d: &qbit) { ctrl(c, d).apply(g)(); }"
      , "fn g() {} fn f(c: &qbit, d: qbit) { ctrl(c, d).apply(g)(); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 45))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 45)) ]

  test "a controlled function takes its qbits all owned or all borrowed" $
    map signaturesAndBodiesOutcome
      [ "fn g(a: &qbit, b: qbit) -> qbit { b } fn f(c: &qbit, a: &qbit, b: qbit) { ctrl(c).apply(g)(a, b); }"
      , "fn g(a: qbit, b: &qbit) -> qbit { a } fn f(c: qbit, a: qbit, b: &qbit) { ctrl(c).apply(g)(a, b); }"
      , "fn g(p: (&qbit, qbit)) -> qbit { p.1 } fn f(c: qbit, a: &qbit, b: qbit) { ctrl(c).apply(g)((a, b)); }" ]
      `shouldBe`
      [ rejectedWith (UnsupportedFeature "controlled callable with owned and borrowed qbits" (spanAt 1 89))
      , rejectedWith (UnsupportedFeature "controlled callable with owned and borrowed qbits" (spanAt 1 88))
      , rejectedWith (UnsupportedFeature "controlled callable with owned and borrowed qbits" (spanAt 1 89)) ]

  test "a value that holds a gate or a function, and a reference to one, can be controlled" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: qbit, t: qbit) -> (qbit, qbit) { let h = H; ctrl(&c).apply(h)(&t); ctrl(c).apply(h)(t) }"
      , "fn f(g: unitary fn(q: &qbit), c: &qbit, t: &qbit) { ctrl(c).apply(g)(t); ctrl(c).apply(&g)(t); }"
      , "fn f(c: &qbit, t: &qbit) { ctrl(c).apply(&H)(t); for g in [H, Y] { ctrl(c).apply(g)(t); } }"
      , "fn f(b: bool, c: &qbit, t: &qbit) { ctrl(c).apply(if b { H } else { Y })(t); }"
      , "fn g(q: &qbit) {} fn f(c: &qbit, t: &qbit) { let r = &g; ctrl(c).apply(r)(t); }" ]
      `shouldBe` replicate 5 accepted

  test "a control whose type is open takes the form that a later operand selects" $
    map (\program => bimap show (localBindingTypes "v") (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit, i: usize) { let v = []; ctrl(v[i]).apply(X)(q); }"
      , "fn f(q: qbit, i: usize) { let v = []; ctrl(v[i]).apply(X)(q); }"
      , "fn f(q: &qbit, i: usize) { let v = []; ctrl(v[i], q).apply(GPHASE)(0.5); }"
      , "fn g(q: &qbit) {} fn f(q: &qbit, i: usize) { let v = []; ctrl(v[i]).apply(g)(q); }"
      , "fn g(q: qbit) -> qbit { q } fn f(q: qbit, i: usize) { let v = []; ctrl(v[i]).apply(g)(q); }"
      , "fn g() {} fn f(q: &qbit, i: usize) { let v = []; ctrl(v[i], q).apply(g)(); }" ]
      `shouldBe`
      [ Right [array qbitRef 0]
      , Right [array linearQbit 0]
      , Right [array qbitRef 0]
      , Right [array qbitRef 0]
      , Right [array linearQbit 0]
      , Right [array qbitRef 0] ]

  test "a controlled call needs a qbit operand whose type is known" $
    map signaturesAndBodiesOutcome
      [ "fn f(r: &qbit) { let q; ctrl(q).apply(GPHASE)(0.5); q = r; }"
      , "fn g() {} fn f(r: &qbit) { let q; ctrl(q).apply(g)(); q = r; }"
      , "fn f(r: &qbit) { let q; ctrl(q).apply(X)(return); q = r; }" ]
      `shouldBe`
      [ rejectedWith (CannotInferType (spanAt 1 22))
      , rejectedWith (CannotInferType (spanAt 1 32))
      , rejectedWith (CannotInferType (spanAt 1 22)) ]

  test "a control of type ! selects no form" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(q: &qbit) { ctrl(return).apply(X)(q); }"
      , "fn f(q: qbit) { ctrl(return).apply(X)(q); }"
      , "fn f() { ctrl(return).apply(GPHASE)(0.5); }" ]
      `shouldBe`
      [ Right [fnType EffectUncompsafe [qbitRef] unit, gateType 0 1 EffectUncompsafe]
      , Right [fnType EffectUncompsafe [linearQbit] (tuple [linearQbit, linearQbit]), gateType 0 1 EffectUncompsafe]
      , Right [fnType EffectUnitary [angle64] linearQbit, gateType 1 0 EffectUnitary] ]

  test "a control of type ! takes the form of a function's parameters, and is owned when the function takes no qbit" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn g(q: &qbit) {} fn f(q: &qbit) { ctrl(return).apply(g)(q); }"
      , "fn g(q: qbit) -> qbit { q } fn f(q: qbit) { ctrl(return).apply(g)(q); }"
      , "fn g(n: i32) -> i32 { n } fn f() { ctrl(return).apply(g)(1); }" ]
      `shouldBe`
      [ Right [fnType EffectGeneral [qbitRef] unit, fnType EffectGeneral [qbitRef] unit]
      , Right [fnType EffectGeneral [linearQbit] (tuple [linearQbit, linearQbit]), fnType EffectGeneral [linearQbit] linearQbit]
      , Right [fnType EffectGeneral [i32] (tuple [linearQbit, i32]), fnType EffectGeneral [i32] i32] ]

  test "a controlled callable has the function type of its call, and the callable keeps its own type" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(c: &qbit, q: &qbit) { ctrl(c).apply(H)(q); }"
      , "fn f(c: qbit, a: qbit, b: qbit) -> (qbit, qbit, qbit) { ctrl(c).apply(CX)(a, b) }"
      , "fn f(c: qbit, q: qbit, a: angle32) -> (qbit, qbit) { ctrl(c).apply(RX)(a, q) }"
      , "fn f(c: &qbit, q: &qbit) { ctrl(c).apply(&H)(q); }"
      , "unitary fn g(q: qbit) -> qbit { q } fn f(c: qbit, q: qbit) -> (qbit, qbit) { ctrl(c).apply(g)(q) }" ]
      `shouldBe`
      [ Right [fnType EffectUnitary [qbitRef] unit, gateType 0 1 EffectUnitary]
      , Right [fnType EffectUncompsafe [linearQbit, linearQbit] (tuple [linearQbit, linearQbit, linearQbit]), gateType 0 2 EffectUncompsafe]
      , Right [fnType EffectUnitary [angle32, linearQbit] (tuple [linearQbit, linearQbit]), gateType 1 1 EffectUnitary]
      , Right [fnType EffectUnitary [qbitRef] unit, ref (gateType 0 1 EffectUnitary), gateType 0 1 EffectUnitary]
      , Right [fnType EffectUnitary [linearQbit] (tuple [linearQbit, linearQbit]), fnType EffectUnitary [linearQbit] linearQbit] ]

  test "the function type of a controlled callable leaves out every control" $
    map (\program => bimap show callableTypesOfExpressions (signaturesAndBodiesTables program))
      [ "fn f(a: &qbit, b: &qbit, c: &qbit, q: &qbit) { ctrl(a, b, c).apply(H)(q); }"
      , "fn f(a: qbit, b: qbit, s: qbit, t: qbit) -> (qbit, qbit, qbit, qbit) { ctrl(a, b).apply(CU2)(0.5, 0.25, s, t) }"
      , "fn g(q: qbit) -> qbit { q } fn f(a: qbit, b: qbit, q: qbit) -> (qbit, qbit, qbit) { ctrl(a, b).apply(g)(q) }" ]
      `shouldBe`
      [ Right [fnType EffectUnitary [qbitRef] unit, gateType 0 1 EffectUnitary]
      , Right [fnType EffectUnitary [angle64, angle64, linearQbit, linearQbit] (tuple [linearQbit, linearQbit, linearQbit, linearQbit]), gateType 2 2 EffectUnitary]
      , Right [fnType EffectGeneral [linearQbit] (tuple [linearQbit, linearQbit, linearQbit]), fnType EffectGeneral [linearQbit] linearQbit] ]

  test "the call of a controlled callable records how each argument of the callable is passed" $
    map (\program => bimap show describeCallResolutions (signaturesAndBodiesTables program))
      [ "fn f(c: qbit, q: qbit) -> (qbit, qbit) { ctrl(c).apply(H)(q) }"
      , "fn f(c: &qbit, q: &qbit) { ctrl(c).apply(RX)(0.5, q); }"
      , "fn g(n: i32, q: &qbit) {} fn f(c: &qbit, q: &qbit) { ctrl(c).apply(g)(1, q); }" ]
      `shouldBe`
      [ Right ["function value, arguments [\"by value\"]"]
      , Right ["function value, arguments [\"by value\", \"threaded\"]"]
      , Right ["function value, arguments [\"by value\", \"threaded\"]"] ]

  test "borrowed controls and targets are reborrowed, also inside a block or an if" $
    map (\program => bimap show namesOfReborrowedReferences (signaturesAndBodiesTables program))
      [ "fn f(c: &qbit, d: &qbit, q: &qbit) { ctrl(c, { d }).apply(X)({ q }); }"
      , "fn f(b: bool, c: &qbit, d: &qbit, q: &qbit) { ctrl(if b { c } else { d }).apply(X)(q); }"
      , "fn g(q: &qbit) {} fn f(c: &qbit, d: &qbit, q: &qbit) { ctrl(c, { d }).apply(g)(q); }"
      , "fn f(b: bool, c: &qbit, d: &qbit, q: &qbit) { ctrl(c, loop { if b { break d; } break q; }).apply(X)(return); }"
      , "fn f(c: qbit, q: qbit) { ctrl({ c }).apply(X)({ q }); }" ]
      `shouldBe`
      [ Right ["c", "d", "q"]
      , Right ["c", "d", "q"]
      , Right ["c", "d", "q"]
      , Right ["c", "d", "q"]
      , Right [] ]

  test "a break inside a controlled call gives its loop a reference that is reborrowed" $
    map (\program => bimap show namesOfReborrowedReferences (signaturesAndBodiesTables program))
      [ "fn f(b: bool, c: &qbit, q: &qbit, t: &qbit) { H(loop { ctrl(if b { break q; } else { c }).apply(X)(t); }); }"
      , "fn f(b: bool, c: &qbit, d: &qbit, q: &qbit, t: &qbit) { H(loop { ctrl(c, if b { break q; } else { d }).apply(X)(t); }); }"
      , "fn f(b: bool, c: &qbit, q: &qbit, t: &qbit) { H(loop { ctrl(c).apply(if b { break q; } else { X })(t); }); }" ]
      `shouldBe`
      [ Right ["c", "q", "t"]
      , Right ["c", "d", "q", "t"]
      , Right ["c", "q", "t"] ]

  test "each control and target is reborrowed once" $
    map (\program => bimap show numberOfReborrows (signaturesAndBodiesTables program))
      [ "fn f(c: &qbit, d: &qbit, q: &qbit) { ctrl(c, d).apply(X)(q); }"
      , "fn g(q: &qbit) {} fn f(c: &qbit, d: &qbit, q: &qbit) { ctrl(c, d).apply(g)(q); }"
      , "fn g() {} fn f(c: &qbit, d: &qbit) { ctrl(c, d).apply(g)(); }" ]
      `shouldBe`
      [ Right 3
      , Right 3
      , Right 2 ]

  -- The limit is reported before the controls and the callable are checked.
  test "a controlled callable that is not called at once is an implementation limit" $
    map signaturesAndBodiesOutcome
      [ "fn f(q0: &qbit, q1: &qbit) { let g = ctrl(q0).apply(X); g(q1); }"
      , "fn f(c: &qbit) { ctrl(c).apply(X); }"
      , "fn g(h: unitary fn(q: &qbit)) {} fn f(c: &qbit) { g(ctrl(c).apply(H)); }"
      , "fn f(c: &qbit) -> unitary fn(q: &qbit) { ctrl(c).apply(H) }"
      , "fn f(c: &qbit, q: &qbit) { { ctrl(c).apply(H) }(q); }"
      , "fn f(c: &qbit, d: &qbit, q: &qbit) { ctrl(c).apply(ctrl(d).apply(X))(q); }"
      , "fn f(b: bool) { let g = ctrl(b + b).apply(5); }" ]
      `shouldBe`
      [ rejectedWith (UnsupportedFeature "stored controlled callable" (spanAt 1 38))
      , rejectedWith (UnsupportedFeature "stored controlled callable" (spanAt 1 18))
      , rejectedWith (UnsupportedFeature "stored controlled callable" (spanAt 1 53))
      , rejectedWith (UnsupportedFeature "stored controlled callable" (spanAt 1 42))
      , rejectedWith (UnsupportedFeature "stored controlled callable" (spanAt 1 30))
      , rejectedWith (UnsupportedFeature "stored controlled callable" (spanAt 1 52))
      , rejectedWith (UnsupportedFeature "stored controlled callable" (spanAt 1 25)) ]

  test "a controlled callable in parentheses is called at once" $
    signaturesAndBodiesOutcome "fn f(c: &qbit, q: &qbit) { (ctrl(c).apply(H))(q); }" `shouldBe` accepted

-- A gate held by a value: it keeps both of its forms until a function type is expected or
-- joined, and has only the form of that function from then on.
gateAliasTests : List TestResult
gateAliasTests = Test.do
  test "a gate alias keeps both forms" $
    signaturesAndBodiesOutcome "fn f(q: qbit) -> qbit { let g = H; g(&q); g(q) }" `shouldBe` accepted

  test "a mutable gate alias can be reassigned" $
    signaturesAndBodiesOutcome "fn f(q: &qbit) { let mut h = H; h = X; h(q); }" `shouldBe` accepted

  -- The gate types are those of H, of the target h and of X.
  test "a reassigned gate alias is called as a value with the effect of the gate that initialized it" $
    bimap show (\typeTables => (localBindingTypes "h" typeTables, callableTypesOfExpressions typeTables, describeCallResolutions typeTables))
      (signaturesAndBodiesTables "fn f(q: &qbit) { let mut h = H; h = X; h(q); }")
      `shouldBe` Right
        ( [gateType 0 1 EffectUnitary]
        , [gateType 0 1 EffectUnitary, gateType 0 1 EffectUnitary, gateType 0 1 EffectUncompsafe, fnType EffectUnitary [qbitRef] unit]
        , ["function value, arguments [\"threaded\"]"] )

  test "a gate keeps both forms wherever a value can hold it" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: qbit) -> qbit { let h; h = H; h(&q); h(q) }"
      , "fn f(q: qbit) -> qbit { let t = (H, 1); t.0(&q); t.0(q) }"
      , "fn f(q: qbit) -> qbit { let (h, n) = (H, 1); h(&q); h(q) }"
      , "fn f(q: qbit) -> qbit { let hs = [H, X]; hs[0](&q); hs[0](q) }"
      , "fn f(q: qbit) -> qbit { let r = &H; r(&q); r(q) }"
      , "fn f(q: qbit) -> qbit { let mut h = H; let r = &mut h; *r = X; r(&q); r(q) }"
      , "fn f(q: qbit) -> qbit { let h = loop { break H; }; h(&q); h(q) }"
      , "fn f(b: bool, q: qbit) -> qbit { let h = if b { H } else { X }; h(&q); h(q) }" ]
      `shouldBe` replicate 8 accepted

  test "a gate joined with a function has only the form of that function" $
    map signaturesAndBodiesOutcome
      [ "unitary fn owned(q: qbit) -> qbit { q } fn f(b: bool, q: qbit) -> qbit { let g = if b { H } else { owned }; g(q) }"
      , "unitary fn owned(q: qbit) -> qbit { q } fn f(b: bool, q: &qbit) { let g = if b { H } else { owned }; g(q); }"
      , "unitary fn borrowed(q: &qbit) {} fn f(b: bool, q: &qbit) { let g = if b { H } else { borrowed }; g(q); }"
      , "unitary fn borrowed(q: &qbit) {} fn f(b: bool, q: qbit) { let g = if b { H } else { borrowed }; g(q); }" ]
      `shouldBe`
      [ accepted, rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 104))
      , accepted, rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 99)) ]

  test "a gate held as a function type has only the form of that type" $
    map signaturesAndBodiesOutcome
      [ "fn f(q: &qbit) { let g: unitary fn(q: qbit) -> qbit = H; g(q); }"
      , "fn f(q: qbit) { let g: unitary fn(q: &qbit) = H; g(q); }"
      , "fn f(a: angle32, q: &qbit) { let g: unitary fn(t: param, q: &qbit) = RX; g(a, q); }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch linearQbit qbitRef (spanAt 1 60))
      , rejectedWith (TypeMismatch qbitRef linearQbit (spanAt 1 52))
      , rejectedWith (TypeMismatch param angle32 (spanAt 1 76)) ]

-- The type of a gate used as a value. A gate keeps it until a function is expected or
-- joined, whose form it then takes.
gateKeepsItsTypeAndIsNotCoerced : TypeTables -> Bool
gateKeepsItsTypeAndIsNotCoerced typeTables =
  let recordedTypes = values typeTables.expressionTypes
  in elem (gateType 0 1 EffectUnitary) recordedTypes
       && not (elem (fnType EffectUnitary [qbitRef] unit) recordedTypes)
       && null (values typeTables.coercions)

gateTypeTests : List TestResult
gateTypeTests = Test.do
  test "a local, a tuple, an array and a reference keep the type of a gate" $
    map (\program => bimap show (localBindingTypes "g") (signaturesAndBodiesTables program))
      [ "fn f() { let g = CU1; }"
      , "fn f() { let g; g = X; }"
      , "fn f() { let g = (H, 1); }"
      , "fn f() { let g = [H; 2]; }"
      , "fn f() { let g = &H; }" ]
      `shouldBe`
      [ Right [gateType 1 2 EffectUnitary], Right [gateType 0 1 EffectUncompsafe], Right [tuple [gateType 0 1 EffectUnitary, i32]], Right [array (gateType 0 1 EffectUnitary) 2]
      , Right [ref (gateType 0 1 EffectUnitary)] ]

  test "a gate holds no owned qubit" $
    signaturesAndBodiesOutcome "fn f() { let linear g = H; }"
      `shouldBe` rejectedWith (InvalidQuantumQualifier "linear" (gateType 0 1 EffectUnitary) (spanAt 1 14))

  test "a gate fits a function type that takes the gate's qubits owned, and one that takes them borrowed" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let g: unitary fn(q: qbit) -> qbit = H; }"
      , "fn f() { let g: unitary fn(q: &qbit) = H; }"
      , "fn f() { let g: unitary fn(a: qbit, b: qbit) -> (qbit, qbit) = CX; }"
      , "fn f() { let g: unitary fn(a: &qbit, b: &qbit) = CX; }"
      , "fn f() { let g: unitary fn(theta: angle64) = GPHASE; }" ]
      `shouldBe` replicate 5 accepted

  test "a gate takes each angle as the angle32, angle64 or param that the function type states" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let g: unitary fn(a: angle32, b: param, c: angle64, q: qbit) -> qbit = U; }"
      , "fn f() { let g: unitary fn(a: param, q: &qbit) = RX; }"
      , "fn f() { let g: unitary fn(a: f64, q: qbit) -> qbit = RX; }" ]
      `shouldBe`
      [ accepted, accepted, rejectedWith (TypeMismatch (fnType EffectUnitary [f64, linearQbit] linearQbit) (gateType 1 1 EffectUnitary) (spanAt 1 55)) ]

  test "a gate does not fit a function type that takes one qubit owned and another one borrowed" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let g: unitary fn(a: &qbit, b: qbit) -> qbit = CX; }"
      , "fn f() { let g: unitary fn(a: qbit, b: &qbit) -> qbit = CX; }"
      , "fn f() { let g: unitary fn(a: &qbit, b: qbit) = CX; }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (fnType EffectUnitary [qbitRef, linearQbit] linearQbit) (gateType 0 2 EffectUncompsafe) (spanAt 1 57))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [linearQbit, qbitRef] linearQbit) (gateType 0 2 EffectUncompsafe) (spanAt 1 57))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [qbitRef, linearQbit] unit) (gateType 0 2 EffectUncompsafe) (spanAt 1 49)) ]

  test "a gate does not fit a function type that takes other numbers of angles or qubits" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let g: unitary fn(q: qbit) -> qbit = CH; }"
      , "fn f() { let g: unitary fn(q: qbit) -> qbit = RX; }"
      , "fn f() { let g: unitary fn(a: param, q: &qbit) = H; }"
      , "fn f() { let g: unitary fn(a: param, q: &qbit) = U2; }"
      , "fn f() { let g: unitary fn(a: param, q: &qbit) = CU1; }"
      , "fn f() { let g: unitary fn(a: &qbit, b: &qbit) = H; }"
      , "fn f() { let g: unitary fn() = H; }"
      , "fn f() { let g: unitary fn() = GPHASE; }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (fnType EffectUnitary [linearQbit] linearQbit) (gateType 0 2 EffectUnitary) (spanAt 1 47))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [linearQbit] linearQbit) (gateType 1 1 EffectUnitary) (spanAt 1 47))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [param, qbitRef] unit) (gateType 0 1 EffectUnitary) (spanAt 1 50))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [param, qbitRef] unit) (gateType 2 1 EffectUnitary) (spanAt 1 50))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [param, qbitRef] unit) (gateType 1 2 EffectUnitary) (spanAt 1 50))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [qbitRef, qbitRef] unit) (gateType 0 1 EffectUnitary) (spanAt 1 50))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [] unit) (gateType 0 1 EffectUnitary) (spanAt 1 32))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [] unit) (gateType 1 0 EffectUnitary) (spanAt 1 32)) ]

  test "a gate gives back each qubit it owns and nothing for a borrowed one" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let g: unitary fn(q: qbit) = H; }"
      , "fn f() { let g: unitary fn(q: &qbit) -> qbit = H; }"
      , "fn f() { let g: unitary fn(a: qbit, b: qbit) -> qbit = CH; }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (fnType EffectUnitary [linearQbit] unit) (gateType 0 1 EffectUnitary) (spanAt 1 39))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [qbitRef] linearQbit) (gateType 0 1 EffectUnitary) (spanAt 1 48))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [linearQbit, linearQbit] linearQbit) (gateType 0 2 EffectUnitary) (spanAt 1 56)) ]

  test "a gate fits a function type only when its effect is at most the expected one" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let g: fn(q: qbit) -> qbit = H; }"
      , "fn f() { let g: uncompsafe fn(q: qbit) -> qbit = X; }"
      , "fn f() { let g: uncompsafe fn(q: qbit) -> qbit = H; }"
      , "fn f() { let g: classical fn(q: &qbit) = X; }" ]
      `shouldBe`
      [ accepted, accepted, rejectedWith (TypeMismatch (fnType EffectUncompsafe [linearQbit] linearQbit) (gateType 0 1 EffectUnitary) (spanAt 1 50))
      , rejectedWith (TypeMismatch (fnType EffectClassical [qbitRef] unit) (gateType 0 1 EffectUncompsafe) (spanAt 1 42)) ]

  test "a gate can be neither compared nor cast" $
    map signaturesAndBodiesOutcome
      [ "fn f() -> bool { H == H }"
      , "fn f() -> i32 { H as i32 }" ]
      `shouldBe`
      [ rejectedWith (InvalidBinaryOperands "==" (gateType 0 1 EffectUnitary) (gateType 0 1 EffectUnitary) (spanAt 1 18))
      , rejectedWith (InvalidCast (gateType 0 1 EffectUnitary) i32 (spanAt 1 17)) ]

  test "a gate that is used as a function keeps the type of the gate and records no coercion" $
    bimap show gateKeepsItsTypeAndIsNotCoerced (signaturesAndBodiesTables "fn f() { let g: unitary fn(q: &qbit) = H; }")
      `shouldBe` Right True

  test "a gate fits a gate type only with the same counts and an effect that is at most the expected one" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let mut h = H; h = X; }"
      , "fn f() { let mut h = X; h = H; }"
      , "fn f() { let mut h = H; h = CH; }"
      , "fn f() { let mut h = H; h = RX; }" ]
      `shouldBe`
      [ accepted, rejectedWith (TypeMismatch (gateType 0 1 EffectUncompsafe) (gateType 0 1 EffectUnitary) (spanAt 1 29))
      , rejectedWith (TypeMismatch (gateType 0 1 EffectUnitary) (gateType 0 2 EffectUnitary) (spanAt 1 29))
      , rejectedWith (TypeMismatch (gateType 0 1 EffectUnitary) (gateType 1 1 EffectUnitary) (spanAt 1 29)) ]

  test "a function does not fit a gate type, and an annotated function type takes both" $
    map signaturesAndBodiesOutcome
      [ "unitary fn owned(q: qbit) -> qbit { q } fn f() { let mut h = H; h = owned; }"
      , "unitary fn owned(q: qbit) -> qbit { q } fn f() { let mut h: unitary fn(q: qbit) -> qbit = H; h = owned; h = X; }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (gateType 0 1 EffectUnitary) (fnType EffectUnitary [linearQbit] linearQbit) (spanAt 1 69)), accepted ]

  test "a gate becomes a function where it is written, and not inside an array or behind a reference" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let gs: [unitary fn(q: qbit) -> qbit; 2] = [H, X]; }"
      , "fn f() { let gs = [H, X]; let ks: [unitary fn(q: qbit) -> qbit; 2] = gs; }"
      , "fn f() { let r = &H; let s: &unitary fn(q: qbit) -> qbit = r; }" ]
      `shouldBe`
      [ accepted, rejectedWith (TypeMismatch (array (fnType EffectUnitary [linearQbit] linearQbit) 2) (array (gateType 0 1 EffectUnitary) 2) (spanAt 1 70))
      , rejectedWith (TypeMismatch (ref (fnType EffectUnitary [linearQbit] linearQbit)) (ref (gateType 0 1 EffectUnitary)) (spanAt 1 60)) ]

  test "the gates inside two arrays must have the same counts and the same effect" $
    map signaturesAndBodiesOutcome
      [ "fn f() { let a = [H, X]; let mut b = [Y, Z]; b = a; }"
      , "fn f() { let a = [X, X]; let mut b = [H, H]; b = a; }"
      , "fn f() { let a = [H, H]; let mut b = [CH, CH]; b = a; }"
      , "fn f() { let a = [H, H]; let mut b = [RX, RX]; b = a; }" ]
      `shouldBe`
      [ accepted, rejectedWith (TypeMismatch (array (gateType 0 1 EffectUnitary) 2) (array (gateType 0 1 EffectUncompsafe) 2) (spanAt 1 50))
      , rejectedWith (TypeMismatch (array (gateType 0 2 EffectUnitary) 2) (array (gateType 0 1 EffectUnitary) 2) (spanAt 1 52))
      , rejectedWith (TypeMismatch (array (gateType 1 1 EffectUnitary) 2) (array (gateType 0 1 EffectUnitary) 2) (spanAt 1 52)) ]

  test "joined gates are a gate with the weaker effect" $
    map (\program => bimap show (localBindingTypes "g") (signaturesAndBodiesTables program))
      [ "fn f(c: bool) { let g = if c { H } else { X }; }"
      , "fn f(c: bool) { let g = if c { X } else { H }; }"
      , "fn f(c: bool) { let g = if c { X } else { I }; }"
      , "fn f() { let g = [CX, CZ, SWAP]; }"
      , "fn f(c: bool) { let g = loop { if c { break X; } break H; }; }"
      , "fn f(c: bool) { let g = if c { (X, 1) } else { (H, 2) }; }" ]
      `shouldBe`
      [ Right [gateType 0 1 EffectUnitary], Right [gateType 0 1 EffectUnitary], Right [gateType 0 1 EffectUncompsafe], Right [array (gateType 0 2 EffectUnitary) 3]
      , Right [gateType 0 1 EffectUnitary], Right [tuple [gateType 0 1 EffectUnitary, i32]] ]

  test "gates that take other numbers of angles or qubits do not join" $
    map signaturesAndBodiesOutcome
      [ "fn f(c: bool) { let g = if c { H } else { RX }; }"
      , "fn f() { let g = [H, CH]; }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (gateType 0 1 EffectUnitary) (gateType 1 1 EffectUnitary) (spanAt 1 43))
      , rejectedWith (TypeMismatch (gateType 0 1 EffectUnitary) (gateType 0 2 EffectUnitary) (spanAt 1 22)) ]

  test "a gate and a function join to a function in the form of that function" $
    map (\program => bimap show (localBindingTypes "g") (signaturesAndBodiesTables program))
      [ "unitary fn owned(q: qbit) -> qbit { q } fn f(c: bool) { let g = if c { H } else { owned }; }"
      , "unitary fn owned(q: qbit) -> qbit { q } fn f(c: bool) { let g = if c { owned } else { H }; }"
      , "unitary fn borrowed(q: &qbit) {} fn f(c: bool) { let g = if c { X } else { borrowed }; }"
      , "fn general_borrowed(q: &qbit) {} fn f() { let g = [general_borrowed, H]; }"
      , "unitary fn owned(q: qbit) -> qbit { q } fn f() { let g = [H, owned, X]; }"
      , "unitary fn rotated(a: param, q: &qbit) {} fn f(c: bool) { let g = loop { if c { break RX; } break rotated; }; }" ]
      `shouldBe`
      [ Right [fnType EffectUnitary [linearQbit] linearQbit], Right [fnType EffectUnitary [linearQbit] linearQbit], Right [fnType EffectUnitary [qbitRef] unit]
      , Right [array (fnType EffectGeneral [qbitRef] unit) 2], Right [array (fnType EffectUnitary [linearQbit] linearQbit) 3], Right [fnType EffectUnitary [param, qbitRef] unit] ]

  test "a gate does not join a function with parameters that the gate cannot take" $
    map signaturesAndBodiesOutcome
      [ "unitary fn pair(a: &qbit, b: &qbit) {} fn f(c: bool) { let g = if c { H } else { pair }; }"
      , "unitary fn pair(a: &qbit, b: &qbit) {} fn f() { let g = [pair, H]; }"
      , "unitary fn owned(q: qbit) -> qbit { q } unitary fn borrowed(q: &qbit) {} fn f() { let g = [H, owned, borrowed]; }" ]
      `shouldBe`
      [ rejectedWith (TypeMismatch (gateType 0 1 EffectUnitary) (fnType EffectUnitary [qbitRef, qbitRef] unit) (spanAt 1 82))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [qbitRef, qbitRef] unit) (gateType 0 1 EffectUnitary) (spanAt 1 64))
      , rejectedWith (TypeMismatch (fnType EffectUnitary [linearQbit] linearQbit) (fnType EffectUnitary [qbitRef] unit) (spanAt 1 102)) ]

  test "a gate beside a reference in an array element still joins the one in the next element" $
    map (\program => bimap show (localBindingTypes "g") (signaturesAndBodiesTables program))
      [ "fn f(x: &i32) { let g = [(X, x), (H, x)]; }"
      , "unitary fn owned(q: qbit) -> qbit { q } fn f(x: &i32) { let g = [(H, x), (owned, x)]; }" ]
      `shouldBe`
      [ Right [array (tuple [gateType 0 1 EffectUnitary, ref i32]) 2], Right [array (tuple [fnType EffectUnitary [linearQbit] linearQbit, ref i32]) 2] ]

-- Each call of a gate held by a value chooses the type of each of its angle parameters
-- anew, independently of the other parameters.
aliasedAngleTests : List TestResult
aliasedAngleTests = Test.do
  test "a rotation alias independently accepts angle32 and angle64 calls" $
    signaturesAndBodiesOutcome "fn f(q: &qbit, a: angle32, b: angle64) { let rotate = RX; rotate(a, q); rotate(b, q); }"
      `shouldBe` accepted

  test "each angle of U3 can have a different representation" $
    signaturesAndBodiesOutcome "fn f(q: &qbit, a: angle32, p: param) { U3(a, 0.5, p, q); }"
      `shouldBe` accepted

  test "a U3 alias can change each angle representation at its next call" $
    signaturesAndBodiesOutcome "fn f(q: &qbit, a: angle32, p: param) { let rotate = U3; rotate(a, 0.5, p, q); rotate(p, a, 0.5, q); }"
      `shouldBe` accepted

export
runQuantumOperationTests : IO Bool
runQuantumOperationTests =
  runTests $ concat
    [ qubitAllocationTests
    , gateTests
    , builtinTests
    , controlTests
    , gateAliasTests
    , gateTypeTests
    , aliasedAngleTests
    ]
