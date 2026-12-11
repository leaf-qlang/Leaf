module ScopeAndNameResolution.ResolveTest

import Compiler.Frontend.ScopeAndNameResolver.Data
import Compiler.Frontend.ASTData
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.Operator
import ScopeAndNameResolution.Helper
import ScopeAndNameResolution.LabelledSource
import ScopeAndNameResolution.ResolveTestHelper

import TestFramework

%default total

-- Each test is a Leaf program with labels on the names it is about: `x@old`
-- labels the name `x`. Names with the same label must resolve to the same
-- symbol, and names with different labels to different symbols; `@none`
-- marks a name that must not resolve and `@prelude` one that resolves to a
-- prelude function registered under that name. Every program that resolves
-- is also checked against the consistency rules C1-C6 in ResolveTestHelper.

--------------------------------------------------------------------------------
-- Labels
--------------------------------------------------------------------------------

labelledSourceTests : List TestResult
labelledSourceTests = Test.do
  test "labels are removed, and each records its name and the name's columns in the program without labels" $
    map (\labelledSource => (labelledSource.plainSource, labelledSource.sourceLabels))
        (parseLabelledSource "fn f(x@param: i32) { x@use; }")
      `shouldBe` Right ("fn f(x: i32) { x; }", [MkSourceLabel "param" "x" 1 6 7, MkSourceLabel "use" "x" 1 16 17])

  test "a label on a path covers the whole path, and labels on later lines record their line" $
    map (.sourceLabels) (parseLabelledSource "fn f(c: my_module::Config@path) {}\nfn g(n@n: i32) { n@n; }")
      `shouldBe` Right [MkSourceLabel "path" "my_module::Config" 1 9 26, MkSourceLabel "n" "n" 2 6 7, MkSourceLabel "n" "n" 2 16 17]

  test "positions in messages count the labels written before them on the same line" $
    map (\labelledSource => writtenPositionText labelledSource (MkSourcePos 1 16)) (parseLabelledSource "fn f(x@param: i32) { x@use; }")
      `shouldBe` Right "1:22"

  -- In both fixtures a label comes before the reported column on the same
  -- line; it must not shift the position in the other file.
  test "an error in another file keeps its position and does not match a label at the same coordinates" $
    map (\labelledSource => labelResolutionError labelledSource
          (UnresolvedName "missing" (MkSourceSpan "other.rs" (MkSourcePos 1 10) (MkSourcePos 1 17))))
        (parseLabelledSource "fn f@function() { missing@use; }")
      `shouldBe` Right (UnresolvedNameAt "missing at other.rs:1:10")

  test "an earlier declaration in another file is described with that file's name" $
    map (\labelledSource => labelResolutionError labelledSource
          (DuplicateDeclaration "f" [MkSymbolId 1]
            (MkSourceSpan resolutionFixtureFileName (MkSourcePos 2 4) (MkSourcePos 2 5))
            (MkSourceSpan "other.rs" (MkSourcePos 1 10) (MkSourcePos 1 11))))
        (parseLabelledSource "fn f@earlier() {}\nfn f@duplicate() {}")
      `shouldBe` Right (DuplicateDeclarationAt "duplicate" "f at other.rs:1:10")

  testEach "a malformed label is rejected" (\labelledProgram => either id (const "accepted") (parseLabelledSource labelledProgram))
    [ ("fn f() { @x; }",      "line 1: label @x does not follow a name")
    , ("fn f(x@: i32) {}",    "line 1: `@` must be followed by a label name")
    , ("fn f(x@1st: i32) {}", "line 1: label @1st must start with a letter")
    ]

  -- Labels are read only in code. Each program has an `@` in a string, byte
  -- string, basis string, character literal, line comment or nested block
  -- comment, then labelled names: the `@` stays, and the labels after it are
  -- read. The escapes decide where a literal ends: `\"` and `\'` do not end
  -- it, `\\` is a whole escape, and a basis string takes no escapes, so its
  -- `\` is plain text. `abs` is a name, so `abs"` starts an ordinary string.
  testEach "an @ in a comment, string or character literal is not a label"
    (\labelledProgram => map (\labelledSource => (labelledSource.plainSource, map (.labelName) labelledSource.sourceLabels))
                             (parseLabelledSource labelledProgram))
    [ ("fn f(x@x: i32) { \"a@none\"; x@x; }",            Right ("fn f(x: i32) { \"a@none\"; x; }", ["x", "x"]))
    , ("fn f(x@x: i32) { \"say \\\"a@none\\\"\"; x@x; }", Right ("fn f(x: i32) { \"say \\\"a@none\\\"\"; x; }", ["x", "x"]))
    , ("fn f(x@x: i32) { \"a\\\\\"; x@x; }",             Right ("fn f(x: i32) { \"a\\\\\"; x; }", ["x", "x"]))
    , ("fn f(x@x: i32) { b\"a@none\"; x@x; }",           Right ("fn f(x: i32) { b\"a@none\"; x; }", ["x", "x"]))
    , ("fn f(x@x: i32) { bs\"0\\\"; x@x; }",             Right ("fn f(x: i32) { bs\"0\\\"; x; }", ["x", "x"]))
    , ("fn f(x@x: i32) { abs\"\\\"a@none\"; x@x; }",     Right ("fn f(x: i32) { abs\"\\\"a@none\"; x; }", ["x", "x"]))
    , ("fn f(x@x: i32) { '@'; x@x; }",                   Right ("fn f(x: i32) { '@'; x; }", ["x", "x"]))
    , ("fn f(x@x: i32) { '\\''; x@x; }",                 Right ("fn f(x: i32) { '\\''; x; }", ["x", "x"]))
    , ("fn f(x@x: i32) { // user@example\n    x@x;\n}",  Right ("fn f(x: i32) { // user@example\n    x;\n}", ["x", "x"]))
    , ("/* a@none /* b@none */\n   c@none */ fn f(x@x: i32) { x@x; }",
                                                         Right ("/* a@none /* b@none */\n   c@none */ fn f(x: i32) { x; }", ["x", "x"]))
    ]

--------------------------------------------------------------------------------
-- Which declaration each name resolves to
--------------------------------------------------------------------------------

-- Each labelled name in the expression should resolve to the constant,
-- function or parameter with the same label.
expressionInFunctionBody : String -> String
expressionInFunctionBody expressionText =
  "const N@N: i32 = 2; fn g@g(x: i32, n: i32) {} " ++
  "fn f(a@a: [i32; 2], i@i: i32, x@x: i32, n@n: i32, pair@pair: (i32, i32)) { " ++ expressionText ++ "; }"

nameResolutionTests : List TestResult
nameResolutionTests = Test.do
  -- Locals and shadowing

  test "a shadowing local's initializer uses the local it shadows" $
    resolutionProblems "fn f() { let x@first = 1; let x@second = x@first + 1; x@second; }"
      `shouldBe` []

  test "a destructuring initializer reads the parameters before the new locals shadow them" $
    resolutionProblems "fn f(x@oldX: i32, y@oldY: i32) { let (x@newX, y@newY) = (y@oldY, x@oldX); x@newX; y@newY; }"
      `shouldBe` []

  -- A function, unlike a constant, is not a pattern, so a local may shadow it.
  test "an array length in a local's annotation calls the function that the local shadows" $
    resolutionProblems "const fn n@function() -> i32 { 2 } fn f() { let n@local: [i32; n@function()] = [0, 0]; n@local; }"
      `shouldBe` []

  test "a block's final expression uses the block's local, and the outer local is visible again after the block" $
    resolutionProblems "fn f() { let x@outer = 1; let y = { let x@inner = 2; x@inner }; x@outer; }"
      `shouldBe` []

  test "parameters and locals may shadow module functions" $
    resolutionProblems "fn g@function() {} fn f(g@parameter: i32) { let g@local = g@parameter; g@local; }"
      `shouldBe` []

  test "a parameter shadows its own function's name" $
    resolutionProblems "fn f@function(f@parameter: i32) { f@parameter; }"
      `shouldBe` []

  test "leaving a for loop nested in a block makes the outer local visible again" $
    resolutionProblems "fn f() { let i@outer = 0; { for i@loop in [1] { i@loop; } } i@outer; }"
      `shouldBe` []

  -- Only constants are protected: mutable binders may shadow functions.
  test "mutable locals may shadow module and prelude functions" $
    resolutionProblems "fn g@function() {} fn f() { let mut g@local = 1; let mut sin@localSin = 2; g@local; sin@localSin; }"
      `shouldBe` []

  -- Functions, parameters and signatures

  test "calls may name a later function, the calling function itself, and each other" $
    resolutionProblems "fn first@first() { second@second(); first@first(); } fn second@second() { first@first(); }"
      `shouldBe` []

  test "parameter and return types may call module functions in array lengths" $
    resolutionProblems "const fn n@n() -> i32 { 2 } fn f(m: i32, values: [i32; n@n()]) -> [i32; n@n()] { values }"
      `shouldBe` []

  test "a local in a parameter type's array length shadows a later parameter" $
    resolutionProblems "fn f(values: [i32; { let n@local = 2; n@local }], n@parameter: i32) { n@parameter; }"
      `shouldBe` []

  test "a parameter named like a constant is a constant pattern, so the signature and the body see the constant" $
    resolutionProblems "const N@const: i32 = 2; fn f(values: [i32; N@const], N@const: i32) -> [i32; N@const] { N@const; }"
      `shouldBe` []

  test "signature array lengths may use module constants alongside parameters" $
    resolutionProblems "const N@const: i32 = 2; fn f(n@parameter: i32, a: [i32; N@const]) -> [i32; N@const] {}"
      `shouldBe` []

  -- The parameter names inside a function type declare nothing, so the body
  -- sees only the function's own parameters.
  test "a parameter of function type is called by its name, which shadows a module function" $
    resolutionProblems """
      fn oracle@function(q: qbit) -> qbit { q }
      general fn f(
          qs@qs: [qbit; 4],
          oracle@parameter: unitary fn(qs: [qbit; 4], target: qbit) -> ([qbit; 4], qbit)
      ) -> [qbit; 4] {
          let scratch ancilla@ancilla = qalloc();
          let (qs@newQs, ancilla@newAncilla) = oracle@parameter(qs@qs, ancilla@ancilla);
          qs@newQs
      }
      """ `shouldBe` []

  test "function-type parameter names do not shadow module constants in signature array lengths" $
    resolutionProblems """
      const N@constant: usize = 2;
      fn f(g: fn(N@none: usize, a@none: [i32; N@constant]) -> [i32; N@constant]) {}
      """ `shouldBe` []

  test "attributes and effect qualifiers leave a function's name and parameters resolvable" $
    resolutionProblems """
      #[qasm_gate]
      unitary fn rotate@rotate(theta@theta: angle32, q@q: &qbit) {
          RZ@prelude(theta@theta, q@q);
      }
      #[qasm_def("measure_once")]
      general fn measure@measure(q@measured: qbit) -> bit { measr(q@measured) }
      fn f(theta@angle: angle32, q@fq: qbit) -> bit {
          rotate@rotate(theta@angle, &q@fq);
          measure@measure(q@fq)
      }
      """ `shouldBe` []

  test "a recursive function passes a re-slice of its slice parameter to itself" $
    resolutionProblems """
      unitary fn layer@layer(qs@qs: &[qbit]) {
          if len(qs@qs) == 0 { return; }
          H@prelude(&qs@qs[0]);
          layer@layer(&qs@qs[1..]);
      }
      """ `shouldBe` []

  -- Let qualifiers and auto-uncomputation

  -- As with `=`, a binder introduced with `:=` is visible only after its initializer.
  test "an auto-uncomputed binding's initializer reads the binding it shadows" $
    resolutionProblems "fn g@g(q: qbit) -> qbit { q } fn f(q@old: qbit) { let q@new: qbit := g@g(q@old); q@new; }"
      `shouldBe` []

  test "scratch, linear and affine qualifiers declare their binders as plain locals" $
    resolutionProblems """
      fn f(q@q: qbit, r@r: qbit) {
          let scratch s@s = qalloc();
          let linear scratch t@t: qbit = qalloc();
          let scratch u@u: affine qbit = qalloc();
          let affine (q@weakQ, r@weakR) = weaken(q@q, r@r);
          s@s; t@t; u@u; q@weakQ; r@weakR;
      }
      """ `shouldBe` []

  -- Loops and branches

  test "a for loop's iterable and the code after the loop use the outer local, and the body uses the loop's binder" $
    resolutionProblems "fn f() { let x@outer = [1]; for x@loop in x@outer { x@loop; } x@outer; }"
      `shouldBe` []

  test "a break value is resolved inside the loop body" $
    resolutionProblems "fn f(x@parameter: i32) { loop { break x@parameter; } }"
      `shouldBe` []

  test "a while condition, its body and the code after the loop use the same outer local" $
    resolutionProblems "fn f() { let mut count@count = 0; while count@count <= 5 { count@count += 1; } count@count; }"
      `shouldBe` []

  test "for loops may iterate over a range up to len() and over a range reversed with rev()" $
    resolutionProblems "fn f(xs@xs: [i32; 3]) { for i@i in 0..len(xs@xs) { xs@xs[i@i]; } for i@reversed in rev(1..6) { i@reversed; } }"
      `shouldBe` []

  -- Quantum blocks and callables

  test "controlled and adjoint callables resolve their controls and function names" $
    resolutionProblems "unitary fn g@g(q: &qbit) {} unitary fn f(q@q: &qbit) { ctrl(q@q).apply(g@g); adjoint(g@g); }"
      `shouldBe` []

  test "a controlled callable resolves every control and the callable" $
    resolutionProblems "unitary fn g@g(target: &qbit) {} unitary fn f(q@q: &qbit, r@r: &qbit) { ctrl(q@q, r@r).apply(g@g); }"
      `shouldBe` []

  -- The new locals take the qubits back only after the controlled call has read the parameters.
  test "a controlled prelude gate applied on a basis reads its controls and target before the new locals shadow them" $
    resolutionProblems """
      fn f(q@q: qbit, r@r: qbit, t@t: qbit) {
          let (q@newQ, r@newR, t@newT) = ctrl(q@q, r@r).on(bs"10").apply(H@prelude)(t@t);
          ctrl(&q@newQ, &r@newR).on(bs"++") {
              H@prelude(&t@newT);
          }
      }
      """ `shouldBe` []

  test "an adjoint callable may be applied directly or through a local that shadows the adjointed function" $
    resolutionProblems """
      unitary fn g@g(q: &qbit) {}
      fn f(q@q: qbit) {
          adjoint(g@g)(&q@q);
          let g@adjointOfG = adjoint(g@g);
          g@adjointOfG(&q@q);
          adjoint(H@prelude)(&q@q);
      }
      """ `shouldBe` []

  -- Built-in functions are not names, but their arguments are resolved.
  test "built-in qubit operations resolve their arguments" $
    resolutionProblems """
      fn f(q@q: qbit, qs@qs: [qbit; 2]) {
          reset(&q@q);
          barrier();
          barrier(&q@q, &qs@qs);
          uncompute(&qs@qs);
          let b@b = measr(&q@q);
          let q@weakened = weaken(q@q);
          discard(q@weakened, qs@qs);
          b@b;
      }
      """ `shouldBe` []

  -- Expression forms

  testEach "every name in this expression resolves" (resolutionProblems . expressionInFunctionBody)
    [ ("g@g(x@x, n@n)",     [])
    , ("(x@x, n@n)",        [])
    , ("[x@x, n@n]",        [])
    , ("[x@x; N@N]",        [])
    , ("a@a[i@i]",          [])
    , ("i@i..n@n",          [])
    , ("i@i..",             [])
    , ("..n@n",             [])
    , ("-x@x",              [])
    , ("x@x + n@n",         [])
    , ("a@a as [i32; N@N]", [])
    , ("pair@pair.0",       [])
    , ("return x@x",        [])
    , ("&x@x",              [])
    , ("&mut n@n",          [])
    , ("!x@x",              [])
    , ("i@i..=n@n",         [])
    , ("..=n@n",            [])
    , ("&a@a[i@i..n@n]",    [])
    , ("len(a@a)",          [])
    , ("rev(i@i..n@n)",     [])
    ]

  testEach "method and field names are not resolved, but their receiver and arguments are" (resolutionProblems . expressionInFunctionBody)
    [ ("x@x.missing@none(n@n)",  [])
    , ("pair@pair.missing@none", [])
    ]

  -- Assignments

  test "an indexed assignment reads the base, the index and the value" $
    resolutionProblems "fn f(mut a@a: [i32; 2], i@i: i32, x@x: i32) { a@a[i@i] = x@x; }"
      `shouldBe` []

  test "a tuple-index assignment reads the base and the value" $
    resolutionProblems "fn f(mut pair@pair: (i32, i32), x@x: i32) { pair@pair.0 = x@x; }"
      `shouldBe` []

  -- Member lookup is left to type checking.
  test "a field assignment reads the base and the value, and does not resolve the field name" $
    resolutionProblems "fn f(mut pair@pair: (i32, i32), x@x: i32) { pair@pair.field@none = x@x; }"
      `shouldBe` []

  -- As in Rust (E0070), assigning to a constant or function is a type error,
  -- not a resolution error: the target resolves to that item.
  test "assignment targets may resolve to constants and functions" $
    resolutionProblems "const N@N: i32 = 1; fn g@g() {} fn f() { N@N = 2; g@g = 3; }"
      `shouldBe` []

  -- A compound assignment keeps its operator, so each written name, including
  -- the names inside the target, is resolved exactly once.
  test "an indexed compound assignment resolves each name of its target once" $
    resolutionProblems "fn f(mut a@a: [i32; 2], i@i: i32, x@x: i32) { a@a[i@i] += x@x; }"
      `shouldBe` []

  test "a tuple-index compound assignment resolves its base once" $
    resolutionProblems "fn f(mut pair@pair: (i32, i32), x@x: i32) { pair@pair.0 += x@x; }"
      `shouldBe` []

  test "a field compound assignment resolves its base once and leaves the field name unresolved" $
    resolutionProblems "fn f(mut value@value: i32, x@x: i32) { value@value.field@none += x@x; }"
      `shouldBe` []

  test "a block in a compound assignment's index reads an outer parameter from one block scope" $
    resolutionProblems "fn f(mut a@a: [i32; 2], i@i: i32) { a@a[{ i@i }] += 1; }"
      `shouldBe` []

  test "a block in a compound assignment's index declares its local once" $
    resolutionProblems "fn f(mut a@a: [i32; 2]) { a@a[{ let i@local = 0; i@local }] += 1; }"
      `shouldBe` []

  test "a conditional index of a compound assignment keeps its branch scopes apart" $
    resolutionProblems "fn f(mut a@a: [i32; 2], choose@choose: bool) { a@a[if choose@choose { let i@first = 0; i@first } else { let i@second = 1; i@second }] += 1; }"
      `shouldBe` []

  -- Constant patterns: an immutable bare name that names a visible constant
  -- matches the constant instead of declaring a local.

  test "a tuple pattern may contain a local binder and repeated constant patterns" $
    resolutionProblems "const U@const: () = (); fn f() { let (x@local, U@const, U@const) = (1, (), ()); x@local; }"
      `shouldBe` []

  test "an array pattern may repeat a constant pattern" $
    resolutionProblems "const U@const: () = (); fn f() { let [U@const, U@const] = [(), ()]; }"
      `shouldBe` []

  test "a constant pattern in a nested block still matches the constant" $
    resolutionProblems "const U@const: () = (); fn f() { { let U@const = (); } }"
      `shouldBe` []

  test "repeated parameters named like a constant are constant patterns" $
    resolutionProblems "const U@const: () = (); fn f(U@const: (), U@const: ()) { U@const; }"
      `shouldBe` []

  test "a for binder named like a constant is a constant pattern" $
    resolutionProblems "const U@const: () = (); fn f() { for U@const in [()] { U@const; } }"
      `shouldBe` []

  test "a constant declared later in the module is still a constant pattern" $
    resolutionProblems "fn f() { let U@const = (); } const U@const: () = ();"
      `shouldBe` []

  test "a constant named like a prelude function is a constant pattern" $
    resolutionProblems "const sin@const: () = (); fn f() { let sin@const = (); }"
      `shouldBe` []

  -- Resolving a constant pattern does not decide whether it is irrefutable.
  test "an integer constant pattern leaves refutability to a later phase" $
    resolutionProblems "const N@const: i32 = 1; fn f() { let N@const = 2; }"
      `shouldBe` []

  test "an immutable parameter named like a later constant is a constant pattern" $
    resolutionProblems "fn f(U@const: ()) { U@const; } const U@const: () = ();"
      `shouldBe` []

  -- Constant contexts are array lengths, repeat counts and qalloc counts. They
  -- cannot use locals or parameters declared outside them (see the errors
  -- below), but they may use everything else.

  test "nested constant contexts use their own locals, and the parameter is usable again after them" $
    resolutionProblems "fn f(x@parameter: i32) { [0; { let n@outer = 2; [0; { let m@inner = 1; m@inner }]; n@outer }]; x@parameter; }"
      `shouldBe` []

  test "constant contexts may use locals they declare themselves" $
    resolutionProblems "fn f() { let a: [i32; { let k@k = 2; k@k }] = [0; { let m@m = 2; m@m }]; }"
      `shouldBe` []

  test "constant contexts may use constants, constant functions and prelude functions" $
    resolutionProblems "const N@N: i32 = 2; const fn g@g() -> i32 { 2 } fn f() { [0; N@N]; [0; g@g()]; [0; abs@prelude(2)]; }"
      `shouldBe` []

  test "a repeated element and the code after it may use a parameter" $
    resolutionProblems "fn f(x@parameter: i32) { [x@parameter; 2]; let a: [i32; 2] = [x@parameter, x@parameter]; x@parameter; }"
      `shouldBe` []

  test "a constant's type and initializer may use another constant as array length" $
    resolutionProblems "const N@N: i32 = 2; const A: [i32; N@N] = [0; N@N];"
      `shouldBe` []

  test "a constant's initializer block may use its own locals" $
    resolutionProblems "const C: i32 = { let x@local = 1; x@local };"
      `shouldBe` []

  test "a local inside a repeat count may shadow an outer parameter" $
    resolutionProblems "fn f(n@parameter: i32) { [0; { let n@local = 1; n@local }]; }"
      `shouldBe` []

  test "a qalloc count may use a module constant" $
    resolutionProblems "const N@N: usize = 2; fn f() { let qs = qalloc(N@N); }"
      `shouldBe` []

  test "a qalloc count may use a local it declares itself" $
    resolutionProblems "fn f() { let qs = qalloc({ let k@k = 2; k@k }); }"
      `shouldBe` []

  test "a local inside a qalloc count may shadow an outer parameter" $
    resolutionProblems "fn f(n@parameter: usize) { let qs = qalloc({ let n@local = 2; n@local }); }"
      `shouldBe` []

  test "a parameter is usable again after a qalloc count" $
    resolutionProblems "fn g@g(qs: [qbit; 2], n: usize) {} fn f(n@parameter: usize) { g@g(qalloc(2), n@parameter); n@parameter; }"
      `shouldBe` []

--------------------------------------------------------------------------------
-- Scope structure
--------------------------------------------------------------------------------
-- A scope tree shows each scope, the symbols it declares and the references
-- made from it: `read`, `assign` (an assignment target) or `match` (a
-- constant pattern). See scopeTreeLines in ResolveTestHelper.

-- A block construct declares `inner`, and the parameter is read after it.
blockConstructProgram : String -> String
blockConstructProgram blockConstruct =
  "fn f(q@q: qbit) { " ++ blockConstruct ++ " { let inner@inner = 1; inner@inner; } q@q; }"

scopeStructureTests : List TestResult
scopeStructureTests = Test.do
  testMultilineText "a mutable local is declared, read, assigned and read again" $
    scopeTreeOf "fn f() { let mut x@x = 1; let y@y = x@x; x@x = y@y; x@x; }" `shouldBe` """
      [module]
        function f
        [function f]
          [block]
            local mut x@x
            local y@y
            read x@x
            assign x@x
            read y@y
            read x@x
      """

  testMultilineText "a local declared without an initializer is assigned and then read" $
    scopeTreeOf "fn f() { let mut x@x: i32; x@x = 1; x@x; }" `shouldBe` """
      [module]
        function f
        [function f]
          [block]
            local mut x@x
            assign x@x
            read x@x
      """

  testMultilineText "each function has its own parameter scope, which records the parameters' mutability" $
    scopeTreeOf "fn f(mut x@fx: i32, y@fy: i32) { let z = x@fx; y@fy; } fn g(x@gx: i32) { x@gx; }" `shouldBe` """
      [module]
        function f
        function g
        [function f]
          parameter mut x@fx
          parameter y@fy
          [block]
            local z
            read x@fx
            read y@fy
        [function g]
          parameter x@gx
          [block]
            read x@gx
      """

  testMultilineText "destructuring declares each binder with its own mutability, and wildcards declare nothing" $
    scopeTreeOf "fn f() { let (mut a@a, (_, b@b)) = (1, (2, 3)); let [mut c@c, _, d@d] = [4, 5, 6]; a@a; b@b; c@c; d@d; }" `shouldBe` """
      [module]
        function f
        [function f]
          [block]
            local mut a@a
            local b@b
            local mut c@c
            local d@d
            read a@a
            read b@b
            read c@c
            read d@d
      """

  testMultilineText "nested for loops shadow the parameter, and each loop's binder is visible only in its body" $
    scopeTreeOf """
      fn f(i@param: i32) {
          for i@outer in [i@param] {
              for i@inner in [i@outer] {
                  i@inner;
              }
              i@outer;
          }
          i@param;
      }
      """ `shouldBe` """
      [module]
        function f
        [function f]
          parameter i@param
          [block]
            read i@param
            read i@param
            [for]
              local i@outer
              [block]
                read i@outer
                read i@outer
                [for]
                  local i@inner
                  [block]
                    read i@inner
      """

  testMultilineText "if, else-if and else branches have sibling block scopes, and their conditions are read outside them" $
    scopeTreeOf """
      fn f(flag@flag: bool) {
          if flag@flag { let x@first = 1; x@first; }
          else if flag@flag { let x@second = 2; x@second; }
          else { let x@third = 3; x@third; }
          flag@flag;
      }
      """ `shouldBe` """
      [module]
        function f
        [function f]
          parameter flag@flag
          [block]
            read flag@flag
            read flag@flag
            read flag@flag
            [block]
              local x@first
              read x@first
            [block]
              local x@second
              read x@second
            [block]
              local x@third
              read x@third
      """

  testMultilineText "a plain block has a scope of its own" $
    scopeTreeOf (blockConstructProgram "") `shouldBe` """
      [module]
        function f
        [function f]
          parameter q@q
          [block]
            read q@q
            [block]
              local inner@inner
              read inner@inner
      """

  testMultilineText "a loop body has a scope of its own" $
    scopeTreeOf (blockConstructProgram "loop") `shouldBe` """
      [module]
        function f
        [function f]
          parameter q@q
          [block]
            read q@q
            [block]
              local inner@inner
              read inner@inner
      """

  testMultilineText "a while body has a scope of its own" $
    scopeTreeOf (blockConstructProgram "while true") `shouldBe` """
      [module]
        function f
        [function f]
          parameter q@q
          [block]
            read q@q
            [block]
              local inner@inner
              read inner@inner
      """

  testMultilineText "a controlled block has a scope of its own" $
    scopeTreeOf (blockConstructProgram "ctrl(&q@q)") `shouldBe` """
      [module]
        function f
        [function f]
          parameter q@q
          [block]
            read q@q
            read q@q
            [block]
              local inner@inner
              read inner@inner
      """

  testMultilineText "an adjoint block has a scope of its own" $
    scopeTreeOf (blockConstructProgram "adjoint") `shouldBe` """
      [module]
        function f
        [function f]
          parameter q@q
          [block]
            read q@q
            [block]
              local inner@inner
              read inner@inner
      """

  testMultilineText "a controlled block reads its controls before its own scope begins" $
    scopeTreeOf "fn f(q@q: qbit, r@r: qbit) { ctrl(&q@q, &r@r) { let q@inner = 1; q@inner; r@r; } q@q; r@r; }" `shouldBe` """
      [module]
        function f
        [function f]
          parameter q@q
          parameter r@r
          [block]
            read q@q
            read r@r
            read q@q
            read r@r
            [block]
              local q@inner
              read q@inner
              read r@r
      """

  testMultilineText "functions and constants are declared in the module scope, and public ones are marked pub" $
    scopeTreeOf "pub const n@n: i32 = 1; pub fn f() { n@n; } fn g() {}" `shouldBe` """
      [module]
        pub constant n@n
        pub function f
        function g
        [function f]
          [block]
            read n@n
        [function g]
          [block]
      """

  testMultilineText "a compound assignment assigns its target and reads its value, each once" $
    scopeTreeOf "fn f(mut x@x: i32, y@y: i32) { x@x += y@y; }" `shouldBe` """
      [module]
        function f
        [function f]
          parameter mut x@x
          parameter y@y
          [block]
            assign x@x
            read y@y
      """

  testMultilineText "a block in a compound assignment's index has one scope, and its local does not escape it" $
    scopeTreeOf "fn f(mut a@a: [i32; 2], i@parameter: i32) { a@a[{ let i@local = 0; i@local }] += 1; i@parameter; }" `shouldBe` """
      [module]
        function f
        [function f]
          parameter mut a@a
          parameter i@parameter
          [block]
            read a@a
            read i@parameter
            [block]
              local i@local
              read i@local
      """

  -- Assigning through a reference reads the reference; it does not assign it.
  testMultilineText "a dereference assignment reads both references" $
    scopeTreeOf "fn f(r@r: &mut i32, s@s: &i32) { *r@r = *s@s; }" `shouldBe` """
      [module]
        function f
        [function f]
          parameter r@r
          parameter s@s
          [block]
            read r@r
            read s@s
      """

  testMultilineText "a block in a compound dereference target has one scope, and its local does not escape it" $
    scopeTreeOf "fn f(mut a@a: i32, r@parameter: &mut i32) { *{ let r@local = &mut a@a; r@local } += 1; r@parameter; }" `shouldBe` """
      [module]
        function f
        [function f]
          parameter mut a@a
          parameter r@parameter
          [block]
            read r@parameter
            [block]
              local r@local
              read a@a
              read r@local
      """

  testMultilineText "a block in a compound assignment's index has one scope even without names" $
    scopeTreeOf "fn f(mut a@a: [i32; 2]) { a@a[{ 0 }] += 1; }" `shouldBe` """
      [module]
        function f
        [function f]
          parameter mut a@a
          [block]
            read a@a
            [block]
      """

  testMultilineText "nested compound assignments in indices have one scope per block" $
    scopeTreeOf "fn f(mut a@a: [i32; 2]) { a@a[{ let i@i = 0; let mut b@b = [0]; b@b[{ i@i }] += 1; i@i }] += 1; }" `shouldBe` """
      [module]
        function f
        [function f]
          parameter mut a@a
          [block]
            read a@a
            [block]
              local i@i
              local mut b@b
              read b@b
              read i@i
              [block]
                read i@i
      """

  testMultilineText "array lengths in a signature are read in the function scope, and those in the body in its block" $
    scopeTreeOf "const n@n: i32 = 2; fn f(value: &([i32; n@n], &[i32])) -> [i32; n@n] { let values: [i32; n@n] = [0; n@n]; }" `shouldBe` """
      [module]
        constant n@n
        function f
        [function f]
          parameter value
          read n@n
          read n@n
          [block]
            local values
            read n@n
            read n@n
      """

  testMultilineText "nested tuple and array patterns declare only their named binders" $
    scopeTreeOf "fn f() { let (a@a, [_, b@b]) = (1, [2, 3]); }" `shouldBe` """
      [module]
        function f
        [function f]
          [block]
            local a@a
            local b@b
      """

  testMultilineText "a local shadowed in the same scope stays declared, and the reads before the shadowing stay with it" $
    scopeTreeOf "const n: i32 = 1; fn f(x@x: i32) { let y@first = x@x; let y@second = y@first; y@second; }" `shouldBe` """
      [module]
        constant n
        function f
        [function f]
          parameter x@x
          [block]
            local y@first (shadowed)
            local y@second
            read x@x
            read y@first
            read y@second
      """

  testMultilineText "a constant's initializer is read in the module scope and may name a later constant" $
    scopeTreeOf "const first@first: i32 = later@later; const later@later: i32 = 2; fn f() { first@first; later@later; }" `shouldBe` """
      [module]
        constant first@first
        constant later@later
        function f
        read later@later
        [function f]
          [block]
            read first@first
            read later@later
      """

  testMultilineText "a constant pattern matches the constant and declares no local" $
    scopeTreeOf "const U@const: () = (); fn f() { let U@const = (); U@const; }" `shouldBe` """
      [module]
        constant U@const
        function f
        [function f]
          [block]
            match U@const
            read U@const
      """

--------------------------------------------------------------------------------
-- Resolution errors
--------------------------------------------------------------------------------
-- In a program that does not resolve, each label marks one name, and the
-- expected error names the labels where the resolver must point.

resolutionErrorTests : List TestResult
resolutionErrorTests = Test.do
  -- Unresolved names

  testEach "a name is not visible outside the scope that declares it" resolutionErrorOf
    [ ("fn f() { let x = x@use; }",                         Right (UnresolvedNameAt "use"))
    , ("fn f() { x@use; let x = 1; }",                      Right (UnresolvedNameAt "use"))
    , ("fn f() { { let x = 1; } x@use; }",                  Right (UnresolvedNameAt "use"))
    , ("fn f() { if true { let x = 1; } else { x@use; } }", Right (UnresolvedNameAt "use"))
    , ("fn f() { for x in [1] {} x@use; }",                 Right (UnresolvedNameAt "use"))
    , ("fn f() { { for i in [1] {} } i@use; }",             Right (UnresolvedNameAt "use"))
    , ("fn f(x: i32) {} fn g() { x@use; }",                 Right (UnresolvedNameAt "use"))
    , ("fn f() { let x = 1; } fn g() { x@use; }",           Right (UnresolvedNameAt "use"))
    , ("fn f() { x@use; } fn g() { let x = 1; }",           Right (UnresolvedNameAt "use"))
    , ("fn f(q: qbit) { ctrl(&q) { let x = 1; } x@use; }",  Right (UnresolvedNameAt "use"))
    , ("fn f() { adjoint { let x = 1; } x@use; }",          Right (UnresolvedNameAt "use"))
    , ("fn f() { while c@use { let c = true; } }",          Right (UnresolvedNameAt "use"))
    , ("fn f() { if { let c = true; c } { c@use; } }",      Right (UnresolvedNameAt "use"))
    , ("fn f(x: i32) {} const C: i32 = x@use;",             Right (UnresolvedNameAt "use"))
    , ("fn f() { let q: qbit := q@use; }",                  Right (UnresolvedNameAt "use"))
    , ("fn f() { { let scratch s = qalloc(); } s@use; }",   Right (UnresolvedNameAt "use"))
    , ("fn f(q: qbit) { ctrl(&q).on(bs\"1\") { let x = 1; } x@use; }", Right (UnresolvedNameAt "use"))
    ]

  test "an unresolved name on a later line is reported at its own position" $
    resolutionErrorOf "fn f() {\n  missing@use;\n}"
      `shouldBe` Right (UnresolvedNameAt "use")

  test "a controlled block reports an unresolved second control" $
    resolutionErrorOf "fn f(q: qbit) { ctrl(&q, &missing@use) {} }"
      `shouldBe` Right (UnresolvedNameAt "use")

  test "a controlled callable reports an unresolved second control" $
    resolutionErrorOf "unitary fn g(target: &qbit) {} unitary fn f(q: &qbit) { ctrl(q, missing@use).apply(g); }"
      `shouldBe` Right (UnresolvedNameAt "use")

  test "an unresolved assignment target is reported" $
    resolutionErrorOf "fn f() { y@use = 1; }"
      `shouldBe` Right (UnresolvedNameAt "use")

  test "an unresolved reference in a dereference target is reported" $
    resolutionErrorOf "fn f() { *missing@use = 1; }"
      `shouldBe` Right (UnresolvedNameAt "use")

  test "the parameter names of a function type declare nothing" $
    resolutionErrorOf "fn f(g: fn(x: i32) -> i32) { x@use; }"
      `shouldBe` Right (UnresolvedNameAt "use")

  test "a function-type parameter name is not visible in its return type's array length" $
    resolutionErrorOf "fn f(g: fn(n: usize) -> [i32; n@use]) {}"
      `shouldBe` Right (UnresolvedNameAt "use")

  test "a function-type parameter name does not replace an outer parameter in an array length" $
    resolutionErrorOf "fn f(n@outer: usize, g: fn(n: usize) -> [i32; n@use]) {}"
      `shouldBe` Right (LocalValueUsedAsConstantAt "use" "outer")

  -- Duplicate declarations

  testEach "a second declaration of a name in the same scope is reported together with the first" resolutionErrorOf
    [ ("fn f@first() {}\nfn f@second() {}",                                     Right (DuplicateDeclarationAt "second" "first"))
    , ("const f@first: i32 = 1;\nfn f@second() {}",                             Right (DuplicateDeclarationAt "second" "first"))
    , ("const n@first: i32 = 1;\nconst n@second: i32 = 2;",                     Right (DuplicateDeclarationAt "second" "first"))
    , ("fn f@first() {}\nconst f@second: i32 = 1;",                             Right (DuplicateDeclarationAt "second" "first"))
    , ("fn f(x@first: i32, x@second: i32) {}",                                  Right (DuplicateDeclarationAt "second" "first"))
    , ("fn f() { let (x@first, x@second) = (1, 2); }",                          Right (DuplicateDeclarationAt "second" "first"))
    , ("fn f() { let (x@first, [x@second]) = (1, [2]); }",                      Right (DuplicateDeclarationAt "second" "first"))
    , ("fn f() { let (x@first, x@second, x) = (1, 2, 3); }",                    Right (DuplicateDeclarationAt "second" "first"))
    , ("fn f(q: qbit) { let affine (q@first, q@second) = weaken(q, q); }",      Right (DuplicateDeclarationAt "second" "first"))
    -- A constant pattern between the duplicates does not hide them.
    , ("const U: () = (); fn f(U: (), x@first: i32, x@second: i32) {}",         Right (DuplicateDeclarationAt "second" "first"))
    , ("const U: () = (); fn f() { let (x@first, U, x@second) = (1, (), 2); }", Right (DuplicateDeclarationAt "second" "first"))
    ]

  -- Mutable binders and constants

  testEach "a mutable binder cannot shadow a constant" resolutionErrorOf
    [ ("const N@const: i32 = 1;\nfn f() { let mut N@binder = 2; }",           Right (BindingShadowsConstantAt "binder" "const"))
    , ("const N@const: i32 = 1;\nfn f() { let (a, mut N@binder) = (1, 2); }", Right (BindingShadowsConstantAt "binder" "const"))
    , ("const N@const: i32 = 1;\nfn f(mut N@binder: i32) {}",                 Right (BindingShadowsConstantAt "binder" "const"))
    , ("fn f() { let mut N@binder = 1; }\nconst N@const: i32 = 2;",           Right (BindingShadowsConstantAt "binder" "const"))
    ]

  -- Locals in constant contexts. As in Rust (E0435), an array length, a
  -- repeat count or a qalloc count cannot use a local or parameter declared
  -- outside it.

  testEach "a constant context cannot use a local or parameter declared outside it" resolutionErrorOf
    [ ("fn f(n@local: i32) { [0; n@use]; }",                              Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("fn f() { let n@local = 2; let a: [i32; n@use] = [0, 0]; }",       Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("fn f(n@local: i32, a: [i32; 2]) { a as [i32; n@use]; }",          Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("fn f() { let n@local = 2; { [0; n@use]; } }",                     Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("fn f() { for i@local in [1] { [0; i@use]; } }",                   Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("fn f() { let n@local = 2; let g: fn(a: [i32; n@use]); }",         Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("fn f() { let mut x@local = 1; [0; { x@use = 2; 2 }]; }",          Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("fn f(abs@local: i32) { [0; abs@use]; }",                          Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("const C: i32 = { let x@local = 1; [0; x@use]; 2 };",              Right (LocalValueUsedAsConstantAt "use" "local"))
    -- A constant context nested in another may not use the outer one's locals,
    -- and leaving a nested constant context does not end the outer one.
    , ("fn f() { [0; { let k@local = 2; [0; k@use]; 2 }]; }",             Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("fn f(x@local: i32) { [0; { [0; 2]; x@use }]; }",                  Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("fn f(n@local: i32) { [0; { let k = n@use; k }]; }",               Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("fn f(n@local: usize) { let qs = qalloc(n@use); }",                Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("fn f(n@local: usize) { let qs = qalloc({ let k = n@use; k }); }", Right (LocalValueUsedAsConstantAt "use" "local"))
    -- The parameter shadows the module function `n`.
    , ("const fn n() -> usize { 2 } fn f(n@local: usize) { let qs = qalloc(n@use()); }", Right (LocalValueUsedAsConstantAt "use" "local"))
    ]

  -- Every parameter name is declared before any parameter type is resolved,
  -- so a parameter type sees all parameters, including later ones, and they
  -- shadow module and prelude functions there.
  testEach "an array length in a signature cannot use a parameter" resolutionErrorOf
    [ ("fn f(n@local: i32, a: [i32; n@use]) {}",                                    Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("fn f(n@local: i32) -> [i32; n@use] {}",                                     Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("fn f(n@local: [i32; n@use]) {}",                                            Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("fn f(a: [i32; n@use], n@local: i32) {}",                                    Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("const fn n() -> i32 { 2 } fn f(n@local: i32, values: [i32; n@use()]) {}",   Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("const fn n() -> i32 { 2 } fn f(values: [i32; n@use()], n@local: i32) {}",   Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("const fn n() -> i32 { 2 }\nfn f(n@local: i32) -> [i32; n@use()] {}",        Right (LocalValueUsedAsConstantAt "use" "local"))
    , ("fn f(values: [i32; abs@use(2)], abs@local: i32) {}",                        Right (LocalValueUsedAsConstantAt "use" "local"))
    ]

  -- Type paths. Leaf has no type declarations yet, so no type path resolves.

  testEach "a written type path is unresolved" resolutionErrorOf
    [ ("fn f(person: Person@path) {}",                   Right (UnresolvedTypePathAt "path"))
    , ("fn f() -> Person@path {}",                       Right (UnresolvedTypePathAt "path"))
    , ("fn f() { let person: Person@path; }",            Right (UnresolvedTypePathAt "path"))
    , ("fn f(x: i32) { x as Person@path; }",             Right (UnresolvedTypePathAt "path"))
    , ("fn f(person: my_module::Config@path) {}",        Right (UnresolvedTypePathAt "path"))
    , ("fn f() -> my_module::Config@path {}",            Right (UnresolvedTypePathAt "path"))
    , ("fn f() { let person: my_module::Config@path; }", Right (UnresolvedTypePathAt "path"))
    , ("fn f(x: i32) { x as my_module::Config@path; }",  Right (UnresolvedTypePathAt "path"))
    ]

--------------------------------------------------------------------------------
-- Details that labels do not show
--------------------------------------------------------------------------------

diagnosticDetailTests : List TestResult
diagnosticDetailTests = Test.do
  test "identical fixture failures cannot satisfy an error-symbol assertion" $
    null (resolutionErrorSymbolProblems "fn" "earlier" "fn") `shouldBe` False

  -- Rendered from real resolution, so the spans are the ones the resolver recorded.
  -- InaccessibleSymbol is not covered: visibility is not checked yet.
  test "resolution diagnostics report the recorded source positions" $
    map (\sourceText => either show (const "resolved") (resolveSource sourceText))
      [ "fn f() {\n  missing;\n}"
      , "fn f() {}\nfn f() {}"
      , "const N: i32 = 1;\nfn f() { let mut N = 2; }"
      , "fn f(n: i32) {\n  [0; n];\n}"
      , "fn f(config: my_module::Config) {}"
      ] `shouldBe`
      [ "Resolution: Could not find a matching declaration for this name: 'missing' in 'resolution-test.lf:2:3'."
      , "Resolution: A duplicate declaration for name: 'f' declared in 'resolution-test.lf:2:4' was found; the previous declaration is in 'resolution-test.lf:1:4'."
      , "Resolution: The mutable binding for name: 'N' in 'resolution-test.lf:2:18' cannot shadow the constant declared in 'resolution-test.lf:1:7'."
      , "Resolution: The local: 'n' used in 'resolution-test.lf:2:7' is not a constant and cannot be used in an array length, in a repeat count from an array declaration or in the qubits register size argument for qalloc; it is declared in 'resolution-test.lf:1:6'."
      , "Resolution: Could not find a type declaration for the type or type path: 'my_module::Config' in 'resolution-test.lf:1:14'. Leaf does not support named types yet!."
      ]

  -- Each expected symbol is the one the earlier declaration gets in a program
  -- that stops before the conflict.
  test "a duplicate function error carries the symbol of the earlier function" $
    resolutionErrorSymbolProblems "fn f() {}\nfn f() {}"
      "earlier" "fn f@earlier() {}" `shouldBe` []

  test "a duplicate constant error carries the symbol of the earlier constant" $
    resolutionErrorSymbolProblems "const n: i32 = 1;\nconst n: i32 = 2;"
      "earlier" "const n@earlier: i32 = 1;" `shouldBe` []

  test "a function conflicting with an earlier constant carries the constant's symbol" $
    resolutionErrorSymbolProblems "const f: i32 = 1;\nfn f() {}"
      "earlier" "const f@earlier: i32 = 1;" `shouldBe` []

  test "a constant conflicting with an earlier function carries the function's symbol" $
    resolutionErrorSymbolProblems "fn f() {}\nconst f: i32 = 1;"
      "earlier" "fn f@earlier() {}" `shouldBe` []

  test "a mutable binder shadowing a constant carries the constant's symbol" $
    resolutionErrorSymbolProblems "const N: i32 = 1;\nfn f() { let mut N = 2; }"
      "earlier" "const N@earlier: i32 = 1;" `shouldBe` []

  test "a constant-context error identifies its parameter" $
    resolutionErrorSymbolProblems "fn f(n: usize) { [0; n]; }"
      "parameter" "fn f(n@parameter: usize) { n@parameter; }" `shouldBe` []

  test "a constant-context error identifies the nearest shadowing local" $
    resolutionErrorSymbolProblems "fn f(n: usize) { let n = 2; [0; n]; }"
      "local" "fn f(n@parameter: usize) { let n@local = 2; n@local; }" `shouldBe` []

  test "a qalloc constant-context error identifies its local" $
    resolutionErrorSymbolProblems "fn f() { let n = 2; qalloc(n); }"
      "local" "fn f() { let n@local = 2; n@local; }" `shouldBe` []

  test "a duplicate parameter error identifies the first parameter" $
    resolutionErrorSymbolProblems "fn f(x: i32, x: i32) {}"
      "first" "fn f(x@first: i32) {}" `shouldBe` []

  test "a duplicate destructuring binder error identifies the first binder" $
    resolutionErrorSymbolProblems "fn f() { let (x, [x]) = (1, [2]); }"
      "first" "fn f() { let (x@first, [_]) = (1, [2]); }" `shouldBe` []

  test "a resolved compound assignment keeps its operator" $
    assignmentOperatorsOf "fn f(mut x: i32, y: i32) { x += y; }"
      `shouldBe` Right [AssignAdd]

--------------------------------------------------------------------------------
-- `for` patterns the parser cannot read yet
--------------------------------------------------------------------------------
-- The parser accepts only a name after `for`. These tests write the pattern
-- in a `let` instead, and the helper moves it into the `for` loop that
-- follows, in place of `unused`.

forPatternTests : List TestResult
forPatternTests = Test.do
  testMultilineText "tuple and array for binders share the loop scope and retain their mutability" $
    scopeTreeOfAfterMovingLetPatternIntoFor """
      fn f() {
          let (mut x@x, [_, y@y]) = (0, [0, 0]);
          for unused in [(1, [2, 3])] { x@x = y@y; }
      }
      """ `shouldBe` """
      [module]
        function f
        [function f]
          [block]
            [for]
              local mut x@x
              local y@y
              [block]
                assign x@x
                read y@y
      """

  testMultilineText "a mixed for pattern declares its local and matches its constant" $
    scopeTreeOfAfterMovingLetPatternIntoFor """
      const U@constant: () = ();
      fn f(x@outer: i32) {
          let (x@inner, U@constant) = (0, ());
          for unused in [(x@outer, ())] { x@inner; U@constant; }
          x@outer;
      }
      """ `shouldBe` """
      [module]
        constant U@constant
        function f
        [function f]
          parameter x@outer
          [block]
            read x@outer
            read x@outer
            [for]
              local x@inner
              match U@constant
              [block]
                read x@inner
                read U@constant
      """

  test "a destructured for binder cannot escape its loop" $
    resolutionErrorOfAfterMovingLetPatternIntoFor """
      fn f() {
          let (x, y) = (0, 0);
          for unused in [(1, 2)] { x; y; }
          y@use;
      }
      """ `shouldBe` Right (UnresolvedNameAt "use")

  testMultilineText "a for pattern may repeat a constant pattern, and declares no local" $
    scopeTreeOfAfterMovingLetPatternIntoFor "const U@const: () = (); fn f() { let (U@const, U@const) = ((), ()); for unused in [((), ())] { U@const; } }" `shouldBe` """
      [module]
        constant U@const
        function f
        [function f]
          [block]
            [for]
              match U@const
              match U@const
              [block]
                read U@const
      """

  test "a mutable for binder cannot shadow a constant" $
    resolutionErrorOfAfterMovingLetPatternIntoFor "const N@const: i32 = 1;\nfn f() { let mut N@binder = 1; for unused in [1] {} }"
      `shouldBe` Right (BindingShadowsConstantAt "binder" "const")

  test "a repeated binder in a for pattern is reported together with its first occurrence" $
    resolutionErrorOfAfterMovingLetPatternIntoFor "fn f() { let (x@first, x@second) = (1, 2); for unused in [(1, 2)] {} }"
      `shouldBe` Right (DuplicateDeclarationAt "second" "first")

--------------------------------------------------------------------------------
-- Contracts the parser cannot read yet
--------------------------------------------------------------------------------
-- Leading requires_* and ensures_* fixture calls become canonical clauses
-- before resolution. Pauli names become Pauli strings, not value references.

contractResolutionTests : List TestResult
contractResolutionTests = Test.do
  testEach "requires and ensures resolve the arguments of every predicate"
    (resolutionProblemsWith moveLeadingCallsIntoContracts)
    [ ("""
        fn f(q@q: qbit) {
            requires_clean(q@q);
            ensures_clean(q@q);
        }
        """, [])
    , ("""
        fn f(q@q: qbit) {
            requires_basis(q@q, Z@none);
            ensures_basis(q@q, X@none);
        }
        """, [])
    , ("""
        fn f(q@q: qbit, r@r: qbit) {
            requires_separable([q@q, r@r]);
            ensures_separable([r@r, q@q]);
        }
        """, [])
    , ("""
        fn f(qs@qs: [qbit; 2]) {
            requires_isolated(qs@qs);
            ensures_isolated(qs@qs[0]);
        }
        """, [])
    , ("""
        fn f(q@q: qbit, r@r: qbit, s@s: qbit) {
            requires_product(q@q, r@r, s@s);
            ensures_product(s@s, r@r, q@q);
        }
        """, [])
    , ("""
        fn f(qs@qs: [qbit; 2]) {
            requires_stabilized(qs@qs, [XX@none, -ZZ@none]);
            ensures_stabilized(qs@qs, [XX@none, -ZZ@none]);
        }
        """, [])
    ]

  testMultilineText "contracts read parameters in the function scope before body locals shadow them" $
    scopeTreeOfWith moveLeadingCallsIntoContracts """
      fn f(q@parameter: qbit) {
          requires_clean(q@parameter);
          ensures_clean(q@parameter);
          let q@local = qalloc();
          q@local;
      }
      """ `shouldBe` """
      [module]
        function f
        [function f]
          parameter q@parameter
          read q@parameter
          read q@parameter
          [block]
            local q@local
            read q@local
      """

  testEach "contract clauses report unresolved arguments at their labels"
    (resolutionErrorOfWith moveLeadingCallsIntoContracts)
    [ ("fn f() { requires_clean(missing@use); }", Right (UnresolvedNameAt "use"))
    , ("fn f() { ensures_clean(missing@use); }", Right (UnresolvedNameAt "use"))
    , ("fn f(q: qbit) { requires_product(q, missing@use); }", Right (UnresolvedNameAt "use"))
    , ("fn f(q: qbit, r: qbit) { ensures_product(q, r, missing@use); }", Right (UnresolvedNameAt "use"))
    , ("fn f() { requires_stabilized(missing@use, [Z]); }", Right (UnresolvedNameAt "use"))
    , ("fn f() { requires_clean(q@use); let q = qalloc(); }", Right (UnresolvedNameAt "use"))
    ]

export
runSymbolAndScopeResolutionTests : IO Bool
runSymbolAndScopeResolutionTests = runTests $
  labelledSourceTests ++
  nameResolutionTests ++
  scopeStructureTests ++
  resolutionErrorTests ++
  diagnosticDetailTests ++
  forPatternTests ++
  contractResolutionTests
