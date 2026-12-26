module Validator.PostParseValidationTest

import TestFramework

import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Validator.PostParseValidation
import Compiler.Frontend.Syntax.AST
import Parser.Helper

%default total

validationMessages : String -> Either String (List String)
validationMessages = map (map interpolate . validateSourceFile) . lexThenParse

||| A validation message reported at a line and column of the fixture.
messageAt : (Nat, Nat) -> String -> String
messageAt (line, column) message = "\{fixtureFile}:\{show line}:\{show column}: \{message}"

mutQbitReferenceAt : (Nat, Nat) -> String
mutQbitReferenceAt position =
  messageAt position ("`mut` should never be written on a qbit reference; " ++
                      "qbit references are mutable by default")

||| A `break`, `continue` or `return` leaving an array length or a repeat count.
jumpOutOfArrayLengthAt : (Nat, Nat) -> (jumpKeyword : String) -> String
jumpOutOfArrayLengthAt position jumpKeyword =
  messageAt position ("`\{jumpKeyword}` cannot jump out of an array length or a repeat count, " ++
                      "which is a constant expression")

||| A qualifier in a let's type annotation that the let already states.
repeatedQualifierAt : (Nat, Nat) -> (written : String) -> (onLet : String) -> String
repeatedQualifierAt position written onLet =
  messageAt position (("`\{written}` cannot be written in the type annotation because the `let` " ++
                       "already has the `\{onLet}` qualifier; " ++
                       "write the quantum usage qualifier in one place only"))

behindReferenceAt : (Nat, Nat) -> (qualifier : String) -> String
behindReferenceAt position qualifier =
  messageAt position ("the `\{qualifier}` qualifier cannot be written behind a reference: " ++
                      "a reference borrows its referent without owning it, so remove the qualifier")

||| An array length whose integer suffix is not `usize`.
nonUsizeLengthAt : (Nat, Nat) -> (suffix : String) -> String
nonUsizeLengthAt position suffix =
  messageAt position ("an array length must have type `usize`, but the suffix gives it type " ++
                      "`\{suffix}`; write a `usize` suffix, or none")

duplicateAttributeAt : (Nat, Nat) -> (attributeName : String) -> String
duplicateAttributeAt position attributeName =
  messageAt position "attribute `\{attributeName}` is already applied to this item"

conflictingAttributeAt : (Nat, Nat) -> (attributeName : String) -> String
conflictingAttributeAt position attributeName =
  messageAt position ("attribute `\{attributeName}` conflicts with another attribute already " ++
                      "applied to this item (qasm_gate and qasm_def are mutually exclusive)")

qasmGateNonUnitReturnTypeAt : (Nat, Nat) -> String
qasmGateNonUnitReturnTypeAt position =
  messageAt position "a `qasm_gate` function must return the unit type `()`"

qasmGateInvalidParameterTypeAt : (Nat, Nat) -> String
qasmGateInvalidParameterTypeAt position =
  messageAt position ("a `qasm_gate` function parameter must have type `angle32`, `angle64`, " ++
                      "`qbit` or `&qbit`")

qasmGateWithoutQbitParameterAt : (Nat, Nat) -> String
qasmGateWithoutQbitParameterAt position =
  messageAt position "a `qasm_gate` function must have at least one `qbit` or `&qbit` parameter"

qasmGateMixedAngleWidthsAt : (Nat, Nat) -> (firstAngleType : String) -> (mismatchedAngleType : String) -> String
qasmGateMixedAngleWidthsAt position firstAngleType mismatchedAngleType =
  messageAt position ("this `\{mismatchedAngleType}` parameter mixes angle widths: the first " ++
                      "angle parameter is `\{firstAngleType}`, and the angle parameters of a " ++
                      "`qasm_gate` function must be all `angle32` or all `angle64`")

||| The types a `qasm_def` signature accepts, as its error messages list them.
qasmDefAllowedTypes : String
qasmDefAllowedTypes =
  "`()`, one of `bit`, `qbit`, `bool`, `i8`, `i16`, `i32`, `i64`, `i128`, `u8`, `u16`, `u32`, " ++
  "`u64`, `u128`, `f32`, `f64`, `angle32`, `angle64`, an array of one of those, or a reference " ++
  "to a `qbit` or to an array of `qbit`s"

qasmDefInvalidParameterTypeAt : (Nat, Nat) -> String
qasmDefInvalidParameterTypeAt position =
  messageAt position "a `qasm_def` function parameter must have type \{qasmDefAllowedTypes}"

qasmDefInvalidReturnTypeAt : (Nat, Nat) -> String
qasmDefInvalidReturnTypeAt position =
  messageAt position "a `qasm_def` function must return a single value of type \{qasmDefAllowedTypes}"

||| Run each signature on line two under both spellings of the attribute:
||| without and with a string argument.
testSignaturesUnderAttribute :
     (attributeName : String)
  -> (testDescription : String)
  -> (signatures : List String)
  -> (expectedMessages : List String)
  -> List TestResult
testSignaturesUnderAttribute attributeName testDescription signatures expectedMessages =
  testEach testDescription validationMessages
    [ (attribute ++ "\n" ++ signature, Right expectedMessages)
    | signature <- signatures
    , attribute <- ["#[\{attributeName}]", "#[\{attributeName}(\"my_subroutine\")]"] ]

export
runPostParseValidationTests : IO Bool
runPostParseValidationTests = runTests $ Test.do

  test "unknown attributes are rejected after parsing" $
    validationMessages "#[unknown]\nfn f() {}" `shouldBe`
      Right [messageAt (1, 1) "unknown attribute `unknown` (supported: qasm_gate, qasm_def)"]

  test "mutable qbit references are rejected after parsing" $
    validationMessages "fn f(q: &mut qbit) {}" `shouldBe` Right [mutQbitReferenceAt (1, 9)]

  test "a mutable reference to a tuple holding a qbit is rejected" $
    validationMessages "fn f(p: &mut (qbit, i32)) {}" `shouldBe` Right [mutQbitReferenceAt (1, 9)]

  test "a mutable reference to a tuple holding qbits in a nested tuple and array is rejected" $
    validationMessages "fn f(p: &mut (i32, ([qbit; 2], bool))) {}" `shouldBe` Right [mutQbitReferenceAt (1, 9)]

  test "a mutable reference to a tuple holding a qualified qbit is rejected with the qualifier" $
    validationMessages "fn f(p: &mut (affine qbit, i32)) {}" `shouldBe`
      Right [mutQbitReferenceAt (1, 9), behindReferenceAt (1, 15) "affine"]

  test "a mutable reference to a tuple holding qbits in a let annotation is rejected" $
    validationMessages "fn f() { let r: &mut (qbit, i32) = &mut p; }" `shouldBe`
      Right [mutQbitReferenceAt (1, 17)]

  test "a mutable reference to a tuple without quantum data is accepted" $
    validationMessages "fn f(p: &mut (i32, bool)) {}" `shouldBe` Right []

  -- A reference to a qbit reference is a qbit reference, so it is mutable by default too.
  test "a mutable reference to a qbit reference is rejected" $
    validationMessages "fn f(r: &mut &qbit) {}" `shouldBe` Right [mutQbitReferenceAt (1, 9)]

  test "mutable references to an array and a slice of qbit references are rejected" $
    validationMessages "fn f(a: &mut [&qbit; 2], s: &mut [&qbit]) {}" `shouldBe`
      Right [mutQbitReferenceAt (1, 9), mutQbitReferenceAt (1, 29)]

  test "a mutable reference to a tuple holding a qbit reference is rejected" $
    validationMessages "fn f(p: &mut (&qbit, i32)) {}" `shouldBe` Right [mutQbitReferenceAt (1, 9)]

  test "a mutable reference to a reference to qbits in a let annotation is rejected" $
    validationMessages "fn f() { let r: &mut &[qbit] = p; }" `shouldBe` Right [mutQbitReferenceAt (1, 17)]

  test "a mutable reference to a mutable qbit reference is rejected at both references" $
    validationMessages "fn f(r: &mut &mut qbit) {}" `shouldBe`
      Right [mutQbitReferenceAt (1, 9), mutQbitReferenceAt (1, 14)]

  test "mutable references to classical references are accepted" $
    validationMessages "fn f(r: &mut &i32, m: &mut &mut [i32]) {}" `shouldBe` Right []

  -- Each `&mut` is checked on its own: it is rejected when a qbit is behind it at any depth.
  test "a mutable reference to a reference to a qbit reference is rejected" $
    validationMessages "fn f(r: &mut & &qbit) {}" `shouldBe` Right [mutQbitReferenceAt (1, 9)]

  test "every mutable reference over a qbit reference three levels deep is rejected" $
    validationMessages "fn f(r: &mut &mut &qbit, s: & &mut &qbit) {}" `shouldBe`
      Right [mutQbitReferenceAt (1, 9), mutQbitReferenceAt (1, 14), mutQbitReferenceAt (1, 31)]

  test "mutable references over three levels of classical references are accepted" $
    validationMessages "fn f(r: &mut & &i32, s: &mut &mut &mut i32) {}" `shouldBe` Right []

  test "shared references to qbit references are accepted" $
    validationMessages "fn f(r: & &qbit, a: &[&qbit], p: &(&qbit, i32)) {}" `shouldBe` Right []

  test "a mutable reference to a function taking a qbit reference is accepted" $
    validationMessages "fn f(g: &mut fn(q: &qbit)) {}" `shouldBe` Right []

  test "a quantum usage qualifier repeated in a let type annotation is rejected" $
    validationMessages "fn f() {let linear q: linear qbit = qalloc();}" `shouldBe`
      Right [repeatedQualifierAt (1, 23) "linear" "linear"]

  test "a conflicting quantum usage qualifier nested in a let type annotation is rejected" $
    validationMessages "fn f() {let linear (a, b): (affine qbit, qbit) = (qalloc(), qalloc());}" `shouldBe`
      Right [repeatedQualifierAt (1, 29) "affine" "linear"]

  test "a quantum usage qualifier written in one place only is accepted" $
    validationMessages ("fn f() {let linear a: qbit = qalloc(); let b: affine qbit = qalloc(); " ++
                        "let scratch c: affine qbit = qalloc();}") `shouldBe`
      Right []

  test "quantum usage qualifiers inside a function type in a let annotation are not repeats" $
    validationMessages ("fn f(g: fn(q: affine qbit) -> qbit) {let linear h: fn(q: affine qbit) " ++
                        "-> linear qbit = g;}") `shouldBe`
      Right []

  test "a quantum usage qualifier behind a reference in a let annotation is not reported as a repeat" $
    validationMessages "fn f(q: qbit) {let affine x: (qbit, &[linear qbit; 1]) = (qalloc(), &q);}" `shouldBe`
      Right [behindReferenceAt (1, 39) "linear"]

  test "a quantum usage qualifier in a referenced slice is rejected" $
    validationMessages "fn f(qs: &[linear qbit]) {}" `shouldBe`
      Right [behindReferenceAt (1, 12) "linear"]

  test "a quantum usage qualifier deep in a referenced tuple is rejected" $
    validationMessages "fn f(p: &(i32, [affine qbit; 2])) {}" `shouldBe`
      Right [behindReferenceAt (1, 17) "affine"]

  test "a quantum usage qualifier behind nested references is rejected once" $
    validationMessages "fn f(v: &[&[affine qbit]]) {}" `shouldBe`
      Right [behindReferenceAt (1, 13) "affine"]

  test "a quantum usage qualifier behind a mutable qbit reference is rejected with the mut" $
    validationMessages "fn f(qs: &mut [affine qbit]) {}" `shouldBe`
      Right
        [ mutQbitReferenceAt (1, 10)
        , behindReferenceAt (1, 16) "affine"
        ]

  test "quantum usage qualifiers in a referenced function type are allowed" $
    validationMessages "fn f(g: &fn(q: affine qbit) -> linear qbit) {}" `shouldBe` Right []

  -- The parser rejects a qualifier written directly after `&`; one inside
  -- parentheses is left to post-parse validation.
  test "a quantum usage qualifier on a parenthesized referenced qbit is rejected" $
    validationMessages "fn f(q: &(affine qbit)) {}" `shouldBe` Right [behindReferenceAt (1, 11) "affine"]

  test "a quantum usage qualifier in nested parentheses behind a reference is rejected" $
    validationMessages "fn f(q: &((linear qbit))) {}" `shouldBe` Right [behindReferenceAt (1, 12) "linear"]

  test "a quantum usage qualifier in a referenced one-element tuple is rejected" $
    validationMessages "fn f(q: &(affine qbit,)) {}" `shouldBe` Right [behindReferenceAt (1, 11) "affine"]

  test "every quantum usage qualifier behind one reference is rejected" $
    validationMessages "fn f(p: &(affine qbit, linear qbit)) {}" `shouldBe`
      Right [behindReferenceAt (1, 11) "affine", behindReferenceAt (1, 24) "linear"]

  test "a quantum usage qualifier behind a reference in a return type is rejected" $
    validationMessages "fn f() -> &[linear qbit; 2] {}" `shouldBe` Right [behindReferenceAt (1, 13) "linear"]

  test "a quantum usage qualifier behind a reference in a cast is rejected" $
    validationMessages "fn f() { let x = y as &[affine qbit]; }" `shouldBe`
      Right [behindReferenceAt (1, 25) "affine"]

  test "a quantum usage qualifier behind a reference in a function type parameter is rejected" $
    validationMessages "fn f(g: fn(qs: &[affine qbit]) -> qbit) {}" `shouldBe`
      Right [behindReferenceAt (1, 18) "affine"]

  test "a quantum usage qualifier behind a reference in a constant type is rejected" $
    validationMessages "const C: &[affine qbit; 1] = c;" `shouldBe` Right [behindReferenceAt (1, 12) "affine"]

  test "quantum usage qualifiers in a function type inside a referenced tuple are allowed" $
    validationMessages "fn f(g: &(i32, fn(q: affine qbit) -> qbit)) {}" `shouldBe` Right []

  test "a quantum usage qualifier on a qbit array element repeated in a let is rejected" $
    validationMessages "fn f() {let affine qs: [linear qbit; 2] = qalloc(2);}" `shouldBe`
      Right [repeatedQualifierAt (1, 25) "linear" "affine"]

  test "errors in a let annotation are reported in source order" $
    validationMessages "fn f() { let linear x: (&mut [qbit], affine qbit) = p; }" `shouldBe`
      Right [mutQbitReferenceAt (1, 25), repeatedQualifierAt (1, 38) "affine" "linear"]

  test "qualifiers behind an outer and a nested reference are reported in source order" $
    validationMessages "fn f() { let x: (&(&[affine qbit], linear qbit), i32) = p; }" `shouldBe`
      Right [behindReferenceAt (1, 22) "affine", behindReferenceAt (1, 36) "linear"]

  test "qualifiers behind references in a constant type are reported in source order" $
    validationMessages "const C: &(&[affine qbit], linear qbit) = c;" `shouldBe`
      Right [behindReferenceAt (1, 14) "affine", behindReferenceAt (1, 28) "linear"]

  test "a signed suffix on a parenthesized array type length is rejected" $
    validationMessages "fn f(qs: [qbit; (3i8)]) {}" `shouldBe` Right [nonUsizeLengthAt (1, 18) "i8"]

  test "a signed suffix on a doubly parenthesized repeated array length is rejected" $
    validationMessages "fn f() {let xs = [0; ((3i8))];}" `shouldBe`
      Right [nonUsizeLengthAt (1, 24) "i8"]

  test "a u8 array length is rejected regardless of its value" $
    validationMessages "fn f(qs: [qbit; 256u8]) {}" `shouldBe` Right [nonUsizeLengthAt (1, 17) "u8"]

  test "usize and missing array length suffixes are accepted" $
    validationMessages ("fn f(qs: [qbit; 3usize], rs: [qbit; 0x2_usize], ss: " ++
                        "[qbit; 4], ts: [qbit; 3usize]) {let xs = [0; 4usize]; let ys = " ++
                        "[0; 0x5_usize];}") `shouldBe`
      Right []

  test "usize maximum is a valid count before object layout is checked" $
    validationMessages ("fn f(qs: [(); 18446744073709551615usize], rs: " ++
                        "[qbit; (0xff_usize)]) {let xs = [0; 65535usize]; let ys = " ++
                        "[(); 18446744073709551615usize];}") `shouldBe`
      Right []

  test "an array type length too large for usize is rejected" $
    validationMessages "fn f(qs: [qbit; 18446744073709551616usize]) {}" `shouldBe`
      Right [messageAt (1, 17) ("the array length `18446744073709551616usize` does not fit in " ++
                                "`usize`, whose largest value is 18446744073709551615")]

  testEach "every fixed-width integer suffix is rejected on an array length"
    (\suffix => validationMessages "fn f(xs: [(); 1\{suffix}]) {}")
    (map (\suffix => (suffix, Right [nonUsizeLengthAt (1, 15) suffix]))
      ["i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32", "u64", "u128"])

  testEach "a non-usize suffix on a repeat count is rejected"
    (\count => validationMessages "fn f() {let xs = [0; \{count}];}")
    [ ("0x2_i128", Right [nonUsizeLengthAt (1, 22) "i128"])
    , ("0x1_0000_u16", Right [nonUsizeLengthAt (1, 22) "u16"])
    , ("3u64", Right [nonUsizeLengthAt (1, 22) "u64"])
    ]

  test "an explicit cast to usize in a length is left for typing" $
    validationMessages "fn f(xs: [i32; 3u64 as usize]) {let ys = [0; 3u8 as usize];}" `shouldBe`
      Right []

  test "break outside a loop is rejected after parsing" $
    validationMessages "fn f() {break;}" `shouldBe`
      Right [messageAt (1, 9) "`break` found outside of a loop"]

  test "continue outside a loop is rejected after parsing" $
    validationMessages "fn f() {continue;}" `shouldBe`
      Right [messageAt (1, 9) "`continue` found outside of a loop"]

  -- As in Rust, the iterable of a `for` runs before its loop, and the condition
  -- of a `while` can jump out of no loop at all.
  test "a break in the iterable of a for leaves only a loop around the for" $
    (validationMessages "fn f() { loop { for i in break { } } }", validationMessages "fn f() { for i in break { } }") `shouldBe`
      (Right [], Right [messageAt (1, 19) "`break` found outside of a loop"])

  -- One message shows that the block is validated, and validated once.
  test "a break in a block inside a dereference target is rejected once" $
    validationMessages "fn f() { *{ break; r } = 1; }" `shouldBe`
      Right [messageAt (1, 13) "`break` found outside of a loop"]

  test "a break in each part of an indexed, tuple index or field expression is rejected" $
    ( validationMessages "fn f() { let x = { break; a }[{ break; 0 }]; }"
    , validationMessages "fn f() { let x = { break; t }.0; }"
    , validationMessages "fn f() { let x = { break; s }.field; }"
    ) `shouldBe`
      ( Right [messageAt (1, 20) "`break` found outside of a loop", messageAt (1, 33) "`break` found outside of a loop"]
      , Right [messageAt (1, 20) "`break` found outside of a loop"]
      , Right [messageAt (1, 20) "`break` found outside of a loop"]
      )

  test "return in a constant initializer is rejected after parsing" $
    validationMessages "const N: i64 = return 4;" `shouldBe`
      Right [messageAt (1, 16) "`return` found outside of a function body"]

  -- An array length and a repeat count are constant expressions, so neither
  -- the enclosing function body nor an enclosing loop counts inside them.
  test "return in an array length of a parameter type is rejected" $
    validationMessages "fn f(a: [i32; return 3]) {}" `shouldBe` Right [jumpOutOfArrayLengthAt (1, 15) "return"]

  test "return in an array length of a let annotation is rejected" $
    validationMessages "fn f() { let a: [i32; return 3] = [1, 2, 3]; }" `shouldBe`
      Right [jumpOutOfArrayLengthAt (1, 23) "return"]

  test "return in a repeat count is rejected" $
    validationMessages "fn f() { let a = [0; return 1]; }" `shouldBe`
      Right [jumpOutOfArrayLengthAt (1, 22) "return"]

  test "break in a repeat count inside a loop is rejected" $
    validationMessages "fn f() { loop { let a = [0; { break; 2 }]; } }" `shouldBe`
      Right [jumpOutOfArrayLengthAt (1, 31) "break"]

  test "continue in an array length inside a loop is rejected" $
    validationMessages "fn f() { loop { let a: [i32; { continue; 2 }] = [1, 2]; } }" `shouldBe`
      Right [jumpOutOfArrayLengthAt (1, 32) "continue"]

  test "a loop inside a repeat count may be left with break" $
    validationMessages "fn f() { let a = [0; loop { break 2; }]; }" `shouldBe` Right []

  test "return in a loop inside a repeat count is rejected" $
    validationMessages "fn f() { let a = [0; loop { return 2; }]; }" `shouldBe`
      Right [jumpOutOfArrayLengthAt (1, 29) "return"]

  test "a repeated attribute name is rejected after parsing" $
    validationMessages "#[qasm_gate]\n#[qasm_gate]\nfn f(q: qbit) {}" `shouldBe`
      Right [duplicateAttributeAt (2, 1) "qasm_gate"]

  test "two distinct known attributes together are rejected after parsing" $
    validationMessages "#[qasm_gate]\n#[qasm_def]\nfn f(q: qbit) {}" `shouldBe`
      Right [conflictingAttributeAt (2, 1) "qasm_def"]

  test "a repeated qasm_def attribute is rejected after parsing" $
    validationMessages "#[qasm_def]\n#[qasm_def]\nfn f(q: qbit) {}" `shouldBe`
      Right [duplicateAttributeAt (2, 1) "qasm_def"]

  test "qasm_gate after qasm_def is rejected after parsing" $
    validationMessages "#[qasm_def]\n#[qasm_gate]\nfn f(q: qbit) {}" `shouldBe`
      Right [conflictingAttributeAt (2, 1) "qasm_gate"]

  testEach "a repeated attribute is rejected whatever its string arguments"
    (\attributes => validationMessages "\{attributes}\nfn f(q: qbit) {}")
    [ ("#[qasm_gate(\"a\")]\n#[qasm_gate(\"b\")]", Right [duplicateAttributeAt (2, 1) "qasm_gate"])
    , ("#[qasm_gate(\"a\")]\n#[qasm_gate(\"a\")]", Right [duplicateAttributeAt (2, 1) "qasm_gate"])
    , ("#[qasm_gate]\n#[qasm_gate(\"b\")]", Right [duplicateAttributeAt (2, 1) "qasm_gate"])
    , ("#[qasm_def(\"a\")]\n#[qasm_def]", Right [duplicateAttributeAt (2, 1) "qasm_def"])
    , ("#[qasm_def(\"a\")]\n#[qasm_def(\"b\")]", Right [duplicateAttributeAt (2, 1) "qasm_def"])
    ]

  testEach "qasm_gate and qasm_def together are rejected whatever their string arguments"
    (\attributes => validationMessages "\{attributes}\nfn f(q: qbit) {}")
    [ ("#[qasm_gate(\"a\")]\n#[qasm_def(\"b\")]", Right [conflictingAttributeAt (2, 1) "qasm_def"])
    , ("#[qasm_gate]\n#[qasm_def(\"b\")]", Right [conflictingAttributeAt (2, 1) "qasm_def"])
    , ("#[qasm_def(\"a\")]\n#[qasm_gate]", Right [conflictingAttributeAt (2, 1) "qasm_gate"])
    , ("#[qasm_def]\n#[qasm_gate(\"b\")]", Right [conflictingAttributeAt (2, 1) "qasm_gate"])
    ]

  test "a repeated attribute and a conflicting one are both rejected" $
    validationMessages "#[qasm_gate]\n#[qasm_gate]\n#[qasm_def]\nfn f(q: qbit) {}" `shouldBe`
      Right [duplicateAttributeAt (2, 1) "qasm_gate", conflictingAttributeAt (3, 1) "qasm_def"]

  test "a repeated qasm_gate attribute does not skip the qasm_gate signature rules" $
    validationMessages "#[qasm_gate]\n#[qasm_gate]\nfn f() -> bit {}" `shouldBe`
      Right [ duplicateAttributeAt (2, 1) "qasm_gate"
            , qasmGateWithoutQbitParameterAt (3, 4)
            , qasmGateNonUnitReturnTypeAt (3, 11) ]

  test "qasm_gate conflicting with qasm_def does not skip the qasm_gate signature rules" $
    validationMessages "#[qasm_def]\n#[qasm_gate]\nfn f(xs: [qbit; 2]) {}" `shouldBe`
      Right [ conflictingAttributeAt (2, 1) "qasm_gate"
            , qasmGateInvalidParameterTypeAt (3, 10) ]

  -- Repeated names, constant patterns included, are reported by name resolution.
  testEach "repeated names pass post-parse validation" validationMessages $ map (\sourceText => (sourceText, Right []))
    [ "fn f(x: i32, x: i32) {}"
    , "fn f() {let (x, x) = pair;}"
    , "fn f() {let ((x, y), (z, x)) = value;}"
    , "fn f() {let (x, [y, x]) = value;}"
    , "const U: () = (); fn f(U: (), U: ()) {let (U, U) = ((), ());}"
    , "const U: () = (); fn f() {for U in [()] {} for U in [()] {}}" ]

  test "repeated parameter names do not skip type validation" $
    validationMessages "fn f(x: &mut qbit, x: &mut qbit) {}" `shouldBe`
      Right [mutQbitReferenceAt (1, 9), mutQbitReferenceAt (1, 23)]

  test "a control basis matching the number of controls is accepted" $
    validationMessages "fn f() {ctrl(q0, q1).on(bs\"10\").apply(H)(q2);}" `shouldBe` Right []

  test "a missing control basis is accepted" $
    validationMessages "fn f() {ctrl(q0, q1).apply(H)(q2); ctrl(q0) {H(q1);}}" `shouldBe` Right []

  test "a control basis shorter than the callable controls is rejected" $
    validationMessages "fn f() {ctrl(q0, q1).on(bs\"1\").apply(H)(q2);}" `shouldBe`
      Right [messageAt (1, 25) ("control basis contains 1 states, but the control expression " ++
                                "has 2 control qbits")]

  test "a control basis longer than the block controls is rejected" $
    validationMessages "fn f() {ctrl(q0).on(bs\"10\") {H(q1);}}" `shouldBe`
      Right [messageAt (1, 21) ("control basis contains 2 states, but the control expression " ++
                                "has 1 control qbits")]

  testSignaturesUnderAttribute "qasm_gate" "an omitted or explicit unit return type of a qasm_gate function is accepted"
    ["fn g(q: qbit) {}", "fn g(q: qbit) -> () {}", "fn g(q: qbit) -> (()) {}"]
    []

  testSignaturesUnderAttribute "qasm_gate" "a non-unit return type of a qasm_gate function is rejected"
    (map (\returnType => "fn g(q: qbit) -> \{returnType} {}") ["bit", "qbit", "((),)"])
    [qasmGateNonUnitReturnTypeAt (2, 18)]

  -- A separate scalar qubit satisfies the minimum-qubit rule in these cases.
  testSignaturesUnderAttribute "qasm_gate" "a qasm_gate parameter of any other type is rejected"
    (map (\parameterType => "fn g(q: qbit, x: \{parameterType}) {}")
      ["i32", "f64", "bit", "param", "()", "CustomType", "(qbit,)", "(qbit, qbit)"])
    [qasmGateInvalidParameterTypeAt (2, 18)]

  testSignaturesUnderAttribute "qasm_gate" "a qasm_gate reference parameter to anything but a qbit is rejected"
    (map (\parameterType => "fn g(q: qbit, x: \{parameterType}) {}") ["&angle32", "&angle64", "&(&qbit)"])
    [qasmGateInvalidParameterTypeAt (2, 18)]

  testSignaturesUnderAttribute "qasm_gate" "a qasm_gate array or slice parameter of qbits or angles is rejected"
    (map (\parameterType => "fn g(q: qbit, x: \{parameterType}) {}")
      ["[qbit; 2]", "[angle32; 2]", "[angle64; 2]", "[&qbit; 2]", "&[qbit; 2]", "&[qbit]", "&[angle64]"])
    [qasmGateInvalidParameterTypeAt (2, 18)]

  testSignaturesUnderAttribute "qasm_gate" "a qasm_gate array or tuple parameter of qualified qbits is rejected"
    (map (\parameterType => "fn g(q: qbit, x: \{parameterType}) {}")
      ["[linear qbit; 2]", "[affine qbit; 2]", "(affine qbit, linear qbit)"])
    [qasmGateInvalidParameterTypeAt (2, 18)]

  testSignaturesUnderAttribute "qasm_gate" "a qasm_gate function with a single qbit parameter is accepted"
    (map (\qbitType => "fn g(q: \{qbitType}) {}") ["qbit", "&qbit", "linear qbit", "affine qbit"])
    []

  testSignaturesUnderAttribute "qasm_gate" "a qasm_gate function with several qbit parameters and no angles is accepted"
    ["fn g(q: qbit, r: &qbit) {}", "fn g(q: (affine qbit), r: (linear qbit)) {}"]
    []

  testSignaturesUnderAttribute "qasm_gate" "a qasm_gate function without parameters is rejected"
    ["fn g() {}"]
    [qasmGateWithoutQbitParameterAt (2, 4)]

  testSignaturesUnderAttribute "qasm_gate" "a qasm_gate function whose intended qubit parameter is invalid is not also reported for a missing qubit"
    ["fn g(qs: &[qbit]) {}", "fn g(qs: [qbit; 2], theta: angle32) {}"]
    [qasmGateInvalidParameterTypeAt (2, 10)]

  testSignaturesUnderAttribute "qasm_gate" "a qasm_gate function with only angle parameters is rejected"
    ["fn g(theta: angle32, phi: angle32) {}", "fn g(theta: angle64) {}"]
    [qasmGateWithoutQbitParameterAt (2, 4)]

  testSignaturesUnderAttribute "qasm_gate" "a qasm_gate function with one angle parameter of either width is accepted"
    ["fn g(theta: (angle32), q: &(qbit)) {}", "fn g(theta: angle64, q: affine qbit) {}"]
    []

  testSignaturesUnderAttribute "qasm_gate" "a qasm_gate function with several angle parameters of one width is accepted"
    [ "fn g(theta: angle32, q: qbit, phi: angle32, r: &qbit) {}"
    , "fn g(q: &qbit, theta: angle64, phi: angle64) {}" ]
    []

  testSignaturesUnderAttribute "qasm_gate" "a qasm_gate angle64 parameter after an angle32 parameter is rejected"
    ["fn g(theta: angle32, phi: angle64, q: qbit) {}"]
    [qasmGateMixedAngleWidthsAt (2, 27) "angle32" "angle64"]

  testSignaturesUnderAttribute "qasm_gate" "every qasm_gate angle32 parameter after a first angle64 parameter is rejected"
    ["fn g(a: angle64, q: qbit, b: angle32, c: angle64, d: angle32) {}"]
    [ qasmGateMixedAngleWidthsAt (2, 30) "angle64" "angle32"
    , qasmGateMixedAngleWidthsAt (2, 54) "angle64" "angle32" ]

  testSignaturesUnderAttribute "qasm_gate" "qasm_gate signature errors are reported in source order"
    ["fn g(x: i32, a: angle32, b: angle64, y: bit) -> bit {}"]
    [ qasmGateInvalidParameterTypeAt (2, 9)
    , qasmGateMixedAngleWidthsAt (2, 29) "angle32" "angle64"
    , qasmGateInvalidParameterTypeAt (2, 41)
    , qasmGateNonUnitReturnTypeAt (2, 49) ]

  testSignaturesUnderAttribute "qasm_gate" "qasm_gate and general signature errors are reported together in source order"
    ["fn g(q: &mut qbit, x: i32) -> bit {}"]
    [mutQbitReferenceAt (2, 9), qasmGateInvalidParameterTypeAt (2, 23), qasmGateNonUnitReturnTypeAt (2, 31)]

  testSignaturesUnderAttribute "qasm_gate" "a qasm_gate qbit reference parameter with a qualifier is rejected only for the qualifier"
    ["fn g(q: &(affine qbit)) {}"]
    [behindReferenceAt (2, 11) "affine"]

  testSignaturesUnderAttribute "qasm_gate" "a qasm_gate mutable qbit reference parameter with a qualifier is rejected only for the mut and the qualifier"
    ["fn g(q: &mut (linear qbit)) {}"]
    [mutQbitReferenceAt (2, 9), behindReferenceAt (2, 15) "linear"]

  testSignaturesUnderAttribute "qasm_gate" "a mutable qbit reference parameter of a qasm_gate function is rejected only as a mutable reference"
    ["fn g(q: &mut qbit) {}"]
    [mutQbitReferenceAt (2, 9)]

  test "qasm_gate signature rules do not apply to other functions" $
    validationMessages "#[qasm_def]\nfn g(xs: [qbit; 2], n: i32) -> bit {}\nfn h() -> bit {}" `shouldBe`
      Right []

  -- qasm_def signatures: each rule is tested on its own, with every other rule
  -- satisfied, and with the attribute written with and without a name.
  testSignaturesUnderAttribute "qasm_def" "a qasm_def parameter of a scalar or unit type is accepted"
    (map (\parameterType => "fn d(x: \{parameterType}) {}")
      [ "bit", "qbit", "bool", "i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32", "u64", "u128"
      , "f32", "f64", "angle32", "angle64", "linear qbit", "affine qbit", "()", "(bit)" ])
    []

  testSignaturesUnderAttribute "qasm_def" "a qasm_def array parameter of a scalar type is accepted"
    (map (\parameterType => "fn d(x: \{parameterType}) {}")
      [ "[bit; 2]", "[qbit; 3]", "[affine qbit; 2]", "[linear qbit; 2]", "[angle64; N]", "[u128; 1]"
      , "[(f32); 2]" ])
    []

  testSignaturesUnderAttribute "qasm_def" "a qasm_def reference parameter to a qbit or a qbit array is accepted"
    (map (\parameterType => "fn d(x: \{parameterType}) {}") ["&qbit", "&[qbit; 2]", "&(qbit)", "&[(qbit); N]"])
    []

  testSignaturesUnderAttribute "qasm_def" "a qasm_def function with any number of parameters is accepted"
    [ "fn d() {}"
    , "fn d(q: qbit) -> bit {}"
    , "fn d(q: &qbit, r: [qbit; 2], theta: angle32, n: i64, flag: bool, xs: [f64; 4]) -> [bit; 3] {}" ]
    []

  testSignaturesUnderAttribute "qasm_def" "a qasm_def parameter of any other type is rejected"
    (map (\parameterType => "fn d(q: qbit, x: \{parameterType}) {}")
      ["usize", "param", "(bit, bit)", "(bit,)", "CustomType", "fn(q: qbit) -> qbit", "[qbit]"])
    [qasmDefInvalidParameterTypeAt (2, 18)]

  testSignaturesUnderAttribute "qasm_def" "a qasm_def reference parameter to anything but a qbit or a qbit array is rejected"
    (map (\parameterType => "fn d(q: qbit, x: \{parameterType}) {}")
      ["&bit", "&mut i32", "&[bit; 2]", "&[qbit]", "&(qbit, qbit)", "&[[qbit; 2]; 2]", "&(&qbit)"])
    [qasmDefInvalidParameterTypeAt (2, 18)]

  testSignaturesUnderAttribute "qasm_def" "a qasm_def array parameter of anything but a scalar type is rejected"
    (map (\parameterType => "fn d(q: qbit, x: \{parameterType}) {}")
      ["[(); 2]", "[[bit; 2]; 2]", "[usize; 2]", "[&qbit; 2]", "[(bit, bit); 2]"])
    [qasmDefInvalidParameterTypeAt (2, 18)]

  testSignaturesUnderAttribute "qasm_def" "a mutable qbit reference parameter of a qasm_def function is rejected only as a mutable reference"
    ["fn d(q: &mut qbit) {}", "fn d(q: &mut [qbit; 2]) {}"]
    [mutQbitReferenceAt (2, 9)]

  testSignaturesUnderAttribute "qasm_def" "a qasm_def qbit array reference parameter with a qualifier is rejected only for the qualifier"
    ["fn d(qs: &[affine qbit; 2]) {}"]
    [behindReferenceAt (2, 12) "affine"]

  testSignaturesUnderAttribute "qasm_def" "qasm_def qbit references with qualifiers are rejected only for the qualifiers"
    ["fn d(q: &(linear qbit)) -> &[affine qbit; 2] {}"]
    [behindReferenceAt (2, 11) "linear", behindReferenceAt (2, 30) "affine"]

  testSignaturesUnderAttribute "qasm_def" "a qasm_def return type of an accepted type is accepted"
    (map (\returnType => "fn d(q: qbit) -> \{returnType} {}")
      ["bit", "qbit", "affine qbit", "angle64", "u8", "()", "[bit; 2]", "[qbit; 2]", "&qbit", "&[qbit; 2]"])
    []

  testSignaturesUnderAttribute "qasm_def" "a qasm_def return type of any other type is rejected"
    (map (\returnType => "fn d(q: qbit) -> \{returnType} {}")
      ["(bit, bit)", "(bit,)", "usize", "param", "&bit", "[(); 2]", "[[bit; 2]; 2]"])
    [qasmDefInvalidReturnTypeAt (2, 18)]

  testSignaturesUnderAttribute "qasm_def" "qasm_def signature errors are reported in source order"
    ["fn d(a: usize, b: bit, c: &bit) -> (bit, bit) {}"]
    [ qasmDefInvalidParameterTypeAt (2, 9)
    , qasmDefInvalidParameterTypeAt (2, 27)
    , qasmDefInvalidReturnTypeAt (2, 36) ]

  testSignaturesUnderAttribute "qasm_def" "qasm_def and general signature errors are reported together in source order"
    ["fn bad(q: &mut qbit, x: usize) {}"]
    [mutQbitReferenceAt (2, 11), qasmDefInvalidParameterTypeAt (2, 25)]

  test "a repeated qasm_def attribute does not skip the qasm_def signature rules" $
    validationMessages "#[qasm_def]\n#[qasm_def]\nfn f(x: &bit) {}" `shouldBe`
      Right [duplicateAttributeAt (2, 1) "qasm_def", qasmDefInvalidParameterTypeAt (3, 9)]

  test "qasm_gate together with qasm_def gets the signature rules of both" $
    validationMessages "#[qasm_gate]\n#[qasm_def]\nfn f(q: &qbit, x: usize) -> bit {}" `shouldBe`
      Right [ conflictingAttributeAt (2, 1) "qasm_def"
            , qasmGateInvalidParameterTypeAt (3, 19)
            , qasmDefInvalidParameterTypeAt (3, 19)
            , qasmGateNonUnitReturnTypeAt (3, 29) ]

  test "qasm_def signature rules do not apply to other functions" $
    validationMessages ("fn f(x: usize, r: &bit) -> (bit, bit) {}\n" ++
                        "#[qasm_gate]\nfn g(theta: angle32, q: &qbit) {}") `shouldBe`
      Right []

  test "valid contextual forms pass post-parse validation" $
    validationMessages ("fn f(x: &mut i32) {loop {break;} while ready {continue;} " ++
                        "return}") `shouldBe`
      Right []
