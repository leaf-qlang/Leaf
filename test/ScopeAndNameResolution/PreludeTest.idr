module ScopeAndNameResolution.PreludeTest

import Compiler.Frontend.Prelude
import Compiler.Frontend.Resolver.Data
import Compiler.Frontend.Resolver.Validate
import Compiler.Frontend.ASTData
import ScopeAndNameResolution.Helper
import ScopeAndNameResolution.PreludeTestHelper
import ScopeAndNameResolution.ResolveTestHelper

import Data.List
import Data.SnocList
import Data.SortedMap
import TestFramework

%default total

export
runPreludeFunctionsResolutionTests : IO Bool
runPreludeFunctionsResolutionTests = runTests $ Test.do
  test "prelude ownership, bindings and declaration order are complete" $
    checkSource "fn f() { sin(0.0); }" (Right . preludeLayoutProblems) `shouldBe` Right []

  test "reversed prelude declaration order is rejected" $
    (checkSource "" $ \resolvedModule => do
      Just rootScope <- pure (lookup resolvedModule.rootScopeId resolvedModule.scopeTables.scopes)
        | Nothing => Left "missing root scope"
      Just preludeScopeId <- pure rootScope.parent
        | Nothing => Left "missing prelude parent"
      Just preludeScope <- pure (lookup preludeScopeId resolvedModule.scopeTables.scopes)
        | Nothing => Left "missing prelude scope"
      let reversedScope : ScopeInfo =
            { declaredSymbolsInOrder := foldl (:<) [<] (reverse (preludeScope.declaredSymbolsInOrder <>> [])) } preludeScope
      let reversedModule : ResolvedModule =
            { scopeTables.scopes := insert preludeScopeId reversedScope resolvedModule.scopeTables.scopes } resolvedModule
      pure (preludeLayoutProblems resolvedModule, preludeLayoutProblems reversedModule))
      `shouldBe` Right ([], ["the prelude declaration order differs from everyPreludeFunction"])

  test "every specified prelude name resolves to its registered symbol" $
    checkSource """
      fn f() {
          abs; acos; asin; atan; ceil; cos; exp; floor; ln; log2; log10;
          max; min; Param; phase; round; sin; sqrt; tan; turns;
          I; X; Y; Z; H; S; SDG; T; TDG; SX; SXDG;
          RX; RY; RZ; U; U1; U2; U3;
          CNOT; CX; CY; CZ; CH; CS; CSDG; CT; CTDG; CSX; CSXDG;
          CRX; CRY; CRZ; CU; CU1; CU2; CU3;
          SWAP; RXX; RYY; RZZ; RZX; CCX; CSWAP; GPHASE; P; CP;
      }
      """ valueReferenceOrigins
      `shouldBe` Right (map (\preludeFunction => (preludeFunctionName preludeFunction, "prelude")) everyPreludeFunction)

  test "a prelude use cannot pass the origin check by targeting another prelude function" $
    (checkSource "fn f() { sin; }" $ \resolvedModule => do
      originalOrigins <- valueReferenceOrigins resolvedModule
      Just absBinding <- pure (preludeBindingNamed "abs" resolvedModule)
        | Nothing => Left "missing abs registration"
      [sinReference] <- pure (valueReferences resolvedModule)
        | _ => Left "expected one sin reference"
      let redirectedModule : ResolvedModule =
            { scopeTables.references := fromList
                [(absBinding.target, [< { target := absBinding.target } sinReference])] } resolvedModule
      pure (originalOrigins, valueReferenceOrigins redirectedModule))
      `shouldBe` Right ([("sin", "prelude")], Left "prelude use sin targets abs instead of its registered symbol")

  test "source functions shadow the prelude even before their declaration" $
    checkSource "fn f() { sin(0.0); } fn sin(x: f64) { x; }" valueReferenceOrigins
      `shouldBe` Right [("sin", "function"), ("x", "parameter")]

  test "parameter bindings shadow prelude functions" $
    checkSource "fn f(sin: i32) { sin; }" valueReferenceOrigins
      `shouldBe` Right [("sin", "parameter")]

  test "local declarations can shadow prelude quantum gates" $
    checkSource "fn f() { H; let H = 1; H; }" valueReferenceOrigins
      `shouldBe` Right [("H", "prelude"), ("H", "local")]

  test "a local initializer sees the prelude before the new binding" $
    checkSource "fn f() { let sin = sin; sin; }" valueReferenceOrigins
      `shouldBe` Right [("sin", "prelude"), ("sin", "local")]

  test "block-local shadowing does not replace the prelude outside the block" $
    checkSource "fn f() { sin; { let sin = 1; sin; } sin; }" valueReferenceOrigins
      `shouldBe` Right [("sin", "prelude"), ("sin", "local"), ("sin", "prelude")]

  test "prelude lookup still reports unknown names" $
    expectUnresolvedName "fn f() { unknown_function(); }" `shouldBe` Right "unknown_function"

  test "prelude registration does not suppress duplicate source declarations" $
    resolutionErrorOf "fn sin@first() {} fn sin@duplicate() {}"
      `shouldBe` Right (DuplicateDeclarationAt "duplicate" "first")

  test "prelude registration creates no source occurrences or locals" $
    (checkSource "" $ \resolvedModule => do
      Just rootScope <- pure (lookup resolvedModule.rootScopeId resolvedModule.scopeTables.scopes)
        | Nothing => Left "missing root scope"
      pure (length (SortedMap.toList resolvedModule.scopeTables.references),
            length (SortedMap.toList resolvedModule.scopeTables.nodeScopes),
            length (SortedMap.toList resolvedModule.scopeTables.localVarsMeta),
            length (SortedMap.toList rootScope.valueBindings),
            length (SortedMap.toList rootScope.typeBindings)))
      `shouldBe` Right (0, 1, 0, 0, 0)

  test "repeated prelude uses retain their symbol identity and use-site scopes" $
    (checkSource "fn f() { sin; { sin; } }" $ \resolvedModule => do
      [outerSinReference, innerSinReference] <- pure (valueReferences resolvedModule)
        | _ => Left "expected two sin references"
      pure $
        problemUnless (outerSinReference.target == innerSinReference.target)
          "the two sin references target different symbols" ++
        problemUnless (outerSinReference.enclosingScope /= innerSinReference.enclosingScope)
          "the inner sin reference has the outer reference's scope" ++
        problemUnless (lookup outerSinReference.occurrence.nodeId resolvedModule.scopeTables.nodeScopes == Just outerSinReference.enclosingScope)
          "the outer sin occurrence has the wrong scope mapping" ++
        problemUnless (lookup innerSinReference.occurrence.nodeId resolvedModule.scopeTables.nodeScopes == Just innerSinReference.enclosingScope)
          "the inner sin occurrence has the wrong scope mapping")
      `shouldBe` Right []

  test "resolved prelude and shadowing tables pass invariant validation" $
    traverse (\sourceText => checkSource sourceText (Right . map show . validateResolvedModule))
      [ ""
      , "fn f() { sin(0.0); cos(0.0); }"
      , "fn f() { sin(0.0); } fn sin(x: f64) { x; }"
      , "fn f() { let sin = sin; sin; }"
      ] `shouldBe` Right [[], [], [], []]

  test "a later source constant shadows a prelude function without changing its registration" $
    checkSource "fn f() { sin; } const sin: i32 = 1;" constantShadowingPreludeProblems `shouldBe` Right []
