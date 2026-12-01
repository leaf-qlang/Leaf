module Run

import Data.String
import System

import Backend.OpenQasm3SerializerTest
import DSL.CircuitInverseCompileTimeTest
import DSL.CircuitInverseSupportCompileTimeTest
import DSL.CircuitInverseSupportTest
import DSL.CircuitMonadicStyleCompileTimeTest
import DSL.CircuitRenamingCompileTimeTest
import DSL.CircuitRenamingTest
import DSL.GateAndCircuitFunctionsCompileTimeTest
import DSL.GatesCompileTimeTest
import DSL.IntrinsicProofsCompileTimeTest
import DSL.RadiansArithmeticTest
import DSL.RadiansCompileTimeTest
import DSL.RadiansTest
import DSL.ReduceModulo4PiTest
import DSL.WireProofsCompileTimeTest
import DSL.WireProofsTest
import Examples.CompileCodeExamples
import Examples.CompileCodeExamplesTest
import Desugarer.DesugaringTest
import TestFramework
import Lexer.LexerTest
import Lexer.UnicodeNormalizationTest
import Parser.ExpressionParseTest
import Parser.FunctionParseTest
import Parser.TopModuleParseTest
import ScopeAndNameResolution.PreludeTest
import ScopeAndNameResolution.ResolveTest
import ScopeAndNameResolution.ValidationTest
import TypeChecker.InferenceVariableTest
import TypeChecker.NumericTest
import TypeChecker.Phases.BodyCheckTest
import TypeChecker.Phases.SignatureCheckTest
import TypeChecker.TypeTranslationTest
import Utils.ASTDebugPrinterTest
import Utils.ASTPrettyPrinterTest
import Validator.PostParseValidationTest

suites : List (String, IO Bool)
suites =
  [ ("Lexer.LexerTest", runLexerTests)
  , ("Lexer.UnicodeNormalizationTest", runUnicodeNormalizationTests)
  , ("Backend.OpenQasm3SerializerTest", runSerializerTests)
  , ("DSL.ReduceModulo4PiTest", runReduceModulo4PiTests)
  , ("DSL.RadiansArithmeticTest", runRadiansArithmeticTests)
  , ("Parser.ExpressionParseTest", runExpressionParseTests)
  , ("Utils.ASTDebugPrinterTest", runASTDebugPrinterTests)
  , ("Utils.ASTPrettyPrinterTest", runASTPrettyPrinterTests)
  , ("Parser.FunctionParseTest", runFunctionParseTests)
  , ("Parser.TopModuleParseTest", runTopModuleParseTests)
  , ("Validator.PostParseValidationTest", runPostParseValidationTests)
  , ("Desugarer.DesugaringTest", runDesugaringTests)
  , ("ScopeAndNameResolution.ResolveTest", runSymbolAndScopeResolutionTests)
  , ("ScopeAndNameResolution.PreludeTest", runPreludeFunctionsResolutionTests)
  , ("ScopeAndNameResolution.ValidationTest", runResolutionValidationTests)
  , ("TypeChecker.NumericTest", runNumericTests)
  , ("TypeChecker.InferenceVariableTest", runInferenceVariableTests)
  , ("TypeChecker.TypeTranslationTest", runTypeTranslationTests)
  , ("TypeChecker.Phases.SignatureCheckTest", runSignatureCheckTests)
  , ("TypeChecker.Phases.BodyCheckTest", runBodyCheckTests)
  , ("Examples.CompileCodeExamplesTest", runCompileCodeExamplesTests)
  ]

||| Runs every suite, even after one fails, and then compiles the examples.
main : IO ()
main = do
  suiteResults <- for suites $ \(suiteName, runSuite) => do
    putStrLn "== \{suiteName} =="
    suitePassed <- runSuite
    pure (suiteName, suitePassed)
  Right () <- discoverAndCompileExamples
    | Left errorMessage => do
        putStrLn errorMessage
        exitFailure
  case map fst (filter (not . snd) suiteResults) of
    [] => putStrLn (coloredText {colorCode = "94"} {text = "All tests completed."})  -- light blue
    failedSuiteNames => do
      putStrLn (coloredText {colorCode = "38;5;169"} {text = "Failing suites: \{joinBy ", " failedSuiteNames}"})  -- pink
      exitFailure
