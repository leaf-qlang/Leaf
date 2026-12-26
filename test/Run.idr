module Run

import Data.String
import System

import Backend.OpenQasm3CircuitProgramTest
import Backend.OpenQasm3UnitaryGateSerializerTest
import Backend.OpenQasm3SingleGateProgramTest
import DSL.AngleCompileTimeTest
import DSL.AngleExpressionCompileTimeTest
import DSL.CircuitBuilderCompileTimeTest
import DSL.CircuitCompileTimeTest
import DSL.GatesCompileTimeTest
import DSL.Transformations.AdjointCompileTimeTest
import DSL.Transformations.CircuitInversionCompileTimeTest
import DSL.WireDeletionCompileTimeTest
import DSL.WiresCompileTimeTest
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
import TypeChecker.ArrayValueTest
import TypeChecker.ConstEligibilityTest
import TypeChecker.ConstEvalMachineTest
import TypeChecker.ConstEvalTest
import TypeChecker.EffectLatticeTest
import TypeChecker.InferenceVariableTest
import TypeChecker.NumericTest
import TypeChecker.Phases.BodyCheckTest
import TypeChecker.Phases.KnownValuesCheckTest
import TypeChecker.Phases.SignatureCheckTest
import TypeChecker.TcTypeTest
import TypeChecker.TypeTranslationTest
import Utils.ASTDebugPrinterTest
import Utils.ASTPrettyPrinterTest
import Validator.PostParseValidationTest

suites : List (String, IO Bool)
suites =
  [ ("Lexer.LexerTest", runLexerTests)
  , ("Lexer.UnicodeNormalizationTest", runUnicodeNormalizationTests)
  , ("Backend.OpenQasm3UnitaryGateSerializerTest", runOpenQasm3UnitaryGateSerializerTests)
  , ("Backend.OpenQasm3SingleGateProgramTest", runOpenQasm3SingleGateProgramTests)
  , ("Backend.OpenQasm3CircuitProgramTest", runOpenQasm3CircuitProgramTests)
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
  , ("TypeChecker.TcTypeTest", runTcTypeTests)
  , ("TypeChecker.InferenceVariableTest", runInferenceVariableTests)
  , ("TypeChecker.EffectLatticeTest", runEffectLatticeTests)
  , ("TypeChecker.TypeTranslationTest", runTypeTranslationTests)
  , ("TypeChecker.Phases.SignatureCheckTest", runSignatureCheckTests)
  , ("TypeChecker.Phases.BodyCheckTest", runBodyCheckTests)
  , ("TypeChecker.ConstEligibilityTest", runConstEligibilityTests)
  , ("TypeChecker.ArrayValueTest", runArrayValueTests)
  , ("TypeChecker.ConstEvalMachineTest", runConstEvalMachineTests)
  , ("TypeChecker.ConstEvalTest", runConstEvalTests)
  , ("TypeChecker.Phases.KnownValuesCheckTest", runKnownValuesCheckTests)
--  , ("Examples.CompileCodeExamplesTest", runCompileCodeExamplesTests)
  ]

||| Runs every suite, even after one fails, and then compiles the examples.
main : IO ()
main = do
  suiteResults <- for suites $ \(suiteName, runSuite) => do
    putStrLn "== \{suiteName} =="
    suitePassed <- runSuite
    pure (suiteName, suitePassed)
-- TODO uncomment once typechecker is complete
--  Right () <- discoverAndCompileExamples
--    | Left errorMessage => do
--        putStrLn errorMessage
--        exitFailure
  case map fst (filter (not . snd) suiteResults) of
    [] => putStrLn (coloredText {colorCode = "94"} {text = "All tests completed."})  -- light blue
    failedSuiteNames => do
      putStrLn (coloredText {colorCode = "38;5;169"} {text = "Failing suites: \{joinBy ", " failedSuiteNames}"})  -- pink
      exitFailure
