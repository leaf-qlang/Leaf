module Main

import Data.List
import Data.String
import Text.Bounds
import System
import System.File

import Compiler.Frontend.Desugarer.Desugar
import Compiler.Frontend.Resolver.Data
import Compiler.Frontend.Resolver.ResolveScopesAndNames
import Compiler.Frontend.Resolver.Validate
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Token
import Compiler.Frontend.Lexer.Error
import Compiler.Frontend.Lexer.Lexer
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Parser
import Compiler.Frontend.Validator.PostParseValidation
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.TypeChecker.TypeCheck
import Compiler.Frontend.Tooling.ASTDebugPrinter
import Compiler.Frontend.Tooling.ASTPrettyPrinter

%default total

isOneWord : String -> Bool
isOneWord fileName =
  fileName /= "" &&
  not (any isSpace (unpack fileName))

isValidLeafFileName : String -> Bool
isValidLeafFileName fileName =
  isOneWord fileName &&
  (isSuffixOf ".lf" fileName || isSuffixOf ".rs" fileName)

printAstAndProgram : TypedModule -> IO ()
printAstAndProgram typedModule = do
  putStrLn astDebugLegend
  putStrLn "AST Tree:"
  putStrLn $ assert_total showTypedAstDebug typedModule.typeTables typedModule.ast
  putStrLn ""
  putStrLn "Parsed then Pretty Printed Program (strict):"
  putStrLn $ showSourceFileStrict typedModule.ast
  putStrLn ""
  putStrLn "Parsed then Pretty Printed Program (lax):"
  putStrLn $ showSourceFileLax typedModule.ast
  putStrLn ""

export
compileSource : (fileName : String) -> (source : String) -> Either String TypedModule
compileSource fileName source =
  case lexFile source of
    Left err => Left $ fileName ++ ": " ++ renderLexerError err
    Right tokens =>
      case parseFile fileName tokens of
        Left err => Left $ showParseError err
        Right surfaceAst =>
          case validateSourceFile surfaceAst of
            errors@(_ :: _) =>
              Left $ joinBy "\n" ("Validation errors:" :: map interpolate errors)
            [] =>
              let canonicalAst = desugarSurfaceSyntax surfaceAst
              in case resolveCanonicalSyntax canonicalAst of
                Left resolutionError => Left $ show resolutionError
                Right resolvedModule =>
                  case validateResolvedModule resolvedModule of
                    errors@(_ :: _) =>
                      Left $ joinBy "\n" $
                        "Internal scope and symbol resolution error:" ::
                        map interpolate errors ++
                        ["This is a bug in Leaf compiler, please file a bug report."]
                    [] =>
                      case typeCheck resolvedModule of
                        Left typeError => Left $ show typeError
                        Right typedModule => Right typedModule


main : IO ()
main = do
    putStrLn "Hello from Leaf!\n"
    (program :: args) <- getArgs
      | [] => putStrLn "impossible: empty argv"
    case args of
      [fileName] => case isValidLeafFileName fileName of
        False => putStrLn "Invalid filename: expected an .lf or .rs file."
        True => do
          fileResult <- assert_total readFile fileName
          case fileResult of
            Left fileErr => putStrLn $ "Failed to read \{fileName}: " ++ show fileErr
            Right sampleProgram =>
              case compileSource fileName sampleProgram of
                Left message => putStrLn message
                Right typedModule => printAstAndProgram typedModule

      _ => putStrLn "Please provide exactly one input .lf or .rs file."
