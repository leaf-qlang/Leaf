module Compiler.Frontend.Parser.Parser

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Doc
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.Item
import Compiler.Frontend.Parser.RuleTypes

%default total

||| Parses all items into a source-file AST spanning the file being parsed.
parseModule : Rule True SurfaceSourceFile
parseModule firstItemNodeId tokens acc =
    case parseItems [<] firstItemNodeId tokens acc of
        Fail0 parseError =>
            Fail0 parseError

        Succ0 (sourceFileItems, nextNodeId) remaining =>
            Succ0
                ( surfaceAstNode
                    (sourceFileInfo (MkNodeId 0 0) sourceFileItems)           -- source file node id is always 0, 0
                    (MkSourceFileNode [] sourceFileItems)                     -- inner doc comments are not yet supported
                , nextNodeId
                )
                remaining

---------------------------------------------------------------------------------------------------
-- Main entry point: parse file using the idris2-parser library's machinery from Text.Parse.Manual
---------------------------------------------------------------------------------------------------

||| Attaches a converted source span, which carries the filename, to a parser error.
||| Tested by the malformed input `fn empty(); }`.
locatedParseError : SourceFileName => Bounds -> ParseError -> Located ParseError
locatedParseError bounds parseError =
    MkLocated (sourceSpan bounds) parseError

public export
||| Runs the module parser over a token stream and returns either a located error or source file.
||| Node ID zero is reserved for the source-file node, so item allocation begins at
||| one. Parser failures are enriched with the filename here. `parseItems` consumes
||| the complete token stream whenever it succeeds, so a successful module parse
||| with leftover tokens indicates an internal parser invariant violation.
parseFile : String -> List (Bounded Token) -> Either (Located ParseError) SurfaceSourceFile
parseFile fileName tokens =
    let sourceFileName = MkSourceFileName fileName in
    case parseModule @{sourceFileName} 1 tokens suffixAcc of   -- first item node id is 1 (0 is source file node id)
        Fail0 (B parseError bounds) =>
            Left (locatedParseError @{sourceFileName} bounds parseError)

        Succ0 (sourceFile, _) [] =>
            Right sourceFile

        Succ0 _ (_ :: _) =>
            assert_total $ idris_crash
                "parseFile: parseModule function succeeded without consuming the complete token stream."
