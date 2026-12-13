module Compiler.Frontend.Parser.Attribute

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.Attribute
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.RuleTypes

%default total

||| Parses a `#[name]` or `#[name("argument")]` function attribute.
||| Tested by: `#[qasm_gate]\nfn empty() -> () {}` and
||| `#[qasm_def("qasm_subroutine_name")]\npub general fn empty() -> () {}`.
export
parseAttribute : Rule True SurfaceAttribute
parseAttribute _ [] _ = Fail0 (B EOI NoBounds)
parseAttribute nodeId
    (B (TokSym SymHash) hashBounds :: B (TokSym SymLBracket) _ ::
     B (TokIdent nameText) nameBounds ::
     B (TokSym SymRBracket) closeBounds :: remaining) _ =
  let (attributeNodeId, afterAttributeNodeId) = reserveNodeId nodeId
      (attributeName, nextNodeId) = makeName nameText nameBounds afterAttributeNodeId
      attribute = surfaceAstNode
        (MkAstInfo attributeNodeId (sourceSpan (hashBounds <+> closeBounds)))
        (MkAttributeNode attributeName Nothing)
   in Succ0 (attribute, nextNodeId) remaining
parseAttribute nodeId
    (B (TokSym SymHash) hashBounds :: B (TokSym SymLBracket) _ ::
     B (TokIdent nameText) nameBounds :: B (TokSym SymLParen) _ ::
     B (TokStringLitRaw rawText) argumentBounds :: B (TokSym SymRParen) _ ::
     B (TokSym SymRBracket) closeBounds :: remaining) _ =
  let (attributeNodeId, afterAttributeNodeId) = reserveNodeId nodeId
      (attributeName, afterNameNodeId) = makeName nameText nameBounds afterAttributeNodeId
      (argumentNodeId, nextNodeId) = reserveNodeId afterNameNodeId
      argument = surfaceAstNode
        (MkAstInfo argumentNodeId (sourceSpan argumentBounds))
        (AttributeArgumentStringLit rawText)
      attribute = surfaceAstNode
        (MkAstInfo attributeNodeId (sourceSpan (hashBounds <+> closeBounds)))
        (MkAttributeNode attributeName (Just [argument]))
   in Succ0 (attribute, nextNodeId) remaining
parseAttribute _ (B _ bounds :: _) _ =
  failWithCustomError (ParseErrorWithMessage "Malformed attribute.") bounds
