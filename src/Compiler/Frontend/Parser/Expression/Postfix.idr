module Compiler.Frontend.Parser.Expression.Postfix

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Parser.CommaList
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.RuleTypes

%default total

||| Repeatedly attaches calls, indexing, fields, tuple indices, and method
||| calls to an already-parsed receiver. Every recognized postfix form builds
||| a new outer expression and recursively continues, producing a maximal
||| chain such as `values()[i].field.size()`. An unrecognized token is not an
||| error: it terminates the chain and is returned untouched to the caller.
||| Tested by: `fn postfix() {values()[i].field.size()}`.
export
parsePostfixExpression :
     {0 root : List (Bounded Token)}
  -> SurfaceExpr
  -> ExpressionRule False root
parsePostfixExpression callee smaller nodeId
    ((B (TokSym SymLParen) _) :: afterOpen)
    suffix (SA recur) =
  let (callNodeId, afterCallNodeId) = reserveNodeId nodeId
   in case succT $
             parseExpressionList SymRParen [<] smaller afterCallNodeId afterOpen
               (trans (uncons Same) suffix) recur of
        Fail0 parseError => Fail0 parseError
        Succ0 (arguments, afterArgumentsNodeId) afterArguments
              @{argumentsSuffix} =>
          let callExpression = surfaceAstNode
                (MkAstInfo callNodeId
                  (mergeSpans callee.astInfo.span
                    (sourceSpan arguments.closeBounds)))
                (ExprCall callee arguments.values)
           in succF $
                parsePostfixExpression callExpression smaller afterArgumentsNodeId
                  afterArguments (suffixWithin argumentsSuffix suffix) recur
parsePostfixExpression indexed smaller nodeId
    ((B (TokSym SymLBracket) _) :: afterOpen)
    suffix (SA recur) =
  let (indexNodeId, afterIndexNodeId) = reserveNodeId nodeId
   in case succT $
             smaller.entry CompleteExpression afterIndexNodeId afterOpen
               (trans (uncons Same) suffix) of
        Fail0 parseError => Fail0 parseError
        Succ0 (index, afterIndexExpressionNodeId) afterIndex @{indexSuffix} =>
          case afterIndex of
            (B (TokSym SymRBracket) closeBounds) :: afterClose =>
              let expression = surfaceAstNode
                    (MkAstInfo indexNodeId
                      (mergeSpans indexed.astInfo.span (sourceSpan closeBounds)))
                    (ExprPlace (PlaceIndex indexed index))
               in succF $
                    parsePostfixExpression expression smaller
                      afterIndexExpressionNodeId afterClose
                      (suffixWithin (uncons indexSuffix) suffix) recur
            (B unexpected unexpectedBounds) :: _ =>
              Fail0 (B (Expected ["]"] (describeToken unexpected)) unexpectedBounds)
            [] => Fail0 (B EOI NoBounds)
parsePostfixExpression receiver smaller nodeId
    ((B (TokSym SymDot) _) ::
     (B (TokIdent methodText) methodBounds) ::
     (B (TokSym SymLParen) _) :: afterOpen)
    suffix (SA recur) =
  let (methodNodeId, afterMethodNodeId) = reserveNodeId nodeId
      (methodName, afterNameNodeId) = makeName methodText methodBounds afterMethodNodeId
   in case succT $
             parseExpressionList SymRParen [<] smaller afterNameNodeId afterOpen
               (trans (uncons $ uncons $ uncons Same) suffix) recur of
        Fail0 parseError => Fail0 parseError
        Succ0 (arguments, afterArgumentsNodeId) afterArguments
              @{argumentsSuffix} =>
          let expression = surfaceAstNode
                (MkAstInfo methodNodeId
                  (mergeSpans receiver.astInfo.span
                    (sourceSpan arguments.closeBounds)))
                (ExprMethodCall receiver methodName arguments.values)
           in succF $
                parsePostfixExpression expression smaller afterArgumentsNodeId
                  afterArguments (suffixWithin argumentsSuffix suffix) recur
parsePostfixExpression receiver smaller nodeId
    ((B (TokSym SymDot) _) ::
     (B (TokIdent fieldText) fieldBounds) :: afterField)
    suffix (SA recur) =
  let (fieldNodeId, afterFieldNodeId) = reserveNodeId nodeId
      (fieldName, afterNameNodeId) = makeName fieldText fieldBounds afterFieldNodeId
      expression = surfaceAstNode
        (MkAstInfo fieldNodeId
          (mergeSpans receiver.astInfo.span (sourceSpan fieldBounds)))
        (ExprPlace (PlaceField receiver fieldName))
   in succF $
        parsePostfixExpression expression smaller afterNameNodeId afterField
          (suffixWithin (uncons $ uncons Same) suffix) recur
-- TODO: nested tuple indexing such as `t.0.1` does not parse yet.
--
-- The lexer uses maximal munch and has no notion of a field-access position,
-- so after `t` and `.` it reads `0.1` as one float literal. The token stream
-- is `TokIdent "t"`, `TokSym SymDot`, `TokFloatLitRaw "0.1"`, not the
-- `.0` `.1` pair this function expects. Only `.` followed by `TokIdent` (a
-- field) or `TokIntLitRaw` (a tuple index) continues the postfix chain, so
-- the chain ends after `t` and the caller reports "expected ';', but got
-- symbol .". `(t.0).1` and `t.0 .1` parse today because there the tokens
-- after each dot are plain integers.
--
-- Fix (rustc's approach): add a clause for `.` followed by `TokFloatLitRaw`.
-- Accept the raw text only when it is decimal digits, `.`, decimal digits,
-- without an exponent, a suffix or underscores (reject `t.1e2` and
-- `t.0.1f32`). Split it at the dot into two `PlaceTupleIndex` nodes, nested
-- left to right, each with its own part of the float token's source span.
--
-- The tuple-index clause below accepts any integer literal spelling, so
-- `t.0x1`, `t.1_0` and `t.0u8` parse as tuple indexes. Rust rejects them;
-- restrict tuple indexes to plain decimal digits when fixing the case above.
parsePostfixExpression receiver smaller nodeId
    ((B (TokSym SymDot) _) ::
     (B (TokIntLitRaw indexRaw) indexBounds) :: afterIndex)
    suffix (SA recur) =
  let (indexNodeId, afterIndexNodeId) = reserveNodeId nodeId
      expression = surfaceAstNode
        (MkAstInfo indexNodeId
          (mergeSpans receiver.astInfo.span (sourceSpan indexBounds)))
        (ExprPlace (PlaceTupleIndex receiver indexRaw))
   in succF $
        parsePostfixExpression expression smaller afterIndexNodeId afterIndex
          (suffixWithin (uncons $ uncons Same) suffix) recur
parsePostfixExpression callee _ nodeId tokens _ _ =
  Succ0 (callee, nodeId) tokens @{Same}
