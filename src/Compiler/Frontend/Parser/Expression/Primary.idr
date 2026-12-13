module Compiler.Frontend.Parser.Expression.Primary

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Parser.CommaList
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Expression.ControlFlow
import Compiler.Frontend.Parser.Expression.QuantumModifiers
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.RuleTypes

%default total

supportedLiteralFromToken : Token -> Maybe LiteralNode
supportedLiteralFromToken (TokIntLitRaw rawText) =
  Just (LiteralIntegerRaw rawText)
supportedLiteralFromToken (TokFloatLitRaw rawText) =
  Just (LiteralFloatRaw rawText)
supportedLiteralFromToken (TokBoolLit booleanValue) =
  Just (LiteralBoolean booleanValue)
supportedLiteralFromToken (TokStringLitRaw rawText) =
  Just (LiteralStringRaw rawText)
supportedLiteralFromToken (TokBasisStringLitRaw rawText) =
  Just (LiteralBasisStringRaw rawText)
supportedLiteralFromToken _ = Nothing

unsupportedPrimaryError : Token -> Maybe CustomParseError
unsupportedPrimaryError (TokKw KwQif) =
  Just (UnsupportedFeature "Quantum if expressions are not yet supported.")
unsupportedPrimaryError (TokKw KwMatch) =
  Just (UnsupportedFeature "Match expressions are not yet supported.")
unsupportedPrimaryError (TokKw KwQmatch) =
  Just (UnsupportedFeature "Quantum match expressions are not yet supported.")
unsupportedPrimaryError (TokKw KwSif) =
  Just (UnsupportedFeature "State if expressions are not yet supported.")
unsupportedPrimaryError (TokKw KwSmatch) =
  Just (UnsupportedFeature "State match expressions are not yet supported.")
unsupportedPrimaryError (TokKw KwSelf) =
  Just (UnsupportedFeature "Self expressions are not yet supported.")
unsupportedPrimaryError (TokByteLitRaw _) =
  Just (UnsupportedFeature "Byte literals are not yet supported.")
unsupportedPrimaryError (TokByteStringLitRaw _) =
  Just (UnsupportedFeature "Byte string literals are not yet supported.")
unsupportedPrimaryError (TokStateLit _) =
  Just (UnsupportedFeature "State literals are not yet supported.")
unsupportedPrimaryError _ = Nothing

||| Parses unit, parenthesized, and tuple expressions after their opening `(`.
parseParenOrTupleExpression :
     {0 root : List (Bounded Token)}
  -> Bounds
  -> NestedRule True SurfaceExpr root
parseParenOrTupleExpression _ _ _ [] _ _ = Fail0 (B EOI NoBounds)
parseParenOrTupleExpression openBounds _ nodeId
    ((B (TokSym SymRParen) closeBounds) :: remaining) _ _ =
  Succ0 (makeLiteralExpression LiteralUnit (openBounds <+> closeBounds) nodeId)
    remaining
parseParenOrTupleExpression openBounds smaller nodeId tokens suffix (SA recur) =
  let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId
      Succ0 (firstExpression, afterFirstNodeId) afterFirst @{firstSuffix} :=
            smaller.entry CompleteExpression afterExpressionNodeId tokens suffix
        | Fail0 parseError => Fail0 parseError
   in case afterFirst of
        (B (TokSym SymRParen) closeBounds) :: finalTokens =>
          Succ0
            (surfaceAstNode
              (MkAstInfo expressionNodeId
                (sourceSpan (openBounds <+> closeBounds)))
              (ExprParenthesized firstExpression),
             afterFirstNodeId)
            finalTokens
        (B (TokSym SymComma) _) :: afterComma =>
          let Succ0 (remainingExpressions, finalNodeId) finalTokens :=
                    succT $
                      parseExpressionTupleTail smaller afterFirstNodeId afterComma
                        (suffixWithinStrict (uncons firstSuffix) suffix) recur
              | Fail0 parseError => Fail0 parseError
           in Succ0
                (surfaceAstNode
                  (MkAstInfo expressionNodeId
                    (sourceSpan (openBounds <+> remainingExpressions.closeBounds)))
                  (ExprTuple (firstExpression ::: remainingExpressions.values)),
                 finalNodeId)
                finalTokens
        (B unexpected unexpectedBounds) :: _ =>
          Fail0 (B (Expected [",", ")"] (describeToken unexpected)) unexpectedBounds)
        [] => Fail0 (B EOI NoBounds)

||| Parses array and repeated-array expressions after their opening `[`.
parseArrayExpression :
     {0 root : List (Bounded Token)}
  -> Bounds
  -> NestedRule True SurfaceExpr root
parseArrayExpression _ _ _ [] _ _ = Fail0 (B EOI NoBounds)
parseArrayExpression openBounds _ nodeId
    ((B (TokSym SymRBracket) closeBounds) :: remaining) _ _ =
  let (expressionNodeId, nextNodeId) = reserveNodeId nodeId
      expression = surfaceAstNode
        (MkAstInfo expressionNodeId (sourceSpan (openBounds <+> closeBounds)))
        (ExprArray [])
   in Succ0 (expression, nextNodeId) remaining
parseArrayExpression openBounds smaller nodeId tokens suffix (SA recur) =
  let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId
      Succ0 (firstElement, afterFirstNodeId) afterFirst @{firstSuffix} :=
            smaller.entry CompleteExpression afterExpressionNodeId tokens suffix
        | Fail0 parseError => Fail0 parseError
   in case afterFirst of
        (B (TokSym SymRBracket) closeBounds) :: finalTokens =>
          Succ0
            (surfaceAstNode
              (MkAstInfo expressionNodeId
                (sourceSpan (openBounds <+> closeBounds)))
              (ExprArray [firstElement]),
             afterFirstNodeId)
            finalTokens
        (B (TokSym SymComma) _) :: afterComma =>
          let Succ0 (remainingElements, finalNodeId) finalTokens :=
                    succT $
                      parseArrayElements smaller afterFirstNodeId afterComma
                        (suffixWithinStrict (uncons firstSuffix) suffix) recur
              | Fail0 parseError => Fail0 parseError
           in Succ0
                (surfaceAstNode
                  (MkAstInfo expressionNodeId
                    (sourceSpan (openBounds <+> remainingElements.closeBounds)))
                  (ExprArray (firstElement :: remainingElements.values)),
                 finalNodeId)
                finalTokens
        (B (TokSym SymSemi) _) :: afterSemi =>
          let Succ0 (repeatCount, finalNodeId) afterCount :=
                    succT $
                      smaller.entry CompleteExpression afterFirstNodeId afterSemi
                        (suffixWithinStrict (uncons firstSuffix) suffix)
              | Fail0 parseError => Fail0 parseError
              (B (TokSym SymRBracket) closeBounds) :: finalTokens := afterCount
                | (B unexpected unexpectedBounds) :: _ =>
                    Fail0 (B (Expected ["]"] (describeToken unexpected)) unexpectedBounds)
                | [] => Fail0 (B EOI NoBounds)
           in Succ0
                (surfaceAstNode
                  (MkAstInfo expressionNodeId
                    (sourceSpan (openBounds <+> closeBounds)))
                  (ExprRepeatedArray firstElement repeatCount),
                 finalNodeId)
                finalTokens
        (B unexpected unexpectedBounds) :: _ =>
          Fail0 (B (Expected [",", ";", "]"] (describeToken unexpected)) unexpectedBounds)
        [] => Fail0 (B EOI NoBounds)

||| Dispatches literals, names, builtins, grouped values, collections, control
||| flow, quantum modifiers, and other primary expression forms.
||| This is where delimiter-sensitive ambiguities are resolved: `()` versus a
||| grouped expression versus a tuple, and an array literal versus
||| `[value; count]`. It creates the outer AST node before recursively parsing
||| children, so node IDs follow source-tree pre-order even when the child
||| parser is mutually recursive.
||| Tested by: `fn booleans() {true; false}`.
export
parsePrimaryExpression :
     {0 root : List (Bounded Token)}
  -> ExpressionRule True root
parsePrimaryExpression _ _ [] _ _ = Fail0 (B EOI NoBounds)
parsePrimaryExpression smaller nodeId
    ((B (TokSym SymLParen) openBounds) :: remaining) suffix (SA recur) =
  succT $
    parseParenOrTupleExpression openBounds smaller nodeId remaining
      (trans (uncons Same) suffix) recur
parsePrimaryExpression smaller nodeId
    ((B (TokSym SymLBracket) openBounds) :: remaining) suffix (SA recur) =
  succT $
    parseArrayExpression openBounds smaller nodeId remaining
      (trans (uncons Same) suffix) recur
parsePrimaryExpression smaller nodeId
    ((B (TokKw KwAdjoint) bounds) :: remaining) suffix (SA recur) =
  succT $
    parseAdjointExpression bounds smaller nodeId remaining
      (trans (uncons Same) suffix) recur
parsePrimaryExpression smaller nodeId
    ((B (TokBuiltin BuiltinCtrl) bounds) :: remaining) suffix (SA recur) =
  succT $
    parseControlExpression bounds smaller nodeId remaining
      (trans (uncons Same) suffix) recur
parsePrimaryExpression smaller nodeId tokens@((B (TokSym SymLBrace) _) :: _) suffix acc =
  parseBlockExpression smaller nodeId tokens suffix acc
parsePrimaryExpression smaller nodeId
    ((B (TokKw KwLoop) bounds) :: remaining) suffix (SA recur) =
  succT $
    parseLoopExpression bounds smaller nodeId remaining
      (trans (uncons Same) suffix) recur
parsePrimaryExpression smaller nodeId
    ((B (TokKw KwWhile) bounds) :: remaining) suffix (SA recur) =
  succT $
    parseWhileExpression bounds smaller nodeId remaining
      (trans (uncons Same) suffix) recur
parsePrimaryExpression smaller nodeId
    ((B (TokKw KwFor) bounds) :: remaining) suffix (SA recur) =
  succT $
    parseForExpression bounds smaller nodeId remaining
      (trans (uncons Same) suffix) recur
parsePrimaryExpression smaller nodeId
    ((B (TokKw KwBreak) bounds) :: remaining) suffix (SA recur) =
  succT $
    parseBreakExpression bounds smaller nodeId remaining
      (trans (uncons Same) suffix) recur
parsePrimaryExpression smaller nodeId
    ((B (TokKw KwContinue) bounds) :: remaining) suffix (SA recur) =
  succT $
    parseContinueExpression bounds smaller nodeId remaining
      (trans (uncons Same) suffix) recur
parsePrimaryExpression smaller nodeId
    ((B (TokKw KwReturn) bounds) :: remaining) suffix (SA recur) =
  succT $
    parseReturnExpression bounds smaller nodeId remaining
      (trans (uncons Same) suffix) recur
parsePrimaryExpression smaller nodeId
    ((B (TokKw KwIf) bounds) :: remaining) suffix (SA recur) =
  succT $
    parseIfExpression bounds smaller nodeId remaining
      (trans (uncons Same) suffix) recur
parsePrimaryExpression smaller nodeId
    ((B token bounds) :: remaining) _ _ =
  case token of
    TokIdent nameText =>
      case remaining of
        (B (TokSym SymLBrace) braceBounds) :: afterBrace =>
          -- In a head, which does not allow struct literals, the `{` starts
          -- the block: `for i in 0..N { … }`, `if FLAG { … }`.
          if smaller.structLiteralsAllowed && readsAsStructLiteralName nameText
            then failWithCustomError
                   (UnsupportedFeature
                     "Struct literal expressions are not yet supported.") bounds
            else Succ0 (makeNameExpression nameText bounds nodeId)
                   (B (TokSym SymLBrace) braceBounds :: afterBrace)
        (B (TokSym SymDoubleColon) _) :: _ =>
          failWithCustomError
            (UnsupportedFeature "Path expressions are not yet supported.") bounds
        _ => Succ0 (makeNameExpression nameText bounds nodeId) remaining
    TokBuiltin builtin =>
      Succ0 (makeBuiltinExpression builtin bounds nodeId) remaining
    _ =>
      case supportedLiteralFromToken token of
        Just literal =>
          Succ0 (makeLiteralExpression literal bounds nodeId) remaining
        Nothing =>
          case unsupportedPrimaryError token of
            Just parseError => failWithCustomError parseError bounds
            Nothing => Fail0 (B (Expected ["an expression"] (describeToken token)) bounds)
