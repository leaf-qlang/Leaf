module Compiler.Frontend.Parser.Pattern

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Pattern
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.RuleTypes

%default total

mutual
  ||| Parses name, wildcard, tuple, and array patterns used by `let`.
  ||| Tested by:
  ||| `fn destructure() {let (a, b, c) = (1, 2, 3); let (x, _, z) = (1, 2, 3);}`.
  export
  parsePattern : Rule True SurfacePattern
  parsePattern _ [] _ = Fail0 (B EOI NoBounds)
  parsePattern nodeId ((B TokUnderscore bounds) :: remaining) _ =
    let (patternNodeId, nextNodeId) = reserveNodeId nodeId
     in Succ0
          (surfaceAstNode (MkAstInfo patternNodeId (sourceSpan bounds))
            PatternWildcard,
           nextNodeId)
          remaining
  parsePattern nodeId ((B (TokIdent binderText) bounds) :: remaining) _ =
    let (patternNodeId, afterPatternNodeId) = reserveNodeId nodeId
        (binderName, nextNodeId) = makeName binderText bounds afterPatternNodeId
     in Succ0
          (surfaceAstNode (MkAstInfo patternNodeId (sourceSpan bounds))
            (PatternName Nothing binderName),
           nextNodeId)
          remaining
  parsePattern nodeId
      ((B (TokKw KwMut) mutBounds) ::
       (B (TokIdent binderText) nameBounds) :: remaining) _ =
    let (patternNodeId, afterPatternNodeId) = reserveNodeId nodeId
        (binderName, nextNodeId) = makeName binderText nameBounds afterPatternNodeId
     in Succ0
          (surfaceAstNode
            (MkAstInfo patternNodeId (sourceSpan (mutBounds <+> nameBounds)))
            (PatternName (Just Mutable) binderName),
           nextNodeId)
          remaining
  parsePattern _ ((B (TokKw KwMut) mutBounds) :: _) _ =
    failWithCustomError
      (ParseErrorWithMessage "`mut` must be followed by a binder name.")
      mutBounds
  parsePattern nodeId
      ((B (TokSym SymLParen) openBounds) ::
       (B (TokSym SymRParen) closeBounds) :: remaining) _ =
    let (patternNodeId, afterPatternNodeId) = reserveNodeId nodeId
        (literalNodeId, nextNodeId) = reserveNodeId afterPatternNodeId
        span = sourceSpan (openBounds <+> closeBounds)
        literal = surfaceAstNode (MkAstInfo literalNodeId span) LiteralUnit
     in Succ0
          (surfaceAstNode (MkAstInfo patternNodeId span)
            (PatternLiteral literal),
           nextNodeId)
          remaining
  parsePattern nodeId
      ((B (TokSym SymLParen) openBounds) :: remaining) (SA recur) =
    let (patternNodeId, afterPatternNodeId) = reserveNodeId nodeId
     in case succT $ parsePattern afterPatternNodeId remaining recur of
          Fail0 parseError => Fail0 parseError
          Succ0 (firstPattern, afterFirstNodeId) afterFirst =>
            case afterFirst of
              (B (TokSym SymRParen) closeBounds) :: finalTokens =>
                Succ0
                  (surfaceAstNode
                    (MkAstInfo patternNodeId
                      (sourceSpan (openBounds <+> closeBounds)))
                    (PatternParenthesized firstPattern),
                   afterFirstNodeId)
                  finalTokens
              (B (TokSym SymComma) _) :: afterComma =>
                case succT $
                       parseTuplePatternTail afterFirstNodeId afterComma recur of
                  Fail0 parseError => Fail0 parseError
                  Succ0 (remainingPatterns, finalNodeId) finalTokens =>
                    Succ0
                      (surfaceAstNode
                        (MkAstInfo patternNodeId
                          (sourceSpan (openBounds <+> remainingPatterns.closeBounds)))
                        (PatternTuple (firstPattern ::: remainingPatterns.values)),
                       finalNodeId)
                      finalTokens
              (B unexpected bounds) :: _ =>
                Fail0 (B (Expected [",", ")"] (describeToken unexpected)) bounds)
              [] => Fail0 (B EOI NoBounds)
  parsePattern nodeId
      ((B (TokSym SymLBracket) openBounds) :: remaining) (SA recur) =
    let (patternNodeId, afterPatternNodeId) = reserveNodeId nodeId
     in case succT $ parseArrayPatternElements afterPatternNodeId remaining recur of
          Fail0 parseError => Fail0 parseError
          Succ0 (elementPatterns, finalNodeId) finalTokens =>
            Succ0
              (surfaceAstNode
                (MkAstInfo patternNodeId
                  (sourceSpan (openBounds <+> elementPatterns.closeBounds)))
                (PatternArray elementPatterns.values),
               finalNodeId)
              finalTokens
  parsePattern _ ((B token bounds) :: _) _ =
    Fail0 (B (Expected ["a pattern"] (describeToken token)) bounds)

  parsePatternCommaList :
       Symbol
    -> SnocList SurfacePattern
    -> Rule True (CommaList SurfacePattern)
  parsePatternCommaList _ _ _ [] _ = Fail0 (B EOI NoBounds)
  parsePatternCommaList closingSymbol parsedPatterns nodeId
      ((B token tokenBounds) :: remaining) acc@(SA recur) =
    if token == TokSym closingSymbol
      then Succ0 (MkCommaList (parsedPatterns <>> []) tokenBounds, nodeId) remaining
      else
        case parsePattern nodeId
               (B token tokenBounds :: remaining) acc of
          Fail0 parseError => Fail0 parseError
          Succ0 (elementPattern, nextNodeId) afterPattern =>
            case afterPattern of
              [] => Fail0 (B EOI NoBounds)
              (B (TokSym symbol) symbolBounds) :: afterSymbol =>
                if symbol == closingSymbol
                  then Succ0
                    (MkCommaList (parsedPatterns <>> [elementPattern]) symbolBounds, nextNodeId)
                    afterSymbol
                  else if symbol == SymComma
                    then succT $
                      parsePatternCommaList closingSymbol
                        (parsedPatterns :< elementPattern) nextNodeId afterSymbol recur
                    else
                      Fail0
                        (B (Expected [",", show closingSymbol]
                             (describeToken (TokSym symbol)))
                           symbolBounds)
              (B unexpected unexpectedBounds) :: _ =>
                Fail0
                  (B (Expected [",", show closingSymbol] (describeToken unexpected))
                     unexpectedBounds)

  ||| Parses the remaining elements and closing `)` of a tuple pattern.
  ||| Tested by: `fn destructure() {let (a, b, c) = (1, 2, 3);}`.
  parseTuplePatternTail : Rule True (CommaList SurfacePattern)
  parseTuplePatternTail nodeId tokens acc =
    parsePatternCommaList SymRParen [<] nodeId tokens acc

  ||| Parses the comma-separated elements and closing `]` of an array pattern.
  ||| Tested by: `fn measure() {let [b0, b1, b2]: [bit; 3] = measr(qs);}`.
  parseArrayPatternElements : Rule True (CommaList SurfacePattern)
  parseArrayPatternElements nodeId tokens acc =
    parsePatternCommaList SymRBracket [<] nodeId tokens acc
