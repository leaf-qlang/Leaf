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

parsePatternCommaList :
     {0 root : List (Bounded Token)}
  -> (parseElement : StrictSuffixEntry SurfacePattern root)
  -> Symbol
  -> SnocList SurfacePattern
  -> (nextNodeId : Nat)
  -> (tokens : List (Bounded Token))
  -> (0 suffix : Suffix True tokens root)
  -> (0 acc : SuffixAcc tokens)
  -> Res True Token tokens CustomParseError (CommaList SurfacePattern, Nat)
parsePatternCommaList _ _ _ _ [] _ _ = Fail0 (B EOI NoBounds)
parsePatternCommaList parseElement closingSymbol parsedPatterns nodeId
    ((B token tokenBounds) :: remaining) suffix (SA recur) =
  if token == TokSym closingSymbol
    then Succ0 (MkCommaList (parsedPatterns <>> []) tokenBounds, nodeId) remaining
    else
      case parseElement nodeId
             (B token tokenBounds :: remaining) suffix of
        Fail0 parseError => Fail0 parseError
        Succ0 (elementPattern, nextNodeId) afterPattern @{patternSuffix} =>
          case afterPattern of
            [] => Fail0 (B EOI NoBounds)
            (B (TokSym symbol) symbolBounds) :: afterSymbol =>
              if symbol == closingSymbol
                then Succ0
                  (MkCommaList (parsedPatterns <>> [elementPattern]) symbolBounds, nextNodeId)
                  afterSymbol
                else if symbol == SymComma
                  then succT $
                    parsePatternCommaList parseElement closingSymbol
                      (parsedPatterns :< elementPattern) nextNodeId afterSymbol
                      (trans (uncons patternSuffix) suffix) recur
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
parseTuplePatternTail :
     {0 root : List (Bounded Token)}
  -> (parseElement : StrictSuffixEntry SurfacePattern root)
  -> StrictSuffixEntry (CommaList SurfacePattern) root
parseTuplePatternTail parseElement nodeId tokens suffix =
  parsePatternCommaList parseElement SymRParen [<] nodeId tokens suffix suffixAcc

||| Parses the comma-separated elements and closing `]` of an array pattern.
||| Tested by: `fn measure() {let [b0, b1, b2]: [bit; 3] = measr(qs);}`.
parseArrayPatternElements :
     {0 root : List (Bounded Token)}
  -> (parseElement : StrictSuffixEntry SurfacePattern root)
  -> StrictSuffixEntry (CommaList SurfacePattern) root
parseArrayPatternElements parseElement nodeId tokens suffix =
  parsePatternCommaList parseElement SymRBracket [<] nodeId tokens suffix suffixAcc

parsePatternForm :
     SourceFileName
  => (nextNodeId : Nat)
  -> (tokens : List (Bounded Token))
  -> (parseNestedPattern : StrictSuffixEntry SurfacePattern tokens)
  -> Res True Token tokens CustomParseError (SurfacePattern, Nat)
parsePatternForm _ [] _ = Fail0 (B EOI NoBounds)
parsePatternForm nodeId ((B TokUnderscore bounds) :: remaining) _ =
  let (patternNodeId, nextNodeId) = reserveNodeId nodeId
   in Succ0
        (surfaceAstNode (MkAstInfo patternNodeId (sourceSpan bounds))
          PatternWildcard,
         nextNodeId)
        remaining
parsePatternForm nodeId ((B (TokIdent binderText) bounds) :: remaining) _ =
  let (patternNodeId, afterPatternNodeId) = reserveNodeId nodeId
      (binderName, nextNodeId) = makeName binderText bounds afterPatternNodeId
   in Succ0
        (surfaceAstNode (MkAstInfo patternNodeId (sourceSpan bounds))
          (PatternName Nothing binderName),
         nextNodeId)
        remaining
parsePatternForm nodeId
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
parsePatternForm _ ((B (TokKw KwMut) mutBounds) :: _) _ =
  failWithCustomError
    (ParseErrorWithMessage "`mut` must be followed by a binder name.")
    mutBounds
parsePatternForm nodeId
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
parsePatternForm nodeId
    ((B (TokSym SymLParen) openBounds) :: remaining) parseNestedPattern =
  let (patternNodeId, afterPatternNodeId) = reserveNodeId nodeId
   in case succT $ parseNestedPattern afterPatternNodeId remaining (uncons Same) of
        Fail0 parseError => Fail0 parseError
        Succ0 (firstPattern, afterFirstNodeId) afterFirst @{firstSuffix} =>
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
                     parseTuplePatternTail parseNestedPattern afterFirstNodeId afterComma
                       (uncons firstSuffix) of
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
parsePatternForm nodeId
    ((B (TokSym SymLBracket) openBounds) :: remaining) parseNestedPattern =
  let (patternNodeId, afterPatternNodeId) = reserveNodeId nodeId
   in case succT $
           parseArrayPatternElements parseNestedPattern afterPatternNodeId remaining
             (uncons Same) of
        Fail0 parseError => Fail0 parseError
        Succ0 (elementPatterns, finalNodeId) finalTokens =>
          Succ0
            (surfaceAstNode
              (MkAstInfo patternNodeId
                (sourceSpan (openBounds <+> elementPatterns.closeBounds)))
              (PatternArray elementPatterns.values),
             finalNodeId)
            finalTokens
parsePatternForm _ ((B token bounds) :: _) _ =
  Fail0 (B (Expected ["a pattern"] (describeToken token)) bounds)

||| Parses name, wildcard, unit, tuple, and array patterns used by `let` and `for`.
||| Tested by:
||| `fn destructure() {let (a, b, c) = (1, 2, 3); let (x, _, z) = (1, 2, 3);}`.
export
parsePattern : Rule True SurfacePattern
parsePattern nodeId tokens (SA recur) =
  parsePatternForm nodeId tokens $ \childNodeId, remaining, suffix =>
    parsePattern childNodeId remaining (recur @{suffix})
