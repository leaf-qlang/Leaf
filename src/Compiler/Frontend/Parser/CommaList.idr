module Compiler.Frontend.Parser.CommaList

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.RuleTypes

%default total

||| Parses elements through a closing delimiter, accepting an empty list or a
||| trailing comma. The caller supplies the grammar for a single element.
export
parseCommaList :
     {0 elementType : Type}
  -> {0 root : List (Bounded Token)}
  -> Symbol
  -> SnocList elementType
  -> (parseElement : StrictSuffixEntry elementType root)
  -> (nextNodeId : Nat)
  -> (tokens : List (Bounded Token))
  -> (0 suffix : Suffix True tokens root)
  -> (0 acc : SuffixAcc tokens)
  -> Res True Token tokens CustomParseError
       (CommaList elementType, Nat)
parseCommaList _ _ _ _ [] _ _ = Fail0 (B EOI NoBounds)
parseCommaList closingSymbol parsedElements parseElement nodeId
    ((B token tokenBounds) :: remaining) suffix (SA recur) =
  if token == TokSym closingSymbol
    then Succ0 (MkCommaList (parsedElements <>> []) tokenBounds, nodeId) remaining
    else
      case parseElement nodeId (B token tokenBounds :: remaining) suffix of
        Fail0 parseError => Fail0 parseError
        Succ0 (element, nextNodeId) afterElement @{elementSuffix} =>
          case afterElement of
            [] => Fail0 (B EOI NoBounds)
            (B (TokSym symbol) symbolBounds) :: afterSymbol =>
              if symbol == closingSymbol
                then Succ0
                  (MkCommaList (parsedElements <>> [element]) symbolBounds, nextNodeId)
                  afterSymbol
                else if symbol == SymComma
                  then succT $
                    parseCommaList closingSymbol
                      (parsedElements :< element) parseElement nextNodeId
                      afterSymbol (trans (uncons elementSuffix) suffix) recur
                  else
                    Fail0
                      (B (Expected [",", show closingSymbol] (describeToken (TokSym symbol)))
                         symbolBounds)
            (B unexpected unexpectedBounds) :: _ =>
              Fail0
                (B (Expected [",", show closingSymbol] (describeToken unexpected)) unexpectedBounds)

||| Parses comma-separated expressions through a required closing symbol.
||| An immediate closing symbol produces an empty list; otherwise every expression
||| must be followed by a comma or the closing symbol. A trailing comma is accepted.
||| The closing bounds are returned with the values, and `smaller` restricts every
||| element to the suffix below the already-consumed opening delimiter.
||| Tested by: `fn calls() {f(); f(x, y)}`.
export
parseExpressionList :
     {0 root : List (Bounded Token)}
  -> Symbol
  -> SnocList SurfaceExpr
  -> (smaller : SmallerExpression root)
  -> (nextNodeId : Nat)
  -> (tokens : List (Bounded Token))
  -> (0 suffix : Suffix True tokens root)
  -> (0 acc : SuffixAcc tokens)
  -> Res True Token tokens CustomParseError
       (CommaList SurfaceExpr, Nat)
parseExpressionList closingSymbol parsedExpressions smaller =
  parseCommaList closingSymbol parsedExpressions (smaller.entry CompleteExpression)

||| Parses the remaining comma-separated values and closing `)` of a tuple expression.
||| Tested by: `fn tuples() {(1, true); (1, (2, 3),)}`.
export
parseExpressionTupleTail :
     {0 root : List (Bounded Token)}
  -> NestedRule True (CommaList SurfaceExpr) root
parseExpressionTupleTail = parseExpressionList SymRParen [<]

||| Parses comma-separated array elements and their closing bracket.
||| Its delimiter protocol mirrors `parseExpressionList`: an immediate `]` is an
||| empty array, commas recurse and allow a trailing comma, and the closing bounds
||| are retained for the array expression's span.
||| Tested by: `fn arrays() {[]; [1, 2, 3]; [1, 2, 3,]}`.
export
parseArrayElements :
     {0 root : List (Bounded Token)}
  -> NestedRule True (CommaList SurfaceExpr) root
parseArrayElements = parseExpressionList SymRBracket [<]
