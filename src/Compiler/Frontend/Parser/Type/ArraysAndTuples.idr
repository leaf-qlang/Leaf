module Compiler.Frontend.Parser.Type.ArraysAndTuples

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Type
import Compiler.Frontend.Parser.CommaList
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.RuleTypes

%default total

||| Parses slice types `[T]` and fixed-length array types `[T; expression]`.
||| Tested by: `fn arrays() { let b: [i32; 2 + 2]; }`.
export
parseArrayType :
     SourceFileName
  => {0 root : List (Bounded Token)}
  -> (parseNestedType : StrictSuffixEntry SurfaceTy root)
  -> (parseLength : StrictSuffixEntry SurfaceExpr root)
  -> NodeId
  -> Bounds
  -> StrictSuffixEntry SurfaceTy root
parseArrayType _ _ _ _ _ [] _ = Fail0 (B EOI NoBounds)
parseArrayType parseNestedType parseLength arrayNodeId openBounds nodeId tokens suffix =
  case parseNestedType nodeId tokens suffix of
    Fail0 parseError => Fail0 parseError
    Succ0 (elementType, afterElementNodeId) afterElement @{elementSuffix} =>
      case afterElement of
        [] => Fail0 (B EOI NoBounds)
        (B (TokSym SymRBracket) closeBounds) :: finalTokens =>
          Succ0
            (surfaceAstNode
              (MkAstInfo arrayNodeId
                (sourceSpan (openBounds <+> closeBounds)))
              (TySlice elementType),
             afterElementNodeId)
            finalTokens
        (B (TokSym SymSemi) _) :: afterSemi =>
          case succT $
                 parseLength afterElementNodeId afterSemi
                   (trans (uncons elementSuffix) suffix) of
            Fail0 parseError => Fail0 parseError
            Succ0 (length, finalNodeId) afterLength =>
              case afterLength of
                [] => Fail0 (B EOI NoBounds)
                (B (TokSym SymRBracket) closeBounds) :: finalTokens =>
                  Succ0
                    (surfaceAstNode
                      (MkAstInfo arrayNodeId
                        (sourceSpan (openBounds <+> closeBounds)))
                      (TyArray elementType length),
                     finalNodeId)
                    finalTokens
                (B unexpected unexpectedBounds) :: _ =>
                  Fail0 (B (Expected ["]"] (describeToken unexpected)) unexpectedBounds)
        (B unexpected unexpectedBounds) :: _ =>
          Fail0 (B (Expected ["]", ";"] (describeToken unexpected)) unexpectedBounds)

||| Parses unit, parenthesized, and tuple types beginning with `(`.
||| Tested by: `fn add(point: (i32, i32)) {}`.
export
parseParenType :
     SourceFileName
  => {0 root : List (Bounded Token)}
  -> (parseNestedType : StrictSuffixEntry SurfaceTy root)
  -> NodeId
  -> Bounds
  -> StrictSuffixEntry SurfaceTy root
parseParenType _ _ _ _ [] _ = Fail0 (B EOI NoBounds)
parseParenType _ typeNodeId openBounds nodeId
    ((B (TokSym SymRParen) closeBounds) :: remaining) _ =
  Succ0 (surfaceAstNode
           (MkAstInfo typeNodeId (sourceSpan (openBounds <+> closeBounds))) TyUnit,
         nodeId) remaining
parseParenType parseNestedType typeNodeId openBounds nodeId tokens suffix =
  case parseNestedType nodeId tokens suffix of
    Fail0 parseError => Fail0 parseError
    Succ0 (firstType, afterFirstNodeId) afterFirst @{firstSuffix} =>
      case afterFirst of
        [] => Fail0 (B EOI NoBounds)
        (B (TokSym SymRParen) closeBounds) :: remaining =>
          Succ0
            (surfaceAstNode
              (MkAstInfo typeNodeId (sourceSpan (openBounds <+> closeBounds)))
              (TyParenthesized firstType),
             afterFirstNodeId)
            remaining
        (B (TokSym SymComma) _) :: afterComma =>
          case succT $
                 parseCommaList SymRParen [<] parseNestedType afterFirstNodeId afterComma
                   (trans (uncons firstSuffix) suffix) suffixAcc of
            Fail0 parseError => Fail0 parseError
            Succ0 (remainingTypes, finalNodeId) finalTokens =>
              Succ0
                (surfaceAstNode
                  (MkAstInfo typeNodeId
                    (sourceSpan (openBounds <+> remainingTypes.closeBounds)))
                  (TyTuple (firstType ::: remainingTypes.values)),
                 finalNodeId)
                finalTokens
        (B unexpected unexpectedBounds) :: _ =>
          Fail0 (B (Expected [",", ")"] (describeToken unexpected)) unexpectedBounds)
