module Compiler.Frontend.Parser.Block

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Doc
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.RuleTypes
import Compiler.Frontend.Parser.Statement

%default total

||| Parses statements and an optional trailing expression until a block's closing brace.
||| A semicolon turns an expression into `StatementSemiExpression`; an expression
||| immediately followed by `}` becomes the block's result value. Block-like
||| expressions may omit a semicolon in non-final position and are stored as
||| `StatementExpression`. Assignment operators are recognized only after parsing
||| their left expression, then delegated to `parseAssignmentStatement`.
||| Expressions are entered through the `StatementStartExpression` callback mode,
||| which prevents an unparenthesized statement-leading block form from absorbing a
||| following operator or postfix token. The closing-brace check comes first, so a
||| final block-like expression is also the block's result value; the block-like
||| check follows, before symbol/assignment dispatch, so the untouched token begins
||| the next statement.
|||
||| `blockNodeId`, the opening bounds, and accumulated statements remain stable
||| across recursion. Each recursive call advances the token suffix and threads the
||| next free node ID returned by the parser that just succeeded.
||| Tested by: `fn simple() {let i: i32 = 1;}`.
parseBlockContents :
     {0 root : List (Bounded Token)}
  -> NodeId
  -> Bounds
  -> SnocList SurfaceStatement
  -> NestedRule True SurfaceBlock root
parseBlockContents _ _ _ _ _ [] _ _ = Fail0 (B EOI NoBounds)
parseBlockContents blockNodeId openBounds statements smaller nodeId
    ((B token bounds) :: remaining) suffix acc@(SA recur) =
  case token of
    TokSym SymRBrace =>
      let block = surfaceAstNode
            (MkAstInfo blockNodeId (sourceSpan (openBounds <+> bounds)))
            (MkBlockNode [] (statements <>> []) Nothing)
       in Succ0 (block, nodeId) remaining

    TokKw KwLet =>
      case parseLetStatement smaller nodeId (B token bounds :: remaining)
             suffix acc of
        Fail0 parseError => Fail0 parseError
        Succ0 (statement, nextNodeId) afterStatement @{statementSuffix} =>
          succT $
            parseBlockContents blockNodeId openBounds
              (statements :< statement) smaller nextNodeId afterStatement
              (suffixWithinStrict statementSuffix suffix)
              recur

    _ =>
      case smaller.entry StatementStartExpression nodeId
             (B token bounds :: remaining) suffix of
        Fail0 parseError => Fail0 parseError
        Succ0 (expression, afterExpressionNodeId) afterExpression
              @{expressionSuffix} =>
          case afterExpression of
            [] => Fail0 (B EOI NoBounds)

            (B (TokSym SymSemi) semiBounds) :: afterSemi =>
              let (statementNodeId, nextNodeId) =
                    reserveNodeId afterExpressionNodeId
                  statement = surfaceAstNode
                    (MkAstInfo statementNodeId
                      (mergeSpans expression.astInfo.span (sourceSpan semiBounds)))
                    (StatementSemiExpression expression)
               in succT $
                    parseBlockContents blockNodeId openBounds
                      (statements :< statement) smaller nextNodeId afterSemi
                      (suffixWithinStrict (uncons expressionSuffix) suffix)
                      recur

            (B (TokSym SymRBrace) closeBounds) :: afterClose =>
              Succ0
                (surfaceAstNode
                  (MkAstInfo blockNodeId
                    (sourceSpan (openBounds <+> closeBounds)))
                  (MkBlockNode [] (statements <>> []) (Just expression)),
                 afterExpressionNodeId)
                afterClose

            (B nextToken nextBounds) :: afterNext =>
              if isBlockLikeExpression expression.nodeValue
                then
                  let (statementNodeId, nextNodeId) =
                        reserveNodeId afterExpressionNodeId
                      statement = surfaceAstNode
                        (MkAstInfo statementNodeId expression.astInfo.span)
                        (StatementExpression expression)
                   in succT $
                        parseBlockContents blockNodeId openBounds
                          (statements :< statement) smaller nextNodeId
                          (B nextToken nextBounds :: afterNext)
                          (suffixWithinStrict expressionSuffix suffix)
                          recur
                else
                  case nextToken of
                    TokSym symbol =>
                      case assignmentOperator symbol of
                        Just writtenAssignmentOperator =>
                          case succT $
                                 parseAssignmentStatement expression writtenAssignmentOperator
                                 nextBounds smaller afterExpressionNodeId afterNext
                                 (suffixWithinStrict
                                   (uncons expressionSuffix) suffix)
                                 recur of
                            Fail0 parseError => Fail0 parseError
                            Succ0 (statement, nextNodeId) afterStatement
                                  @{statementSuffix} =>
                              succT $
                                parseBlockContents blockNodeId openBounds
                                  (statements :< statement) smaller
                                  nextNodeId afterStatement
                                  (suffixWithinStrict statementSuffix suffix)
                                  recur
                        Nothing =>
                          failWithCustomError (ParseErrorWithMessage
                            "Expected `;` or `}`, found instead: `\{interpolate (TokSym symbol)}`.")
                            nextBounds

                    unexpected =>
                      failWithCustomError (ParseErrorWithMessage
                        "Expected `;` or `}`, found instead: `\{interpolate unexpected}`.")
                        nextBounds

||| Requires an opening `{` and parses a block within an existing expression
||| root, preserving the suffix evidence needed by recursively nested expressions.
export
parseBracedBlockWithin :
     {0 root : List (Bounded Token)}
  -> RootedRule True SurfaceBlock root
parseBracedBlockWithin _ _ [] _ _ = Fail0 (B EOI NoBounds)
parseBracedBlockWithin smaller nodeId
    ((B (TokSym SymLBrace) bounds) :: remaining) suffix (SA recur) =
  let (blockNodeId, nextNodeId) = reserveNodeId nodeId
   in succT $
        parseBlockContents blockNodeId bounds [<] smaller nextNodeId remaining
          (trans (uncons Same) suffix) recur
parseBracedBlockWithin _ _ ((B token bounds) :: _) _ _ =
  failWithCustomError (ParseErrorWithMessage
    "Expected a braced block starting with `{`, found instead: `\{interpolate token}`.") bounds
