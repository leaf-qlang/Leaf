module Compiler.Frontend.Parser.Expression

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.ParseRules
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Expression.ControlFlow
import Compiler.Frontend.Parser.Expression.Precedence
import Compiler.Frontend.Parser.Expression.QuantumModifiers
import Compiler.Frontend.Parser.RuleTypes

%default total

||| Parses an expression at the start of a statement.
||| Unparenthesized expressions with blocks are complete statements in Leaf, so
||| this phase parses them directly and does not let the general postfix,
||| cast, binary, or range parsers consume following statement tokens.
||| Callable `ctrl` and `adjoint` forms are not block statements; after inspecting
||| their AST form, they resume through `parseExpressionContinuation`.
parseStatementExpressionWithin :
     {0 root : List (Bounded Token)}
  -> RootedRule True SurfaceExpr root
parseStatementExpressionWithin smaller nodeId
    tokens@((B (TokSym SymLBrace) _) :: _) suffix acc =
  parseBlockExpression smaller nodeId tokens suffix acc
parseStatementExpressionWithin smaller nodeId
    ((B (TokKw KwIf) bounds) :: remaining) suffix (SA recur) =
  succT $
    parseIfExpression bounds smaller nodeId remaining
      (trans (uncons Same) suffix) recur
parseStatementExpressionWithin smaller nodeId
    ((B (TokKw KwLoop) bounds) :: remaining) suffix (SA recur) =
  succT $
    parseLoopExpression bounds smaller nodeId remaining
      (trans (uncons Same) suffix) recur
parseStatementExpressionWithin smaller nodeId
    ((B (TokKw KwWhile) bounds) :: remaining) suffix (SA recur) =
  succT $
    parseWhileExpression bounds smaller nodeId remaining
      (trans (uncons Same) suffix) recur
parseStatementExpressionWithin smaller nodeId
    ((B (TokKw KwFor) bounds) :: remaining) suffix (SA recur) =
  succT $
    parseForExpression bounds smaller nodeId remaining
      (trans (uncons Same) suffix) recur
parseStatementExpressionWithin smaller nodeId
    ((B (TokBuiltin BuiltinCtrl) bounds) :: remaining) suffix (SA recur) =
  let 0 remainingWithin = trans (uncons Same) suffix in
  case parseControlExpression bounds smaller nodeId remaining remainingWithin recur of
    Fail0 parseError => Fail0 parseError
    Succ0 (control, afterControlNodeId) afterControl @{controlSuffix} =>
      let 0 resultSuffix = trans controlSuffix (uncons Same) in
      if isBlockLikeExpression control.nodeValue
        then Succ0 (control, afterControlNodeId) afterControl @{resultSuffix}
        else
          let 0 afterControlWithin =
                suffixWithinStrict controlSuffix remainingWithin
           in succT @{resultSuffix} $
                parseExpressionContinuation control smaller afterControlNodeId
                  afterControl afterControlWithin
                  (recur @{resultSuffix})
parseStatementExpressionWithin smaller nodeId
    ((B (TokKw KwAdjoint) bounds) :: remaining) suffix (SA recur) =
  let 0 remainingWithin = trans (uncons Same) suffix in
  case parseAdjointExpression bounds smaller nodeId remaining remainingWithin recur of
    Fail0 parseError => Fail0 parseError
    Succ0 (adjoint, afterAdjointNodeId) afterAdjoint @{adjointSuffix} =>
      let 0 resultSuffix = trans adjointSuffix (uncons Same) in
      if isBlockLikeExpression adjoint.nodeValue
        then Succ0 (adjoint, afterAdjointNodeId) afterAdjoint @{resultSuffix}
        else
          let 0 afterAdjointWithin =
                suffixWithinStrict adjointSuffix remainingWithin
           in succT @{resultSuffix} $
                parseExpressionContinuation adjoint smaller afterAdjointNodeId
                  afterAdjoint afterAdjointWithin
                  (recur @{resultSuffix})
parseStatementExpressionWithin smaller nodeId tokens suffix acc =
  parseRangeExpression smaller nodeId tokens suffix acc

mutual
  ||| In the head of an `if`, `while` or `for`, a brace after a name starts the body.
  parseExpressionByMode : ExpressionParseMode -> Rule True SurfaceExpr
  parseExpressionByMode CompleteExpression nodeId tokens acc =
    parseRangeExpression (expressionSmaller acc True) nodeId tokens Same acc
  parseExpressionByMode StatementStartExpression nodeId tokens acc =
    parseStatementExpressionWithin (expressionSmaller acc True) nodeId tokens Same acc
  parseExpressionByMode HeadExpression nodeId tokens acc =
    parseRangeExpression (expressionSmaller acc False) nodeId tokens Same acc

  ||| Builds the entry for nested expressions on strict suffixes of the current input.
  %inline
  export
  expressionSmaller :
       SourceFileName
    => {0 tokens : List (Bounded Token)}
    -> (0 acc : SuffixAcc tokens)
    -> (structLiteralsAllowed : Bool)
    -> SmallerExpression tokens
  expressionSmaller (SA recur) structLiteralsAllowed =
    MkSmallerExpression structLiteralsAllowed $ \mode, nextNodeId, remaining, suffix =>
      parseExpressionByMode mode nextNodeId remaining (recur @{suffix})

||| Parses a complete expression, including ranges and every tighter-precedence form.
||| Tested by: `fn arithmetic() {1 + 2 * 3}`.
export
parseExpression : Rule True SurfaceExpr
parseExpression = parseExpressionByMode CompleteExpression
