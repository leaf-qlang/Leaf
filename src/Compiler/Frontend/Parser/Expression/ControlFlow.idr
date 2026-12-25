module Compiler.Frontend.Parser.Expression.ControlFlow

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Pattern
import Compiler.Frontend.Parser.Block
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.Pattern
import Compiler.Frontend.Parser.RuleTypes

%default total

||| Wraps a parsed braced block as an expression node.
||| Tested by: `fn block() {{1}}`.
export
parseBlockExpression :
     {0 root : List (Bounded Token)}
  -> ExpressionRule True root
parseBlockExpression smaller nodeId tokens suffix acc =
  let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId
   in case parseBracedBlockWithin smaller afterExpressionNodeId tokens suffix acc of
        Fail0 parseError => Fail0 parseError
        Succ0 (block, finalNodeId) finalTokens =>
          Succ0
            (surfaceAstNode (MkAstInfo expressionNodeId block.astInfo.span)
              (ExprBlock block),
             finalNodeId)
            finalTokens

||| Parses the body of an unconditional `loop` expression after its keyword.
||| Tested by:
||| `fn control() {loop {break}; while ready {continue}; for x in values {x}}`.
export
parseLoopExpression :
     {0 root : List (Bounded Token)}
  -> Bounds
  -> NestedRule True SurfaceExpr root
parseLoopExpression loopBounds smaller nodeId tokens suffix acc =
  let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId
   in case parseBracedBlockWithin smaller afterExpressionNodeId tokens
             (weaken suffix) acc of
        Fail0 parseError => Fail0 parseError
        Succ0 (loopBody, finalNodeId) finalTokens =>
          Succ0
            (surfaceAstNode
              (MkAstInfo expressionNodeId
                (mergeSpans (sourceSpan loopBounds) loopBody.astInfo.span))
              (ExprLoop loopBody),
             finalNodeId)
            finalTokens

||| Parses a `while` condition and its braced body after the `while` keyword.
||| Tested by:
||| `fn control() {loop {break}; while ready {continue}; for x in values {x}}`.
export
parseWhileExpression :
     {0 root : List (Bounded Token)}
  -> Bounds
  -> NestedRule True SurfaceExpr root
parseWhileExpression whileBounds smaller nodeId tokens suffix (SA recur) =
  let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId
      Succ0 (loopCondition, afterConditionNodeId) afterCondition
            @{conditionSuffix} :=
            smaller.entry HeadExpression afterExpressionNodeId tokens suffix
        | Fail0 parseError => Fail0 parseError
      0 afterConditionWithin = suffixWithinStrict conditionSuffix suffix
   in case succT $
             parseBracedBlockWithin smaller afterConditionNodeId afterCondition
               (weaken afterConditionWithin) recur of
        Fail0 parseError => Fail0 parseError
        Succ0 (loopBody, finalNodeId) finalTokens =>
          Succ0
            (surfaceAstNode
              (MkAstInfo expressionNodeId
                (mergeSpans (sourceSpan whileBounds) loopBody.astInfo.span))
              (ExprWhile loopCondition loopBody),
             finalNodeId)
            finalTokens

||| Parses `pattern in expression` and a braced body after the `for` keyword. The
||| pattern is any that a `let` takes.
||| Tested by:
||| `fn control() {for x in values {x}; for (a, _) in pairs {a}}`.
export
parseForExpression :
     {0 root : List (Bounded Token)}
  -> Bounds
  -> NestedRule True SurfaceExpr root
parseForExpression forBounds smaller nodeId tokens suffix acc@(SA recur) =
  let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId
   in case parsePattern afterExpressionNodeId tokens acc of
        Fail0 parseError => Fail0 parseError
        Succ0 _ [] => Fail0 (B EOI NoBounds)
        Succ0 (loopPattern, afterPatternNodeId) ((B (TokKw KwIn) _) :: afterIn) @{patternSuffix} =>
          let 0 afterInSuffix = trans (uncons Same) patternSuffix
              0 afterInWithin = suffixWithinStrict afterInSuffix suffix
           in case smaller.entry HeadExpression afterPatternNodeId afterIn afterInWithin of
                Fail0 parseError => Fail0 parseError
                Succ0 (iterable, afterIterableNodeId) afterIterable @{iterableSuffix} =>
                  let 0 afterIterableSuffix = trans iterableSuffix afterInSuffix
                      0 afterIterableWithin = suffixWithinStrict afterIterableSuffix suffix
                   in case parseBracedBlockWithin smaller afterIterableNodeId afterIterable
                             (weaken afterIterableWithin) (recur @{afterIterableSuffix}) of
                        Fail0 parseError => Fail0 parseError
                        Succ0 (loopBody, finalNodeId) finalTokens @{bodySuffix} =>
                          Succ0
                            (surfaceAstNode
                              (MkAstInfo expressionNodeId
                                (mergeSpans (sourceSpan forBounds) loopBody.astInfo.span))
                              (ExprFor loopPattern iterable loopBody),
                             finalNodeId)
                            finalTokens @{trans bodySuffix afterIterableSuffix}
        Succ0 _ ((B unexpected unexpectedBounds) :: _) =>
          Fail0 (B (Expected ["in"] (describeToken unexpected)) unexpectedBounds)

||| Parses a classical `if` after its keyword, including chained `else if` and
||| an optional `else` block.
||| Tested by: `fn choose() {if ready {1} else if retry {2} else {3}}`.
export
parseIfExpression :
     {0 root : List (Bounded Token)}
  -> Bounds
  -> NestedRule True SurfaceExpr root
parseIfExpression ifBounds smaller nodeId tokens suffix (SA recur) =
  let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId
      Succ0 (ifCondition, afterConditionNodeId) afterCondition
            @{conditionSuffix} :=
            smaller.entry HeadExpression afterExpressionNodeId tokens suffix
        | Fail0 parseError => Fail0 parseError
      0 afterConditionWithin = suffixWithinStrict conditionSuffix suffix
      Succ0 (thenBlock, afterThenNodeId) afterThen @{thenSuffix} :=
            succT $
              parseBracedBlockWithin smaller afterConditionNodeId afterCondition
                (weaken afterConditionWithin) recur
        | Fail0 parseError => Fail0 parseError
      0 afterThenWithin = suffixWithinStrict thenSuffix suffix
      makeIfExpression : Maybe (ClassicalElseNode SurfaceAstPhase) -> SourceSpan -> SurfaceExpr
      makeIfExpression elseBranch endSpan =
        let ifSpan = mergeSpans (sourceSpan ifBounds) endSpan
            ifNode = MkClassicalIfNode ifCondition thenBlock elseBranch
         in surfaceAstNode
              (MkAstInfo expressionNodeId ifSpan) (ExprIf ifNode)
   in case afterThen of
        (B (TokKw KwElse) _) ::
          afterElse@((B (TokSym SymLBrace) _) :: _) =>
            let 0 afterElseWithin =
                      suffixWithinStrict (uncons Same) afterThenWithin
                Succ0 (elseBlock, finalNodeId) finalTokens :=
                      succT $
                        parseBracedBlockWithin smaller afterThenNodeId afterElse
                          (weaken afterElseWithin) recur
                | Fail0 parseError => Fail0 parseError
                expression = makeIfExpression
                  (Just (ElseBlock elseBlock)) elseBlock.astInfo.span
             in Succ0 (expression, finalNodeId) finalTokens
        (B (TokKw KwElse) elseBounds) ::
          (B (TokKw KwIf) chainedIfBounds) :: afterChainedIf =>
            let 0 afterChainedWithin =
                      suffixWithinStrict (uncons $ uncons Same) afterThenWithin
                Succ0 (chainedExpression, finalNodeId) finalTokens :=
                      succT $
                        parseIfExpression chainedIfBounds smaller afterThenNodeId
                          afterChainedIf afterChainedWithin recur
                | Fail0 parseError => Fail0 parseError
             in case chainedExpression of
                  MkAstNode chainedInfo _ (ExprIf chainedIf) =>
                    let chainedNode = surfaceAstNode chainedInfo chainedIf
                        expression = makeIfExpression
                          (Just (ElseChainedIf chainedNode))
                          chainedExpression.astInfo.span
                     in Succ0 (expression, finalNodeId) finalTokens
                  _ =>
                    failWithCustomError
                      (ParseErrorWithMessage "Expected `if` after `else`.")
                      elseBounds
        (B (TokKw KwElse) _) :: (B unexpected unexpectedBounds) :: _ =>
          Fail0 (B (Expected ["{", "if"] (describeToken unexpected)) unexpectedBounds)
        [B (TokKw KwElse) _] => Fail0 (B EOI NoBounds)
        _ =>
          let expression = makeIfExpression Nothing thenBlock.astInfo.span
           in Succ0 (expression, afterThenNodeId) afterThen

||| Builds a `break` or `return` expression, parsing its optional value.
parseOptionalExitExpression :
     {0 root : List (Bounded Token)}
  -> (Maybe SurfaceExpr -> ExpressionNode SurfaceAstPhase)
  -> (blockIsNeverItsValue : Bool)
  -> Bounds
  -> NestedRule False SurfaceExpr root
parseOptionalExitExpression makeExit blockIsNeverItsValue keywordBounds smaller nodeId tokens suffix _ =
  let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId in
  if nextTokenSatisfies isOptionalValueTerminator tokens ||
     (blockIsNeverItsValue && nextTokenSatisfies (== TokSym SymLBrace) tokens)
    then
      Succ0
        (surfaceAstNode
          (MkAstInfo expressionNodeId (sourceSpan keywordBounds))
          (makeExit Nothing),
         afterExpressionNodeId)
        tokens @{Same}
    else
      case smaller.entry CompleteExpression afterExpressionNodeId tokens suffix of
        Fail0 parseError => Fail0 parseError
        Succ0 (exitValue, finalNodeId) finalTokens @{valueSuffix} =>
          Succ0
            (surfaceAstNode
              (MkAstInfo expressionNodeId
                (mergeSpans (sourceSpan keywordBounds) exitValue.astInfo.span))
              (makeExit (Just exitValue)),
             finalNodeId)
            finalTokens @{weaken valueSuffix}

||| Parses the optional value of a `break` expression after its keyword. As in Rust, a
||| `break` in the head of an `if`, `while` or `for` leaves the block after it to the
||| head, so `if break { }` has an empty body. A `return` there takes the block as its
||| value.
||| Tested by: `fn exits() {break 1; continue; return; return value; if break {}}`.
export
parseBreakExpression :
     {0 root : List (Bounded Token)}
  -> Bounds
  -> NestedRule False SurfaceExpr root
parseBreakExpression breakBounds smaller =
  let blockIsNeverItsValue = not smaller.structLiteralsAllowed
   in parseOptionalExitExpression ExprBreak blockIsNeverItsValue breakBounds smaller

||| Builds a value-less `continue` expression after its keyword.
||| Tested by: `fn exits() {break 1; continue; return; return value}`.
export
parseContinueExpression :
     {0 root : List (Bounded Token)}
  -> Bounds
  -> NestedRule False SurfaceExpr root
parseContinueExpression continueBounds _ nodeId tokens _ _ =
  let (expressionNodeId, nextNodeId) = reserveNodeId nodeId in
  Succ0
    (surfaceAstNode
      (MkAstInfo expressionNodeId (sourceSpan continueBounds)) ExprContinue,
     nextNodeId)
    tokens

||| Parses the optional value of a `return` expression after its keyword.
||| Tested by: `fn exits() {return; return value}`.
export
parseReturnExpression :
     {0 root : List (Bounded Token)}
  -> Bounds
  -> NestedRule False SurfaceExpr root
parseReturnExpression =
  let blockIsNeverItsValue = False
   in parseOptionalExitExpression ExprReturn blockIsNeverItsValue
