module Compiler.Frontend.Parser.Expression.Precedence

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Syntax.Type
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Expression.Postfix
import Compiler.Frontend.Parser.Expression.Primary
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.RuleTypes
import Compiler.Frontend.Parser.Type

%default total

||| Falls through to primary and postfix parsing once no unary prefix
||| operator is present. Shared by the operator dispatch below and by the
||| final catch-all clause, so the fallback is written exactly once.
||| Tested by: `fn postfix() {values()[i].field.size()}`.
parsePrimaryAndPostfix :
     {0 root : List (Bounded Token)}
  -> ExpressionRule True root
parsePrimaryAndPostfix smaller nodeId tokens suffix acc@(SA recur) =
  case parsePrimaryExpression smaller nodeId tokens suffix acc of
    Fail0 parseError => Fail0 parseError
    Succ0 (primary, afterPrimaryNodeId) afterPrimary @{primarySuffix} =>
      succT $
        parsePostfixExpression primary smaller afterPrimaryNodeId afterPrimary
          (suffixWithin primarySuffix suffix) recur

||| Wraps a parsed operand in the expression that the prefix before it makes.
wrapOperandAfterPrefix :
     SourceFileName
  => {0 tokens : List (Bounded Token)}
  -> (expressionNodeId : NodeId)
  -> (prefixSpan : SourceSpan)
  -> (expressionOfOperand : SurfaceExpr -> ExpressionNode SurfaceAstPhase)
  -> Res True Token tokens CustomParseError (SurfaceExpr, Nat)
  -> Res True Token tokens CustomParseError (SurfaceExpr, Nat)
wrapOperandAfterPrefix _ _ _ (Fail0 parseError) = Fail0 parseError
wrapOperandAfterPrefix expressionNodeId prefixSpan expressionOfOperand
    (Succ0 (operand, finalNodeId) finalTokens) =
  Succ0
    (surfaceAstNode
      (MkAstInfo expressionNodeId (mergeSpans prefixSpan operand.astInfo.span))
      (expressionOfOperand operand),
     finalNodeId)
    finalTokens

mutual
  ||| Builds a unary-operator expression node around an already-classified
  ||| operator and recurses to parse its operand. Shared by every unary
  ||| operator so each `parseUnaryExpression` clause only has to say which
  ||| operator it matched and how many tokens that took.
  ||| Tested by: `fn unary() {-x; !x; &x; &mut x}`.
  parseUnaryOperand :
       {0 root : List (Bounded Token)}
    -> Bounds
    -> UnaryOperator
    -> ExpressionRule True root
  parseUnaryOperand operatorBounds operatorValue smaller nodeId remaining
      suffix acc =
    let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId
        (operatorNodeId, afterOperatorNodeId) = reserveNodeId afterExpressionNodeId
        unaryOperatorNode = surfaceAstNode
          (MkAstInfo operatorNodeId (sourceSpan operatorBounds)) operatorValue
     in wrapOperandAfterPrefix expressionNodeId (sourceSpan operatorBounds) (ExprUnary unaryOperatorNode) $
          parseUnaryExpression smaller afterOperatorNodeId remaining suffix acc

  ||| Builds the shared borrow of a second borrow and recurses to parse the operand of
  ||| the second one. An `&&` before an operand is two borrows, as in Rust: `&&x` is
  ||| `&(&x)`, and `&&mut x` is `&(&mut x)`.
  ||| Tested by: `fn borrow_twice() {&&x; &&mut x}`.
  parseBorrowOfBorrow :
       {0 root : List (Bounded Token)}
    -> (outerBorrowBounds : Bounds)
    -> (innerBorrowBounds : Bounds)
    -> (innerBorrowKind : BorrowKind)
    -> ExpressionRule True root
  parseBorrowOfBorrow outerBorrowBounds innerBorrowBounds innerBorrowKind smaller
      nodeId remaining suffix acc =
    let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId
        (operatorNodeId, afterOperatorNodeId) = reserveNodeId afterExpressionNodeId
        outerBorrowNode = surfaceAstNode
          (MkAstInfo operatorNodeId (sourceSpan outerBorrowBounds))
          (UnaryBorrow SharedBorrow)
     in wrapOperandAfterPrefix expressionNodeId (sourceSpan outerBorrowBounds) (ExprUnary outerBorrowNode) $
          parseUnaryOperand innerBorrowBounds (UnaryBorrow innerBorrowKind) smaller
            afterOperatorNodeId remaining suffix acc

  ||| Parses prefix negation, logical not, shared borrow, mutable borrow, dereference, or a
  ||| postfix expression. `&mut`, `&&`, which is two borrows here, and `*`, which makes a
  ||| place, are matched directly; every other prefix operator is one token, dispatched
  ||| through `unaryOperator`.
  ||| Tested by: `fn unary() {-x; !x; &x; &mut x; *x; &&x; &&mut x}`.
  parseUnaryExpression :
       {0 root : List (Bounded Token)}
    -> ExpressionRule True root
  parseUnaryExpression _ _ [] _ _ = Fail0 (B EOI NoBounds)
  parseUnaryExpression smaller nodeId
      ((B (TokSym SymAmp) ampBounds) ::
       (B (TokKw KwMut) mutBounds) :: remaining) suffix (SA recur) =
    succT $
      parseUnaryOperand (ampBounds <+> mutBounds)
        (UnaryBorrow MutableBorrow) smaller nodeId remaining
        (suffixWithin (uncons $ uncons Same) suffix) recur
  parseUnaryExpression smaller nodeId
      ((B (TokSym SymAndAnd) doubleAmpersandBounds) ::
       (B (TokKw KwMut) mutBounds) :: remaining) suffix (SA recur) =
    let (outerAmpersandBounds, innerAmpersandBounds) =
          boundsOfBothAmpersands doubleAmpersandBounds
     in succT $
          parseBorrowOfBorrow outerAmpersandBounds (innerAmpersandBounds <+> mutBounds)
            MutableBorrow smaller nodeId remaining
            (suffixWithin (uncons $ uncons Same) suffix) recur
  parseUnaryExpression smaller nodeId
      ((B (TokSym SymAndAnd) doubleAmpersandBounds) :: remaining) suffix (SA recur) =
    let (outerAmpersandBounds, innerAmpersandBounds) =
          boundsOfBothAmpersands doubleAmpersandBounds
     in succT $
          parseBorrowOfBorrow outerAmpersandBounds innerAmpersandBounds SharedBorrow
            smaller nodeId remaining (suffixWithin (uncons Same) suffix) recur
  parseUnaryExpression smaller nodeId
      ((B (TokSym SymStar) starBounds) :: remaining) suffix (SA recur) =
    let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId
     in succT $
          wrapOperandAfterPrefix expressionNodeId (sourceSpan starBounds) (ExprPlace . PlaceDereference) $
            parseUnaryExpression smaller afterExpressionNodeId remaining
              (suffixWithin (uncons Same) suffix) recur
  parseUnaryExpression smaller nodeId
      ((B (TokSym symbol) operatorBounds) :: remaining)
      suffix (SA recur) =
    case unaryOperator symbol of
      Just operatorValue =>
        succT $
          parseUnaryOperand operatorBounds operatorValue smaller nodeId remaining
            (suffixWithin (uncons Same) suffix) recur
      Nothing =>
        parsePrimaryAndPostfix smaller nodeId
          (B (TokSym symbol) operatorBounds :: remaining) suffix (SA recur)
  parseUnaryExpression smaller nodeId tokens suffix acc =
    parsePrimaryAndPostfix smaller nodeId tokens suffix acc

||| Repeatedly attaches `as type` casts to an existing operand.
||| Tested by: `fn casts() {value as i32 as i64}`.
parseCastExpressionRest :
     {0 root : List (Bounded Token)}
  -> SurfaceExpr
  -> ExpressionRule False root
parseCastExpressionRest operand smaller nodeId
    ((B (TokKw KwAs) asBounds) :: afterAs) suffix (SA recur) =
  let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId
      0 typeWithin = trans (uncons Same) suffix
   in case succT $
             parseTypeWithin afterExpressionNodeId afterAs
               (rebaseSmaller smaller typeWithin) recur of
        Fail0 parseError => Fail0 parseError
        Succ0 (targetType, afterTypeNodeId) afterType @{typeSuffix} =>
          let expression = surfaceAstNode
                (MkAstInfo expressionNodeId
                  (mergeSpans operand.astInfo.span targetType.astInfo.span))
                (ExprCast operand targetType)
           in succF $
                parseCastExpressionRest expression smaller afterTypeNodeId afterType
                  (suffixWithin typeSuffix suffix) (recur @{typeSuffix})
parseCastExpressionRest operand _ nodeId tokens _ _ =
  Succ0 (operand, nodeId) tokens @{Same}

||| Parses a unary expression followed by zero or more `as type` casts.
||| Tested by: `fn casts() {x as i32; value as i32 as i64}`.
parseCastExpression :
     {0 root : List (Bounded Token)}
  -> ExpressionRule True root
parseCastExpression smaller nodeId tokens suffix acc@(SA recur) =
  case parseUnaryExpression smaller nodeId tokens suffix acc of
    Fail0 parseError => Fail0 parseError
    Succ0 (operand, afterOperandNodeId) afterOperand @{operandSuffix} =>
      succT $
        parseCastExpressionRest operand smaller afterOperandNodeId afterOperand
          (suffixWithin operandSuffix suffix) (recur @{operandSuffix})

||| Extends a parsed left operand with eligible binary operators and right operands.
||| For an operator with precedence `p`, the right side is parsed with minimum
||| precedence `p + 1`, which makes equal-precedence operators left-associative.
||| The combined node is then fed back into this helper at the caller's original
||| minimum. Unknown operators and operators below that minimum are intentionally
||| left unconsumed for an outer parser.
||| Tested by: `fn logic() {a & b ^ c | d && e || f}`.
parseBinaryExpressionRest :
     {0 root : List (Bounded Token)}
  -> Nat
  -> SurfaceExpr
  -> ExpressionRule False root
parseBinaryExpressionRest minimumPrecedence leftOperand smaller nodeId
    ((B (TokSym symbol) operatorBounds) :: afterOperator)
    suffix (SA recur) =
  case binaryOperator symbol of
    Nothing =>
      Succ0 (leftOperand, nodeId)
        (B (TokSym symbol) operatorBounds :: afterOperator) @{Same}
    Just (operatorValue, precedence) =>
      if precedence < minimumPrecedence
        then Succ0 (leftOperand, nodeId)
               (B (TokSym symbol) operatorBounds :: afterOperator) @{Same}
        else if isComparisonOperator operatorValue &&
                isUnparenthesizedComparison leftOperand
          then failWithCustomError
                 (ParseErrorWithMessage
                   "Comparison operators cannot be chained. Parenthesize one of the comparisons.")
                 operatorBounds
        else
          let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId
              (operatorNodeId, afterOperatorNodeId) =
                reserveNodeId afterExpressionNodeId
              binaryOperatorNode = surfaceAstNode
                (MkAstInfo operatorNodeId (sourceSpan operatorBounds)) operatorValue
           in case succT $
                     parseCastExpression smaller afterOperatorNodeId afterOperator
                       (suffixWithin (uncons Same) suffix) recur of
                Fail0 parseError => Fail0 parseError
                Succ0 (rightOperand, afterOperandNodeId) afterOperand
                      @{operandSuffix} =>
                  case succT $
                         parseBinaryExpressionRest (S precedence) rightOperand
                           smaller afterOperandNodeId afterOperand
                           (suffixWithin operandSuffix suffix) recur of
                    Fail0 parseError => Fail0 parseError
                    Succ0 (rightHandSide, afterRightNodeId) afterRight @{rightSuffix} =>
                      let expression = surfaceAstNode
                            (MkAstInfo expressionNodeId
                              (mergeSpans leftOperand.astInfo.span rightHandSide.astInfo.span))
                            (ExprBinary binaryOperatorNode leftOperand rightHandSide)
                       in succF $
                            parseBinaryExpressionRest minimumPrecedence expression
                              smaller afterRightNodeId afterRight
                              (suffixWithin rightSuffix suffix) recur
parseBinaryExpressionRest _ leftOperand _ nodeId tokens _ _ =
  Succ0 (leftOperand, nodeId) tokens @{Same}

||| Parses a precedence-climbing binary expression at the requested minimum precedence.
||| It first parses the tighter cast/unary/postfix operand, then asks
||| `parseBinaryExpressionRest` to extend that operand. The minimum-precedence
||| parameter prevents a recursive right operand from consuming an operator that
||| belongs to its caller.
||| Tested by: `fn arithmetic() {1 + 2 * 3}`.
parseBinaryExpression :
     {0 root : List (Bounded Token)}
  -> Nat
  -> ExpressionRule True root
parseBinaryExpression minimumPrecedence smaller nodeId tokens suffix
    acc@(SA recur) =
  case parseCastExpression smaller nodeId tokens suffix acc of
    Fail0 parseError => Fail0 parseError
    Succ0 (leftOperand, afterLeftNodeId) afterLeft @{leftSuffix} =>
      succT $
        parseBinaryExpressionRest minimumPrecedence leftOperand smaller
          afterLeftNodeId afterLeft
          (suffixWithin leftSuffix suffix) recur

||| Builds a range after its operator token has been consumed.
parseRangeAfterOperator :
     {0 root : List (Bounded Token)}
  -> Maybe SurfaceExpr
  -> RangeOperator
  -> Bounds
  -> NestedRule False SurfaceExpr root
parseRangeAfterOperator rangeStart rangeOperator operatorBounds
    smaller nodeId tokens suffix acc =
  let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId
      (operatorNodeId, afterOperatorNodeId) = reserveNodeId afterExpressionNodeId
      operatorSpan = sourceSpan operatorBounds
      rangeOperatorNode = surfaceAstNode
        (MkAstInfo operatorNodeId operatorSpan) rangeOperator
      blockFollowsInHead = not smaller.structLiteralsAllowed && nextTokenSatisfies (== TokSym SymLBrace) tokens
      openEnded = case rangeOperator of
        RangeExclusive => nextTokenSatisfies isOpenRangeTerminator tokens || blockFollowsInHead
        RangeInclusive => False
   in if openEnded
        then
          let expressionSpan = case rangeStart of
                Just writtenRangeStart => mergeSpans writtenRangeStart.astInfo.span operatorSpan
                Nothing => operatorSpan
           in Succ0
                (surfaceAstNode
                  (MkAstInfo expressionNodeId expressionSpan)
                  (ExprRange rangeStart rangeOperatorNode Nothing),
                 afterOperatorNodeId)
                tokens @{Same}
        else
          case parseBinaryExpression 0 smaller afterOperatorNodeId tokens
                 (weaken suffix) acc of
            Fail0 parseError => Fail0 parseError
            Succ0 (rangeEnd, finalNodeId) finalTokens @{endSuffix} =>
              let expressionSpan = case rangeStart of
                    Just writtenRangeStart => mergeSpans writtenRangeStart.astInfo.span rangeEnd.astInfo.span
                    Nothing => mergeSpans operatorSpan rangeEnd.astInfo.span
               in Succ0
                    (surfaceAstNode
                      (MkAstInfo expressionNodeId expressionSpan)
                      (ExprRange rangeStart rangeOperatorNode (Just rangeEnd)),
                     finalNodeId)
                    finalTokens @{weaken endSuffix}

||| Parses an optional range operator and endpoint after an existing start expression.
||| The caller has already parsed the possible left endpoint. If no range operator
||| is present, it returns the original expression and token stream unchanged.
||| Tested by: `fn ranges() {1 + 2..3 * 4}`.
parseRangeExpressionRest :
     {0 root : List (Bounded Token)}
  -> SurfaceExpr
  -> ExpressionRule False root
parseRangeExpressionRest rangeStart smaller nodeId
    ((B (TokSym symbol) operatorBounds) :: remaining)
    suffix (SA recur) =
  case rangeOperator symbol of
    Just writtenRangeOperator =>
      succF $
        parseRangeAfterOperator (Just rangeStart) writtenRangeOperator operatorBounds
          smaller nodeId remaining (trans (uncons Same) suffix) recur
    Nothing =>
      Succ0 (rangeStart, nodeId)
        (B (TokSym symbol) operatorBounds :: remaining) @{Same}
parseRangeExpressionRest rangeStart _ nodeId tokens _ _ =
  Succ0 (rangeStart, nodeId) tokens @{Same}

||| Parses a binary expression and any range suffix following it. Shared by
||| the range-operator dispatch below and by its final catch-all clause, so
||| the fallback is written exactly once.
parseBinaryAndRange :
     {0 root : List (Bounded Token)}
  -> ExpressionRule True root
parseBinaryAndRange smaller nodeId tokens suffix acc@(SA recur) =
  case parseBinaryExpression 0 smaller nodeId tokens suffix acc of
    Fail0 parseError => Fail0 parseError
    Succ0 (rangeStart, afterStartNodeId) afterStart @{startSuffix} =>
      succT $
        parseRangeExpressionRest rangeStart smaller afterStartNodeId afterStart
          (suffixWithin startSuffix suffix) recur

||| Parses a range expression or delegates to binary-expression parsing.
||| Tested by: `fn ranges() {1..5; 1..; ..5; ..=5; ..}`.
export
parseRangeExpression :
     {0 root : List (Bounded Token)}
  -> ExpressionRule True root
parseRangeExpression smaller nodeId
    ((B (TokSym symbol) operatorBounds) :: remaining)
    suffix (SA recur) =
  case rangeOperator symbol of
    Just writtenRangeOperator =>
      succT $
        parseRangeAfterOperator Nothing writtenRangeOperator operatorBounds
          smaller nodeId remaining (trans (uncons Same) suffix) recur
    Nothing =>
      parseBinaryAndRange smaller nodeId
        (B (TokSym symbol) operatorBounds :: remaining) suffix (SA recur)
parseRangeExpression smaller nodeId tokens suffix acc =
  parseBinaryAndRange smaller nodeId tokens suffix acc

||| Continues an expression whose primary node has already been parsed.
||| Postfix operations bind first, followed by casts, binary operators, and
||| finally a possible range. Statement-position parsing uses this for callable
||| `ctrl` and `adjoint` forms only; their block forms deliberately bypass continuation.
export
parseExpressionContinuation :
     {0 root : List (Bounded Token)}
  -> SurfaceExpr
  -> NestedRule False SurfaceExpr root
parseExpressionContinuation primary smaller nodeId tokens suffix acc =
  let Succ0 (postfix, afterPostfixNodeId) afterPostfix @{postfixSuffix} :=
            parsePostfixExpression primary smaller nodeId tokens (weaken suffix) acc
        | Fail0 parseError => Fail0 parseError
      0 afterPostfixAcc = suffixAccFrom postfixSuffix acc
      0 afterPostfixWithin = suffixWithinStrict postfixSuffix suffix
      Succ0 (castExpression, afterCastNodeId) afterCast @{castSuffix} :=
            parseCastExpressionRest postfix smaller afterPostfixNodeId afterPostfix
              (weaken afterPostfixWithin) afterPostfixAcc
        | Fail0 parseError => Fail0 parseError
      0 afterCastSuffix = trans castSuffix postfixSuffix
      0 afterCastAcc = suffixAccFrom afterCastSuffix acc
      0 afterCastWithin = suffixWithinStrict castSuffix afterPostfixWithin
      Succ0 (binaryExpression, afterBinaryNodeId) afterBinary @{binarySuffix} :=
            parseBinaryExpressionRest 0 castExpression smaller afterCastNodeId afterCast
              (weaken afterCastWithin) afterCastAcc
        | Fail0 parseError => Fail0 parseError
      0 afterBinarySuffix = trans binarySuffix afterCastSuffix
      0 afterBinaryAcc = suffixAccFrom afterBinarySuffix acc
      0 afterBinaryWithin = suffixWithinStrict binarySuffix afterCastWithin
      Succ0 rangeExpressionResult finalTokens @{rangeSuffix} :=
            parseRangeExpressionRest binaryExpression smaller afterBinaryNodeId afterBinary
              (weaken afterBinaryWithin) afterBinaryAcc
        | Fail0 parseError => Fail0 parseError
      0 finalSuffix = trans rangeSuffix afterBinarySuffix
   in Succ0 rangeExpressionResult finalTokens
        @{finalSuffix}
