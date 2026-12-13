module Compiler.Frontend.Parser.Expression.QuantumModifiers

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Parser.Block
import Compiler.Frontend.Parser.CommaList
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.RuleTypes

%default total

||| Finishes a control expression as either `.apply(callable)` or a controlled block.
||| At this point the controls, and possibly `.on(basis)`, have already been parsed.
||| `.apply(...)` parses exactly one callable inside its own parentheses and builds
||| an expression that can still receive ordinary postfix calls. A leading `{`
||| instead produces the block form. Keeping these two continuations here avoids
||| treating the control-list parentheses as normal call arguments.
||| Tested by: `fn f() {ctrl(&q0, &q1) {H(&q2);}}`.
parseControlAfterControls :
     {0 root : List (Bounded Token)}
  -> NodeId
  -> Bounds
  -> List1 SurfaceExpr
  -> Maybe (SurfaceAstNode String)
  -> NestedRule True SurfaceExpr root
parseControlAfterControls _ _ _ (Just _) _ _
    ((B (TokSym SymDot) _) ::
     (B (TokBuiltin BuiltinOn) onBounds) :: _) _ _ =
  failWithCustomError
    (ParseErrorWithMessage
      "A control expression can contain only one `.on(...)` clause.")
    onBounds
parseControlAfterControls expressionNodeId ctrlBounds controls _ smaller nodeId
    ((B (TokSym SymDot) _) ::
     (B (TokBuiltin BuiltinOn) _) ::
     (B (TokSym SymLParen) _) ::
     (B (TokBasisStringLitRaw rawBasis) basisBounds) ::
     (B (TokSym SymRParen) _) :: remaining) suffix (SA recur) =
  let (basisNodeId, nextNodeId) = reserveNodeId nodeId
      basis = surfaceAstNode
        (MkAstInfo basisNodeId (sourceSpan basisBounds)) rawBasis
   in succT $
        parseControlAfterControls expressionNodeId ctrlBounds controls
          (Just basis) smaller nextNodeId remaining
          (suffixWithinStrict
            (uncons $ uncons $ uncons $ uncons $ uncons Same) suffix) recur
parseControlAfterControls expressionNodeId ctrlBounds controls onBasis smaller nodeId
    ((B (TokSym SymDot) _) ::
     (B (TokBuiltin BuiltinApply) _) ::
     (B (TokSym SymLParen) _) :: afterOpen) suffix _ =
  case succT $
         smaller.entry CompleteExpression nodeId afterOpen
           (suffixWithinStrict (uncons $ uncons $ uncons Same) suffix) of
    Fail0 parseError => Fail0 parseError
    Succ0 (callable, afterCallableNodeId) afterCallable =>
      case afterCallable of
        (B (TokSym SymRParen) closeBounds) :: remaining =>
          Succ0
            (surfaceAstNode
              (MkAstInfo expressionNodeId
                (sourceSpan (ctrlBounds <+> closeBounds)))
              (ExprCtrl (ControlledCallable controls onBasis callable)),
             afterCallableNodeId)
            remaining
        (B unexpected unexpectedBounds) :: _ =>
          Fail0 (B (Expected [")"] (describeToken unexpected)) unexpectedBounds)
        [] => Fail0 (B EOI NoBounds)
parseControlAfterControls expressionNodeId ctrlBounds controls onBasis smaller
    nodeId tokens@((B (TokSym SymLBrace) _) :: _) suffix acc =
  case parseBracedBlockWithin smaller nodeId tokens (weaken suffix) acc of
    Fail0 parseError => Fail0 parseError
    Succ0 (controlledBlock, finalNodeId) finalTokens =>
      Succ0
        (surfaceAstNode
          (MkAstInfo expressionNodeId
            (mergeSpans (sourceSpan ctrlBounds) controlledBlock.astInfo.span))
          (ExprCtrl (ControlledBlock controls onBasis controlledBlock)),
         finalNodeId)
        finalTokens
parseControlAfterControls _ _ _ _ _ _ [] _ _ = Fail0 (B EOI NoBounds)
parseControlAfterControls _ _ _ _ _ _
    ((B token bounds) :: _) _ _ =
  Fail0
    (B
      (Expected ["`.apply(...)` or a controlled block"] (describeToken token))
      bounds)

||| Parses `ctrl(...)` controls, an optional basis clause, and the callable or
||| block continuation after the `ctrl` builtin has been consumed.
||| Tested by: `fn f() {ctrl(&q0, &q1).on(bs"10").apply(H)(&q2)}`.
export
parseControlExpression :
     {0 root : List (Bounded Token)}
  -> Bounds
  -> NestedRule True SurfaceExpr root
parseControlExpression _ _ _ [] _ _ = Fail0 (B EOI NoBounds)
parseControlExpression ctrlBounds smaller nodeId
    ((B (TokSym SymLParen) _) :: afterOpen) suffix (SA recur) =
  let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId
   in case succT $
             parseExpressionList SymRParen [<] smaller
               afterExpressionNodeId afterOpen
               (suffixWithinStrict (uncons Same) suffix) recur of
        Fail0 parseError => Fail0 parseError
        Succ0 (MkCommaList [] closeBounds, _) _ =>
          failWithCustomError
            (ParseErrorWithMessage
              "`ctrl` requires at least one control qbit.")
            (ctrlBounds <+> closeBounds)
        Succ0 (MkCommaList (firstControl :: remainingControls) closeBounds, afterControlsNodeId)
              afterControls @{controlsSuffix} =>
          succT $
            parseControlAfterControls expressionNodeId ctrlBounds
              (firstControl ::: remainingControls) Nothing smaller afterControlsNodeId afterControls
              (suffixWithinStrict controlsSuffix suffix) recur
parseControlExpression _ _ _ ((B token bounds) :: _) _ _ =
  Fail0 (B (Expected ["`(` after `ctrl`"] (describeToken token)) bounds)

||| Parses adjoint callable syntax `(f)` or an `{ ... }` block after the
||| `adjoint` keyword has been consumed.
||| Tested by: `fn f() {adjoint(f)(q1, q2, q3)}` and
||| `fn f() {adjoint {H(&q1); CT(&q1, &q2)}}`.
export
parseAdjointExpression :
     {0 root : List (Bounded Token)}
  -> Bounds
  -> NestedRule True SurfaceExpr root
parseAdjointExpression _ _ _ [] _ _ = Fail0 (B EOI NoBounds)
parseAdjointExpression _ _ _
    ((B (TokSym SymLParen) openBounds) ::
     (B (TokSym SymRParen) closeBounds) :: _) _ _ =
  failWithCustomError
    (ParseErrorWithMessage
      "`adjoint(...)` requires one callable expression.")
    (openBounds <+> closeBounds)
parseAdjointExpression adjointBounds smaller nodeId
    ((B (TokSym SymLParen) _) :: afterOpen) suffix _ =
  let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId
   in case succT $
             smaller.entry CompleteExpression afterExpressionNodeId afterOpen
               (suffixWithinStrict (uncons Same) suffix) of
        Fail0 parseError => Fail0 parseError
        Succ0 (callable, afterCallableNodeId) afterCallable =>
          case afterCallable of
            (B (TokSym SymRParen) closeBounds) :: remaining =>
              Succ0
                (surfaceAstNode
                  (MkAstInfo expressionNodeId
                    (sourceSpan (adjointBounds <+> closeBounds)))
                  (ExprAdjoint (AdjointOfCallable callable)),
                 afterCallableNodeId)
                remaining
            (B unexpected unexpectedBounds) :: _ =>
              Fail0 (B (Expected [")"] (describeToken unexpected)) unexpectedBounds)
            [] => Fail0 (B EOI NoBounds)
parseAdjointExpression adjointBounds smaller nodeId
    ((B (TokSym SymLBrace) openBounds) :: remaining) suffix acc =
  let (expressionNodeId, afterExpressionNodeId) = reserveNodeId nodeId
   in case parseBracedBlockWithin smaller afterExpressionNodeId
               (B (TokSym SymLBrace) openBounds :: remaining) (weaken suffix) acc of
        Fail0 parseError => Fail0 parseError
        Succ0 (adjointedBlock, finalNodeId) finalTokens =>
          Succ0
            (surfaceAstNode
              (MkAstInfo expressionNodeId
                (mergeSpans (sourceSpan adjointBounds) adjointedBlock.astInfo.span))
              (ExprAdjoint (AdjointBlock adjointedBlock)),
             finalNodeId)
            finalTokens
parseAdjointExpression _ _ _ ((B token bounds) :: _) _ _ =
  Fail0
    (B
      (Expected ["`(` or `{` after `adjoint`"] (describeToken token))
      bounds)
