module Compiler.Frontend.Parser.Type.Functions

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Type
import Compiler.Frontend.Parser.CommaList
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.RuleTypes

%default total

||| Parses one named and typed parameter inside a function type.
||| Tested by: `fn callback(f: fn(value: i32)) {}`.
parseFunctionTypeParameter :
     SourceFileName
  => {0 root : List (Bounded Token)}
  -> (parseNestedType : StrictSuffixEntry SurfaceTy root)
  -> StrictSuffixEntry
       (SurfaceAstNode (FunctionTypeParameterNode SurfaceAstPhase SurfaceExpr)) root
parseFunctionTypeParameter parseNestedType nodeId tokens suffix =
  let (parameterNodeId, afterParameterNodeId) = reserveNodeId nodeId in
  case parseName "function type parameter name" afterParameterNodeId tokens suffixAcc of
    Fail0 parseError => Fail0 parseError
    Succ0 (parameterName, afterNameNodeId) afterName @{nameSuffix} =>
      case afterName of
        (B (TokSym SymColon) _ :: afterColon) =>
          case succT $
                 parseNestedType afterNameNodeId afterColon
                   (trans (uncons nameSuffix) suffix) of
            Fail0 parseError => Fail0 parseError
            Succ0 (parameterType, finalNodeId) finalTokens =>
              Succ0
                (surfaceAstNode
                  (MkAstInfo parameterNodeId
                    (mergeSpans parameterName.astInfo.span parameterType.astInfo.span))
                  (MkFunctionTypeParameterNode parameterName parameterType),
                 finalNodeId)
                finalTokens
        [] => Fail0 (B EOI NoBounds)
        (B unexpected unexpectedBounds :: _) =>
          Fail0 (B (Expected [":"] (describeToken unexpected)) unexpectedBounds)

||| Parses a function type, its optional effect, parameters, and optional return type.
||| Tested by: `fn callback(f: fn(value: i32)) {}`.
export
parseFunctionType :
     SourceFileName
  => {0 root : List (Bounded Token)}
  -> (parseNestedType : StrictSuffixEntry SurfaceTy root)
  -> NodeId
  -> Maybe (SurfaceAstNode FunctionEffect)
  -> Bounds
  -> StrictSuffixEntry SurfaceTy root
parseFunctionType _ _ _ _ _ [] _ = Fail0 (B EOI NoBounds)
parseFunctionType parseNestedType typeNodeId effect startBounds nodeId
    (B (TokSym SymLParen) _ :: remaining) suffix =
  case succT $
         parseCommaList SymRParen [<] (parseFunctionTypeParameter parseNestedType)
           nodeId remaining (trans (uncons Same) suffix) suffixAcc of
    Fail0 parseError => Fail0 parseError
    Succ0 (MkCommaList functionParams closeBounds, afterParamsNodeId)
          afterParams @{paramsSuffix} =>
      case afterParams of
        (B (TokSym SymArrow) _ :: afterArrow) =>
          case succT $
                 parseNestedType afterParamsNodeId afterArrow
                   (trans (uncons paramsSuffix) suffix) of
            Fail0 parseError => Fail0 parseError
            Succ0 (returnType, finalNodeId) finalTokens =>
              Succ0
                (surfaceAstNode
                  (MkAstInfo typeNodeId
                    (mergeSpans (sourceSpan startBounds) returnType.astInfo.span))
                  (TyFunction effect functionParams (Just returnType)),
                 finalNodeId)
                finalTokens
        _ =>
          Succ0
            (surfaceAstNode
              (MkAstInfo typeNodeId
                (sourceSpan (startBounds <+> closeBounds)))
              (TyFunction effect functionParams Nothing),
             afterParamsNodeId)
            afterParams
parseFunctionType _ _ _ _ _ ((B token bounds) :: _) _ =
  Fail0 (B (Expected ["`(` after `fn`"] (describeToken token)) bounds)

||| Parses an effect-qualified function type, requiring `fn` after the effect.
||| Tested by:
||| `general fn phase_kickback(oracle: unitary fn(qs: [qbit; 4], target: qbit) -> ([qbit; 4], qbit)) {}`.
export
parseEffectFunctionType :
     SourceFileName
  => {0 root : List (Bounded Token)}
  -> (parseNestedType : StrictSuffixEntry SurfaceTy root)
  -> NodeId
  -> FunctionEffect
  -> Bounds
  -> StrictSuffixEntry SurfaceTy root
parseEffectFunctionType parseNestedType typeNodeId effect effectBounds nodeId
    ((B (TokKw KwFn) fnBounds) :: remaining) suffix =
  let (effectNodeId, nextNodeId) = reserveNodeId nodeId
      locatedEffect = surfaceAstNode
        (MkAstInfo effectNodeId (sourceSpan effectBounds)) effect
   in succT $ parseFunctionType parseNestedType typeNodeId (Just locatedEffect)
        (effectBounds <+> fnBounds) nextNodeId remaining
        (trans (uncons Same) suffix)
parseEffectFunctionType _ _ effect _ _ ((B token bounds) :: _) _ =
  Fail0 (B (Expected ["`fn` after `" ++ show effect ++ "`"] (describeToken token)) bounds)
parseEffectFunctionType _ _ _ _ _ [] _ = Fail0 (B EOI NoBounds)
