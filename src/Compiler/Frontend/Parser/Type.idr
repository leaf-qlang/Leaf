module Compiler.Frontend.Parser.Type

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Type
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.RuleTypes
import Compiler.Frontend.Parser.Type.ArraysAndTuples
import Compiler.Frontend.Parser.Type.Functions
import Compiler.Frontend.Parser.Type.Paths
import Compiler.Frontend.Parser.Type.References

%default total

||| Parses the `qbit` following a quantum usage qualifier. A qualifier applies to
||| a single qbit, so anything else is rejected at the token following it: a
||| second qualifier, and qbit collections, which qualify their elements.
||| Tested by: `fn qualified(q: affine qbit, pair: (linear qbit, affine qbit)) {}`.
parseQualifiedQbit :
     SourceFileName
  => NodeId
  -> SurfaceAstNode QuantumUsageQualifier
  -> (nextNodeId : Nat)
  -> (tokens : List (Bounded Token))
  -> Res True Token tokens CustomParseError (SurfaceTy, Nat)
parseQualifiedQbit typeNodeId qualifier nodeId
    ((B (TokTypPrim TypPrimQbit) qbitBounds) :: remaining) =
  let (qbitNodeId, nextNodeId) = reserveNodeId nodeId
      qbitType = surfaceAstNode
        (MkAstInfo qbitNodeId (sourceSpan qbitBounds))
        (TyPrimitive TypPrimQbit)
   in Succ0
        (surfaceAstNode
          (MkAstInfo typeNodeId
            (mergeSpans qualifier.astInfo.span qbitType.astInfo.span))
          (TyQualified qualifier qbitType),
         nextNodeId)
        remaining
parseQualifiedQbit _ qualifier _ ((B token bounds) :: _) =
  failWithCustomError
    (ParseErrorWithMessage (qualifiedNonQbitMessage qualifier.nodeValue token))
    bounds
parseQualifiedQbit _ _ _ [] = Fail0 (B EOI NoBounds)

||| Dispatches to the parser for a primitive, path, reference, array, tuple,
||| qualified, or function type. After the head token, each rule can parse
||| nested types on strict suffixes of this input through `parseNestedType`.
||| Tested by: `fn use_types(person: Person, config: my_module::Config) {}`.
export
parseTypeWithin : TypeRule True SurfaceTy
parseTypeWithin _ [] _ _ = Fail0 (B EOI NoBounds)
parseTypeWithin nodeId ((B token bounds) :: remaining) smaller (SA recur) =
  let (typeNodeId, nextNodeId) = reserveNodeId nodeId
      parseNestedType : StrictSuffixEntry SurfaceTy (B token bounds :: remaining)
      parseNestedType childNodeId tokens suffix =
        parseTypeWithin childNodeId tokens (rebaseSmaller smaller suffix) (recur @{suffix})
   in case token of
        TokTypPrim TypPrimQState =>
          failWithCustomError
            (UnsupportedFeature "The `qstate` type is not yet supported.") bounds
        TokTypPrim primitiveName =>
          Succ0
            (surfaceAstNode
              (MkAstInfo typeNodeId (sourceSpan bounds))
              (TyPrimitive primitiveName),
             nextNodeId)
            remaining
        TokSym SymLParen =>
          succT $
            parseParenType parseNestedType typeNodeId bounds nextNodeId remaining
              (uncons Same)
        TokSym SymLBracket =>
          succT $
            parseArrayType parseNestedType (smaller.entry CompleteExpression)
              typeNodeId bounds nextNodeId remaining (uncons Same)
        TokSym SymAmp =>
          succT $
            parseReferenceType parseNestedType typeNodeId bounds nextNodeId remaining
              (uncons Same)
        TokSym SymAndAnd =>
          succT $
            parseReferenceToReferenceType parseNestedType typeNodeId bounds nextNodeId
              remaining (uncons Same)
        TokIdent typeNameText =>
          succT $ parsePathType typeNodeId typeNameText bounds nextNodeId remaining recur
        TokKw keyword =>
          case storageQualifierFromKeyword keyword of
            Just storageQualifier =>
              case typeQuantumUsageQualifier storageQualifier of
                Left message =>
                  failWithCustomError (ParseErrorWithMessage message) bounds
                Right quantumUsage =>
                  let (qualifierNodeId, afterQualifierNodeId) =
                        reserveNodeId nextNodeId
                      locatedQualifier = surfaceAstNode
                        (MkAstInfo qualifierNodeId (sourceSpan bounds)) quantumUsage
                   in succT $
                        parseQualifiedQbit typeNodeId locatedQualifier
                          afterQualifierNodeId remaining
            Nothing =>
              case functionEffectFromKeyword keyword of
                Just effect =>
                  succT $ parseEffectFunctionType parseNestedType typeNodeId effect bounds
                    nextNodeId remaining (uncons Same)
                Nothing =>
                  case keyword of
                    KwFn =>
                      succT $ parseFunctionType parseNestedType typeNodeId Nothing bounds
                        nextNodeId remaining (uncons Same)
                    _ =>
                      Fail0
                        (B (Expected ["a type declaration"] (describeToken token)) bounds)
        _ => Fail0 (B (Expected ["a type declaration"] (describeToken token)) bounds)
