module Compiler.Frontend.Parser.Type.Paths

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Type
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.RuleTypes

%default total

||| Parses the `::name` segments following the first name of a type path.
||| The first segment is handled by `parsePathType`; this helper consumes only
||| complete `:: identifier` pairs and deliberately succeeds without consuming
||| anything when the next token is not another segment. Recursion returns the
||| merged bounds of the tail's segments (`NoBounds` is the neutral element of
||| `<+>`, so an empty tail vanishes) so the caller can span the complete path.
||| The explicit suffix composition proves that every returned token list is a
||| suffix of the original input.
||| Tested by: `fn use_types(config: my_module::Config) {}`.
parseTypePathTail : Rule False TypePathTail
parseTypePathTail nodeId
    ((B (TokSym SymDoubleColon) _) ::
     (B (TokIdent name) nameBounds) :: remaining) (SA recur) =
  let (segmentNodeId, nextNodeId) = reserveNodeId nodeId
      segment = surfaceAstNode
        (MkAstInfo segmentNodeId (sourceSpan nameBounds))
        (PathSegmentName name)
   in case succF $ parseTypePathTail nextNodeId remaining recur of
        Fail0 parseError => Fail0 parseError
        Succ0 (MkTypePathTail segments lastBounds, finalNodeId) finalTokens =>
          Succ0
            (MkTypePathTail (segment :: segments) (nameBounds <+> lastBounds),
             finalNodeId)
            finalTokens
parseTypePathTail nodeId tokens _ =
  Succ0 (MkTypePathTail [] NoBounds, nodeId) tokens @{Same}

||| Builds a named or qualified path type from its first identifier and tail.
||| Tested by: `fn use_types(person: Person, config: my_module::Config) {}`.
export
parsePathType :
     NodeId -> String -> Bounds -> Rule False SurfaceTy
parsePathType typeNodeId firstName firstBounds nodeId tokens acc =
  let (pathNodeId, afterPathNodeId) = reserveNodeId nodeId
      (segmentNodeId, afterSegmentNodeId) = reserveNodeId afterPathNodeId
      firstSegment = surfaceAstNode
        (MkAstInfo segmentNodeId (sourceSpan firstBounds))
        (PathSegmentName firstName)
   in case parseTypePathTail afterSegmentNodeId tokens acc of
        Fail0 parseError => Fail0 parseError
        Succ0 (MkTypePathTail segments lastBounds, finalNodeId) finalTokens =>
          let pathBounds = firstBounds <+> lastBounds
              typePath = surfaceAstNode
                (MkAstInfo pathNodeId (sourceSpan pathBounds))
                (MkPathNode firstSegment segments)
              pathType = surfaceAstNode
                (MkAstInfo typeNodeId (sourceSpan pathBounds))
                (TyPath typePath)
           in Succ0 (pathType, finalNodeId) finalTokens
