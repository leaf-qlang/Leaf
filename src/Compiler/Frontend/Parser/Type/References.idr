module Compiler.Frontend.Parser.Type.References

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Syntax.Type
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.RuleTypes

%default total

||| Wraps a parsed inner type as a reference type with the given borrow node.
wrapReferenceType :
     SourceFileName
  => {0 tokens : List (Bounded Token)}
  -> NodeId
  -> SurfaceAstNode BorrowKind
  -> Bounds
  -> Res True Token tokens CustomParseError (SurfaceTy, Nat)
  -> Res True Token tokens CustomParseError (SurfaceTy, Nat)
wrapReferenceType _ _ _ (Fail0 parseError) = Fail0 parseError
wrapReferenceType typeNodeId borrow ampBounds
    (Succ0 (referencedType, finalNodeId) finalTokens) =
  Succ0
    (surfaceAstNode
      (MkAstInfo typeNodeId
        (mergeSpans (sourceSpan ampBounds) referencedType.astInfo.span))
      (TyReference borrow referencedType),
     finalNodeId)
    finalTokens

||| Parses the type a reference refers to. A reference borrows its referent
||| without owning it, so a quantum usage qualifier written directly after `&`
||| or `&mut` is rejected here; post-parse validation rejects one nested
||| deeper (`&[linear qbit]`).
||| Tested by: `fn bad(q: &affine qbit) {}`.
parseReferentType :
     SourceFileName
  => {0 root : List (Bounded Token)}
  -> (parseNestedType : StrictSuffixEntry SurfaceTy root)
  -> StrictSuffixEntry SurfaceTy root
parseReferentType parseNestedType nodeId ((B token bounds) :: remaining) suffix =
  case quantumUsageQualifierFromToken token of
    Just quantumUsage =>
      failWithCustomError
        (ParseErrorWithMessage (qualifierBehindReferenceMessage quantumUsage))
        bounds
    Nothing => parseNestedType nodeId ((B token bounds) :: remaining) suffix
parseReferentType parseNestedType nodeId [] suffix = parseNestedType nodeId [] suffix

||| Parses shared and mutable reference types beginning with `&`.
||| Tested by: `fn borrow(person: &Person, mutable: &mut Person) {}`.
export
parseReferenceType :
     SourceFileName
  => {0 root : List (Bounded Token)}
  -> (parseNestedType : StrictSuffixEntry SurfaceTy root)
  -> NodeId
  -> Bounds
  -> StrictSuffixEntry SurfaceTy root
parseReferenceType parseNestedType typeNodeId ampBounds nodeId
    ((B (TokKw KwMut) mutBounds) :: remaining) suffix =
  let (borrowNodeId, afterBorrowNodeId) = reserveNodeId nodeId
      borrow = surfaceAstNode
        (MkAstInfo borrowNodeId (sourceSpan (ampBounds <+> mutBounds)))
        MutableBorrow
   in wrapReferenceType typeNodeId borrow ampBounds $
        succT $
          parseReferentType parseNestedType afterBorrowNodeId remaining
            (trans (uncons Same) suffix)
parseReferenceType parseNestedType typeNodeId ampBounds nodeId tokens suffix =
  let (borrowNodeId, afterBorrowNodeId) = reserveNodeId nodeId
      borrow = surfaceAstNode
        (MkAstInfo borrowNodeId (sourceSpan ampBounds)) SharedBorrow
   in wrapReferenceType typeNodeId borrow ampBounds $
        parseReferentType parseNestedType afterBorrowNodeId tokens suffix

||| Parses the types beginning with `&&`, which is two `&` where a type starts, as
||| in Rust: `&&T` is a shared reference to `&T`, and `&&mut T` is one to `&mut T`.
||| Tested by: `fn borrow_twice(shared: &&i32, mutable: &&mut i32) {}`.
export
parseReferenceToReferenceType :
     SourceFileName
  => {0 root : List (Bounded Token)}
  -> (parseNestedType : StrictSuffixEntry SurfaceTy root)
  -> NodeId
  -> Bounds
  -> StrictSuffixEntry SurfaceTy root
parseReferenceToReferenceType parseNestedType typeNodeId doubleAmpersandBounds
    nodeId tokens suffix =
  let (outerAmpersandBounds, innerAmpersandBounds) =
        boundsOfBothAmpersands doubleAmpersandBounds
      (outerBorrowNodeId, afterOuterBorrowNodeId) = reserveNodeId nodeId
      (innerTypeNodeId, afterInnerTypeNodeId) = reserveNodeId afterOuterBorrowNodeId
      outerBorrow = surfaceAstNode
        (MkAstInfo outerBorrowNodeId (sourceSpan outerAmpersandBounds)) SharedBorrow
   in wrapReferenceType typeNodeId outerBorrow outerAmpersandBounds $
        parseReferenceType parseNestedType innerTypeNodeId innerAmpersandBounds
          afterInnerTypeNodeId tokens suffix
