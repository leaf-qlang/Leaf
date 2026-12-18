module Compiler.Frontend.TypeChecker.Phases.BodyCheck.AssignmentRules

import Compiler.Helper
import Data.SortedMap

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification

%default total

--------------------------------------------------------------------------------
-- Pass B: assignment
--------------------------------------------------------------------------------

||| The type pass B recorded for an expression it has already typed, resolved.
recordedResolvedExpressionType : (typedExpression : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
recordedResolvedExpressionType typedExpression = do
  checkerState <- get
  case lookup typedExpression.astInfo.nodeId checkerState.inferenceState.expressionTypes of
    Just expressionType => liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences expressionType)
    Nothing => unreachable __FILE__ {function = "recordedResolvedExpressionType"} {reason = "an expression on the path to a place was not typed before the path"}

mutual
  ||| The reference types a write to an element or a component of `placeObject` goes
  ||| through: every reference around the object, which indexing and tuple indexing read
  ||| through, then the references the object's own place is reached through.
  referenceTypesWrittenThroughToReachPartOf : (placeObject : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) (List TcType)
  referenceTypesWrittenThroughToReachPartOf placeObject = do
    objectType <- recordedResolvedExpressionType placeObject
    referenceTypesToReachObject <- referenceTypesWrittenThroughToReachPlace placeObject
    pure (referenceTypesAround objectType ++ referenceTypesToReachObject)

  ||| The reference types a write to the place an expression names, or a mutable borrow of
  ||| it, goes through, as in Rust's place expressions: an index or a tuple index reaches
  ||| its place through its object, and a dereference through the one reference it
  ||| dereferences. Any other expression, such as a local's name or a call, starts the
  ||| path, so the references in its own type are not written through: `r = s;` writes `r`
  ||| itself.
  export
  referenceTypesWrittenThroughToReachPlace : (placeExpression : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) (List TcType)
  referenceTypesWrittenThroughToReachPlace (MkAstNode _ _ placeNode) =
    case placeNode of
      ExprIndex indexedObject _ => referenceTypesWrittenThroughToReachPartOf indexedObject
      ExprTupleIndex tupleObject _ => referenceTypesWrittenThroughToReachPartOf tupleObject
      ExprUnary (MkAstNode _ _ UnaryDereference) dereferencedReference => do
        referenceType <- recordedResolvedExpressionType dereferencedReference
        referenceTypesToReachReference <- referenceTypesWrittenThroughToReachPlace dereferencedReference
        pure (referenceType :: referenceTypesToReachReference)
      _ => pure []

||| The reference types a write to an assignment target goes through, once the target is
||| typed.
export
referenceTypesWrittenThroughToReachAssignmentTarget : AssignmentTargetNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) (List TcType)
referenceTypesWrittenThroughToReachAssignmentTarget targetNode =
  case targetNode of
    AssignTargetName _ => pure []
    AssignTargetIndex indexedObject _ => referenceTypesWrittenThroughToReachPartOf indexedObject
    AssignTargetTupleIndex tupleObject _ => referenceTypesWrittenThroughToReachPartOf tupleObject
    AssignTargetField _ _ => unreachable __FILE__ {function = "referenceTypesWrittenThroughToReachAssignmentTarget"} {reason = "typing a field target never succeeds"}
    AssignTargetDereference dereferencedReference => do
      referenceType <- recordedResolvedExpressionType dereferencedReference
      referenceTypesToReachReference <- referenceTypesWrittenThroughToReachPlace dereferencedReference
      pure (referenceType :: referenceTypesToReachReference)

||| The symbol whose own value holds the place an expression names: a name, or an index
||| or a tuple index of such a place. A dereference, or any other expression, holds no
||| place of a symbol's own value.
rootSymbolOfPlace : (placeExpression : ResolvedExpr) -> Maybe SymbolId
rootSymbolOfPlace (MkAstNode _ _ placeNode) =
  case placeNode of
    ExprName (MkAstNode _ _ resolvedName) => Just resolvedName.nameNodeSymbolId
    ExprIndex indexedObject _ => rootSymbolOfPlace indexedObject
    ExprTupleIndex tupleObject _ => rootSymbolOfPlace tupleObject
    _ => Nothing

||| The symbol whose own value holds the place an assignment target names, as for
||| rootSymbolOfPlace: `x` for `x = v`, `x[i].0 = v` and `x.0 += v`, and none for `*r = v`.
rootSymbolOfAssignmentTarget : AssignmentTargetNode ResolvedAstPhase -> Maybe SymbolId
rootSymbolOfAssignmentTarget targetNode =
  case targetNode of
    AssignTargetName (MkAstNode _ _ resolvedName) => Just resolvedName.nameNodeSymbolId
    AssignTargetIndex indexedObject _ => rootSymbolOfPlace indexedObject
    AssignTargetTupleIndex tupleObject _ => rootSymbolOfPlace tupleObject
    AssignTargetField _ _ => unreachable __FILE__ {function = "rootSymbolOfAssignmentTarget"} {reason = "typing a field target never succeeds"}
    AssignTargetDereference _ => Nothing

||| Only a local variable or a parameter has a place of its own to assign. A constant's
||| value is copied wherever the constant is used, and a function names code, so assigning
||| one is InvalidAssignmentTarget at the target, as rustc reports E0070 (`N = 2;`, `N +=
||| 1;`, `g = g;`). Leaf also rejects writing a part of a constant's value, `N[0] = 1;` or
||| `N.0 = 1;`, which Rust accepts with a warning: the write would go to a copy and be lost
||| Runs once the target is typed. A write that goes through a reference is left to the reference 
||| rules: a constant holds no `&mut`, so a write through a reference it holds is AssignmentThroughSharedReference.
export
checkAssignmentTargetIsPartOfLocalOrParameter : (targetSpan : SourceSpan) -> AssignmentTargetNode ResolvedAstPhase -> (referenceTypesWrittenThrough : List TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkAssignmentTargetIsPartOfLocalOrParameter targetSpan targetNode referenceTypesWrittenThrough =
  when (null referenceTypesWrittenThrough) $
    case rootSymbolOfAssignmentTarget targetNode of
      Nothing => pure ()
      Just rootSymbolId => do
        checkerState <- get
        case lookup rootSymbolId checkerState.typeTables.symbols of
          Nothing => unreachable __FILE__ {function = "checkAssignmentTargetIsPartOfLocalOrParameter"} {reason = "the target's root symbol is not in the symbol table"}
          Just rootSymbolInfo =>
            case rootSymbolInfo.symbolKind of
              SymbolLocalBinding => pure ()
              SymbolFunctionParameter => pure ()
              SymbolSelfReceiverParameter => pure ()
              SymbolConstant => liftTypeError (InvalidAssignmentTarget "constant" rootSymbolInfo.declaredName targetSpan)
              SymbolFunction => liftTypeError (InvalidAssignmentTarget "function" rootSymbolInfo.declaredName targetSpan)
              SymbolAssociatedFunction => liftTypeError (InvalidAssignmentTarget "function" rootSymbolInfo.declaredName targetSpan)
              SymbolMethod => liftTypeError (InvalidAssignmentTarget "method" rootSymbolInfo.declaredName targetSpan)
              SymbolModule => liftTypeError (InvalidAssignmentTarget "module" rootSymbolInfo.declaredName targetSpan)
              SymbolStruct => liftTypeError (InvalidAssignmentTarget "struct" rootSymbolInfo.declaredName targetSpan)
              SymbolField => liftTypeError (InvalidAssignmentTarget "field" rootSymbolInfo.declaredName targetSpan)
              SymbolEnum => liftTypeError (InvalidAssignmentTarget "enum" rootSymbolInfo.declaredName targetSpan)
              SymbolEnumVariant => liftTypeError (InvalidAssignmentTarget "enum variant" rootSymbolInfo.declaredName targetSpan)
              SymbolQEnum => liftTypeError (InvalidAssignmentTarget "qenum" rootSymbolInfo.declaredName targetSpan)
              SymbolQEnumVariant => liftTypeError (InvalidAssignmentTarget "qenum variant" rootSymbolInfo.declaredName targetSpan)

||| A qbit reference is a shared reference whose referent holds a qbit, directly or behind
||| other references: a reference to a qbit reference is treated as a qbit reference
||| (decided 2026-12-18), so `& &qbit`, `&[&qbit]` and `&(&qbit, i32)` are qbit references,
||| as `&qbit`, `&[qbit]` and `&(qbit, i32)` are. Quantum operations update the qubits
||| behind it, and nothing else may change what it reaches. A `&mut T` is one only when its
||| referent holds an owned qbit, which the borrow rules reject; one whose referent holds
||| qbit references, such as `&mut [&qbit]`, is an ordinary mutable reference.
isQbitReference : (resolvedReferenceType : TcType) -> Bool
isQbitReference resolvedReferenceType =
  case resolvedReferenceType of
    TcReferenceType SharedBorrow referencedType => resolvedTypeHoldsQbitEvenBehindReferences referencedType
    TcReferenceType MutableBorrow referencedType => resolvedTypeHoldsOwnedQbit referencedType
    _ => False

isSharedReference : (resolvedReferenceType : TcType) -> Bool
isSharedReference resolvedReferenceType =
  case resolvedReferenceType of
    TcReferenceType SharedBorrow _ => True
    _ => False

||| Runs once the target is typed, before the assigned value is checked, and returns
||| whether it recorded the write check for writeback. A write through a qbit reference
||| that is already known is AssignmentThroughQbitReference at the target: the place behind
||| a qbit reference has the type the reference gives it, without quantum usage, so
||| checking an owned qubit against it first would report a type mismatch instead (`p.0 =
||| q;` with `p: &(qbit, i32)`). A referent that still holds an open general variable may
||| yet hold an owned qbit, so the write check is then recorded and run at writeback, once
||| every referent is final. Recording it before the value is checked keeps the diagnostic
||| independent of where a referent's type is fixed, the value included, and a dereference
||| on the target's path, recorded while the target was typed, still runs first: `*r = [q;
||| 0];` with `r: &[_; 0]` is DereferenceOfQbitReference at `*r`, as it is when the
||| referent is known to be `[qbit; 0]`.
export
checkWriteThroughReferencesBeforeValue : (targetSpan : SourceSpan) -> (referenceTypesWrittenThrough : List TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
checkWriteThroughReferencesBeforeValue targetSpan referenceTypesWrittenThrough = do
  resolvedReferenceTypes <- liftInferenceOperationIntoTypeChecker (traverse resolveTcTypeThroughParentReferences referenceTypesWrittenThrough)
  if any isQbitReference resolvedReferenceTypes
    then liftTypeError (AssignmentThroughQbitReference targetSpan)
    else do
      referenceTypesHoldNoOpenGeneralVariable <- traverse typeHoldsNoOpenGeneralVariable resolvedReferenceTypes
      if all id referenceTypesHoldNoOpenGeneralVariable
        then pure False
        else do
          recordDeferredTypeRuleCheck (DeferredWriteThroughReferencesCheck targetSpan referenceTypesWrittenThrough)
          pure True

||| The write check for referents whose types are known: a write through a qbit reference
||| is AssignmentThroughQbitReference at the target, and a write through any other shared
||| reference is AssignmentThroughSharedReference. A write that goes through both kinds is
||| AssignmentThroughQbitReference. It runs after the assigned value is checked, as rustc
||| reports a type error before a write through a shared reference, or at writeback for a
||| check that checkWriteThroughReferencesBeforeValue recorded.
export
checkWriteThroughReferences : (targetSpan : SourceSpan) -> (referenceTypesWrittenThrough : List TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkWriteThroughReferences targetSpan referenceTypesWrittenThrough = do
  resolvedReferenceTypes <- liftInferenceOperationIntoTypeChecker (traverse resolveTcTypeThroughParentReferences referenceTypesWrittenThrough)
  if any isQbitReference resolvedReferenceTypes
    then liftTypeError (AssignmentThroughQbitReference targetSpan)
    else when (any isSharedReference resolvedReferenceTypes) $
      liftTypeError (AssignmentThroughSharedReference targetSpan)

||| A mutable borrow of a place reached through a qbit reference would let the place
||| change, so it is AssignmentThroughQbitReference at the borrow, as a write would be
||| (`&mut p.1` with `p: &(qbit, i32)`). Through any other shared reference it is
||| MutableBorrowThroughSharedReference at the borrow, as in Rust (`&mut r.0` with `r:
||| &(i32, i32)`, `&mut *r` with `r: &i32`). The implicit reborrow of a place checked
||| against an expected `&mut T` is checked the same way at the place (`inc(rs[0])` with
||| `rs: &[&mut i32]`, see checkExpression). A borrow that goes through both kinds is
||| AssignmentThroughQbitReference. Whether a place reached only through mutable
||| references, or through none, may be borrowed mutably is pass C's check. A referent that
||| still holds an open general variable may yet hold an owned qbit, so while no qbit
||| reference is known, the check is recorded and repeated at writeback, once every
||| referent is final.
export
checkMutableBorrowThroughReferences : (borrowSpan : SourceSpan) -> (referenceTypesBorrowedThrough : List TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkMutableBorrowThroughReferences borrowSpan referenceTypesBorrowedThrough = do
  resolvedReferenceTypes <- liftInferenceOperationIntoTypeChecker (traverse resolveTcTypeThroughParentReferences referenceTypesBorrowedThrough)
  if any isQbitReference resolvedReferenceTypes
    then liftTypeError (AssignmentThroughQbitReference borrowSpan)
    else do
      referenceTypesHoldNoOpenGeneralVariable <- traverse typeHoldsNoOpenGeneralVariable resolvedReferenceTypes
      if all id referenceTypesHoldNoOpenGeneralVariable
        then when (any isSharedReference resolvedReferenceTypes) $
          liftTypeError (MutableBorrowThroughSharedReference borrowSpan)
        else recordDeferredTypeRuleCheck (DeferredMutableBorrowThroughReferencesCheck borrowSpan referenceTypesBorrowedThrough)
