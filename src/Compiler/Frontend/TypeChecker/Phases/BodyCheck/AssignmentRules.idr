module Compiler.Frontend.TypeChecker.Phases.BodyCheck.AssignmentRules

import Compiler.Helper
import Data.SortedMap

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ReferenceRules
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Pass B: assignment
--------------------------------------------------------------------------------

||| The reference types a write to an assignment target goes through, once the target is
||| typed.
export
referenceTypesWrittenThroughToReachAssignmentTarget : AssignmentTargetNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) (List TcType)
referenceTypesWrittenThroughToReachAssignmentTarget targetNode =
  case targetNode of
    AssignTargetName _ => pure []
    AssignTargetIndex indexedObject _ => referenceTypesToReachPartOf indexedObject
    AssignTargetTupleIndex tupleObject _ => referenceTypesToReachPartOf tupleObject
    AssignTargetField _ _ => unreachable __FILE__ {function = "referenceTypesWrittenThroughToReachAssignmentTarget"} {reason = "typing a field target never succeeds"}
    AssignTargetDereference dereferencedReference => do
      referenceType <- recordedResolvedExpressionType dereferencedReference
      referenceTypesToReachReference <- referenceTypesToReachPlace dereferencedReference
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
||| one is InvalidAssignmentTarget at the target, as rustc reports E0070 for `N = 2;` and
||| `g = g;` and E0067 for `N += 1;`. Leaf also rejects writing a part of a constant's
||| value, `N[0] = 1;` or `N.0 = 1;`, which Rust accepts with a warning: the write would go
||| to a copy and be lost. Runs once the target is typed. A write that goes through a
||| reference is left to checkWriteThroughReferences: a constant holds no `&mut`, so a write
||| through a reference it holds is AssignmentThroughSharedReference.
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

||| Runs once the target is typed, before the assigned value is checked, and returns
||| whether it recorded the write check for writeback. A write through a qbit reference
||| that is already known is AssignmentThroughQbitReference at the target: the place behind
||| a qbit reference has the type the reference gives it, without quantum usage, so
||| checking an owned qubit against it first would report a type mismatch instead (`p.0 =
||| q;` with `p: &(qbit, i32)`). A referent that still holds an open general variable may
||| yet hold a qbit, so the write check is then recorded and run at writeback, once
||| every referent is final. Recording it before the value is checked keeps the diagnostic
||| independent of where a referent's type is fixed, the value included, and a dereference
||| on the target's path, recorded while the target was typed, still runs first: `*r = [q;
||| 0];` with `r: &[_; 0]` is DereferenceOfQbitReference at `*r`, as it is when the
||| referent is known to be `[qbit; 0]`.
export
checkWriteThroughReferencesBeforeValue : (targetSpan : SourceSpan) -> (referenceTypesWrittenThrough : List TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
checkWriteThroughReferencesBeforeValue targetSpan referenceTypesWrittenThrough = do
  resolvedReferenceTypes <- liftInferenceOperationIntoTypeChecker (traverse resolveTcTypeThroughFixedVariables referenceTypesWrittenThrough)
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
  resolvedReferenceTypes <- liftInferenceOperationIntoTypeChecker (traverse resolveTcTypeThroughFixedVariables referenceTypesWrittenThrough)
  if any isQbitReference resolvedReferenceTypes
    then liftTypeError (AssignmentThroughQbitReference targetSpan)
    else when (any isSharedReference resolvedReferenceTypes) $
      liftTypeError (AssignmentThroughSharedReference targetSpan)
