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
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ReferenceRules
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Pass B: assignment
--------------------------------------------------------------------------------

||| The symbol whose own value holds a place: a name, or an index or a tuple index of such a
||| place, so `x` for `x`, `x[i].0` and `x.0`. No symbol's own value holds the place of a
||| dereference, or of a part of any other expression's value.
rootSymbolOfPlace : PlaceNode ResolvedAstPhase -> Maybe SymbolId
rootSymbolOfPlace placeNode =
  case placeNode of
    PlaceName (MkAstNode _ _ resolvedName) => Just resolvedName.nameNodeSymbolId
    PlaceIndex (MkAstNode _ _ (ExprPlace indexedPlace)) _ => rootSymbolOfPlace indexedPlace
    PlaceTupleIndex (MkAstNode _ _ (ExprPlace tuplePlace)) _ => rootSymbolOfPlace tuplePlace
    PlaceField _ _ => unreachable __FILE__ {function = "rootSymbolOfPlace"} {reason = "typing a field place never succeeds"}
    _ => Nothing

||| Only a local variable or a parameter has a place of its own to assign. A constant's
||| value is copied wherever the constant is used, and a function names code, so assigning
||| one is InvalidAssignmentTarget at the target, as rustc reports E0070 for `N = 2;` and
||| `g = g;` and E0067 for `N += 1;`. Leaf also rejects writing a part of a constant's
||| value, `N[0] = 1;` or `N.0 = 1;`, which Rust accepts with a warning: the write would go
||| to a copy and be lost. Runs once the target is typed. A write that goes through a
||| reference is left to checkWriteThroughReferences: a constant holds no `&mut`, so a write
||| through a reference it holds is AssignmentThroughSharedReference.
export
checkAssignmentTargetIsPartOfLocalOrParameter : (targetSpan : SourceSpan) -> PlaceNode ResolvedAstPhase -> (referenceTypesWrittenThrough : List TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkAssignmentTargetIsPartOfLocalOrParameter targetSpan targetNode referenceTypesWrittenThrough =
  when (null referenceTypesWrittenThrough) $
    case rootSymbolOfPlace targetNode of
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

||| Runs once the target is typed, before the assigned value is checked. A write through a
||| qbit reference that is already known is AssignmentThroughQbitReference at the target: the
||| place behind a qbit reference has the type the reference gives it, without quantum usage,
||| so checking an owned qubit against it first would report a type mismatch instead (`p.0 =
||| q;` with `p: &(qbit, i32)`). Any other write is recorded for checkWriteThroughReferences,
||| which writeback runs after every type rule, that of a dereference on the target's path
||| among them, so `*r = [q; 0];` with `r: &[_; 0]` is DereferenceOfQbitReference at `*r`, as
||| it is when the referent is known to be `[qbit; 0]`.
export
checkWriteThroughReferencesBeforeValue : (targetSpan : SourceSpan) -> (referenceTypesWrittenThrough : List TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkWriteThroughReferencesBeforeValue targetSpan referenceTypesWrittenThrough = do
  resolvedReferenceTypes <- traverse resolveTcTypeThroughFixedVariables referenceTypesWrittenThrough
  if any isQbitReference resolvedReferenceTypes
    then liftTypeError (AssignmentThroughQbitReference targetSpan)
    else recordAccessThroughReferencesCheck (WriteThroughReferencesCheck targetSpan referenceTypesWrittenThrough)

||| A write through a qbit reference is AssignmentThroughQbitReference at the target, and a
||| write through any other shared reference is AssignmentThroughSharedReference. A write
||| that goes through both kinds is AssignmentThroughQbitReference. It is checked at
||| writeback, once every referent is final: one whose type was open at the write may have
||| become a qbit reference, and rustc too reports a type error anywhere in the body before a
||| write through a shared reference.
export
checkWriteThroughReferences : (targetSpan : SourceSpan) -> (referenceTypesWrittenThrough : List TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkWriteThroughReferences targetSpan referenceTypesWrittenThrough = do
  resolvedReferenceTypes <- traverse resolveTcTypeThroughFixedVariables referenceTypesWrittenThrough
  if any isQbitReference resolvedReferenceTypes
    then liftTypeError (AssignmentThroughQbitReference targetSpan)
    else when (any isSharedReference resolvedReferenceTypes) $
      liftTypeError (AssignmentThroughSharedReference targetSpan)
