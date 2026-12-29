module Compiler.Frontend.TypeChecker.Phases.BodyCheck.Writeback

import Compiler.Helper
import Data.List
import Data.SortedMap

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.CastRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.AggregateRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ReferenceRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.AssignmentRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.PendingOperations
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Pass B: writeback
--------------------------------------------------------------------------------

||| Writeback for the body, const initializer or isolated constant expression just
||| checked, in this order: default every open variable that has a default; complete the
||| pending operations whose operand types that decides, which may leave new variables to
||| default, and report a general variable still open as CannotInferType at its report span,
||| so that no operation is left pending, unless a cast or a repeated element whose type is
||| known is invalid, which is reported first; apply each deferred type rule check's rule to
||| the final types, then check each write and mutable borrow through references, and then the
||| range of each recorded literal; commit expression, pattern and binder types, and classify
||| the storage of each binder; then reset the inference state.
|||
||| The writes and mutable borrows are checked in the order they are written, as Rust's borrow
||| checker reports them. They are not always recorded in that order: a join records how its
||| values are reborrowed only once its last value is joined.
export
writeBackInferenceResults : StateT TypeCheckerState (Either CheckFailure) ()
writeBackInferenceResults = do
  ignore defaultOpenVariables
  completePendingOperations
  openGeneralVariableId <- defaultOpenVariables
  checkerState <- get
  let inferenceState = checkerState.inferenceState
  -- Each list was built by prepending, so reversing it runs its checks in the order they were recorded.
  case openGeneralVariableId of
    Nothing => pure ()
    Just variableId => do
      traverse_ checkCastOrRepeatedElementOfKnownType (reverse inferenceState.deferredTypeRuleChecks)
      reportSpan <- reportSpanOfOpenGeneralVariable variableId
      liftTypeError (CannotInferType reportSpan)
  traverse_ checkDeferredTypeRuleCheck (reverse inferenceState.deferredTypeRuleChecks)
  traverse_ checkAccessThroughReferences (sortBy (comparing positionOfAccess) (reverse inferenceState.accessThroughReferencesChecks))
  traverse_ checkLiteralRange (reverse inferenceState.literalRangeChecks)
  expressionLeafTypes <- traverse convertEntryToLeafType (Data.SortedMap.toList inferenceState.expressionTypes)
  patternLeafTypes <- traverse convertEntryToLeafType (Data.SortedMap.toList inferenceState.patternTypes)
  binderLeafTypes <- traverse convertEntryToLeafType (Data.SortedMap.toList inferenceState.binderTypes)
  modify $ \currentState =>
    { typeTables.expressionTypes := insertFrom expressionLeafTypes currentState.typeTables.expressionTypes
    , typeTables.patternTypes := insertFrom patternLeafTypes currentState.typeTables.patternTypes
    } currentState
  for_ binderLeafTypes $ \(binderSymbolId, binderLeafType) => do
    recordSymbolType binderSymbolId binderLeafType
    recordLocalStorage binderSymbolId binderLeafType
  modify $ \currentState => { inferenceState := emptyInferenceState } currentState
  where
    convertEntryToLeafType : (key, TcType) -> StateT TypeCheckerState (Either CheckFailure) (key, LeafType)
    convertEntryToLeafType (entryKey, entryType) = (entryKey,) <$> tcTypeToLeafType entryType

    -- Every variable has its final type by now, so each check's own rule decides. A typing rule
    -- that is confirmed here reports the same error as it would have where it was applied, had
    -- its operand types been known there.
    checkDeferredTypeRuleCheck : DeferredTypeRuleCheck -> StateT TypeCheckerState (Either CheckFailure) ()
    checkDeferredTypeRuleCheck (DeferredTypingRule typingRule) = do
      answer <- answerOfTypingRule typingRule
      case answer of
        GivesType _ => pure ()
        GivesTypeToConfirm _ => unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "a typing rule is still to be confirmed once every type is final"}
        WaitsForAType => unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "a typing rule still waits for a type once every type is final"}
    checkDeferredTypeRuleCheck (DeferredCastCheck castSpan sourceType targetLeafType) =
      checkCast castSpan sourceType targetLeafType
    checkDeferredTypeRuleCheck (DeferredRepeatedElementCheck elementSpan repeatCount elementType) =
      checkRepeatedElementTypeIsCopyable elementSpan repeatCount elementType
    -- `affine` is not supported yet, so every owned qbit is linear, and the qualifier only
    -- requires an owned qbit in the type.
    checkDeferredTypeRuleCheck (DeferredLinearQualifierCheck qualifierSpan patternNodeId) = do
      checkerState <- get
      case lookup patternNodeId checkerState.inferenceState.patternTypes of
        Nothing => unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "a linear qualifier's pattern has no recorded type"}
        Just patternType => do
          patternLeafType <- tcTypeToLeafType patternType
          unless (hasOwnedQbit patternLeafType) $
            liftTypeError (InvalidQuantumQualifier "linear" patternLeafType qualifierSpan)

    -- As in Rust, an invalid cast or repeated element is reported before a type that nothing
    -- decides, wherever in the body the two are, provided that its own type is known.
    checkCastOrRepeatedElementOfKnownType : DeferredTypeRuleCheck -> StateT TypeCheckerState (Either CheckFailure) ()
    checkCastOrRepeatedElementOfKnownType deferredTypeRuleCheck =
      case deferredTypeRuleCheck of
        DeferredCastCheck _ sourceType _ => do
          sourceTypeIsKnown <- typeHoldsNoOpenGeneralVariable sourceType
          when sourceTypeIsKnown $ checkDeferredTypeRuleCheck deferredTypeRuleCheck
        DeferredRepeatedElementCheck _ _ elementType => do
          elementTypeIsKnown <- typeHoldsNoOpenGeneralVariable elementType
          when elementTypeIsKnown $ checkDeferredTypeRuleCheck deferredTypeRuleCheck
        _ => pure ()

    positionOfAccess : AccessThroughReferencesCheck -> (Nat, Nat)
    positionOfAccess (WriteThroughReferencesCheck targetSpan _) = (targetSpan.start.line, targetSpan.start.column)
    positionOfAccess (MutableBorrowThroughReferencesCheck borrowSpan _) = (borrowSpan.start.line, borrowSpan.start.column)

    checkAccessThroughReferences : AccessThroughReferencesCheck -> StateT TypeCheckerState (Either CheckFailure) ()
    checkAccessThroughReferences (WriteThroughReferencesCheck targetSpan referenceTypesWrittenThrough) =
      checkWriteThroughReferences targetSpan referenceTypesWrittenThrough
    checkAccessThroughReferences (MutableBorrowThroughReferencesCheck borrowSpan referenceTypesBorrowedThrough) =
      checkMutableBorrowThroughReferences borrowSpan referenceTypesBorrowedThrough

    checkLiteralRange : LiteralRangeCheck -> StateT TypeCheckerState (Either CheckFailure) ()
    -- The literal has the type of its suffix, the type expected of it or the type of its
    -- {integer} variable, so its final type is an integer primitive or bit.
    checkLiteralRange (IntegerLiteralRangeCheck literalSpan literalValue literalType) = do
      resolvedLiteralType <- resolveTcTypeThroughFixedVariables literalType
      case resolvedLiteralType of
        TcPrimitiveType literalPrimitive =>
          case checkIntegerLiteralRange literalPrimitive literalValue literalSpan of
            Left typeError => liftTypeError typeError
            Right () => pure ()
        _ => unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "an integer literal's final type is not a primitive"}
    -- The literal has the type of its suffix, the type expected of it or the type of its
    -- {float} variable, so its final type is f32, f64 or an angle.
    checkLiteralRange (FloatLiteralRangeCheck literalSpan rawLiteralText literalType) = do
      resolvedLiteralType <- resolveTcTypeThroughFixedVariables literalType
      case resolvedLiteralType of
        TcPrimitiveType literalPrimitive =>
          case checkFloatLiteralRange literalPrimitive rawLiteralText literalSpan of
            Left typeError => liftTypeError typeError
            Right () => pure ()
        _ => unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "a float literal's final type is not a primitive"}
