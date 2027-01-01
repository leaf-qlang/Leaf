module Compiler.Frontend.TypeChecker.Phases.BodyCheck.Assignability

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.EffectOrder
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.ASTData
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification

%default total

--------------------------------------------------------------------------------
-- Pass B: assignability
--------------------------------------------------------------------------------

||| What turns a reference of one type into a reference of another: the coercions, in the
||| order they apply, and the types of the references inside the original one that the
||| result goes through.
public export
record ReferenceCoercions where
  constructor MkReferenceCoercions
  coercions                 : List Coercion
  innerReferenceTypesPassed : List TcType

||| The coercions that turn a reference of the actual type into one of the expected type, or
||| Nothing when it does not fit. As in Rust, `&mut T` fits where `&T` is expected, never
||| the reverse, and a reference to an array fits where a slice reference of its elements is
||| expected. Otherwise outer references are removed until the type fits: `& &T`, `& &mut T`
||| and `&mut &T` fit `&T`. Only the outermost reference turns an array into a slice, so
||| `& &[T; n]` does not fit `&[T]`. `&mut &T` fits `&mut T` too, but borrows the `T`
||| mutably through a shared reference, which the caller must reject. No inference variable
||| needs to be reset between two tries: unifying fixes one only when it reaches the types
||| behind equally many references on both sides, and when it then fails, no other number of
||| removed references fits either.
export
coercionsBetweenReferences : SourceSpan ->
                             (expectedBorrowKind : BorrowKind) -> (resolvedExpectedReferencedType : TcType) ->
                             (actualBorrowKind : BorrowKind) -> (resolvedActualReferencedType : TcType) ->
                             StateT TypeCheckerState (Either CheckFailure) (Maybe ReferenceCoercions)
coercionsBetweenReferences sourceSpan expectedBorrowKind expectedReferencedType actualBorrowKind actualReferencedType =
  case (actualBorrowKind, expectedBorrowKind) of
    (SharedBorrow, MutableBorrow) => pure Nothing
    _ =>
      case (actualReferencedType, expectedReferencedType) of
        (TcArrayType elementType arrayLength, TcSliceType expectedElementType) => do
          elementTypesMatch <- unifyAndReturnWhetherTypesMatch sourceSpan True expectedElementType elementType
          pure $ if elementTypesMatch
            then Just (MkReferenceCoercions (coercionsToExpectedBorrowKind actualBorrowKind ++ [ArrayToSlice arrayLength]) [])
            else Nothing
        _ => coercionsRemovingOuterReferences [] [] actualBorrowKind actualReferencedType
  where
    coercionsToExpectedBorrowKind : BorrowKind -> List Coercion
    coercionsToExpectedBorrowKind borrowKind =
      case (borrowKind, expectedBorrowKind) of
        (MutableBorrow, SharedBorrow) => [MutableToSharedReference]
        _ => []

    coercionsRemovingOuterReferences : (removedReferences : List Coercion) -> (innerReferenceTypesPassed : List TcType) ->
                                       (reachedBorrowKind : BorrowKind) -> (reachedReferencedType : TcType) ->
                                       StateT TypeCheckerState (Either CheckFailure) (Maybe ReferenceCoercions)
    coercionsRemovingOuterReferences removedReferences innerReferenceTypesPassed reachedBorrowKind reachedReferencedType = do
      referencedTypesMatch <- unifyAndReturnWhetherTypesMatch sourceSpan True expectedReferencedType reachedReferencedType
      if referencedTypesMatch
        then pure (Just (MkReferenceCoercions (removedReferences ++ coercionsToExpectedBorrowKind reachedBorrowKind) innerReferenceTypesPassed))
        else
          case reachedReferencedType of
            TcReferenceType innerBorrowKind innerReferencedType =>
              coercionsRemovingOuterReferences
                (ReferenceToInnerReference :: removedReferences)
                (reachedReferencedType :: innerReferenceTypesPassed)
                innerBorrowKind
                innerReferencedType
            _ => pure Nothing

||| Checks that a value of the actual type may be used where the expected type is required.
||| Besides what `unify` accepts, a `!` fits any type, and an open general one then defaults
||| to `!`, as `a` does in `let a; a = return;`. A function value fits a function
||| type with the same parameter and result types whose effect is at least its own when it
||| provides every support kind that type requires. A gate fits a function type when the form
||| that gateTypeInFormOfFunctionType gives it does. No coercion is recorded for it, since
||| its own type and the expected one tell the form. A gate also fits a gate type with the
||| same counts whose effect is at least its own. As in Rust, where a variable initialized
||| with one `fn` item cannot hold another, a function never fits a gate type. A reference
||| coerces as coercionsBetweenReferences says. The coercions are recorded at the value's
||| node, in the order they apply: `&mut [T; n]` passed as `&[T]` records
||| `MutableToSharedReference`, then `ArrayToSlice n`. A `&mut &T` where `&mut T` is
||| expected is MutableBorrowThroughSharedReference at the value, which writeback reports,
||| since rustc too reports a type error anywhere in the body before that E0596.
export
checkAssignabilityAndRecordCoercions : SourceSpan -> (valueNodeId : NodeId) -> (expected : TcType) -> (actual : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkAssignabilityAndRecordCoercions sourceSpan valueNodeId expectedType actualType = do
  resolvedAssignedValueType <- resolveTcTypeThroughFixedVariables actualType
  resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
  case (gateTypeInFormOfFunctionType resolvedExpectedType resolvedAssignedValueType, resolvedExpectedType) of
    (TcNeverType, TcVariable GeneralTypeDomain expectedVariableId) =>
      recordVariableDefaultsToNever expectedVariableId
    (TcNeverType, _) => pure ()
    (TcFunctionType actualEffect actualSupportKinds actualParameterTypes actualResultType,
     TcFunctionType expectedEffect expectedSupportKinds expectedParameterTypes expectedResultType) => do
      let providesEveryRequiredSupportKind = all (`elem` actualSupportKinds) expectedSupportKinds
      if isEffectAtMost actualEffect expectedEffect && providesEveryRequiredSupportKind
        then do
          -- The effect and support kinds fit, so only the parameter and result types are left to compare
          parameterAndResultTypesMatch <-
            unifyAndReturnWhetherTypesMatch sourceSpan False
              resolvedExpectedType
              (TcFunctionType expectedEffect expectedSupportKinds actualParameterTypes actualResultType)
          unless parameterAndResultTypesMatch $ reportTypeMismatch sourceSpan expectedType actualType
        else reportTypeMismatch sourceSpan expectedType actualType
    (TcGateType actualAngleCount actualQbitCount actualEffect, TcGateType expectedAngleCount expectedQbitCount expectedEffect) =>
      unless (actualAngleCount == expectedAngleCount && actualQbitCount == expectedQbitCount && isEffectAtMost actualEffect expectedEffect) $
        reportTypeMismatch sourceSpan expectedType actualType
    (TcReferenceType actualBorrowKind actualReferencedType, TcReferenceType expectedBorrowKind expectedReferencedType) => do
      maybeCoercionsOfValue <- coercionsBetweenReferences sourceSpan expectedBorrowKind expectedReferencedType actualBorrowKind actualReferencedType
      case maybeCoercionsOfValue of
        Just coercionsOfValue => do
          when (expectedBorrowKind == MutableBorrow && any isSharedReference coercionsOfValue.innerReferenceTypesPassed) $
            recordAccessThroughReferencesCheck (MutableBorrowThroughReferencesCheck sourceSpan coercionsOfValue.innerReferenceTypesPassed)
          traverse_ (recordCoercion valueNodeId) coercionsOfValue.coercions
        Nothing => reportTypeMismatch sourceSpan expectedType actualType
    _ => unify sourceSpan expectedType actualType

||| Where a certain type is expected of a value, a general variable that is still open
||| becomes that type, as in Rust: after `let v = [];`, `if v[i] { }` makes the elements of
||| `v` `bool`s. A value of any other type is left to the caller's own check.
export
giveExpectedTypeToOpenType : (valueSpan : SourceSpan) -> (expectedType : TcType) -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
giveExpectedTypeToOpenType valueSpan expectedType valueType = do
  resolvedValueType <- resolveTcTypeThroughFixedVariables valueType
  case resolvedValueType of
    TcVariable GeneralTypeDomain _ => unify valueSpan expectedType valueType
    _ => pure ()

||| Checks that a value fits the type expected of it, or lets the value decide that type where
||| it is still open. An open type of the value itself then takes the place of the expected type.
||| Unifying the two would keep the older variable open, which is the expected type, but a
||| CannotInferType belongs where the value's type was made, unless a `let` holds the expected
||| type. A value of type `!` decides nothing.
export
checkValueFitsOrDecidesExpectedType : SourceSpan -> (valueNodeId : NodeId) -> (expected : TcType) -> (actual : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkValueFitsOrDecidesExpectedType sourceSpan valueNodeId expectedType actualType = do
  resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
  resolvedValueType <- resolveTcTypeThroughFixedVariables actualType
  case (resolvedExpectedType, resolvedValueType) of
    (TcVariable GeneralTypeDomain expectedVariableId, TcVariable GeneralTypeDomain valueVariableId) =>
      unless (expectedVariableId == valueVariableId) $
        ignore (mergeTypeVariableInto resolvedValueType expectedVariableId)
    (TcVariable GeneralTypeDomain _, TcNeverType) => pure ()
    _ => checkAssignabilityAndRecordCoercions sourceSpan valueNodeId expectedType actualType
