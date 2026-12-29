module Compiler.Frontend.TypeChecker.Phases.BodyCheck.JoinRules

import Compiler.Helper
import Data.List1

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.EffectOrder
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ReferenceRules

%default total

--------------------------------------------------------------------------------
-- Pass B: joins
--------------------------------------------------------------------------------

-- Joining a component may fix a variable that a later component holds, so going on with the
-- type of a fixed variable takes one unit of fuel, and as many units as there are variables
-- suffice, as in unifyWithFuel.
joinTypesWithFuel : (fuel : Nat) -> SourceSpan -> (firstAlternative : TcType) -> (secondAlternative : TcType) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TcType)
joinTypesWithFuel fuel sourceSpan firstAlternativeType secondAlternativeType = do
  firstTypeIsFixedVariable <- typeIsFixedVariable firstAlternativeType
  secondTypeIsFixedVariable <- typeIsFixedVariable secondAlternativeType
  if firstTypeIsFixedVariable || secondTypeIsFixedVariable
    then
      case fuel of
        Z => unreachable __FILE__ {function = "joinTypesWithFuel"} {reason = "more fixed variables were followed than there are variables"}
        S remainingFuel => do
          resolvedFirstAlternativeType <- resolveTcTypeThroughFixedVariables firstAlternativeType
          resolvedSecondAlternativeType <- resolveTcTypeThroughFixedVariables secondAlternativeType
          joinTypesWithFuel remainingFuel sourceSpan resolvedFirstAlternativeType resolvedSecondAlternativeType
    else
      -- A gate that joins a function takes the function's form, so the two join as functions
      -- and the result has only that form.
      case ( gateTypeInFormOfFunctionType secondAlternativeType firstAlternativeType
           , gateTypeInFormOfFunctionType firstAlternativeType secondAlternativeType ) of
        -- As in Rust, an open general type that joins a `!` defaults to `!`.
        (TcNeverType, TcVariable GeneralTypeDomain secondVariableId) => do
          recordVariableDefaultsToNever secondVariableId
          pure (Just secondAlternativeType)
        (TcVariable GeneralTypeDomain firstVariableId, TcNeverType) => do
          recordVariableDefaultsToNever firstVariableId
          pure (Just firstAlternativeType)
        (TcNeverType, _) => pure (Just secondAlternativeType)
        (_, TcNeverType) => pure (Just firstAlternativeType)
        (TcTupleType (firstHeadType ::: firstTailTypes), TcTupleType (secondHeadType ::: secondTailTypes)) => do
          joinedHeadType <- joinComponents firstHeadType secondHeadType
          joinedTailTypes <- joinComponentLists firstTailTypes secondTailTypes
          pure (TcTupleType <$> ((:::) <$> joinedHeadType <*> joinedTailTypes))
        (TcArrayType firstElementType firstLength, TcArrayType secondElementType secondLength) =>
          if firstLength == secondLength
            then map (\joinedElementType => TcArrayType joinedElementType firstLength) <$> joinComponents firstElementType secondElementType
            else pure Nothing
        (TcFunctionType firstEffect firstSupportKinds firstParameterTypes firstResultType,
         TcFunctionType secondEffect secondSupportKinds secondParameterTypes secondResultType) => do
          -- Parameter and result types stay invariant: unify them by giving the second
          -- function the first one's effect and support kinds, which are joined separately.
          parameterAndResultTypesMatch <-
            unifyAndReturnWhetherTypesMatch sourceSpan False
              (TcFunctionType firstEffect firstSupportKinds firstParameterTypes firstResultType)
              (TcFunctionType firstEffect firstSupportKinds secondParameterTypes secondResultType)
          let supportKindsOfBothFunctions = filter (`elem` secondSupportKinds) firstSupportKinds
          pure $ if parameterAndResultTypesMatch
            then Just (TcFunctionType (joinEffects firstEffect secondEffect) supportKindsOfBothFunctions firstParameterTypes firstResultType)
            else Nothing
        -- Two gates that take as many angles and qbits join to a gate, which keeps both forms.
        (TcGateType firstAngleCount firstQbitCount firstEffect, TcGateType secondAngleCount secondQbitCount secondEffect) =>
          pure $ if firstAngleCount == secondAngleCount && firstQbitCount == secondQbitCount
            then Just (TcGateType firstAngleCount firstQbitCount (joinEffects firstEffect secondEffect))
            else Nothing
        _ => do
          alternativesMatch <- unifyAndReturnWhetherTypesMatch sourceSpan False firstAlternativeType secondAlternativeType
          pure $ if alternativesMatch then Just firstAlternativeType else Nothing
  where
    joinComponents : (firstComponent : TcType) -> (secondComponent : TcType) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TcType)
    joinComponents firstComponent secondComponent =
      joinTypesWithFuel fuel sourceSpan
        (assert_smaller firstAlternativeType firstComponent)
        (assert_smaller secondAlternativeType secondComponent)

    -- Lists of different lengths never join: the tuple arity differs.
    joinComponentLists : (firstComponents : List TcType) -> (secondComponents : List TcType) -> StateT TypeCheckerState (Either CheckFailure) (Maybe (List TcType))
    joinComponentLists [] [] = pure (Just [])
    joinComponentLists (firstComponent :: remainingFirstComponents) (secondComponent :: remainingSecondComponents) = do
      joinedComponent <- joinComponents firstComponent secondComponent
      case joinedComponent of
        Nothing => pure Nothing
        Just joinedComponentType => map (joinedComponentType ::) <$> joinComponentLists remainingFirstComponents remainingSecondComponents
    joinComponentLists _ _ = pure Nothing

joinTypesAndReturnNothingIfIncompatible : SourceSpan -> (firstAlternative : TcType) -> (secondAlternative : TcType) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TcType)
joinTypesAndReturnNothingIfIncompatible sourceSpan firstAlternativeType secondAlternativeType = do
  checkerState <- get
  joinTypesWithFuel checkerState.inferenceState.nextInferenceVariableId sourceSpan firstAlternativeType secondAlternativeType

||| One value, not joined with any other yet.
export
joinedValuesOfOneValue : JoinedValue -> (valueType : TcType) -> ValuesJoinedSoFar
joinedValuesOfOneValue value valueType =
  case valueType of
    TcNeverType => MkValuesJoinedSoFar valueType valueType []
    _ => MkValuesJoinedSoFar valueType valueType [value]

-- Coerces joined references to a common type of the given borrow kind. Each coerced value is
-- a reborrow of the reference in its place. No coercion that passes a shared reference makes
-- a `&mut`, so the borrow is recorded as soon as the two values are joined: with `m: &mut
-- i32` and `x: &mut &i32`, `[m, x]` is rejected at `x`, even when a later value makes the
-- common type a shared reference. `values` holds the latest value first, and the earliest one
-- is reported.
recordCoercionsAndMarkAsReborrowed : (commonBorrowKind : BorrowKind) -> (coercionsOfValues : ReferenceCoercions) -> (values : List JoinedValue) -> StateT TypeCheckerState (Either CheckFailure) (List JoinedValue)
recordCoercionsAndMarkAsReborrowed commonBorrowKind coercionsOfValues values = do
  let reborrowedValues : List JoinedValue
      reborrowedValues = map { referenceTypesToReachValue $= (coercionsOfValues.innerReferenceTypesPassed ++), isReborrowed := True } values
  when (commonBorrowKind == MutableBorrow && any isSharedReference coercionsOfValues.innerReferenceTypesPassed) $
    for_ (reverse reborrowedValues) $ \value =>
      recordAccessThroughReferencesCheck (MutableBorrowThroughReferencesCheck value.span value.referenceTypesToReachValue)
  for_ values $ \value =>
    traverse_ (recordCoercion value.nodeId) coercionsOfValues.coercions
  pure reborrowedValues

||| Joins values that are alternatives of each other: the branches of an `if`, the elements
||| of an array or the breaks of a `loop` with a suggested type. References are joined as in
||| Rust: the later values are coerced to the earlier ones' type when they fit it, and
||| otherwise the earlier ones to the later ones' type, so `&mut T` and `&T` join to `&T` in
||| either order, and `&[T; n]` and `&[T]` to `&[T]`. The coercions are recorded at the
||| values' nodes, after those an earlier join recorded there. Only the values themselves
||| coerce, not a part of one, so `(&[T; n],)` and `(&[T],)` do not join. Any other types
||| join by joinTypesAndReturnNothingIfIncompatible. When every value is joined, the caller
||| runs checkReborrowsOfCompletedJoin, and then recordReborrowsOfCompletedJoin for the
||| elements of an array and for breaks.
export
joinValues : SourceSpan -> (earlierValues : ValuesJoinedSoFar) -> (laterValues : ValuesJoinedSoFar) -> StateT TypeCheckerState (Either CheckFailure) ValuesJoinedSoFar
joinValues sourceSpan earlierValues laterValues = do
  resolvedEarlierType <- resolveTcTypeThroughFixedVariables earlierValues.commonType
  resolvedLaterType <- resolveTcTypeThroughFixedVariables laterValues.commonType
  let typeOfFirstValue : TcType
      typeOfFirstValue =
        case earlierValues.typeOfFirstValue of
          TcNeverType => laterValues.typeOfFirstValue
          _ => earlierValues.typeOfFirstValue
  case (resolvedEarlierType, resolvedLaterType) of
    (TcReferenceType earlierBorrowKind earlierReferencedType, TcReferenceType laterBorrowKind laterReferencedType) => do
      maybeCoercionsOfLaterValues <- coercionsBetweenReferences sourceSpan earlierBorrowKind earlierReferencedType laterBorrowKind laterReferencedType
      case maybeCoercionsOfLaterValues of
        Just coercionsOfLaterValues => do
          reborrowedLaterValues <- recordCoercionsAndMarkAsReborrowed earlierBorrowKind coercionsOfLaterValues laterValues.values
          pure (MkValuesJoinedSoFar resolvedEarlierType typeOfFirstValue (reborrowedLaterValues ++ earlierValues.values))
        Nothing => do
          maybeCoercionsOfEarlierValues <- coercionsBetweenReferences sourceSpan laterBorrowKind laterReferencedType earlierBorrowKind earlierReferencedType
          case maybeCoercionsOfEarlierValues of
            Just coercionsOfEarlierValues => do
              reborrowedEarlierValues <- recordCoercionsAndMarkAsReborrowed laterBorrowKind coercionsOfEarlierValues earlierValues.values
              pure (MkValuesJoinedSoFar resolvedLaterType typeOfFirstValue (laterValues.values ++ reborrowedEarlierValues))
            Nothing => reportTypeMismatch sourceSpan resolvedEarlierType resolvedLaterType
    _ => do
      joinedType <- joinTypesAndReturnNothingIfIncompatible sourceSpan resolvedEarlierType resolvedLaterType
      case joinedType of
        Just commonType => pure (MkValuesJoinedSoFar commonType typeOfFirstValue (laterValues.values ++ earlierValues.values))
        Nothing => reportTypeMismatch sourceSpan resolvedEarlierType resolvedLaterType

||| Joins the first `break` value of a `loop` with a suggested type to that type, which
||| `suggestedValues` holds without any value. As in Rust, a reference must be coerced to
||| the suggested type, which only a later `break` may change: with `m`, `n: &mut i32` and
||| `s: &i32`, `[m, loop { if c { break n; } break s; }]` joins to `&i32`, and
||| `[m, loop { if c { break s; } break n; }]` is a TypeMismatch at `s`. Any other type
||| joins by joinValues.
export
joinFirstBreakValueToSuggestedType : SourceSpan -> (suggestedValues : ValuesJoinedSoFar) -> (firstBreakValues : ValuesJoinedSoFar) -> StateT TypeCheckerState (Either CheckFailure) ValuesJoinedSoFar
joinFirstBreakValueToSuggestedType sourceSpan suggestedValues firstBreakValues = do
  resolvedSuggestedType <- resolveTcTypeThroughFixedVariables suggestedValues.commonType
  resolvedBreakValueType <- resolveTcTypeThroughFixedVariables firstBreakValues.commonType
  case (resolvedSuggestedType, resolvedBreakValueType) of
    (TcReferenceType suggestedBorrowKind suggestedReferencedType, TcReferenceType breakBorrowKind breakReferencedType) => do
      maybeCoercionsOfBreakValue <- coercionsBetweenReferences sourceSpan suggestedBorrowKind suggestedReferencedType breakBorrowKind breakReferencedType
      case maybeCoercionsOfBreakValue of
        Just coercionsOfBreakValue => do
          reborrowedBreakValues <- recordCoercionsAndMarkAsReborrowed suggestedBorrowKind coercionsOfBreakValue firstBreakValues.values
          pure (MkValuesJoinedSoFar resolvedSuggestedType suggestedValues.typeOfFirstValue reborrowedBreakValues)
        Nothing => reportTypeMismatch sourceSpan resolvedSuggestedType resolvedBreakValueType
    _ => joinValues sourceSpan suggestedValues firstBreakValues

||| Records the borrow check of each reborrow that joinValues made, once all the values are
||| joined; writeback runs it (see checkMutableBorrowThroughReferences). As in Rust,
||| only the final common type tells how a value is reborrowed. A `&mut` one reborrows it
||| mutably, even when it needed no coercion, so it must not be reached through a shared or
||| a qbit reference: with `rs: &[&mut i32]`, `[m, rs[0]]` is
||| MutableBorrowThroughSharedReference at `rs[0]`, as `[m, &mut *rs[0]]` is. A shared one
||| reborrows it as shared, so `[m, rs[0], s]` with `s: &i32` is accepted. A value whose own
||| coercion to a `&mut` passes a shared reference had its check recorded when it was joined. A
||| value that no join coerced and that has none before it, such as the first element of an
||| array, is moved, and a move out of a place behind a reference is pass C's check.
export
checkReborrowsOfCompletedJoin : ValuesJoinedSoFar -> StateT TypeCheckerState (Either CheckFailure) ()
checkReborrowsOfCompletedJoin joinedValues =
  case joinedValues.commonType of
    TcReferenceType MutableBorrow _ =>
      for_ (reverse joinedValues.values) $ \value =>
        when value.isReborrowed $
          recordAccessThroughReferencesCheck (MutableBorrowThroughReferencesCheck value.span value.referenceTypesToReachValue)
    _ => pure ()

||| Records the reborrow of each array element or `break` value that a join coerced or that
||| joined the ones before it, once all the values are joined. A value that no join coerced
||| and that has none before it is moved: with `m`, `n` and `s: &i32`, `[m, n]` moves `m`
||| and reborrows `n`, and `[m, n, s]` reborrows both. The branches of an `if` record none:
||| as in Rust, the block of a branch moves its value out before the join, so `m` is moved
||| in `if c { m } else { s }`, although the value is then coerced.
export
recordReborrowsOfCompletedJoin : ValuesJoinedSoFar -> StateT TypeCheckerState (Either CheckFailure) ()
recordReborrowsOfCompletedJoin joinedValues =
  for_ joinedValues.values $ \value =>
    when value.isReborrowed $
      recordReborrowOfExclusiveReference value.nodeId

||| The type that the breaks of a `loop` without a suggested type share once another one is
||| seen. As in Rust, a reference is reborrowed and coerced to the type of the breaks before
||| it, recorded at the break's value, but they are never coerced to its type: `break xs`
||| before `break &[1, 2]` joins to `&[i32]` with `xs: &[i32]`, and is a TypeMismatch the
||| other way around. Their type is thus final, so the check of a reborrow into a `&mut` is
||| recorded at once, where checkReborrowsOfCompletedJoin waits for the last value of other
||| joins. Any other types join by joinTypesAndReturnNothingIfIncompatible.
export
joinBreakValueType : (breakValue : JoinedValue) -> (typeOfEarlierBreaks : TcType) -> (breakValueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
joinBreakValueType breakValue typeOfEarlierBreaks breakValueType = do
  resolvedTypeOfEarlierBreaks <- resolveTcTypeThroughFixedVariables typeOfEarlierBreaks
  resolvedBreakValueType <- resolveTcTypeThroughFixedVariables breakValueType
  case (resolvedTypeOfEarlierBreaks, resolvedBreakValueType) of
    (TcReferenceType earlierBorrowKind earlierReferencedType, TcReferenceType breakBorrowKind breakReferencedType) => do
      maybeCoercionsOfBreakValue <- coercionsBetweenReferences breakValue.span earlierBorrowKind earlierReferencedType breakBorrowKind breakReferencedType
      case maybeCoercionsOfBreakValue of
        Just coercionsOfBreakValue => do
          traverse_ (recordCoercion breakValue.nodeId) coercionsOfBreakValue.coercions
          recordReborrowOfExclusiveReference breakValue.nodeId
          when (earlierBorrowKind == MutableBorrow) $
            recordAccessThroughReferencesCheck (MutableBorrowThroughReferencesCheck breakValue.span (coercionsOfBreakValue.innerReferenceTypesPassed ++ breakValue.referenceTypesToReachValue))
          pure resolvedTypeOfEarlierBreaks
        Nothing => reportTypeMismatch breakValue.span resolvedTypeOfEarlierBreaks resolvedBreakValueType
    _ => do
      joinedType <- joinTypesAndReturnNothingIfIncompatible breakValue.span resolvedTypeOfEarlierBreaks resolvedBreakValueType
      case joinedType of
        Just commonType => pure commonType
        Nothing => reportTypeMismatch breakValue.span resolvedTypeOfEarlierBreaks resolvedBreakValueType
