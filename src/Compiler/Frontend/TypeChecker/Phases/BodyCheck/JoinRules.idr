module Compiler.Frontend.TypeChecker.Phases.BodyCheck.JoinRules

import Compiler.Helper
import Data.List1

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
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Assignability
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ReferenceRules

%default total

--------------------------------------------------------------------------------
-- Pass B: joins of types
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

-- A value of type `!` never exists, so its type joins any other one. As in Rust, that holds
-- only for the value itself: a component of type `!` joins only another `!` or an open type,
-- which becomes `!`, so `[!; 1]` and `[i32; 1]` do not join.
joinTypesAndReturnNothingIfIncompatible : SourceSpan -> (resolvedFirstAlternative : TcType) -> (resolvedSecondAlternative : TcType) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TcType)
joinTypesAndReturnNothingIfIncompatible sourceSpan resolvedFirstAlternativeType resolvedSecondAlternativeType =
  case (resolvedFirstAlternativeType, resolvedSecondAlternativeType) of
    -- As in Rust, an open general type that joins a `!` defaults to `!`.
    (TcNeverType, TcVariable GeneralTypeDomain secondVariableId) => do
      recordVariableDefaultsToNever secondVariableId
      pure (Just resolvedSecondAlternativeType)
    (TcVariable GeneralTypeDomain firstVariableId, TcNeverType) => do
      recordVariableDefaultsToNever firstVariableId
      pure (Just resolvedFirstAlternativeType)
    (TcNeverType, _) => pure (Just resolvedSecondAlternativeType)
    (_, TcNeverType) => pure (Just resolvedFirstAlternativeType)
    _ => do
      checkerState <- get
      joinTypesWithFuel checkerState.inferenceState.nextInferenceVariableId sourceSpan resolvedFirstAlternativeType resolvedSecondAlternativeType

--------------------------------------------------------------------------------
-- Pass B: joins of values
--------------------------------------------------------------------------------

||| One value, not joined with any other yet. A value of type `!` decides nothing of the values
||| after it. As in Rust, that also holds for a name whose open type has become `!` before the
||| value is typed. So the caller resolves the type of an array element or a `break` value right
||| after typing it: after `let x = return; let _ = [&x, &return];`, `[x, a, { s }]` is a
||| TypeMismatch at `s`, as `[return, a, { s }]` is, with `a: &[i32; 2]` and `s: &[i32]`.
export
joinedValuesOfOneValue : JoinedValue -> (valueType : TcType) -> ValuesJoinedSoFar
joinedValuesOfOneValue value valueType =
  case valueType of
    TcNeverType => MkValuesJoinedSoFar {commonType = valueType} {typeOfFirstValue = valueType} {values = []}
    _ => MkValuesJoinedSoFar {commonType = valueType} {typeOfFirstValue = valueType} {values = [value]}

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
||| of an array or the breaks of a `loop`. References are joined as in Rust: the later values
||| are coerced to the earlier ones' type when they fit it, and otherwise the earlier ones to
||| the later ones' type, so `&mut T` and `&T` join to `&T` in either order, and `&[T; n]` and
||| `&[T]` to `&[T]`. The coercions are recorded at the values' nodes, after those an earlier
||| join recorded there. Only the values themselves coerce, not a part of one, so `(&[T; n],)`
||| and `(&[T],)` do not join. Any other types join by joinTypesAndReturnNothingIfIncompatible.
||| When all the elements of an array or all the breaks of a `loop` are joined, the caller runs
||| checkReborrowsOfCompletedJoin, and then recordReborrowsOfCompletedJoin. The branches of an
||| `if` need neither: a block moves its value out, so no reference is on the way to it.
export
joinValues : SourceSpan -> (earlierValues : ValuesJoinedSoFar) -> (laterValues : ValuesJoinedSoFar) -> StateT TypeCheckerState (Either CheckFailure) ValuesJoinedSoFar
joinValues sourceSpan earlierValues laterValues = do
  resolvedEarlierType <- resolveTcTypeThroughFixedVariables earlierValues.commonType
  resolvedLaterType <- resolveTcTypeThroughFixedVariables laterValues.commonType
  let typeOfFirstValue : TcType
      typeOfFirstValue =
        case (earlierValues.typeOfFirstValue, resolvedEarlierType) of
          (TcNeverType, TcNeverType) => laterValues.typeOfFirstValue
          (TcNeverType, TcVariable _ _) => laterValues.typeOfFirstValue
          -- Every earlier `break` value has type `!`, but the body of the `loop` has decided the type
          -- since: by an assignment, for example, or by a `break` of a `loop` inside the later value.
          (TcNeverType, _) => resolvedEarlierType
          _ => earlierValues.typeOfFirstValue
  case (resolvedEarlierType, resolvedLaterType) of
    (TcReferenceType earlierBorrowKind earlierReferencedType, TcReferenceType laterBorrowKind laterReferencedType) => do
      maybeCoercionsOfLaterValues <- coercionsBetweenReferences sourceSpan earlierBorrowKind earlierReferencedType laterBorrowKind laterReferencedType
      case maybeCoercionsOfLaterValues of
        Just coercionsOfLaterValues => do
          reborrowedLaterValues <- recordCoercionsAndMarkAsReborrowed earlierBorrowKind coercionsOfLaterValues laterValues.values
          pure (MkValuesJoinedSoFar {commonType = resolvedEarlierType} {typeOfFirstValue = typeOfFirstValue} {values = reborrowedLaterValues ++ earlierValues.values})
        Nothing => do
          maybeCoercionsOfEarlierValues <- coercionsBetweenReferences sourceSpan laterBorrowKind laterReferencedType earlierBorrowKind earlierReferencedType
          case maybeCoercionsOfEarlierValues of
            Just coercionsOfEarlierValues => do
              reborrowedEarlierValues <- recordCoercionsAndMarkAsReborrowed laterBorrowKind coercionsOfEarlierValues earlierValues.values
              pure (MkValuesJoinedSoFar {commonType = resolvedLaterType} {typeOfFirstValue = typeOfFirstValue} {values = laterValues.values ++ reborrowedEarlierValues})
            Nothing => reportTypeMismatch sourceSpan resolvedEarlierType resolvedLaterType
    _ => do
      joinedType <- joinTypesAndReturnNothingIfIncompatible sourceSpan resolvedEarlierType resolvedLaterType
      -- An earlier value's type that was open when the value was typed may have become `!` since
      -- then. Such a value never exists, so no later join may coerce it: after `let x =
      -- return;`, only `m` is coerced in `[x, { let _ = [&x, &return]; x }, m, s]`, with `m:
      -- &mut i32` and `s: &i32`. The later values were typed just now.
      let earlierValuesThatMayExist : List JoinedValue
          earlierValuesThatMayExist =
            case resolvedEarlierType of
              TcNeverType => []
              _ => earlierValues.values
      case joinedType of
        Just commonType => pure (MkValuesJoinedSoFar {commonType = commonType} {typeOfFirstValue = typeOfFirstValue} {values = laterValues.values ++ earlierValuesThatMayExist})
        Nothing => reportTypeMismatch sourceSpan resolvedEarlierType resolvedLaterType

--------------------------------------------------------------------------------
-- Pass B: joins of the `break` values of a `loop`
--------------------------------------------------------------------------------

||| Joins the first `break` value of a `loop` with a suggested type to that type. As in Rust, a
||| reference must be coerced to the suggested type, which only a later `break` may change: with
||| `m`, `n: &mut i32` and `s: &i32`, `[m, loop { if c { break n; } break s; }]` joins to `&i32`,
||| and `[m, loop { if c { break s; } break n; }]` is a TypeMismatch at `s`. For the same reason,
||| a suggested type that was open when the `loop` began and has become `!` since then takes only
||| a `!` or an open type: with an `x` of open type, `[x, loop { break [{ let _ = [&x, &return]; 1
||| }]; }]` is a TypeMismatch at the inner array. Any other type joins by joinValues.
joinFirstBreakValueToSuggestedType : (suggestedType : TcType) -> (breakValue : JoinedValue) -> (resolvedBreakValueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ValuesJoinedSoFar
joinFirstBreakValueToSuggestedType suggestedType breakValue resolvedBreakValueType = do
  resolvedSuggestedType <- resolveTcTypeThroughFixedVariables suggestedType
  case (resolvedSuggestedType, resolvedBreakValueType) of
    (TcNeverType, _) => do
      unify breakValue.span TcNeverType resolvedBreakValueType
      -- The break value has type `!` now, so it is left out and no later join coerces it.
      pure (MkValuesJoinedSoFar {commonType = resolvedSuggestedType} {typeOfFirstValue = suggestedType} {values = []})
    (TcReferenceType suggestedBorrowKind suggestedReferencedType, TcReferenceType breakBorrowKind breakReferencedType) => do
      maybeCoercionsOfBreakValue <- coercionsBetweenReferences breakValue.span suggestedBorrowKind suggestedReferencedType breakBorrowKind breakReferencedType
      case maybeCoercionsOfBreakValue of
        Just coercionsOfBreakValue => do
          reborrowedBreakValues <- recordCoercionsAndMarkAsReborrowed suggestedBorrowKind coercionsOfBreakValue [breakValue]
          pure (MkValuesJoinedSoFar {commonType = resolvedSuggestedType} {typeOfFirstValue = suggestedType} {values = reborrowedBreakValues})
        Nothing => reportTypeMismatch breakValue.span resolvedSuggestedType resolvedBreakValueType
    _ => do
      let suggestedTypeWithoutValues = MkValuesJoinedSoFar {commonType = suggestedType} {typeOfFirstValue = suggestedType} {values = []}
      joinValues breakValue.span suggestedTypeWithoutValues (joinedValuesOfOneValue breakValue resolvedBreakValueType)

||| Joins the first `break` value of a `loop` without a suggested type, whose open type
||| `noBreakValues` holds. As in Rust, the value decides that type at once. It may be the type
||| expected of the `loop`, and the code after the `break` must then fit it: with `a: &[i32; 2]`,
||| `s: &[i32]` and `let mut e;`, `e = loop { if c { break a; } e = s; };` is a TypeMismatch at
||| `s`. When code before the `break` or inside its value has decided the type, the value must fit
||| it, as joinFirstBreakValueToSuggestedType says: `e = loop { e = s; if c { break a; } break s;
||| };` is accepted. A value of type `!` decides nothing. Neither does one that holds a function
||| or a gate: a later one may need a greater effect, so the type of the whole `loop` decides.
||| The value's type counts as it is at the `break`: one that is still open there decides, also
||| when it turns out to be a function later. With `h: fn()` and an `x` of open type, `let g =
||| loop { if c { break x; } let _: classical fn() = x; break h; };` is a TypeMismatch at the
||| `loop`.
joinFirstBreakValueToOpenType : (noBreakValues : ValuesJoinedSoFar) -> (breakValue : JoinedValue) -> (resolvedBreakValueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ValuesJoinedSoFar
joinFirstBreakValueToOpenType noBreakValues breakValue resolvedBreakValueType = do
  resolvedOpenType <- resolveTcTypeThroughFixedVariables noBreakValues.commonType
  case (resolvedOpenType, resolvedBreakValueType) of
    (_, TcNeverType) => joinValues breakValue.span noBreakValues (joinedValuesOfOneValue breakValue TcNeverType)
    (TcVariable GeneralTypeDomain _, _) => do
      unless (resolvedTypeHoldsFunctionValue resolvedBreakValueType) $
        checkValueFitsOrDecidesExpectedType breakValue.span breakValue.nodeId resolvedOpenType resolvedBreakValueType
      pure (joinedValuesOfOneValue breakValue resolvedBreakValueType)
    _ => joinFirstBreakValueToSuggestedType resolvedOpenType breakValue resolvedBreakValueType

-- An open type, with each open part that faces a function or a gate in the type of a value
-- replaced by what the value has there. A part of the value that holds a function counts as one.
fillOpenPartsWithFunctionsOfValue : (resolvedOpenType : TcType) -> (resolvedValueType : TcType) -> TcType
fillOpenPartsWithFunctionsOfValue resolvedOpenType resolvedValueType =
  case (resolvedOpenType, resolvedValueType) of
    (TcVariable GeneralTypeDomain _, _) => if resolvedTypeHoldsFunctionValue resolvedValueType then resolvedValueType else resolvedOpenType
    (TcTupleType openComponentTypes, TcTupleType valueComponentTypes) =>
      if length openComponentTypes == length valueComponentTypes
        then TcTupleType (zipWith recur openComponentTypes valueComponentTypes)
        else resolvedOpenType
    (TcArrayType openElementType arrayLength, TcArrayType valueElementType _) => TcArrayType (recur openElementType valueElementType) arrayLength
    _ => resolvedOpenType
  where
    recur : TcType -> TcType -> TcType
    recur openPartType valuePartType = fillOpenPartsWithFunctionsOfValue (assert_smaller resolvedOpenType openPartType) valuePartType

||| Joins a `break` value of a `loop` of which a type is expected only in part, or one with an
||| open part, while no value before it has told what that part is. `undecidedValues` holds the
||| type of the `loop` so far: the expected type, or a new one where only parts are expected. As in
||| Rust, the value decides the open parts of that type at once, and the code after the `break`
||| must fit them: with `a: &[i32; 2]`, `s: &[i32]` and a `y` whose type is open, after `let mut e
||| = (y, 1);`, `e = loop { if c { break (a, 1); } e = (s, 1); };` is a TypeMismatch at `s`.
|||
||| A part that holds a function or a gate stays open until the `loop` ends, since a later value
||| may need a greater effect there: with `k: classical fn()` and `h: fn()`, `e = loop { if c {
||| break (k, 1); } break (h, 1); };` is accepted. A value of type `!` decides nothing, and neither
||| does one whose type is open as a whole, which takes the type of the `loop`.
joinBreakValueToTypeWithOpenPart : (undecidedValues : ValuesJoinedSoFar) -> (breakValue : JoinedValue) -> (resolvedBreakValueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ValuesJoinedSoFar
joinBreakValueToTypeWithOpenPart undecidedValues breakValue resolvedBreakValueType =
  case resolvedBreakValueType of
    TcNeverType => pure undecidedValues
    TcVariable GeneralTypeDomain _ => do
      unify breakValue.span undecidedValues.commonType resolvedBreakValueType
      pure undecidedValues
    _ => do
      resolvedOpenType <- resolveTcTypeThroughFixedVariables undecidedValues.commonType
      let openTypeWithFunctionsOfValue = fillOpenPartsWithFunctionsOfValue resolvedOpenType resolvedBreakValueType
      let typeWithoutValues = MkValuesJoinedSoFar {commonType = openTypeWithFunctionsOfValue} {typeOfFirstValue = openTypeWithFunctionsOfValue} {values = []}
      joinValues breakValue.span typeWithoutValues (joinedValuesOfOneValue breakValue resolvedBreakValueType)

||| Joins a later `break` value of a `loop` to the ones before it, as joinValues says. While the
||| type of the earlier ones is still open as a whole, a value that holds a function or a gate
||| does not decide it, as in joinFirstBreakValueToOpenType: with `k: classical fn()` and `h:
||| fn()`, `let g = loop { if c { break return; } if c { break k; } break h; };` is accepted.
joinLaterBreakValue : (earlierBreakValues : ValuesJoinedSoFar) -> (breakValue : JoinedValue) -> (resolvedBreakValueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ValuesJoinedSoFar
joinLaterBreakValue earlierBreakValues breakValue resolvedBreakValueType = do
  resolvedCommonType <- resolveTcTypeThroughFixedVariables earlierBreakValues.commonType
  case (resolvedCommonType, resolvedTypeHoldsFunctionValue resolvedBreakValueType) of
    (TcVariable GeneralTypeDomain _, True) => pure (joinedValuesOfOneValue breakValue resolvedBreakValueType)
    _ => joinValues breakValue.span earlierBreakValues (joinedValuesOfOneValue breakValue resolvedBreakValueType)

||| Joins a `break` value, once it is typed, to the earlier ones of the innermost loop, which is a
||| `loop`, and updates the entry of that `loop`. The break lets the `loop` finish unless its own
||| value has diverged. A break inside the value belongs to the same `loop` and comes before this
||| one, so the entry is read here and not before the value is typed.
export
joinBreakValueToInnermostLoop : (breakValue : JoinedValue) -> (breakValueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
joinBreakValueToInnermostLoop breakValue breakValueType = do
  resolvedBreakValueType <- resolveTcTypeThroughFixedVariables breakValueType
  checkerState <- get
  let thisBreakLetsTheLoopFinish = not checkerState.inferenceState.currentPathDiverges
  case checkerState.inferenceState.enclosingLoops of
    ValueLoop earlierBreakValues expectedOfBreakValues aBreakHasBeenSeen anEarlierBreakLetsItFinish :: _ => do
      breakValuesSoFar <-
        case (expectedOfBreakValues, aBreakHasBeenSeen, earlierBreakValues.typeOfFirstValue) of
          -- Every earlier `break` value has type `!` or an open type, or there is none.
          (TupleExpected _, _, TcNeverType) => joinBreakValueToTypeWithOpenPart earlierBreakValues breakValue resolvedBreakValueType
          (ArrayExpected _ _, _, TcNeverType) => joinBreakValueToTypeWithOpenPart earlierBreakValues breakValue resolvedBreakValueType
          (_, True, _) => joinLaterBreakValue earlierBreakValues breakValue resolvedBreakValueType
          -- The `loop` has no suggested type.
          (_, False, TcNeverType) => joinFirstBreakValueToOpenType earlierBreakValues breakValue resolvedBreakValueType
          (_, False, suggestedType) => joinFirstBreakValueToSuggestedType suggestedType breakValue resolvedBreakValueType
      popEnclosingLoop
      pushEnclosingLoop $
        ValueLoop breakValuesSoFar expectedOfBreakValues
          {aBreakHasBeenSeen = True}
          {aBreakLetsItFinish = anEarlierBreakLetsItFinish || thisBreakLetsTheLoopFinish}
    _ => unreachable __FILE__ {function = "joinBreakValueToInnermostLoop"} {reason = "a break value belongs to a loop, whose entry stays the innermost one while the value is typed"}

||| The type of a `loop` of which `openExpectedType` is expected, a type that was open when the `loop`
||| began. `loopType` is the type that its `break` values join to. While the expected type is open, a
||| function or a gate does not decide it, but an earlier `break` value of open type shares it, and other
||| code may decide that value's type later. The `loop` must then fit the expected type and has it, as the
||| value of a block does: with `k: classical fn()` and a `z` whose type is open, `let g = loop { if c {
||| break z; } if c { break k; } let _: fn() = z; };` makes `g` a general function, as `z` is one.
export
typeOfLoopWhereOpenTypeIsExpected : (loopSpan : SourceSpan) -> (loopNodeId : NodeId) -> (openExpectedType : TcType) -> (loopType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeOfLoopWhereOpenTypeIsExpected loopSpan loopNodeId openExpectedType loopType = do
  resolvedExpectedType <- resolveTcTypeThroughFixedVariables openExpectedType
  resolvedLoopType <- resolveTcTypeThroughFixedVariables loopType
  case resolvedExpectedType of
    TcVariable GeneralTypeDomain _ => pure loopType
    _ =>
      if resolvedTypeHoldsFunctionValue resolvedLoopType
        then do
          checkAssignabilityAndRecordCoercions loopSpan loopNodeId openExpectedType loopType
          pure openExpectedType
        else pure loopType

||| The type of a `loop` of which no type is expected, or one only in part. `typeOfFirstBreakValue` was
||| a new type when the `loop` began, and `loopType` is the type that the `break` values join to. A `loop`
||| without a `break` leaves the new type open, and so does one whose first `break` value holds a function
||| or a gate. The new type is then that of the `loop`, since every type must be known in the end.
|||
||| Other code may have decided the type of a first value of open type after a later value was joined, so
||| that type is joined with the type of the `loop`: with `h: fn()` and a `z` whose type is open, `loop {
||| if c { break z; } if c { break h; } let _: i32 = z; };` is a TypeMismatch. With `k: classical fn()` and
||| `let _: fn() = z;` in place of `h` and that annotation, the `loop` is a general function.
export
joinTypeOfFirstBreakValueWithTypeOfLoop : (loopSpan : SourceSpan) -> (typeOfFirstBreakValue : TcType) -> (loopType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
joinTypeOfFirstBreakValueWithTypeOfLoop loopSpan typeOfFirstBreakValue loopType = do
  giveExpectedTypeToOpenType loopSpan loopType typeOfFirstBreakValue
  let firstBreakValue = MkValuesJoinedSoFar {commonType = typeOfFirstBreakValue} {typeOfFirstValue = typeOfFirstBreakValue} {values = []}
  let allBreakValues = MkValuesJoinedSoFar {commonType = loopType} {typeOfFirstValue = loopType} {values = []}
  rejoinedBreakValues <- joinValues loopSpan firstBreakValue allBreakValues
  pure rejoinedBreakValues.commonType

--------------------------------------------------------------------------------
-- Pass B: reborrows of joined values
--------------------------------------------------------------------------------

||| Records the borrow check of each value that a join reborrowed, once all the values are
||| joined; writeback runs it (see checkMutableBorrowThroughReferences). As in Rust,
||| only the final common type tells how a value is reborrowed. A `&mut` one reborrows it
||| mutably, even when it needed no coercion, so it must not be reached through a shared or
||| a qbit reference: with `rs: &[&mut i32]`, `[m, rs[0]]` is
||| MutableBorrowThroughSharedReference at `rs[0]`, as `[m, &mut *rs[0]]` is. A shared one
||| reborrows it as shared, so `[m, rs[0], s]` with `s: &i32` is accepted. A value whose own
||| coercion to a `&mut` passes a shared reference had its check recorded when it was joined. A
||| value that no join reborrowed is moved, as recordReborrowsOfCompletedJoin says, and a move
||| out of a place behind a reference is pass C's check.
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
||| and that has none before it is moved: with `m`, `n: &mut i32` and `s: &i32`, `[m, n]` moves
||| `m` and reborrows `n`, and `[m, n, s]` reborrows both. The suggested type of a `loop` counts
||| as that of a value before the first `break`: `let r: &mut i32 = loop { break m; };` reborrows
||| `m`, and `let r = loop { break m; };` moves it. The branches of an `if` record none:
||| as in Rust, the block of a branch moves its value out before the join, so `m` is moved
||| in `if c { m } else { s }`, although the value is then coerced.
export
recordReborrowsOfCompletedJoin : ValuesJoinedSoFar -> StateT TypeCheckerState (Either CheckFailure) ()
recordReborrowsOfCompletedJoin joinedValues =
  for_ joinedValues.values $ \value =>
    when value.isReborrowed $
      recordReborrowOfExclusiveReference value.nodeId
