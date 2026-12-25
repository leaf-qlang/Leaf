module Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification

import Compiler.Helper
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.SortedSet

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.EffectOrder
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token

%default total

--------------------------------------------------------------------------------
-- Pass B: unification and assignability
--------------------------------------------------------------------------------

export
typeIsInVariableDomain : TcType -> TypeVariableDomain -> Bool
typeIsInVariableDomain _ AnyTypeDomain = True
typeIsInVariableDomain (TcPrimitiveType primitiveName) IntegerLiteralDomain =
  isJust (integerBitWidth primitiveName) || primitiveName == TypPrimBit
typeIsInVariableDomain (TcPrimitiveType primitiveName) FloatLiteralDomain =
  primitiveName `elem` [TypPrimF32, TypPrimF64, TypPrimAngle32, TypPrimAngle64]
typeIsInVariableDomain _ _ = False

supportKindListsAreEqualAsSets : List SupportKind -> List SupportKind -> Bool
supportKindListsAreEqualAsSets firstSupportKinds secondSupportKinds =
  all (`elem` secondSupportKinds) firstSupportKinds && all (`elem` firstSupportKinds) secondSupportKinds

||| Whether a type, once resolved, holds no open general variable, so that every part of it
||| is known (an open `{integer}` or `{float}` variable counts as known).
export
typeHoldsNoOpenGeneralVariable : TcType -> StateT TypeCheckerState (Either CheckFailure) Bool
typeHoldsNoOpenGeneralVariable tcType = do
  resolvedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables tcType)
  pure (isJust (resolvedTcTypeToDiagnosticLeafType resolvedType))

export
reportTypeMismatch : SourceSpan -> (expected : TcType) -> (actual : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportTypeMismatch sourceSpan expectedType actualType = do
  shownExpectedType <- liftInferenceOperationIntoTypeChecker (leafTypeToShowInError expectedType)
  shownActualType <- liftInferenceOperationIntoTypeChecker (leafTypeToShowInError actualType)
  case (shownExpectedType, shownActualType) of
    (Just expectedLeafType, Just actualLeafType) => liftTypeError (TypeMismatch expectedLeafType actualLeafType sourceSpan)
    _ => liftTypeError (CannotInferType sourceSpan)

reportUnsizedValue : (valueSpan : SourceSpan) -> (resolvedSliceType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportUnsizedValue valueSpan resolvedSliceType = do
  shownSliceType <- liftInferenceOperationIntoTypeChecker (leafTypeToShowInError resolvedSliceType)
  case shownSliceType of
    Just sliceLeafType => liftTypeError (UnsizedValue sliceLeafType valueSpan)
    Nothing => liftTypeError (CannotInferType valueSpan)

||| A general variable stands for the type of a value: an empty array's element, a pattern
||| component or a local without a written type. A value is held by value, so its type may
||| not be or hold a slice, which a reference annotation could otherwise give it: in `let x;
||| let r: &[i32] = &x;` the variable would make `x` a `[i32]`. Only a variable that stands
||| for what an indexing yields may become a slice type itself, as `y[a]` does in `let r:
||| &[i32] = &y[a];` when the type of `a` is still open.
checkGeneralVariableTypeHoldsNoSliceByValue : (variableId : Nat) -> (candidateType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkGeneralVariableTypeHoldsNoSliceByValue variableId candidateType = do
  checkerState <- get
  let typeThatHoldsNoSlice : TcType =
        case candidateType of
          TcSliceType elementType => if contains variableId checkerState.inferenceState.variablesThatMayBecomeSlices then elementType else candidateType
          _ => candidateType
  case firstSliceTypeHeldByValue typeThatHoldsNoSlice of
    Nothing => pure ()
    Just sliceType =>
      case lookup variableId checkerState.inferenceState.anyTypeDomainVariableSpans of
        Just reportSpan => reportUnsizedValue reportSpan sliceType
        Nothing => unreachable __FILE__ {function = "checkGeneralVariableTypeHoldsNoSliceByValue"} {reason = "general variable " ++ show variableId ++ " has no report span"}

export
unifyQuantumUsagesAndReturnWhetherTheyMatch : (resolvedExpected : TcQuantumUsage) -> (resolvedActual : TcQuantumUsage) -> StateT TypeCheckerState (Either CheckFailure) Bool
unifyQuantumUsagesAndReturnWhetherTheyMatch expectedQuantumUsage actualQuantumUsage =
  case (expectedQuantumUsage, actualQuantumUsage) of
    (KnownQuantumUsage expectedQualifier, KnownQuantumUsage actualQualifier) =>
      pure (expectedQualifier == actualQualifier)
    (UnknownQuantumUsage expectedVariableId, KnownQuantumUsage _) => do
      liftInferenceOperationIntoTypeChecker (recordInferenceVariableState expectedVariableId (FixedQuantumUsage actualQuantumUsage))
      pure True
    (KnownQuantumUsage _, UnknownQuantumUsage actualVariableId) => do
      liftInferenceOperationIntoTypeChecker (recordInferenceVariableState actualVariableId (FixedQuantumUsage expectedQuantumUsage))
      pure True
    (UnknownQuantumUsage expectedVariableId, UnknownQuantumUsage actualVariableId) => do
      unless (expectedVariableId == actualVariableId) $
        liftInferenceOperationIntoTypeChecker (recordInferenceVariableState actualVariableId (FixedQuantumUsage expectedQuantumUsage))
      pure True

||| Gives every bare qubit, one without a quantum usage qualifier, in an owned position of
||| the type, one not behind a reference or inside a function type, a fresh unknown
||| quantum usage qualifier.
addUnknownQuantumUsageToBareOwnedQbits : (resolvedType : TcType) -> StateT InferenceState (Either TypeError) TcType
addUnknownQuantumUsageToBareOwnedQbits resolvedType =
  case resolvedType of
    TcPrimitiveType TypPrimQbit => do
      unknownQuantumUsage <- freshQuantumUsageVariable
      pure (TcQuantumQualifiedType unknownQuantumUsage resolvedType)
    TcTupleType componentTypes => TcTupleType <$> traverse recur componentTypes
    TcArrayType elementType arrayLength => (\qualifiedElementType => TcArrayType qualifiedElementType arrayLength) <$> recur elementType
    TcSliceType elementType => TcSliceType <$> recur elementType
    TcRangeType rangeShape elementType => TcRangeType rangeShape <$> recur elementType
    _ => pure resolvedType
  where
    recur : TcType -> StateT InferenceState (Either TypeError) TcType
    recur componentType = addUnknownQuantumUsageToBareOwnedQbits (assert_smaller resolvedType componentType)

||| A referenced type holds no quantum usage qualifier, so qualifiers are not compared when
||| `comparingReferencedTypes`: `&[linear qbit; 0]` and `&[qbit; 0]` are the same type. A
||| borrow drops the qualifiers its referent has, but a variable in the referent is shared
||| with the borrowed place's type and may be fixed after the borrow, from either side.
||| Fixed from a referenced type, it must not decide the place's qualifiers, so each
||| unqualified owned qubit in its type gets an unknown qualifier, which the place's type
||| may fix and which writeback otherwise defaults to `linear`.
export
unifyAndReturnWhetherTypesMatch : SourceSpan -> (comparingReferencedTypes : Bool) -> (expected : TcType) -> (actual : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
unifyAndReturnWhetherTypesMatch sourceSpan comparingReferencedTypes expectedType actualType = do
  resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables expectedType)
  resolvedActualType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables actualType)
  case (resolvedExpectedType, resolvedActualType) of
    (TcVariable expectedDomain expectedVariableId, TcVariable actualDomain actualVariableId) =>
      case (expectedDomain, actualDomain) of
        (IntegerLiteralDomain, FloatLiteralDomain) => pure False
        (FloatLiteralDomain, IntegerLiteralDomain) => pure False
        (AnyTypeDomain, IntegerLiteralDomain) => mergeTypeVariableInto resolvedActualType expectedVariableId
        (AnyTypeDomain, FloatLiteralDomain) => mergeTypeVariableInto resolvedActualType expectedVariableId
        (IntegerLiteralDomain, AnyTypeDomain) => mergeTypeVariableInto resolvedExpectedType actualVariableId
        (FloatLiteralDomain, AnyTypeDomain) => mergeTypeVariableInto resolvedExpectedType actualVariableId
        -- Both have the same domain. Variables are numbered in creation order, and the first
        -- created one stays open whatever the order of the merges. A CannotInferType is
        -- reported at its report span, so it does not depend on that order either.
        _ =>
          case compare expectedVariableId actualVariableId of
            LT => mergeTypeVariableInto resolvedExpectedType actualVariableId
            GT => mergeTypeVariableInto resolvedActualType expectedVariableId
            EQ => pure True
    (TcVariable expectedDomain expectedVariableId, _) => fixTypeVariableIfTypeIsInItsDomain expectedDomain expectedVariableId resolvedActualType
    (_, TcVariable actualDomain actualVariableId) => fixTypeVariableIfTypeIsInItsDomain actualDomain actualVariableId resolvedExpectedType
    (TcPrimitiveType expectedPrimitive, TcPrimitiveType actualPrimitive) => pure (expectedPrimitive == actualPrimitive)
    (TcNamedType expectedSymbolId, TcNamedType actualSymbolId) => pure (expectedSymbolId == actualSymbolId)
    (TcUnitType, TcUnitType) => pure True
    (TcTupleType expectedElementTypes, TcTupleType actualElementTypes) =>
      unifyComponentLists comparingReferencedTypes (forget expectedElementTypes) (forget actualElementTypes)
    -- The element types are unified even when the lengths differ, so the element
    -- variable of an empty array is solved and the mismatch can show both types.
    (TcArrayType expectedElementType expectedLength, TcArrayType actualElementType actualLength) => do
      elementTypesMatch <- unifyComponents comparingReferencedTypes expectedElementType actualElementType
      pure (elementTypesMatch && expectedLength == actualLength)
    (TcSliceType expectedElementType, TcSliceType actualElementType) =>
      unifyComponents comparingReferencedTypes expectedElementType actualElementType
    (TcRangeType expectedRangeShape expectedElementType, TcRangeType actualRangeShape actualElementType) =>
      if expectedRangeShape == actualRangeShape
        then unifyComponents comparingReferencedTypes expectedElementType actualElementType
        else pure False
    (TcReferenceType expectedBorrowKind expectedReferencedType, TcReferenceType actualBorrowKind actualReferencedType) =>
      if expectedBorrowKind == actualBorrowKind
        then unifyComponents True expectedReferencedType actualReferencedType
        else pure False
    -- A function type's parameter and result types are its own owned positions, so their
    -- qualifiers are compared even when the function type is behind a reference.
    (TcFunctionType expectedEffect expectedSupportKinds expectedParameterTypes expectedResultType,
     TcFunctionType actualEffect actualSupportKinds actualParameterTypes actualResultType) =>
      if expectedEffect == actualEffect && supportKindListsAreEqualAsSets expectedSupportKinds actualSupportKinds
        then do
          parameterTypesMatch <- unifyComponentLists False expectedParameterTypes actualParameterTypes
          if parameterTypesMatch
            then unifyComponents False expectedResultType actualResultType
            else pure False
        else pure False
    (TcQuantumQualifiedType expectedQuantumUsage expectedQualifiedType, TcQuantumQualifiedType actualQuantumUsage actualQualifiedType) =>
      if comparingReferencedTypes
        then unifyComponents True expectedQualifiedType actualQualifiedType
        else do
          quantumUsagesMatch <- unifyQuantumUsagesAndReturnWhetherTheyMatch expectedQuantumUsage actualQuantumUsage
          if quantumUsagesMatch
            then unifyComponents False expectedQualifiedType actualQualifiedType
            else pure False
    (TcQuantumQualifiedType _ expectedQualifiedType, _) =>
      if comparingReferencedTypes
        then unifyComponents True expectedQualifiedType resolvedActualType
        else pure False
    (_, TcQuantumQualifiedType _ actualQualifiedType) =>
      if comparingReferencedTypes
        then unifyComponents True resolvedExpectedType actualQualifiedType
        else pure False
    (TcNeverType, TcNeverType) => pure True
    (TcStringLiteralType, TcStringLiteralType) => pure True
    _ => pure False
  where
    unifyComponents : (comparingReferencedComponents : Bool) -> (expectedComponent : TcType) -> (actualComponent : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
    unifyComponents comparingReferencedComponents expectedComponent actualComponent =
      unifyAndReturnWhetherTypesMatch sourceSpan comparingReferencedComponents
        (assert_smaller expectedType expectedComponent)
        (assert_smaller actualType actualComponent)

    -- Lists of different lengths never match: the tuple arity or the parameter count differs.
    unifyComponentLists : (comparingReferencedComponents : Bool) -> (expectedComponents : List TcType) -> (actualComponents : List TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
    unifyComponentLists _ [] [] = pure True
    unifyComponentLists comparingReferencedComponents (expectedComponent :: remainingExpectedComponents) (actualComponent :: remainingActualComponents) = do
      componentsMatch <- unifyComponents comparingReferencedComponents expectedComponent actualComponent
      if componentsMatch
        then unifyComponentLists comparingReferencedComponents remainingExpectedComponents remainingActualComponents
        else pure False
    unifyComponentLists _ _ _ = pure False

    -- Two merged general variables stand for one type, so it defaults to `!` when either did,
    -- and it may become a slice only when both could.
    mergeTypeVariableInto : (variableThatStaysOpen : TcType) -> (mergedVariableId : Nat) -> StateT TypeCheckerState (Either CheckFailure) Bool
    mergeTypeVariableInto variableThatStaysOpen mergedVariableId = do
      liftInferenceOperationIntoTypeChecker (recordInferenceVariableState mergedVariableId (FixedTypeVariable variableThatStaysOpen))
      checkerState <- get
      case variableThatStaysOpen of
        TcVariable AnyTypeDomain openVariableId => do
          when (contains mergedVariableId checkerState.inferenceState.variablesDefaultingToNever) $
            liftInferenceOperationIntoTypeChecker (recordVariableDefaultsToNever openVariableId)
          unless (contains mergedVariableId checkerState.inferenceState.variablesThatMayBecomeSlices) $
            liftInferenceOperationIntoTypeChecker (recordVariableStandsForValue openVariableId)
        _ => pure ()
      pure True

    -- The occurs check runs before the variable is fixed, so no variable stands for an infinite type.
    fixTypeVariableIfTypeIsInItsDomain : TypeVariableDomain -> (variableId : Nat) -> (candidateType : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
    fixTypeVariableIfTypeIsInItsDomain variableDomain variableId candidateType =
      if typeIsInVariableDomain candidateType variableDomain
        then do
          checkGeneralVariableTypeHoldsNoSliceByValue variableId candidateType
          fixedType <-
            if comparingReferencedTypes
              then liftInferenceOperationIntoTypeChecker (addUnknownQuantumUsageToBareOwnedQbits candidateType)
              else pure candidateType
          liftInferenceOperationIntoTypeChecker (checkVariableDoesNotOccurInType sourceSpan variableId fixedType)
          liftInferenceOperationIntoTypeChecker (recordInferenceVariableState variableId (FixedTypeVariable fixedType))
          pure True
        else pure False

export
unify : SourceSpan -> (expected : TcType) -> (actual : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
unify sourceSpan expectedType actualType = do
  typesMatch <- unifyAndReturnWhetherTypesMatch sourceSpan False expectedType actualType
  unless typesMatch $ reportTypeMismatch sourceSpan expectedType actualType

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
||| provides every support kind that type requires, and a reference coerces as
||| coercionsBetweenReferences says. The coercions are recorded at the value's node, in the
||| order they apply: `&mut [T; n]` passed as `&[T]` records `MutableToSharedReference`,
||| then `ArrayToSlice n`. A `&mut &T` where `&mut T` is expected is
||| MutableBorrowThroughSharedReference at the value, as rustc reports E0596.
export
checkAssignabilityAndRecordCoercions : SourceSpan -> (valueNodeId : NodeId) -> (expected : TcType) -> (actual : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkAssignabilityAndRecordCoercions sourceSpan valueNodeId expectedType actualType = do
  let resolveAssignedValueType = resolveTcTypeThroughFixedVariables actualType
  let resolveExpectedType = resolveTcTypeThroughFixedVariables expectedType
  resolvedAssignedValueType <- liftInferenceOperationIntoTypeChecker resolveAssignedValueType
  resolvedExpectedType <- liftInferenceOperationIntoTypeChecker resolveExpectedType
  case (resolvedAssignedValueType, resolvedExpectedType) of
    (TcNeverType, TcVariable AnyTypeDomain expectedVariableId) =>
      liftInferenceOperationIntoTypeChecker (recordVariableDefaultsToNever expectedVariableId)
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
    (TcReferenceType actualBorrowKind actualReferencedType, TcReferenceType expectedBorrowKind expectedReferencedType) => do
      maybeCoercionsOfValue <- coercionsBetweenReferences sourceSpan expectedBorrowKind expectedReferencedType actualBorrowKind actualReferencedType
      case maybeCoercionsOfValue of
        Just coercionsOfValue => do
          when (expectedBorrowKind == MutableBorrow && any isSharedReference coercionsOfValue.innerReferenceTypesPassed) $
            liftTypeError (MutableBorrowThroughSharedReference sourceSpan)
          traverse_ (recordCoercion valueNodeId) coercionsOfValue.coercions
        Nothing => reportTypeMismatch sourceSpan expectedType actualType
    _ => unify sourceSpan expectedType actualType

--------------------------------------------------------------------------------
-- Pass B: types that cannot be inferred
--------------------------------------------------------------------------------

||| Reports an operand whose type must be known where it is used, such as the operand of `-`
||| and `*`, a callee or an indexed value: it is CannotInferType at its open general
||| variable's report span, the binding whose type needs an annotation.
export
reportCouldNotInferOperandType : (variableId : Nat) -> StateT TypeCheckerState (Either CheckFailure) a
reportCouldNotInferOperandType variableId = do
  checkerState <- get
  case lookup variableId checkerState.inferenceState.anyTypeDomainVariableSpans of
    Just reportSpan => liftTypeError (CannotInferType reportSpan)
    Nothing => unreachable __FILE__ {function = "reportCouldNotInferOperandType"} {reason = "general variable " ++ show variableId ++ " has no report span"}

||| Whether an operand's type is known well enough for an operation to apply its rule: False
||| for a general variable that is still open, and for a reference to one, since an operator
||| may read through a reference. An open `{integer}` or `{float}` variable counts as known.
||| A comparison and a unary operator need more, as
||| decideOpenOperandTypesAndReturnWhetherBothAreKnown and unaryOperandTypeIsKnown say.
export
operandTypeIsKnown : (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
operandTypeIsKnown operandType = do
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables operandType)
  pure $ case resolvedOperandType of
    TcVariable AnyTypeDomain _ => False
    TcReferenceType _ (TcVariable AnyTypeDomain _) => False
    _ => True

||| Where a certain type is expected of a value, a general variable that is still open
||| becomes that type, as in Rust: after `let v = [];`, `if v[i] { }` makes the elements of
||| `v` `bool`s. A value of any other type is left to the caller's own check.
export
giveExpectedTypeToOpenType : (valueSpan : SourceSpan) -> (expectedType : TcType) -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
giveExpectedTypeToOpenType valueSpan expectedType valueType = do
  resolvedValueType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables valueType)
  case resolvedValueType of
    TcVariable AnyTypeDomain _ => unify valueSpan expectedType valueType
    _ => pure ()

--------------------------------------------------------------------------------
-- Pass B: values held by value
--------------------------------------------------------------------------------

||| A range index yields an unsized slice, which must be used through a reference. A value
||| stored in a local, an assigned place, a tuple, an array or a range, iterated by a `for`,
||| discarded by `;`, produced by a block (so also by an `if` branch) or carried by a
||| `break` out of a `loop` is held by value, so it may not be or hold such a slice. A type
||| that still holds an open general variable is recorded and checked at writeback, once it is
||| final: what an indexing yields may yet turn out to be a slice, and a slice whose element
||| type is open cannot be shown yet. The diagnostic then does not depend on where a later
||| annotation fixes the open type, and a check recorded earlier, such as a dereference that
||| may yet find a qubit, still runs first.
export
checkValueTypeHoldsNoSliceByValue : (valueSpan : SourceSpan) -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkValueTypeHoldsNoSliceByValue valueSpan valueType = do
  valueTypeIsKnown <- typeHoldsNoOpenGeneralVariable valueType
  if valueTypeIsKnown
    then do
      resolvedValueType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables valueType)
      case firstSliceTypeHeldByValue resolvedValueType of
        Just sliceType => reportUnsizedValue valueSpan sliceType
        Nothing => pure ()
    else recordDeferredTypeRuleCheck (DeferredUnsizedValueCheck valueSpan valueType)
