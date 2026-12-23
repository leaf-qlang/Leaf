module Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification

import Compiler.Helper
import Data.List1
import Data.Maybe
import Data.SortedMap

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
-- Pass B: unification, assignability and joins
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

||| Whether a type, once resolved, holds no open general variable, so that every part of it is known
||| (an open `{integer}` or `{float}` variable counts as known).
export
typeHoldsNoOpenGeneralVariable : TcType -> StateT TypeCheckerState (Either CheckFailure) Bool
typeHoldsNoOpenGeneralVariable tcType = do
  resolvedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences tcType)
  checkerState <- get
  pure (isJust (resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedType))

reportTypeMismatch : SourceSpan -> (expected : TcType) -> (actual : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportTypeMismatch sourceSpan expectedType actualType = do
  resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences expectedType)
  resolvedActualType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences actualType)
  checkerState <- get
  let inferenceVariables = checkerState.inferenceState.inferenceVariables
  case (resolvedTcTypeToDiagnosticLeafType inferenceVariables resolvedExpectedType,
        resolvedTcTypeToDiagnosticLeafType inferenceVariables resolvedActualType) of
    (Just expectedLeafType, Just actualLeafType) => liftTypeError (TypeMismatch expectedLeafType actualLeafType sourceSpan)
    _ => liftTypeError (CannotInferType sourceSpan)

reportUnsizedValue : (valueSpan : SourceSpan) -> (resolvedSliceType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportUnsizedValue valueSpan resolvedSliceType = do
  checkerState <- get
  case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedSliceType of
    Just sliceLeafType => liftTypeError (UnsizedValue sliceLeafType valueSpan)
    Nothing => liftTypeError (CannotInferType valueSpan)

||| A general variable stands for the type of a value: an empty array's element, a pattern
||| component or a local without a written type. A value is held by value, so its type may
||| not be or hold a slice, which a reference annotation could otherwise give it: in `let x;
||| let r: &[i32] = &x;` the variable would make `x` a `[i32]`.
checkGeneralVariableTypeHoldsNoSliceByValue : (rootId : Nat) -> (candidateType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkGeneralVariableTypeHoldsNoSliceByValue rootId candidateType =
  case firstSliceTypeHeldByValue candidateType of
    Nothing => pure ()
    Just sliceType => do
      checkerState <- get
      case lookup rootId checkerState.inferenceState.anyTypeDomainVariableSpans of
        Just reportSpan => reportUnsizedValue reportSpan sliceType
        Nothing => unreachable __FILE__ {function = "checkGeneralVariableTypeHoldsNoSliceByValue"} {reason = "general variable " ++ show rootId ++ " has no report span"}

export
unifyQuantumUsagesAndReturnWhetherTheyMatch : (expected : TcQuantumUsage) -> (actual : TcQuantumUsage) -> StateT TypeCheckerState (Either CheckFailure) Bool
unifyQuantumUsagesAndReturnWhetherTheyMatch expectedQuantumUsage actualQuantumUsage =
  case (expectedQuantumUsage, actualQuantumUsage) of
    (KnownQuantumUsage expectedQualifier, KnownQuantumUsage actualQualifier) =>
      pure (expectedQualifier == actualQualifier)
    (UnknownQuantumUsage expectedRootId, KnownQuantumUsage actualQualifier) => do
      liftInferenceOperationIntoTypeChecker (recordInferenceVariableState expectedRootId (FixedQuantumUsage actualQualifier))
      pure True
    (KnownQuantumUsage expectedQualifier, UnknownQuantumUsage actualRootId) => do
      liftInferenceOperationIntoTypeChecker (recordInferenceVariableState actualRootId (FixedQuantumUsage expectedQualifier))
      pure True
    (UnknownQuantumUsage expectedRootId, UnknownQuantumUsage actualRootId) => do
      liftInferenceOperationIntoTypeChecker (mergeQuantumUsageVariables expectedRootId actualRootId)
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
  resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences expectedType)
  resolvedActualType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences actualType)
  case (resolvedExpectedType, resolvedActualType) of
    (TcVariable expectedRootId, TcVariable actualRootId) =>
      mergeTypeVariablesUnlessLiteralDomainsClash expectedRootId actualRootId
    (TcVariable expectedRootId, _) => fixTypeVariableIfTypeIsInItsDomain expectedRootId resolvedActualType
    (_, TcVariable actualRootId) => fixTypeVariableIfTypeIsInItsDomain actualRootId resolvedExpectedType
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

    -- An {integer} and a {float} variable share no type. Checking it here, rather than
    -- letting mergeTypeVariables report it, keeps the report on the whole types.
    mergeTypeVariablesUnlessLiteralDomainsClash : (expectedRootId : Nat) -> (actualRootId : Nat) -> StateT TypeCheckerState (Either CheckFailure) Bool
    mergeTypeVariablesUnlessLiteralDomainsClash expectedRootId actualRootId = do
      (_, expectedRootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath expectedRootId)
      (_, actualRootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath actualRootId)
      case (expectedRootState, actualRootState) of
        (OpenTypeVariable IntegerLiteralDomain, OpenTypeVariable FloatLiteralDomain) => pure False
        (OpenTypeVariable FloatLiteralDomain, OpenTypeVariable IntegerLiteralDomain) => pure False
        _ => do
          liftInferenceOperationIntoTypeChecker (mergeTypeVariables sourceSpan expectedRootId actualRootId)
          pure True

    -- The occurs check runs before the root is fixed, so no variable stands for an infinite type.
    fixTypeVariableIfTypeIsInItsDomain : (rootId : Nat) -> (candidateType : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
    fixTypeVariableIfTypeIsInItsDomain rootId candidateType = do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable variableDomain =>
          if typeIsInVariableDomain candidateType variableDomain
            then do
              checkGeneralVariableTypeHoldsNoSliceByValue rootId candidateType
              fixedType <-
                if comparingReferencedTypes
                  then liftInferenceOperationIntoTypeChecker (addUnknownQuantumUsageToBareOwnedQbits candidateType)
                  else pure candidateType
              liftInferenceOperationIntoTypeChecker (checkVariableDoesNotOccurInType sourceSpan rootId fixedType)
              liftInferenceOperationIntoTypeChecker (recordInferenceVariableState rootId (FixedTypeVariable fixedType))
              pure True
            else pure False
        _ =>
          unreachable __FILE__
            {function = "unifyAndReturnWhetherTypesMatch"}
            {reason = "type variable " ++ show rootId ++ " is not an open root after resolution"}

export
unify : SourceSpan -> (expected : TcType) -> (actual : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
unify sourceSpan expectedType actualType = do
  typesMatch <- unifyAndReturnWhetherTypesMatch sourceSpan False expectedType actualType
  unless typesMatch $ reportTypeMismatch sourceSpan expectedType actualType

||| Checks that a value of the actual type may be used where the expected type is required.
||| Besides what `unify` accepts, a `!` fits any type, and a function value fits a function
||| type whose effect is at least its own when it provides every support kind that type
||| requires. A reference coerces as in Rust: `&mut T` to `&T`, and `&[T; n]` or `&mut [T; n]`
||| to a slice reference. The coercions are recorded at the value's node, in the order they
||| apply: `&mut [T; n]` passed as `&[T]` records `MutableToSharedReference`, then `ArrayToSlice n`.
export
checkAssignabilityAndRecordCoercions : SourceSpan -> (valueNodeId : NodeId) -> (expected : TcType) -> (actual : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkAssignabilityAndRecordCoercions sourceSpan valueNodeId expectedType actualType = do
  let resolveAssignedValueType = resolveTcTypeThroughParentReferences actualType
  let resolveExpectedType = resolveTcTypeThroughParentReferences expectedType
  resolvedAssignedValueType <- liftInferenceOperationIntoTypeChecker resolveAssignedValueType
  resolvedExpectedType <- liftInferenceOperationIntoTypeChecker resolveExpectedType
  case (resolvedAssignedValueType, resolvedExpectedType) of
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
      let (borrowKindCoercions, coercedBorrowKind) =
            case (actualBorrowKind, expectedBorrowKind) of
              (MutableBorrow, SharedBorrow) => ([MutableToSharedReference], SharedBorrow)
              _ => ([], actualBorrowKind)
      let (referencedTypeCoercions, coercedReferencedType) =
            case (actualReferencedType, expectedReferencedType) of
              (TcArrayType elementType arrayLength, TcSliceType _) => ([ArrayToSlice arrayLength], TcSliceType elementType)
              _ => ([], actualReferencedType)
      let coercions = borrowKindCoercions ++ referencedTypeCoercions
      if null coercions
        then unify sourceSpan expectedType actualType
        else do
          -- The coerced type must still match the expected one: `&[T; n]` keeps its kind, so it does not fit `&mut [T]`
          coercedTypeMatches <-
            unifyAndReturnWhetherTypesMatch sourceSpan False
              resolvedExpectedType
              (TcReferenceType coercedBorrowKind coercedReferencedType)
          unless coercedTypeMatches $ reportTypeMismatch sourceSpan expectedType actualType
          traverse_ (recordCoercion valueNodeId) coercions
    _ => unify sourceSpan expectedType actualType

joinTypesAndReturnNothingIfIncompatible : SourceSpan -> (firstAlternative : TcType) -> (secondAlternative : TcType) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TcType)
joinTypesAndReturnNothingIfIncompatible sourceSpan firstAlternativeType secondAlternativeType = do
  resolvedFirstAlternativeType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences firstAlternativeType)
  resolvedSecondAlternativeType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences secondAlternativeType)
  case (resolvedFirstAlternativeType, resolvedSecondAlternativeType) of
    (TcNeverType, _) => pure (Just resolvedSecondAlternativeType)
    (_, TcNeverType) => pure (Just resolvedFirstAlternativeType)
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
          resolvedFirstAlternativeType
          (TcFunctionType firstEffect firstSupportKinds secondParameterTypes secondResultType)
      let supportKindsOfBothFunctions = filter (`elem` secondSupportKinds) firstSupportKinds
      pure $ if parameterAndResultTypesMatch
        then Just (TcFunctionType (joinEffects firstEffect secondEffect) supportKindsOfBothFunctions firstParameterTypes firstResultType)
        else Nothing
    _ => do
      alternativesMatch <- unifyAndReturnWhetherTypesMatch sourceSpan False resolvedFirstAlternativeType resolvedSecondAlternativeType
      pure $ if alternativesMatch then Just resolvedFirstAlternativeType else Nothing
  where
    joinComponents : (firstComponent : TcType) -> (secondComponent : TcType) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TcType)
    joinComponents firstComponent secondComponent =
      joinTypesAndReturnNothingIfIncompatible sourceSpan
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

export
joinTypes : SourceSpan -> TcType -> TcType -> StateT TypeCheckerState (Either CheckFailure) TcType
joinTypes sourceSpan firstAlternativeType secondAlternativeType = do
  joinedType <- joinTypesAndReturnNothingIfIncompatible sourceSpan firstAlternativeType secondAlternativeType
  case joinedType of
    Just commonType => pure commonType
    Nothing => reportTypeMismatch sourceSpan firstAlternativeType secondAlternativeType

--------------------------------------------------------------------------------
-- Pass B: types that cannot be inferred
--------------------------------------------------------------------------------

export
reportCouldNotInferOperandType : (rootId : Nat) -> StateT TypeCheckerState (Either CheckFailure) a
reportCouldNotInferOperandType rootId = do
  checkerState <- get
  case lookup rootId checkerState.inferenceState.anyTypeDomainVariableSpans of
    Just reportSpan => liftTypeError (CannotInferType reportSpan)
    Nothing => unreachable __FILE__ {function = "reportCouldNotInferOperandType"} {reason = "general variable " ++ show rootId ++ " has no report span"}

||| An operand typed by a general variable that is still open, or by a reference to one,
||| is CannotInferType at that variable's report span, the binding whose type needs an
||| annotation, as rustc reports it. This holds whether or not the operator would read
||| through the reference: `r == 1`, `r + 1` with `r: &mut T` and `r && true` are reported
||| there too. Any other operand type passes.
export
checkOperandTypeCanBeInferred : (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkOperandTypeCanBeInferred operandType = do
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences operandType)
  case resolvedOperandType of
    TcVariable rootId => reportIfGeneralVariableIsOpen rootId
    TcReferenceType _ (TcVariable rootId) => reportIfGeneralVariableIsOpen rootId
    _ => pure ()
  where
    reportIfGeneralVariableIsOpen : (rootId : Nat) -> StateT TypeCheckerState (Either CheckFailure) ()
    reportIfGeneralVariableIsOpen rootId = do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable AnyTypeDomain => reportCouldNotInferOperandType rootId
        _ => pure ()

--------------------------------------------------------------------------------
-- Pass B: values held by value
--------------------------------------------------------------------------------

||| A range index yields an unsized slice, which must be used through a reference. A value
||| stored in a local, a tuple, an array or a range, discarded by `;`, produced by a block
||| (so also by an `if` branch) or carried by a `break` out of a `loop` is held by value, so
||| it may not be or hold such a slice. A slice whose element type still holds an open
||| general variable cannot be shown yet, so the value is recorded and checked at
||| writeback, once the element type is final. The diagnostic then does not depend on where
||| a later annotation fixes the element type, and a check recorded earlier, such as a
||| dereference that may yet find a qubit, still runs first.
export
checkValueTypeHoldsNoSliceByValue : (valueSpan : SourceSpan) -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkValueTypeHoldsNoSliceByValue valueSpan valueType = do
  resolvedValueType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences valueType)
  case firstSliceTypeHeldByValue resolvedValueType of
    Just sliceType => do
      checkerState <- get
      -- The conversion fails exactly when the type still holds an open general variable.
      case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables sliceType of
        Just sliceLeafType => liftTypeError (UnsizedValue sliceLeafType valueSpan)
        Nothing => recordDeferredTypeRuleCheck (DeferredUnsizedValueCheck valueSpan valueType)
    Nothing => pure ()
