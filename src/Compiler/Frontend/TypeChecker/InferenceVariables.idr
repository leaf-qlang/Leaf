module Compiler.Frontend.TypeChecker.InferenceVariables

import Compiler.Helper
import Control.Monad.State
import Data.List
import Data.List1
import Data.SortedMap
import Data.SortedSet

import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Token

%default total

--------------------------------------------------------------------------------
-- Inference variables
--------------------------------------------------------------------------------
-- Tracks unknown types and quantum usage qualifiers during type checking.
-- Creates inference variables, merges them (records that they represent the same
-- unknown), resolves them, checks for infinite types, applies defaults, and
-- converts resolved types to LeafType.
--------------------------------------------------------------------------------

export
liftInferenceOperationIntoTypeChecker : StateT InferenceState (Either TypeError) a -> StateT TypeCheckerState (Either CheckFailure) a
liftInferenceOperationIntoTypeChecker inferenceOperation = do
  checkerState <- get
  case runStateT checkerState.inferenceState inferenceOperation of
    Left typeError => liftTypeError typeError
    Right (updatedInferenceState, operationResult) => do
      put $ { inferenceState := updatedInferenceState } checkerState
      pure operationResult

export
recordInferenceVariableState : (variableId : Nat) -> InferenceVariableState -> StateT InferenceState (Either TypeError) ()
recordInferenceVariableState variableId variableState =
  modify $ \currentState => { inferenceVariables := insert variableId variableState currentState.inferenceVariables } currentState

allocateInferenceVariable : InferenceVariableState -> StateT InferenceState (Either TypeError) Nat
allocateInferenceVariable initialVariableState = do
  inferenceState <- get
  let variableId = inferenceState.nextInferenceVariableId
  put $ { nextInferenceVariableId := S variableId } inferenceState
  recordInferenceVariableState variableId initialVariableState
  pure variableId

export
freshTypeVariable : (creatingNodeSpan : SourceSpan) -> TypeVariableDomain -> StateT InferenceState (Either TypeError) TcType
freshTypeVariable creatingNodeSpan variableDomain = do
  variableId <- allocateInferenceVariable (OpenTypeVariable variableDomain)
  case variableDomain of
    AnyTypeDomain => modify $
      \currentState => { anyTypeDomainVariableSpans := insert variableId creatingNodeSpan currentState.anyTypeDomainVariableSpans } currentState
    IntegerLiteralDomain => pure ()
    FloatLiteralDomain => pure ()
  pure (TcVariable variableId)

export
freshQuantumUsageVariable : StateT InferenceState (Either TypeError) TcQuantumUsage
freshQuantumUsageVariable = do
  variableId <- allocateInferenceVariable OpenQuantumUsage
  pure (UnknownQuantumUsage variableId)

followParentIdsToRoot : (fuel : Nat)
  -> (variableId : Nat)
  -> SortedMap Nat InferenceVariableState
  -> (visitedVariableIds : List Nat)
  -> (Nat, InferenceVariableState, List Nat)
followParentIdsToRoot fuel variableId inferenceVariables visitedVariableIds =
  case lookup variableId inferenceVariables of
    Nothing =>
      unreachable __FILE__
        {function = "followParentIdsToRoot"}
        {reason = "inference variable " ++ show variableId ++ " does not exist"}
    Just (ParentReference parentVariableId) =>
      case fuel of
        Z =>
          unreachable __FILE__
            {function = "followParentIdsToRoot"}
            {reason = "the parent references from inference variable " ++
                      show variableId ++ " form a cycle"}
        S remainingFuel =>
          followParentIdsToRoot remainingFuel parentVariableId inferenceVariables (variableId :: visitedVariableIds)
    Just rootInferenceVariableState => (variableId, rootInferenceVariableState, visitedVariableIds)

export
findInferenceVariableRootAndShortenPath : (variableId : Nat) -> StateT InferenceState (Either TypeError) (Nat, InferenceVariableState)
findInferenceVariableRootAndShortenPath variableId = do
  inferenceState <- get
  let (rootId, rootState, visitedVariableIds) = followParentIdsToRoot inferenceState.nextInferenceVariableId variableId inferenceState.inferenceVariables []
  traverse_ (\visitedVariableId => recordInferenceVariableState visitedVariableId (ParentReference rootId)) visitedVariableIds
  pure (rootId, rootState)

||| Merges the groups of two distinct open roots. Variables are numbered in creation order
||| and the lower-numbered root survives, so a group's root is its first created variable
||| whatever the order of the merges. A CannotInferType is reported at the root's report
||| span, so it does not depend on that order either.
mergeOpenRootsKeepingFirstCreated : (firstRootId : Nat)
  -> (secondRootId : Nat)
  -> (mergedRootState : InferenceVariableState)
  -> StateT InferenceState (Either TypeError) ()
mergeOpenRootsKeepingFirstCreated firstRootId secondRootId mergedRootState =
  if firstRootId < secondRootId
    then do
      recordInferenceVariableState secondRootId (ParentReference firstRootId)
      recordInferenceVariableState firstRootId mergedRootState
    else do
      recordInferenceVariableState firstRootId (ParentReference secondRootId)
      recordInferenceVariableState secondRootId mergedRootState

export
mergeTypeVariables : SourceSpan -> (expectedVariableId : Nat) -> (actualVariableId : Nat) -> StateT InferenceState (Either TypeError) ()
mergeTypeVariables sourceSpan expectedVariableId actualVariableId = do
  (expectedRootId, expectedRootState) <- findInferenceVariableRootAndShortenPath expectedVariableId
  (actualRootId, actualRootState) <- findInferenceVariableRootAndShortenPath actualVariableId
  if expectedRootId == actualRootId
    then pure ()
    else
      case (expectedRootState, actualRootState) of
        (OpenTypeVariable expectedDomain, OpenTypeVariable actualDomain) =>
          case (expectedDomain, actualDomain) of
            (IntegerLiteralDomain, FloatLiteralDomain) =>
              lift (Left (TypeMismatch
                (LeafPrimitiveType TypPrimI32)
                (LeafPrimitiveType TypPrimF64)
                sourceSpan))
            (FloatLiteralDomain, IntegerLiteralDomain) =>
              lift (Left (TypeMismatch
                (LeafPrimitiveType TypPrimF64)
                (LeafPrimitiveType TypPrimI32)
                sourceSpan))
            (AnyTypeDomain, _) => mergeOpenRootsKeepingFirstCreated expectedRootId actualRootId (OpenTypeVariable actualDomain)
            -- the actual domain is AnyTypeDomain or equals the expected one
            _ => mergeOpenRootsKeepingFirstCreated expectedRootId actualRootId (OpenTypeVariable expectedDomain)
        _ =>
          unreachable __FILE__
            {function = "mergeTypeVariables"}
            {reason = "only two open type variables can be merged, not " ++
                      show expectedVariableId ++ " and " ++ show actualVariableId}

export
mergeQuantumUsageVariables : (firstVariableId : Nat) -> (secondVariableId : Nat) -> StateT InferenceState (Either TypeError) ()
mergeQuantumUsageVariables firstVariableId secondVariableId = do
  (firstRootId, firstRootState) <- findInferenceVariableRootAndShortenPath firstVariableId
  (secondRootId, secondRootState) <- findInferenceVariableRootAndShortenPath secondVariableId
  if firstRootId == secondRootId
    then pure ()
    else
      case (firstRootState, secondRootState) of
        (OpenQuantumUsage, OpenQuantumUsage) =>
          mergeOpenRootsKeepingFirstCreated firstRootId secondRootId OpenQuantumUsage
        _ =>
          unreachable __FILE__
            {function = "mergeQuantumUsageVariables"}
            {reason = "only two open quantum usage variables can be merged, not " ++
                      show firstVariableId ++ " and " ++ show secondVariableId}

export
resolveQuantumUsageThroughParentReferences : TcQuantumUsage -> StateT InferenceState (Either TypeError) TcQuantumUsage
resolveQuantumUsageThroughParentReferences (KnownQuantumUsage quantumUsageQualifier) =
  pure (KnownQuantumUsage quantumUsageQualifier)
resolveQuantumUsageThroughParentReferences (UnknownQuantumUsage variableId) = do
  (rootId, rootState) <- findInferenceVariableRootAndShortenPath variableId
  case rootState of
    OpenQuantumUsage => pure (UnknownQuantumUsage rootId)
    FixedQuantumUsage quantumUsageQualifier => pure (KnownQuantumUsage quantumUsageQualifier)
    OpenTypeVariable _ =>
      unreachable __FILE__
        {function = "resolveQuantumUsageThroughParentReferences"}
        {reason = "type variable " ++ show rootId ++ " is used as a quantum usage"}
    FixedTypeVariable _ =>
      unreachable __FILE__
        {function = "resolveQuantumUsageThroughParentReferences"}
        {reason = "type variable " ++ show rootId ++ " is used as a quantum usage"}
    ParentReference _ =>
      unreachable __FILE__
        {function = "resolveQuantumUsageThroughParentReferences"}
        {reason = "the root lookup returned a parent reference for variable " ++ show rootId}

resolveTcTypeWithFuel : (fuel : Nat) -> TcType -> StateT InferenceState (Either TypeError) TcType
resolveTcTypeWithFuel fuel tcType =
  case tcType of
    TcPrimitiveType _ => pure tcType
    TcNamedType _ => pure tcType
    TcUnitType => pure tcType
    TcTupleType elementTypes => TcTupleType <$> traverse resolveComponent elementTypes
    TcArrayType elementType arrayLength => (\resolvedElementType => TcArrayType resolvedElementType arrayLength) <$> resolveComponent elementType
    TcSliceType elementType => TcSliceType <$> resolveComponent elementType
    TcRangeType rangeShape elementType => TcRangeType rangeShape <$> resolveComponent elementType
    TcReferenceType borrowKind referencedType => TcReferenceType borrowKind <$> resolveComponent referencedType
    TcFunctionType functionEffect supportKinds parameterTypes resultType =>
      TcFunctionType functionEffect supportKinds <$> traverse resolveComponent parameterTypes <*> resolveComponent resultType
    TcQuantumQualifiedType quantumUsage qualifiedType =>
      TcQuantumQualifiedType <$> resolveQuantumUsageThroughParentReferences quantumUsage
                             <*> resolveComponent qualifiedType
    TcNeverType => pure tcType
    TcStringLiteralType => pure tcType
    TcVariable variableId => do
      (rootId, rootState) <- findInferenceVariableRootAndShortenPath variableId
      case rootState of
        OpenTypeVariable _ => pure (TcVariable rootId)
        FixedTypeVariable fixedType =>
          case fuel of
            Z =>
              unreachable __FILE__
                {function = "resolveTcTypeWithFuel"}
                {reason = "the fixed type of inference variable " ++ show rootId ++ " contains itself"}
            S remainingFuel => resolveTcTypeWithFuel remainingFuel fixedType
        OpenQuantumUsage =>
          unreachable __FILE__
            {function = "resolveTcTypeWithFuel"}
            {reason = "quantum usage variable " ++ show rootId ++ " is used as a type"}
        FixedQuantumUsage _ =>
          unreachable __FILE__
            {function = "resolveTcTypeWithFuel"}
            {reason = "quantum usage variable " ++ show rootId ++ " is used as a type"}
        ParentReference _ =>
          unreachable __FILE__
            {function = "resolveTcTypeWithFuel"}
            {reason = "the root lookup returned a parent reference for variable " ++ show rootId}
  where
    resolveComponent : TcType -> StateT InferenceState (Either TypeError) TcType
    resolveComponent componentType = resolveTcTypeWithFuel fuel (assert_smaller tcType componentType)

||| Replaces every fixed variable in the type by its resolved fixed type, and
||| every open variable by its root, so the result holds only open roots.
export
resolveTcTypeThroughParentReferences : TcType -> StateT InferenceState (Either TypeError) TcType
resolveTcTypeThroughParentReferences tcType = do
  inferenceState <- get
  resolveTcTypeWithFuel inferenceState.nextInferenceVariableId tcType

typeContainsVariable : (variableId : Nat) -> TcType -> Bool
typeContainsVariable variableId tcType =
  case tcType of
    TcPrimitiveType _ => False
    TcNamedType _ => False
    TcUnitType => False
    TcTupleType elementTypes => any recur (forget elementTypes)
    TcArrayType elementType _ => recur elementType
    TcSliceType elementType => recur elementType
    TcRangeType _ elementType => recur elementType
    TcReferenceType _ referencedType => recur referencedType
    TcFunctionType _ _ parameterTypes resultType => any recur parameterTypes || recur resultType
    TcQuantumQualifiedType _ qualifiedType => recur qualifiedType
    TcNeverType => False
    TcStringLiteralType => False
    TcVariable candidateVariableId => variableId == candidateVariableId
  where
    recur : TcType -> Bool
    recur componentType = typeContainsVariable variableId (assert_smaller tcType componentType)

||| The occurs check, run before fixing a type variable to a type: fixing it to a
||| type that contains the variable would describe an infinite type, such as a
||| variable inside its own array or function type. No finite type exists to show
||| in a TypeMismatch, so this is CannotInferType at the span. A candidate that is
||| the variable itself is not infinite and passes.
export
checkVariableDoesNotOccurInType : SourceSpan
  -> (variableId : Nat)
  -> (candidateType : TcType)
  -> StateT InferenceState (Either TypeError) ()
checkVariableDoesNotOccurInType sourceSpan variableId candidateType = do
  (rootId, _) <- findInferenceVariableRootAndShortenPath variableId
  resolvedCandidateType <- resolveTcTypeThroughParentReferences candidateType
  case resolvedCandidateType of
    TcVariable _ => pure ()
    _ =>
      when (typeContainsVariable rootId resolvedCandidateType) $
        lift (Left (CannotInferType sourceSpan))

variableIdsInType : TcType -> List Nat
variableIdsInType tcType =
  case tcType of
    TcPrimitiveType _ => []
    TcNamedType _ => []
    TcUnitType => []
    TcTupleType elementTypes => concatMap recur (forget elementTypes)
    TcArrayType elementType _ => recur elementType
    TcSliceType elementType => recur elementType
    TcRangeType _ elementType => recur elementType
    TcReferenceType _ referencedType => recur referencedType
    TcFunctionType _ _ parameterTypes resultType => concatMap recur parameterTypes ++ recur resultType
    TcQuantumQualifiedType _ qualifiedType => recur qualifiedType
    TcNeverType => []
    TcStringLiteralType => []
    TcVariable variableId => [variableId]
  where
    recur : TcType -> List Nat
    recur componentType = variableIdsInType (assert_smaller tcType componentType)

||| After a let pattern's type is recorded, every AnyTypeDomain variable still open in
||| it is reported at the pattern if it stays open, as Rust reports `let a = [];` at
||| `a`. Only the first let moves a variable's report span: a later let leaves it.
export
moveOpenAnyTypeDomainVariableSpansToLetPattern : (patternSpan : SourceSpan) -> (patternType : TcType) -> StateT InferenceState (Either TypeError) ()
moveOpenAnyTypeDomainVariableSpansToLetPattern patternSpan patternType = do
  resolvedPatternType <- resolveTcTypeThroughParentReferences patternType
  traverse_ moveReportSpanToLetPattern (variableIdsInType resolvedPatternType)
  where
    moveReportSpanToLetPattern : Nat -> StateT InferenceState (Either TypeError) ()
    moveReportSpanToLetPattern rootId = do
      inferenceState <- get
      case lookup rootId inferenceState.inferenceVariables of
        Just (OpenTypeVariable AnyTypeDomain) =>
          unless (contains rootId inferenceState.variablesWithLetReportSpan) $
            put $ { anyTypeDomainVariableSpans := insert rootId patternSpan inferenceState.anyTypeDomainVariableSpans
                  , variablesWithLetReportSpan := insert rootId inferenceState.variablesWithLetReportSpan
                  } inferenceState
        _ => pure ()

||| Fixes every open root that has a default: an integer literal variable to i32,
||| a float literal variable to f64 and a quantum usage variable to linear. A general
||| variable has no default and stays open; the result is the lowest-numbered root still
||| open, the first created of all open variables, which writeback reports as
||| CannotInferType, or Nothing when none is left.
export
defaultOpenVariables : StateT InferenceState (Either TypeError) (Maybe Nat)
defaultOpenVariables = do
  inferenceState <- get
  let variableEntries = Data.SortedMap.toList inferenceState.inferenceVariables
  traverse_ defaultVariable variableEntries
  pure (head' (mapMaybe openGeneralVariableId variableEntries))
  where
    defaultVariable : (Nat, InferenceVariableState) -> StateT InferenceState (Either TypeError) ()
    defaultVariable (variableId, variableState) =
      case variableState of
        OpenTypeVariable IntegerLiteralDomain => recordInferenceVariableState variableId (FixedTypeVariable (TcPrimitiveType TypPrimI32))
        OpenTypeVariable FloatLiteralDomain => recordInferenceVariableState variableId (FixedTypeVariable (TcPrimitiveType TypPrimF64))
        OpenQuantumUsage => recordInferenceVariableState variableId (FixedQuantumUsage QuantumUsageLinear)
        _ => pure ()

    openGeneralVariableId : (Nat, InferenceVariableState) -> Maybe Nat
    openGeneralVariableId (variableId, variableState) =
      case variableState of
        OpenTypeVariable AnyTypeDomain => Just variableId
        _ => Nothing

resolvedTcTypeToLeafType : TcType -> LeafType
resolvedTcTypeToLeafType tcType =
  case tcType of
    TcPrimitiveType primitiveName => LeafPrimitiveType primitiveName
    TcNamedType symbolId => LeafNamedType symbolId
    TcUnitType => LeafUnitType
    TcTupleType elementTypes => LeafTupleType (map recur elementTypes)
    TcArrayType elementType arrayLength => LeafArrayType (recur elementType) arrayLength
    TcSliceType elementType => LeafSliceType (recur elementType)
    TcRangeType rangeShape elementType => LeafRangeType rangeShape (recur elementType)
    -- A borrow drops the qualifiers of its referent's known type, but a part of that type
    -- still unknown at the borrow may become a qualified qbit later, as the element type
    -- of `e` in `let e = []; let r = &e; let b: [qbit; 0] = e;`. Dropping them here too
    -- keeps every reference in the tables free of qualifiers.
    TcReferenceType borrowKind referencedType => quantumUsageFreeReference borrowKind (recur referencedType)
    TcFunctionType functionEffect supportKinds parameterTypes resultType =>
      LeafFunctionType functionEffect supportKinds (map recur parameterTypes) (recur resultType)
    TcQuantumQualifiedType (KnownQuantumUsage quantumUsageQualifier) qualifiedType =>
      LeafQuantumQualifiedType quantumUsageQualifier (recur qualifiedType)
    TcQuantumQualifiedType (UnknownQuantumUsage variableId) _ =>
      unreachable __FILE__
        {function = "resolvedTcTypeToLeafType"}
        {reason = "quantum usage variable " ++ show variableId ++
                  " is still open; writeback defaults every variable before converting"}
    TcNeverType => LeafNeverType
    TcStringLiteralType => LeafStringLiteralType
    TcVariable variableId =>
      unreachable __FILE__
        {function = "resolvedTcTypeToLeafType"}
        {reason = "type variable " ++ show variableId ++
                  " is still open; writeback defaults every variable before converting"}
  where
    recur : TcType -> LeafType
    recur componentType = resolvedTcTypeToLeafType (assert_smaller tcType componentType)

||| Converts a type to a LeafType after writeback has defaulted every variable.
||| A variable still open at this point is an internal error.
export
tcTypeToLeafType : TcType -> StateT InferenceState (Either TypeError) LeafType
tcTypeToLeafType tcType = resolvedTcTypeToLeafType <$> resolveTcTypeThroughParentReferences tcType

export
leafTypeToTcType : LeafType -> TcType
leafTypeToTcType leafType =
  case leafType of
    LeafPrimitiveType primitiveName => TcPrimitiveType primitiveName
    LeafNamedType symbolId => TcNamedType symbolId
    LeafUnitType => TcUnitType
    LeafTupleType elementTypes => TcTupleType (map recur elementTypes)
    LeafArrayType elementType arrayLength => TcArrayType (recur elementType) arrayLength
    LeafSliceType elementType => TcSliceType (recur elementType)
    LeafRangeType rangeShape elementType => TcRangeType rangeShape (recur elementType)
    LeafReferenceType borrowKind referencedType => TcReferenceType borrowKind (recur referencedType)
    LeafFunctionType functionEffect supportKinds parameterTypes resultType =>
      TcFunctionType functionEffect supportKinds (map recur parameterTypes) (recur resultType)
    LeafQuantumQualifiedType quantumUsageQualifier qualifiedType =>
      TcQuantumQualifiedType (KnownQuantumUsage quantumUsageQualifier) (recur qualifiedType)
    LeafStringLiteralType => TcStringLiteralType
    LeafNeverType => TcNeverType
  where
    recur : LeafType -> TcType
    recur componentType = leafTypeToTcType (assert_smaller leafType componentType)
