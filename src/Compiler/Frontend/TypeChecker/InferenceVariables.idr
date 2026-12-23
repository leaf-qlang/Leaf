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
-- Creates inference variables, resolves them, checks for infinite types, applies
-- defaults, and converts resolved types to LeafType. Unification fixes and merges them.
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
  pure (TcVariable variableDomain variableId)

export
freshQuantumUsageVariable : StateT InferenceState (Either TypeError) TcQuantumUsage
freshQuantumUsageVariable = do
  variableId <- allocateInferenceVariable OpenQuantumUsage
  pure (UnknownQuantumUsage variableId)

-- Resolving follows fixed variables, and following one takes one unit of fuel. No variable's
-- fixed type contains the variable itself, so as many units as there are variables always
-- suffice. Merging can build a long chain of variables, each fixed to the next, such as the
-- one that `x2 = x1; x1 = x0;` leaves. So that later resolutions do not walk the chain
-- again, a variable found fixed to another one is fixed directly to what that one resolves to.

resolveQuantumUsageWithFuel : (fuel : Nat) -> TcQuantumUsage -> StateT InferenceState (Either TypeError) TcQuantumUsage
resolveQuantumUsageWithFuel _ (KnownQuantumUsage quantumUsageQualifier) = pure (KnownQuantumUsage quantumUsageQualifier)
resolveQuantumUsageWithFuel fuel (UnknownQuantumUsage variableId) = do
  inferenceState <- get
  case lookup variableId inferenceState.inferenceVariables of
    Just OpenQuantumUsage => pure (UnknownQuantumUsage variableId)
    Just (FixedQuantumUsage (KnownQuantumUsage quantumUsageQualifier)) => pure (KnownQuantumUsage quantumUsageQualifier)
    Just (FixedQuantumUsage (UnknownQuantumUsage otherVariableId)) =>
      case fuel of
        Z => unreachable __FILE__ {function = "resolveQuantumUsageWithFuel"} {reason = "quantum usage variable " ++ show variableId ++ " is fixed to itself"}
        S remainingFuel => do
          resolvedQuantumUsage <- resolveQuantumUsageWithFuel remainingFuel (UnknownQuantumUsage otherVariableId)
          recordInferenceVariableState variableId (FixedQuantumUsage resolvedQuantumUsage)
          pure resolvedQuantumUsage
    _ => unreachable __FILE__ {function = "resolveQuantumUsageWithFuel"} {reason = "quantum usage variable " ++ show variableId ++ " does not exist"}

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
      TcQuantumQualifiedType <$> resolveQuantumUsageWithFuel fuel quantumUsage <*> resolveComponent qualifiedType
    TcNeverType => pure tcType
    TcStringLiteralType => pure tcType
    TcVariable _ variableId => do
      inferenceState <- get
      case lookup variableId inferenceState.inferenceVariables of
        Just (OpenTypeVariable _) => pure tcType
        Just (FixedTypeVariable fixedType) =>
          case fuel of
            Z => unreachable __FILE__ {function = "resolveTcTypeWithFuel"} {reason = "the fixed type of type variable " ++ show variableId ++ " contains itself"}
            S remainingFuel => do
              resolvedFixedType <- resolveTcTypeWithFuel remainingFuel fixedType
              case fixedType of
                TcVariable _ _ => recordInferenceVariableState variableId (FixedTypeVariable resolvedFixedType)
                _ => pure ()
              pure resolvedFixedType
        _ => unreachable __FILE__ {function = "resolveTcTypeWithFuel"} {reason = "type variable " ++ show variableId ++ " does not exist"}
  where
    resolveComponent : TcType -> StateT InferenceState (Either TypeError) TcType
    resolveComponent componentType = resolveTcTypeWithFuel fuel (assert_smaller tcType componentType)

||| Replaces every fixed variable in the type by its resolved fixed type, so the result
||| holds only open variables.
export
resolveTcTypeThroughFixedVariables : TcType -> StateT InferenceState (Either TypeError) TcType
resolveTcTypeThroughFixedVariables tcType = do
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
    TcVariable _ candidateVariableId => variableId == candidateVariableId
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
  resolvedCandidateType <- resolveTcTypeThroughFixedVariables candidateType
  case resolvedCandidateType of
    TcVariable _ _ => pure ()
    _ =>
      when (typeContainsVariable variableId resolvedCandidateType) $
        lift (Left (CannotInferType sourceSpan))

openGeneralVariableIdsInType : (resolvedType : TcType) -> List Nat
openGeneralVariableIdsInType resolvedType =
  case resolvedType of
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
    TcVariable AnyTypeDomain variableId => [variableId]
    TcVariable IntegerLiteralDomain _ => []
    TcVariable FloatLiteralDomain _ => []
  where
    recur : TcType -> List Nat
    recur componentType = openGeneralVariableIdsInType (assert_smaller resolvedType componentType)

||| After a let pattern's type is recorded, every AnyTypeDomain variable still open in
||| it is reported at the pattern if it stays open, as Rust reports `let a = [];` at
||| `a`. Only the first let moves a variable's report span: a later let leaves it.
export
moveOpenAnyTypeDomainVariableSpansToLetPattern : (patternSpan : SourceSpan) -> (patternType : TcType) -> StateT InferenceState (Either TypeError) ()
moveOpenAnyTypeDomainVariableSpansToLetPattern patternSpan patternType = do
  resolvedPatternType <- resolveTcTypeThroughFixedVariables patternType
  traverse_ moveReportSpanToLetPattern (openGeneralVariableIdsInType resolvedPatternType)
  where
    moveReportSpanToLetPattern : Nat -> StateT InferenceState (Either TypeError) ()
    moveReportSpanToLetPattern variableId = do
      inferenceState <- get
      unless (contains variableId inferenceState.variablesWithLetReportSpan) $
        put $ { anyTypeDomainVariableSpans := insert variableId patternSpan inferenceState.anyTypeDomainVariableSpans
              , variablesWithLetReportSpan := insert variableId inferenceState.variablesWithLetReportSpan
              } inferenceState

||| Fixes every open variable that has a default: an integer literal variable to i32,
||| a float literal variable to f64 and a quantum usage variable to linear. A general
||| variable has no default and stays open; the result is the lowest-numbered variable
||| still open, the first created of them, which writeback reports as CannotInferType,
||| or Nothing when none is left.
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
        OpenQuantumUsage => recordInferenceVariableState variableId (FixedQuantumUsage (KnownQuantumUsage QuantumUsageLinear))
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
    TcVariable _ variableId =>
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
tcTypeToLeafType tcType = resolvedTcTypeToLeafType <$> resolveTcTypeThroughFixedVariables tcType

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
