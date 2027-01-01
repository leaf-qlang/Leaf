module Compiler.Frontend.TypeChecker.InferenceVariables

import Compiler.Helper
import Control.Monad.State
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap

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
-- Of the whole checker state, these operations read and change only the inference state.
--------------------------------------------------------------------------------

export
recordInferenceVariableState : (variableId : Nat) -> InferenceVariableState -> StateT TypeCheckerState (Either CheckFailure) ()
recordInferenceVariableState variableId variableState =
  modify $ \currentState => { inferenceState.inferenceVariables := insert variableId variableState currentState.inferenceState.inferenceVariables } currentState

allocateInferenceVariable : InferenceVariableState -> StateT TypeCheckerState (Either CheckFailure) Nat
allocateInferenceVariable initialVariableState = do
  checkerState <- get
  let variableId = checkerState.inferenceState.nextInferenceVariableId
  put $ { inferenceState.nextInferenceVariableId := S variableId } checkerState
  recordInferenceVariableState variableId initialVariableState
  pure variableId

export
freshTypeVariable : (creatingNodeSpan : SourceSpan) -> TypeVariableDomain -> StateT TypeCheckerState (Either CheckFailure) TcType
freshTypeVariable creatingNodeSpan variableDomain = do
  variableId <- allocateInferenceVariable $
    case variableDomain of
      GeneralTypeDomain => OpenGeneralTypeVariable (MkGeneralTypeVariableInfo {creatingNodeSpan} {defaultsToNever = False} {mayBecomeSlice = False})
      IntegerLiteralDomain => OpenIntegerLiteralVariable
      FloatLiteralDomain => OpenFloatLiteralVariable
  pure (TcVariable variableDomain variableId)

||| What is known about a general type variable that is still open, as every general variable
||| in a resolved type is.
export
infoOfOpenGeneralTypeVariable : (variableId : Nat) -> StateT TypeCheckerState (Either CheckFailure) GeneralTypeVariableInfo
infoOfOpenGeneralTypeVariable variableId = do
  checkerState <- get
  case lookup variableId checkerState.inferenceState.inferenceVariables of
    Just (OpenGeneralTypeVariable variableInfo) => pure variableInfo
    _ => unreachable __FILE__ {function = "infoOfOpenGeneralTypeVariable"} {reason = "type variable " ++ show variableId ++ " is not an open general variable"}

||| Records that a general variable was given to a value of type `!`, so that it defaults
||| to `!` when nothing else fixes it.
export
recordVariableDefaultsToNever : (variableId : Nat) -> StateT TypeCheckerState (Either CheckFailure) ()
recordVariableDefaultsToNever variableId = do
  variableInfo <- infoOfOpenGeneralTypeVariable variableId
  recordInferenceVariableState variableId (OpenGeneralTypeVariable ({ defaultsToNever := True } variableInfo))

export
freshQuantumUsageVariable : StateT TypeCheckerState (Either CheckFailure) TcQuantumUsage
freshQuantumUsageVariable = do
  variableId <- allocateInferenceVariable OpenQuantumUsage
  pure (UnknownQuantumUsage variableId)

-- Resolving follows fixed variables, and following one takes one unit of fuel. No variable's
-- fixed type contains the variable itself, so as many units as there are variables always
-- suffice. Merging can build a long chain of variables, each fixed to the next, such as the
-- one that `x2 = x1; x1 = x0;` leaves. So that later resolutions do not walk the chain
-- again, a variable found fixed to another one is fixed directly to what that one resolves to.

resolveQuantumUsageWithFuel : (fuel : Nat) -> TcQuantumUsage -> StateT TypeCheckerState (Either CheckFailure) TcQuantumUsage
resolveQuantumUsageWithFuel _ (KnownQuantumUsage quantumUsageQualifier) = pure (KnownQuantumUsage quantumUsageQualifier)
resolveQuantumUsageWithFuel fuel (UnknownQuantumUsage variableId) = do
  checkerState <- get
  case lookup variableId checkerState.inferenceState.inferenceVariables of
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

resolveTcTypeWithFuel : (fuel : Nat) -> TcType -> StateT TypeCheckerState (Either CheckFailure) TcType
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
    TcGateType _ _ _ => pure tcType
    TcQuantumQualifiedType quantumUsage qualifiedType =>
      TcQuantumQualifiedType <$> resolveQuantumUsageWithFuel fuel quantumUsage <*> resolveComponent qualifiedType
    TcNeverType => pure tcType
    TcStringLiteralType => pure tcType
    TcVariable _ variableId => do
      checkerState <- get
      case lookup variableId checkerState.inferenceState.inferenceVariables of
        Just (OpenGeneralTypeVariable _) => pure tcType
        Just OpenIntegerLiteralVariable => pure tcType
        Just OpenFloatLiteralVariable => pure tcType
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
    resolveComponent : TcType -> StateT TypeCheckerState (Either CheckFailure) TcType
    resolveComponent componentType = resolveTcTypeWithFuel fuel (assert_smaller tcType componentType)

||| Replaces every fixed variable in the type by its resolved fixed type, so the result
||| holds only open variables.
export
resolveTcTypeThroughFixedVariables : TcType -> StateT TypeCheckerState (Either CheckFailure) TcType
resolveTcTypeThroughFixedVariables tcType = do
  checkerState <- get
  resolveTcTypeWithFuel checkerState.inferenceState.nextInferenceVariableId tcType

||| Resolves every type that is expected, as a whole or of a part, as
||| resolveTcTypeThroughFixedVariables does. An open type that is decided by now is a TypeExpected.
export
resolveTypeExpectationThroughFixedVariables : (expected : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
resolveTypeExpectationThroughFixedVariables expected =
  case expected of
    NoTypeExpected => pure NoTypeExpected
    TypeExpected expectedType => TypeExpected <$> resolveTcTypeThroughFixedVariables expectedType
    OpenTypeExpected expectedType => do
      resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
      pure $ case resolvedExpectedType of
        TcVariable GeneralTypeDomain _ => OpenTypeExpected resolvedExpectedType
        _ => TypeExpected resolvedExpectedType
    ConditionExpected => pure ConditionExpected
    TupleExpected expectedOfComponents =>
      TupleExpected <$> traverse (\expectedOfComponent => resolveTypeExpectationThroughFixedVariables (assert_smaller expectedOfComponents expectedOfComponent)) expectedOfComponents
    ArrayExpected expectedOfElements arrayLength => do
      resolvedExpectedOfElements <- resolveTypeExpectationThroughFixedVariables expectedOfElements
      pure (ArrayExpected resolvedExpectedOfElements arrayLength)
    SliceElementsExpected expectedOfElements => SliceElementsExpected <$> resolveTypeExpectationThroughFixedVariables expectedOfElements

export
resolveQuantumUsageThroughFixedVariables : TcQuantumUsage -> StateT TypeCheckerState (Either CheckFailure) TcQuantumUsage
resolveQuantumUsageThroughFixedVariables quantumUsage = do
  checkerState <- get
  resolveQuantumUsageWithFuel checkerState.inferenceState.nextInferenceVariableId quantumUsage

||| Whether a type is a variable that is fixed to another type.
export
typeIsFixedVariable : TcType -> StateT TypeCheckerState (Either CheckFailure) Bool
typeIsFixedVariable tcType =
  case tcType of
    TcVariable _ variableId => do
      checkerState <- get
      pure $ case lookup variableId checkerState.inferenceState.inferenceVariables of
        Just (FixedTypeVariable _) => True
        _ => False
    _ => pure False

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
    TcGateType _ _ _ => False
    TcQuantumQualifiedType _ qualifiedType => recur qualifiedType
    TcNeverType => False
    TcStringLiteralType => False
    TcVariable _ candidateVariableId => variableId == candidateVariableId
  where
    recur : TcType -> Bool
    recur componentType = typeContainsVariable variableId (assert_smaller tcType componentType)

typeIsVariableOrArrayThatHoldsIt : (variableId : Nat) -> (resolvedType : TcType) -> Bool
typeIsVariableOrArrayThatHoldsIt variableId resolvedType =
  case resolvedType of
    TcVariable _ _ => typeContainsVariable variableId resolvedType
    TcArrayType _ _ => typeContainsVariable variableId resolvedType
    _ => False

||| Whether a resolved type is the variable or holds it by value, that is, not behind a
||| reference.
typeHoldsVariableByValue : (variableId : Nat) -> (resolvedType : TcType) -> Bool
typeHoldsVariableByValue variableId resolvedType =
  case resolvedType of
    TcVariable _ candidateVariableId => variableId == candidateVariableId
    _ => any recur (partsHeldByValue resolvedType)
  where
    recur : TcType -> Bool
    recur componentType = typeHoldsVariableByValue variableId (assert_smaller resolvedType componentType)

||| The occurs check, run before fixing a type variable to a type: fixing it to a
||| type that contains the variable would describe an infinite type, such as a
||| variable inside its own array or function type. No finite type exists to show
||| in a TypeMismatch, so this is CannotInferType at the span. A candidate that is
||| the variable itself is not infinite and passes.
export
checkVariableDoesNotOccurInType : SourceSpan
  -> (variableId : Nat)
  -> (candidateType : TcType)
  -> StateT TypeCheckerState (Either CheckFailure) ()
checkVariableDoesNotOccurInType sourceSpan variableId candidateType = do
  resolvedCandidateType <- resolveTcTypeThroughFixedVariables candidateType
  case resolvedCandidateType of
    TcVariable _ _ => pure ()
    _ =>
      when (typeContainsVariable variableId resolvedCandidateType) $
        liftTypeError (CannotInferType sourceSpan)

||| As in Rust, `!` coerces to any type, so a value of type `!` leaves its type open where
||| no type is expected of it: in a local, a tuple, an array, a range, or as the value of a
||| block, an `if` or a `loop`. So does an operand of a comparison, where a right one takes
||| the type that the left one compares with, and the first argument of a math function. Other
||| code may then decide the type, which is `!` when none does: after `let a = return;`,
||| `let b: i32 = a;` makes `a` an `i32`. Any other type is returned as it is. A borrow does
||| not coerce its operand, so `&return` is a `&!`.
export
openTypeIfNever : (valueSpan : SourceSpan) -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
openTypeIfNever valueSpan valueType = do
  resolvedValueType <- resolveTcTypeThroughFixedVariables valueType
  case resolvedValueType of
    TcNeverType => do
      variableId <- allocateInferenceVariable $
        OpenGeneralTypeVariable (MkGeneralTypeVariableInfo {creatingNodeSpan = valueSpan} {defaultsToNever = True} {mayBecomeSlice = False})
      pure (TcVariable GeneralTypeDomain variableId)
    _ => pure valueType

||| An open type that may turn out to be a slice: what an indexing yields while the type of its
||| index is open, which is a slice when the index turns out to be a range, what a reference
||| refers to, or the type that an expression or the first `break` value of a `loop` decides. A
||| slice held by value is then reported where that value is checked, not at the open type.
export
freshTypeVariableThatMayBecomeSlice : (creatingNodeSpan : SourceSpan) -> StateT TypeCheckerState (Either CheckFailure) TcType
freshTypeVariableThatMayBecomeSlice creatingNodeSpan = do
  variableId <- allocateInferenceVariable $
    OpenGeneralTypeVariable (MkGeneralTypeVariableInfo {creatingNodeSpan} {defaultsToNever = False} {mayBecomeSlice = True})
  pure (TcVariable GeneralTypeDomain variableId)

spanOfFirstLetWhoseType : (hasProperty : (resolvedType : TcType) -> Bool) -> List (SourceSpan, TcType) -> StateT TypeCheckerState (Either CheckFailure) (Maybe SourceSpan)
spanOfFirstLetWhoseType _ [] = pure Nothing
spanOfFirstLetWhoseType hasProperty ((patternSpan, bindingType) :: laterLetBindingTypes) = do
  resolvedBindingType <- resolveTcTypeThroughFixedVariables bindingType
  if hasProperty resolvedBindingType
    then pure (Just patternSpan)
    else spanOfFirstLetWhoseType hasProperty laterLetBindingTypes

||| Where CannotInferType is reported for a general variable that is still open: at the
||| pattern of the first `let` whose type is the variable itself or an array that holds it, as
||| those of `let x;` and `let a = [];` are; when there is none, at the first `let` whose type
||| holds the variable in any way; and otherwise at the node that created the variable. The
||| types are the ones known when the error is reported, so `let x; x = [];` is reported at
||| `x`. As in Rust, a reference or a tuple does not hide the simpler type of a later `let`:
||| `let p; let x; p = &x;` and `let y = ([], 1); let x; x = y.0;` are reported at `x`.
export
reportSpanOfOpenGeneralVariable : (variableId : Nat) -> StateT TypeCheckerState (Either CheckFailure) SourceSpan
reportSpanOfOpenGeneralVariable variableId = do
  variableInfo <- infoOfOpenGeneralTypeVariable variableId
  checkerState <- get
  -- The list was built by prepending, so reversing it gives the `let`s in the order they were checked.
  let letBindingTypesInOrder = reverse checkerState.inferenceState.letBindingTypes
  firstLetOfVariableOrArray <- spanOfFirstLetWhoseType (typeIsVariableOrArrayThatHoldsIt variableId) letBindingTypesInOrder
  firstLetThatHoldsVariable <- spanOfFirstLetWhoseType (typeContainsVariable variableId) letBindingTypesInOrder
  pure (fromMaybe variableInfo.creatingNodeSpan (firstLetOfVariableOrArray <|> firstLetThatHoldsVariable))

||| Where UnsizedValue is reported for an open general variable that would become a slice: at
||| the pattern of the first `let` whose type holds the variable by value, the local that would
||| hold the slice. A `let` that only refers to the slice is valid: `let p; let x; p = &x; let
||| s: &[i32] = p;` is reported at `x`, not at `p`. When no `let` holds the variable by value,
||| it is reported where CannotInferType would be.
export
reportSpanOfUnsizedGeneralVariable : (variableId : Nat) -> StateT TypeCheckerState (Either CheckFailure) SourceSpan
reportSpanOfUnsizedGeneralVariable variableId = do
  checkerState <- get
  firstLetThatHoldsVariableByValue <- spanOfFirstLetWhoseType (typeHoldsVariableByValue variableId) (reverse checkerState.inferenceState.letBindingTypes)
  case firstLetThatHoldsVariableByValue of
    Just patternSpan => pure patternSpan
    Nothing => reportSpanOfOpenGeneralVariable variableId

||| Fixes every open variable that has a default: an integer literal variable to i32,
||| a float literal variable to f64, a quantum usage variable to linear, and a general
||| variable that was given to a value of type `!` to `!`. Any other general variable has no
||| default and stays open; the result is the lowest-numbered variable still open, the first
||| created of them, which writeback reports as CannotInferType, or Nothing when none is
||| left.
export
defaultOpenVariables : StateT TypeCheckerState (Either CheckFailure) (Maybe Nat)
defaultOpenVariables = do
  checkerState <- get
  let variableEntries = Data.SortedMap.toList checkerState.inferenceState.inferenceVariables
  traverse_ defaultVariable variableEntries
  pure (head' (mapMaybe openGeneralVariableWithoutDefault variableEntries))
  where
    defaultVariable : (Nat, InferenceVariableState) -> StateT TypeCheckerState (Either CheckFailure) ()
    defaultVariable (variableId, variableState) =
      case variableState of
        OpenIntegerLiteralVariable => recordInferenceVariableState variableId (FixedTypeVariable (TcPrimitiveType TypPrimI32))
        OpenFloatLiteralVariable => recordInferenceVariableState variableId (FixedTypeVariable (TcPrimitiveType TypPrimF64))
        OpenGeneralTypeVariable variableInfo =>
          when variableInfo.defaultsToNever $
            recordInferenceVariableState variableId (FixedTypeVariable TcNeverType)
        OpenQuantumUsage => recordInferenceVariableState variableId (FixedQuantumUsage (KnownQuantumUsage QuantumUsageLinear))
        _ => pure ()

    openGeneralVariableWithoutDefault : (Nat, InferenceVariableState) -> Maybe Nat
    openGeneralVariableWithoutDefault (variableId, variableState) =
      case variableState of
        OpenGeneralTypeVariable variableInfo => if variableInfo.defaultsToNever then Nothing else Just variableId
        _ => Nothing

||| The type as an error shows it. A part that is still open but has a default is given its
||| default: `(return, 1)` is `(!, i32)`. A part without one stays open, and is shown as `_`:
||| `[]` is `[_; 0]`. Only a copy of the state gets the defaults, so showing a type decides
||| nothing.
export
typeToShowInError : TcType -> StateT TypeCheckerState (Either CheckFailure) TcType
typeToShowInError tcType = do
  checkerState <- get
  lift $ evalStateT checkerState $ do
    ignore defaultOpenVariables
    resolveTcTypeThroughFixedVariables tcType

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
    TcGateType angleCount qbitCount gateEffect => LeafGateType angleCount qbitCount gateEffect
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
tcTypeToLeafType : TcType -> StateT TypeCheckerState (Either CheckFailure) LeafType
tcTypeToLeafType tcType = resolvedTcTypeToLeafType <$> resolveTcTypeThroughFixedVariables tcType
