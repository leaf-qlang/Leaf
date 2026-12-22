module Compiler.Frontend.TypeChecker.State

import Compiler.Helper
import Control.Monad.State
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.SortedSet

import Compiler.Frontend.Resolver.Data
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Phases.ConstEval.Values
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.QuantumAnnotations
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token

%default total

--------------------------------------------------------------------------------
-- Type checker state
--------------------------------------------------------------------------------
-- Threaded through the checker in a State monad and dropped when checking
-- ends: later passes read only the TypeTables it builds.
--------------------------------------------------------------------------------

public export
data LoopContext
  = ValueLoop (Maybe TcType)                  -- `loop`: the type its break values combine to so far
  | ValueLoopWithExpectedType TcType Bool     -- `loop` checked against a type: each reachable break value is checked
                                              -- against it; True once a reachable break has been seen
  | UnitLoop                                  -- while / for: break takes no value

public export
data DeferredTypeRuleCheck
  = DeferredUnaryOperatorCheck SourceSpan UnaryOperator TcType                  -- operation span, operator, operand type
  | DeferredBinaryOperatorCheck SourceSpan String BinaryOperator TcType TcType  -- operation span, operator as written (`+` or `+=`), operator, left and right operand types
  | DeferredCastCheck SourceSpan TcType LeafType                                -- cast span, source type, target type
  | DeferredFloatLiteralRangeCheck SourceSpan String TcType                     -- literal span, literal as written, literal type
  | DeferredConditionCheck String SourceSpan NodeId TcType                      -- construct name (if, while), condition span, condition node, condition type
  | DeferredRepeatedElementCheck SourceSpan Nat TcType                          -- element span, repeat count, element type
  | DeferredForRangeCheck SourceSpan TcType TcType                              -- iterable span, range type, range element type
  | DeferredUnsizedValueCheck SourceSpan TcType                                 -- value span, type of a value that holds a slice whose element type is still open
  | DeferredWriteThroughReferencesCheck SourceSpan (List TcType)                -- assignment target span, the reference types the write goes through
  | DeferredMutableBorrowThroughReferencesCheck SourceSpan (List TcType)        -- borrow span, the reference types the mutably borrowed place is reached through

public export
record InferenceState where                                          -- per function or const initializer, emptied by writeback
  constructor MkInferenceState
  nextInferenceVariableId    : Nat                                   -- identifier of the next fresh inference variable
  currentPathDiverges        : Bool                                  -- whether the path reaching the code that pass B is checking right now has already diverged
  enclosingBlockStartedOnDivergedPath : Bool                         -- a block between the innermost loop and the code being checked started on a diverged path,
                                                                     -- so a break there is unreachable, although the block cleared currentPathDiverges
  inferenceVariables         : SortedMap Nat InferenceVariableState  -- inference variables by their Nat identifier: placeholders for something the type checker doesn't know yet.
  expressionTypes            : SortedMap NodeId TcType               -- type of every expression in the body being checked
  patternTypes               : SortedMap NodeId TcType               -- type of each pattern node in the body being checked
  binderTypes                : SortedMap SymbolId TcType             -- locals of the function being checked
  scratchBinders             : List SymbolId                         -- list of the local bindings in the current body that were declared with let scratch
  uncomputeModeBinders       : List SymbolId                         -- list of the variables in the current function that were declared with :=
  integerLiterals            : List (SourceSpan, NodeId, Integer)    -- list of the integer literals in the current body whose range can't be checked yet
  deferredTypeRuleChecks     : List DeferredTypeRuleCheck            -- info for type rules (operators, casts, conditions, repeat expressions, unsized values,
                                                                     -- writes and mutable borrows through references) whose operand types were not yet
                                                                     -- resolved to be checked at writeback, and the range check of every float literal
  enclosingLoops             : List LoopContext                      -- stack of loops surrounding the code that pass B is checking right now, innermost first
  linearQualifiers           : List (SourceSpan, NodeId)             -- each remaining `let linear` qualifier's span and its pattern's NodeId, checked at writeback
  anyTypeDomainVariableSpans : SortedMap Nat SourceSpan              -- where writeback reports CannotInferType for each AnyTypeDomain type variable still open
  variablesWithLetReportSpan : SortedSet Nat                         -- AnyTypeDomain variables whose report span a let already moved to its pattern

 
public export
emptyInferenceState : InferenceState
emptyInferenceState = MkInferenceState 0 False False empty empty empty empty [] [] [] [] [] [] empty Data.SortedSet.empty

public export
record TypeCheckerState where
  constructor MkTypeCheckerState
  typeTables                  : TypeTables
  enclosingFunctionReturnType : Maybe LeafType                    -- declared return type of the function whose body pass B is checking; Nothing for a const initializer and in an isolated const context
  inferenceState              : InferenceState                    -- pass B's (BodyCheck) scratch space for the one body it is checking right now
  topLevelItems               : SortedMap SymbolId ResolvedItem   -- maps each top-level item's symbol (const and fn for now) to that item's resolved AST node
  checkedBodies               : SortedSet SymbolId                -- set of functions whose bodies pass B (BodyCheck) has already finished, a `const fn` only once found const-eligible
  constExprs                  : SortedMap NodeId Nat              -- memo table for evaluated length expressions
  evaluatedConstants          : SortedMap SymbolId MachineValue   -- each constant in typeTables.constValues, converted once into the form constant evaluation computes with

public export
data CheckFailure
  = Blocked SymbolId        -- needs this symbol's signature, value or checked body first
  | Failed TypeError

export
liftTypeError : TypeError -> StateT TypeCheckerState (Either CheckFailure) a
liftTypeError typeError = lift (Left (Failed typeError))

export
blocked : SymbolId -> StateT TypeCheckerState (Either CheckFailure) a
blocked awaitedSymbol = do
  checkerState <- get
  case lookup awaitedSymbol checkerState.topLevelItems of
    Just _  => lift (Left (Blocked awaitedSymbol))
    Nothing => unreachable __FILE__ {function = "blocked"} {reason = "symbol cannot be found in the checker state top-level items"}

--------------------------------------------------------------------------------
-- Recording results
--------------------------------------------------------------------------------

updatedTypedSymbolInfo : TypedSymbolInfo -> InferredType -> TypedSymbolInfo
updatedTypedSymbolInfo symbolInfo inferredType = { symbolType := inferredType } symbolInfo

export
recordInferenceVariableState : (variableId : Nat) -> InferenceVariableState -> StateT InferenceState (Either TypeError) ()
recordInferenceVariableState variableId variableState =
  modify $ \currentState => { inferenceVariables := insert variableId variableState currentState.inferenceVariables } currentState

export
recordSymbolType : SymbolId -> LeafType -> StateT TypeCheckerState (Either CheckFailure) ()
recordSymbolType symbolId leafType = do
  checkerState <- get
  case lookup symbolId checkerState.typeTables.symbols of
    Nothing => unreachable __FILE__ {function = "recordSymbolType"} {reason = "symbol cannot be found in the symbol table"}
    Just symbolInfo => do
      let updatedSymbolInfo = updatedTypedSymbolInfo symbolInfo (ResolvedType leafType)
      modify $ \currentState => { typeTables.symbols := insert symbolId updatedSymbolInfo currentState.typeTables.symbols } currentState

typedLocalVarQualifiers : TypedLocalVarQualifiers -> LeafType -> TypedLocalVarQualifiers
typedLocalVarQualifiers localVarQualifiers leafType =
  if hasOwnedQbit leafType
    then { quantumStorage := AssignedQbitStorage (MkQuantumStorageProperties NoAutomaticCleanup) } localVarQualifiers
    else { quantumStorage := NotQbitLocal } localVarQualifiers

export
recordLocalStorage : SymbolId -> LeafType -> StateT TypeCheckerState (Either CheckFailure) ()
recordLocalStorage symbolId leafType = do
  checkerState <- get
  case lookup symbolId checkerState.typeTables.localVarsMeta of
    Nothing => unreachable __FILE__ {function = "recordLocalStorage"} {reason = "symbol cannot be found in the local variable metadata"}
    Just localVariableQualifiers => do
      let classifiedQualifiers = typedLocalVarQualifiers localVariableQualifiers leafType
      modify $ \currentState => { typeTables.localVarsMeta := insert symbolId classifiedQualifiers currentState.typeTables.localVarsMeta } currentState

||| Records a constant's published value, with its type and in the form that constant
||| evaluation reads when another constant or a length uses this one.
export
recordConstValue : SymbolId -> (constantType : LeafType) -> ConstValue -> StateT TypeCheckerState (Either CheckFailure) ()
recordConstValue symbolId constantType constValue =
  modify $ \currentState =>
    { typeTables.constValues := insert symbolId constValue currentState.typeTables.constValues
    , evaluatedConstants := insert symbolId (machineValueOfConstant constantType constValue) currentState.evaluatedConstants
    } currentState

export
recordExpressionType : NodeId -> TcType -> StateT TypeCheckerState (Either CheckFailure) ()
recordExpressionType nodeId expressionType =
  modify $ \currentState => { inferenceState.expressionTypes := insert nodeId expressionType currentState.inferenceState.expressionTypes } currentState

export
recordPatternType : NodeId -> TcType -> StateT TypeCheckerState (Either CheckFailure) ()
recordPatternType nodeId patternType =
  modify $ \currentState => { inferenceState.patternTypes := insert nodeId patternType currentState.inferenceState.patternTypes } currentState

export
recordBinderType : SymbolId -> TcType -> StateT TypeCheckerState (Either CheckFailure) ()
recordBinderType symbolId binderType =
  modify $ \currentState => { inferenceState.binderTypes := insert symbolId binderType currentState.inferenceState.binderTypes } currentState

export
recordIntegerLiteral : SourceSpan -> NodeId -> (literalValue : Integer) -> StateT TypeCheckerState (Either CheckFailure) ()
recordIntegerLiteral literalSpan literalNodeId literalValue =
  modify $ \currentState => { inferenceState.integerLiterals := (literalSpan, literalNodeId, literalValue) :: currentState.inferenceState.integerLiterals } currentState

export
recordDeferredTypeRuleCheck : DeferredTypeRuleCheck -> StateT TypeCheckerState (Either CheckFailure) ()
recordDeferredTypeRuleCheck deferredTypeRuleCheck =
  modify $ \currentState => { inferenceState.deferredTypeRuleChecks := deferredTypeRuleCheck :: currentState.inferenceState.deferredTypeRuleChecks } currentState

export
setCurrentPathDiverges : (pathDiverges : Bool) -> StateT TypeCheckerState (Either CheckFailure) ()
setCurrentPathDiverges pathDiverges =
  modify $ \currentState => { inferenceState.currentPathDiverges := pathDiverges } currentState

export
setEnclosingBlockStartedOnDivergedPath : (blockStartedOnDivergedPath : Bool) -> StateT TypeCheckerState (Either CheckFailure) ()
setEnclosingBlockStartedOnDivergedPath blockStartedOnDivergedPath =
  modify $ \currentState => { inferenceState.enclosingBlockStartedOnDivergedPath := blockStartedOnDivergedPath } currentState

export
pushEnclosingLoop : LoopContext -> StateT TypeCheckerState (Either CheckFailure) ()
pushEnclosingLoop loopContext =
  modify $ \currentState => { inferenceState.enclosingLoops := loopContext :: currentState.inferenceState.enclosingLoops } currentState

export
popEnclosingLoop : StateT TypeCheckerState (Either CheckFailure) ()
popEnclosingLoop =
  modify $ \currentState => { inferenceState.enclosingLoops := drop 1 currentState.inferenceState.enclosingLoops } currentState

export
recordLinearQualifier : (qualifierSpan : SourceSpan) -> (patternNodeId : NodeId) -> StateT TypeCheckerState (Either CheckFailure) ()
recordLinearQualifier qualifierSpan patternNodeId =
  modify $ \currentState => { inferenceState.linearQualifiers := (qualifierSpan, patternNodeId) :: currentState.inferenceState.linearQualifiers } currentState

||| Appends the coercion to the node's list, in the order they apply,
||| a later conversion applies to the result of the earlier ones.
export
recordCoercion : NodeId -> Coercion -> StateT TypeCheckerState (Either CheckFailure) ()
recordCoercion coercedNodeId coercion =
  modify $ \currentState =>
    let earlierCoercions = fromMaybe [] (lookup coercedNodeId currentState.typeTables.coercions)
    in { typeTables.coercions := insert coercedNodeId (earlierCoercions ++ [coercion]) currentState.typeTables.coercions } currentState

export
recordCallResolution : NodeId -> CallResolution -> StateT TypeCheckerState (Either CheckFailure) ()
recordCallResolution callNodeId callResolution =
  modify $ \currentState => { typeTables.calls := insert callNodeId callResolution currentState.typeTables.calls } currentState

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
  variableId <- allocateInferenceVariable (OpenTypeVariable variableDomain 0)
  case variableDomain of
    AnyTypeDomain => modify $
      \currentState => { anyTypeDomainVariableSpans := insert variableId creatingNodeSpan currentState.anyTypeDomainVariableSpans } currentState
    IntegerLiteralDomain => pure ()
    FloatLiteralDomain => pure ()
  pure (TcVariable variableId)

export
freshQuantumUsageVariable : StateT InferenceState (Either TypeError) TcQuantumUsage
freshQuantumUsageVariable = do
  variableId <- allocateInferenceVariable (OpenQuantumUsage 0)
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

mergeOpenRootsByRank : (firstRootId : Nat)
  -> (firstRank : Nat)
  -> (secondRootId : Nat)
  -> (secondRank : Nat)
  -> (buildSurvivingRootStateFromRank : Nat -> InferenceVariableState)
  -> StateT InferenceState (Either TypeError) ()
mergeOpenRootsByRank firstRootId firstRank secondRootId secondRank buildSurvivingRootStateFromRank =
  if firstRank < secondRank
    then do
      recordInferenceVariableState firstRootId (ParentReference secondRootId)
      recordInferenceVariableState secondRootId (buildSurvivingRootStateFromRank secondRank)
    else if secondRank < firstRank
      then do
        recordInferenceVariableState secondRootId (ParentReference firstRootId)
        recordInferenceVariableState firstRootId (buildSurvivingRootStateFromRank firstRank)
      else do
        recordInferenceVariableState secondRootId (ParentReference firstRootId)
        recordInferenceVariableState firstRootId (buildSurvivingRootStateFromRank (S firstRank))

||| The lowest-numbered variable whose root is `rootId`, which is the first one of its
||| group to be created, since variables are numbered in creation order.
firstCreatedVariableInGroup : (rootId : Nat) -> InferenceState -> Nat
firstCreatedVariableInGroup rootId inferenceState =
  case filter variableBelongsToGroup (keys inferenceState.inferenceVariables) of
    firstCreatedVariableId :: _ => firstCreatedVariableId
    [] => unreachable __FILE__ {function = "firstCreatedVariableInGroup"} {reason = "the root " ++ show rootId ++ " does not belong to its own group"}
  where
    variableBelongsToGroup : Nat -> Bool
    variableBelongsToGroup variableId =
      let (variableRootId, _, _) = followParentIdsToRoot inferenceState.nextInferenceVariableId variableId inferenceState.inferenceVariables []
      in variableRootId == rootId

||| After a merge, the surviving root takes the report span of the group whose first
||| variable was created first, together with whether a `let` already moved that span,
||| so a CannotInferType does not depend on the order in which the groups were merged.
keepReportSpanOfFirstCreatedGroup : (rootOfFirstCreatedGroup : Nat) -> (survivingRootId : Nat) -> StateT InferenceState (Either TypeError) ()
keepReportSpanOfFirstCreatedGroup rootOfFirstCreatedGroup survivingRootId =
  unless (rootOfFirstCreatedGroup == survivingRootId) $ do
    inferenceState <- get
    case lookup rootOfFirstCreatedGroup inferenceState.anyTypeDomainVariableSpans of
      Nothing => pure ()
      Just reportSpan =>
        put $ { anyTypeDomainVariableSpans := insert survivingRootId reportSpan inferenceState.anyTypeDomainVariableSpans
              , variablesWithLetReportSpan :=
                  if contains rootOfFirstCreatedGroup inferenceState.variablesWithLetReportSpan
                    then insert survivingRootId inferenceState.variablesWithLetReportSpan
                    else delete survivingRootId inferenceState.variablesWithLetReportSpan
              } inferenceState

export
mergeTypeVariables : SourceSpan -> (expectedVariableId : Nat) -> (actualVariableId : Nat) -> StateT InferenceState (Either TypeError) ()
mergeTypeVariables sourceSpan expectedVariableId actualVariableId = do
  (expectedRootId, expectedRootState) <- findInferenceVariableRootAndShortenPath expectedVariableId
  (actualRootId, actualRootState) <- findInferenceVariableRootAndShortenPath actualVariableId
  if expectedRootId == actualRootId
    then pure ()
    else
      case (expectedRootState, actualRootState) of
        (OpenTypeVariable expectedDomain expectedRank, OpenTypeVariable actualDomain actualRank) => do
          inferenceStateBeforeMerge <- get
          let rootOfFirstCreatedGroup =
                if firstCreatedVariableInGroup expectedRootId inferenceStateBeforeMerge < firstCreatedVariableInGroup actualRootId inferenceStateBeforeMerge
                  then expectedRootId
                  else actualRootId
              mergeWithDomain = \sharedDomain =>
                mergeOpenRootsByRank expectedRootId expectedRank actualRootId actualRank (OpenTypeVariable sharedDomain)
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
            (AnyTypeDomain, _) => mergeWithDomain actualDomain
            _ => mergeWithDomain expectedDomain   -- the actual domain is AnyTypeDomain or equals the expected one
          (survivingRootId, _) <- findInferenceVariableRootAndShortenPath expectedRootId
          keepReportSpanOfFirstCreatedGroup rootOfFirstCreatedGroup survivingRootId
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
        (OpenQuantumUsage firstRank, OpenQuantumUsage secondRank) =>
          mergeOpenRootsByRank firstRootId firstRank secondRootId secondRank OpenQuantumUsage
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
    OpenQuantumUsage _ => pure (UnknownQuantumUsage rootId)
    FixedQuantumUsage quantumUsageQualifier => pure (KnownQuantumUsage quantumUsageQualifier)
    OpenTypeVariable _ _ =>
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
        OpenTypeVariable _ _ => pure (TcVariable rootId)
        FixedTypeVariable fixedType =>
          case fuel of
            Z =>
              unreachable __FILE__
                {function = "resolveTcTypeWithFuel"}
                {reason = "the fixed type of inference variable " ++ show rootId ++ " contains itself"}
            S remainingFuel => resolveTcTypeWithFuel remainingFuel fixedType
        OpenQuantumUsage _ =>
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
        Just (OpenTypeVariable AnyTypeDomain _) =>
          unless (contains rootId inferenceState.variablesWithLetReportSpan) $
            put $ { anyTypeDomainVariableSpans := insert rootId patternSpan inferenceState.anyTypeDomainVariableSpans
                  , variablesWithLetReportSpan := insert rootId inferenceState.variablesWithLetReportSpan
                  } inferenceState
        _ => pure ()

||| Fixes every open root that has a default: an integer literal variable to i32,
||| a float literal variable to f64 and a quantum usage variable to linear. A general
||| variable has no default and stays open; the result is the root of the open group
||| holding the lowest-numbered variable, the first one created, which writeback
||| reports as CannotInferType, or Nothing when none is left.
export
defaultOpenVariables : StateT InferenceState (Either TypeError) (Maybe Nat)
defaultOpenVariables = do
  inferenceState <- get
  let variableEntries = Data.SortedMap.toList inferenceState.inferenceVariables
  traverse_ defaultVariable variableEntries
  inferenceStateAfterDefaulting <- get
  pure (head' (mapMaybe (openGeneralRootOfVariable inferenceStateAfterDefaulting) (keys inferenceStateAfterDefaulting.inferenceVariables)))
  where
    defaultVariable : (Nat, InferenceVariableState) -> StateT InferenceState (Either TypeError) ()
    defaultVariable (variableId, variableState) =
      case variableState of
        OpenTypeVariable IntegerLiteralDomain _ => recordInferenceVariableState variableId (FixedTypeVariable (TcPrimitiveType TypPrimI32))
        OpenTypeVariable FloatLiteralDomain _ => recordInferenceVariableState variableId (FixedTypeVariable (TcPrimitiveType TypPrimF64))
        OpenQuantumUsage _ => recordInferenceVariableState variableId (FixedQuantumUsage QuantumUsageLinear)
        _ => pure ()

    openGeneralRootOfVariable : InferenceState -> (variableId : Nat) -> Maybe Nat
    openGeneralRootOfVariable inferenceStateAfterDefaulting variableId =
      let (rootId, rootState, _) = followParentIdsToRoot inferenceStateAfterDefaulting.nextInferenceVariableId variableId inferenceStateAfterDefaulting.inferenceVariables []
      in case rootState of
           OpenTypeVariable AnyTypeDomain _ => Just rootId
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
