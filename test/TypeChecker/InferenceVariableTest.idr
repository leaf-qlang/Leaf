module TypeChecker.InferenceVariableTest

import Control.Monad.State
import Data.List1
import Data.SortedMap
import Data.SortedSet
import TestFramework

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.Phases.ConstEval.Values
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Token

%default total

-- The operations run on emptyInferenceState, which numbers variables from 0 in
-- creation order, so a test refers to its variables by those numbers. Type
-- variables and quantum usage variables share the numbering.

inferenceTestSpan : SourceSpan
inferenceTestSpan = MkSourceSpan "inference-test.rs" (MkSourcePos 1 1) (MkSourcePos 1 2)

secondInferenceTestSpan : SourceSpan
secondInferenceTestSpan = MkSourceSpan "inference-test.rs" (MkSourcePos 2 5) (MkSourcePos 2 6)

-- InferenceVariableState has no Show or Eq implementation, so tests compare
-- descriptions of the variable states.
describeVariableState : InferenceVariableState -> String
describeVariableState variableState =
  case variableState of
    OpenTypeVariable AnyTypeDomain => "open general"
    OpenTypeVariable IntegerLiteralDomain => "open integer"
    OpenTypeVariable FloatLiteralDomain => "open float"
    FixedTypeVariable (TcVariable _ otherVariableId) => "merged into " ++ show otherVariableId
    FixedTypeVariable _ => "fixed type"
    OpenQuantumUsage => "open quantum usage"
    FixedQuantumUsage (UnknownQuantumUsage otherVariableId) => "merged into " ++ show otherVariableId
    FixedQuantumUsage (KnownQuantumUsage quantumUsageQualifier) => "fixed quantum usage " ++ show quantumUsageQualifier

runFromEmptyState : StateT InferenceState (Either TypeError) a -> Either String (InferenceState, a)
runFromEmptyState inferenceOperation =
  case runStateT emptyInferenceState inferenceOperation of
    Left typeError => Left (show typeError)
    Right finalStateAndResult => Right finalStateAndResult

resultFromEmptyState : StateT InferenceState (Either TypeError) a -> Either String a
resultFromEmptyState inferenceOperation = snd <$> runFromEmptyState inferenceOperation

variableStatesFromEmptyState : StateT InferenceState (Either TypeError) a -> Either String (List (Nat, String))
variableStatesFromEmptyState inferenceOperation = do
  (finalState, _) <- runFromEmptyState inferenceOperation
  pure (map (\(variableId, variableState) => (variableId, describeVariableState variableState))
            (Data.SortedMap.toList finalState.inferenceVariables))

anyTypeDomainVariableSpansFromEmptyState : StateT InferenceState (Either TypeError) a -> Either String (List (Nat, String))
anyTypeDomainVariableSpansFromEmptyState inferenceOperation = do
  (finalState, _) <- runFromEmptyState inferenceOperation
  pure (map (\(variableId, reportSpan) => (variableId, showSourceSpan reportSpan))
            (Data.SortedMap.toList finalState.anyTypeDomainVariableSpans))

-- unify runs over the whole checker state. These tests need only its inference
-- state, so the tables and the other fields start empty.
emptyTypeTables : TypeTables
emptyTypeTables = MkTypeTables empty empty empty empty empty empty empty empty empty empty empty

-- Runs a checker operation from an empty checker state, and returns the final
-- inference state with the result.
runCheckerOperationFromEmptyState : StateT TypeCheckerState (Either CheckFailure) a -> Either String (InferenceState, a)
runCheckerOperationFromEmptyState checkerOperation =
  case runStateT (MkTypeCheckerState emptyTypeTables emptyInferenceState empty Data.SortedSet.empty empty empty) checkerOperation of
    Left (Failed typeError) => Left (show typeError)
    Left (Blocked (MkSymbolId symbolNumber)) => Left ("blocked on symbol " ++ show symbolNumber)
    Right (finalCheckerState, operationResult) => Right (finalCheckerState.inferenceState, operationResult)

checkerResultFromEmptyState : StateT TypeCheckerState (Either CheckFailure) a -> Either String a
checkerResultFromEmptyState checkerOperation = snd <$> runCheckerOperationFromEmptyState checkerOperation

checkerVariableStatesFromEmptyState : StateT TypeCheckerState (Either CheckFailure) a -> Either String (List (Nat, String))
checkerVariableStatesFromEmptyState checkerOperation = do
  (finalInferenceState, _) <- runCheckerOperationFromEmptyState checkerOperation
  pure (map (\(variableId, variableState) => (variableId, describeVariableState variableState))
            (Data.SortedMap.toList finalInferenceState.inferenceVariables))

freshTypeVariables : List TypeVariableDomain -> StateT InferenceState (Either TypeError) ()
freshTypeVariables variableDomains = traverse_ (freshTypeVariable inferenceTestSpan) variableDomains

typesOfTwoMergedVariablesAfterDefaulting : (idOfVariableDefaultingToNever : Nat) -> Either String (Maybe Nat, List LeafType)
typesOfTwoMergedVariablesAfterDefaulting idOfVariableDefaultingToNever =
  checkerResultFromEmptyState $ do
    liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain, AnyTypeDomain])
    liftInferenceOperationIntoTypeChecker (recordVariableDefaultsToNever idOfVariableDefaultingToNever)
    unify inferenceTestSpan (TcVariable AnyTypeDomain 0) (TcVariable AnyTypeDomain 1)
    liftInferenceOperationIntoTypeChecker $ do
      openGeneralVariableId <- defaultOpenVariables
      variableTypes <- traverse tcTypeToLeafType [TcVariable AnyTypeDomain 0, TcVariable AnyTypeDomain 1]
      pure (openGeneralVariableId, variableTypes)

||| Merges a variable for an indexing's result with another variable, then gives them a slice type.
sliceTypeOfTwoMergedVariables : (makeOtherVariable : StateT InferenceState (Either TypeError) TcType) -> (indexingResultIsMergedFirst : Bool) -> Either String LeafType
sliceTypeOfTwoMergedVariables makeOtherVariable indexingResultIsMergedFirst =
  checkerResultFromEmptyState $ do
    indexingResultType <- liftInferenceOperationIntoTypeChecker (freshTypeVariableThatMayBecomeSlice inferenceTestSpan)
    otherType <- liftInferenceOperationIntoTypeChecker makeOtherVariable
    if indexingResultIsMergedFirst
      then unify inferenceTestSpan indexingResultType otherType
      else unify inferenceTestSpan otherType indexingResultType
    unify inferenceTestSpan indexingResultType (TcSliceType (TcPrimitiveType TypPrimI32))
    liftInferenceOperationIntoTypeChecker (tcTypeToLeafType otherType)

qbitWithUnknownQuantumUsage : (quantumUsageVariableId : Nat) -> TcType
qbitWithUnknownQuantumUsage quantumUsageVariableId =
  TcQuantumQualifiedType (UnknownQuantumUsage quantumUsageVariableId) (TcPrimitiveType TypPrimQbit)

i32Type : LeafType
i32Type = LeafPrimitiveType TypPrimI32

f64Type : LeafType
f64Type = LeafPrimitiveType TypPrimF64

u8Type : LeafType
u8Type = LeafPrimitiveType TypPrimU8

typeMismatchMessage : LeafType -> LeafType -> String
typeMismatchMessage expectedType actualType = show (TypeMismatch expectedType actualType inferenceTestSpan)

export
runInferenceVariableTests : IO Bool
runInferenceVariableTests = runTests $ Test.do

  -- Fresh variables

  test "fresh variables are open, numbered in creation order" $
    variableStatesFromEmptyState (do
      freshTypeVariables [AnyTypeDomain, IntegerLiteralDomain, FloatLiteralDomain]
      freshQuantumUsageVariable) `shouldBe`
      Right [(0, "open general"), (1, "open integer"), (2, "open float"), (3, "open quantum usage")]

  test "only a general variable records the span of the node that created it" $
    anyTypeDomainVariableSpansFromEmptyState (do
      _ <- freshTypeVariable inferenceTestSpan IntegerLiteralDomain
      _ <- freshTypeVariable secondInferenceTestSpan AnyTypeDomain
      freshTypeVariable inferenceTestSpan FloatLiteralDomain) `shouldBe`
      Right [(1, showSourceSpan secondInferenceTestSpan)]

  -- Unifying a variable with itself

  test "unifying a type variable with itself leaves it open" $
    checkerVariableStatesFromEmptyState (do
      liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain])
      unify inferenceTestSpan (TcVariable AnyTypeDomain 0) (TcVariable AnyTypeDomain 0)) `shouldBe`
      Right [(0, "open general")]

  test "unifying two type variables that are already merged changes nothing" $
    checkerVariableStatesFromEmptyState (do
      liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain, AnyTypeDomain])
      unify inferenceTestSpan (TcVariable AnyTypeDomain 0) (TcVariable AnyTypeDomain 1)
      unify inferenceTestSpan (TcVariable AnyTypeDomain 1) (TcVariable AnyTypeDomain 0)) `shouldBe`
      Right [(0, "open general"), (1, "merged into 0")]

  test "unifying a qualified qbit with itself leaves its quantum usage variable open" $
    checkerVariableStatesFromEmptyState (do
      _ <- liftInferenceOperationIntoTypeChecker freshQuantumUsageVariable
      unify inferenceTestSpan (qbitWithUnknownQuantumUsage 0) (qbitWithUnknownQuantumUsage 0)) `shouldBe`
      Right [(0, "open quantum usage")]

  -- A general variable merged with a literal variable

  test "a general variable is merged into an integer literal variable, on either side of the unification" $
    ( checkerVariableStatesFromEmptyState (do
        liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain, IntegerLiteralDomain])
        unify inferenceTestSpan (TcVariable AnyTypeDomain 0) (TcVariable IntegerLiteralDomain 1))
    , checkerVariableStatesFromEmptyState (do
        liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain, IntegerLiteralDomain])
        unify inferenceTestSpan (TcVariable IntegerLiteralDomain 1) (TcVariable AnyTypeDomain 0)) ) `shouldBe`
      ( Right [(0, "merged into 1"), (1, "open integer")]
      , Right [(0, "merged into 1"), (1, "open integer")] )

  test "a general variable is merged into a float literal variable, on either side of the unification" $
    ( checkerVariableStatesFromEmptyState (do
        liftInferenceOperationIntoTypeChecker (freshTypeVariables [FloatLiteralDomain, AnyTypeDomain])
        unify inferenceTestSpan (TcVariable AnyTypeDomain 1) (TcVariable FloatLiteralDomain 0))
    , checkerVariableStatesFromEmptyState (do
        liftInferenceOperationIntoTypeChecker (freshTypeVariables [FloatLiteralDomain, AnyTypeDomain])
        unify inferenceTestSpan (TcVariable FloatLiteralDomain 0) (TcVariable AnyTypeDomain 1)) ) `shouldBe`
      ( Right [(0, "open float"), (1, "merged into 0")]
      , Right [(0, "open float"), (1, "merged into 0")] )

  test "a general variable merged into an integer literal variable defaults to i32" $
    checkerResultFromEmptyState (do
      liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain, IntegerLiteralDomain])
      unify inferenceTestSpan (TcVariable AnyTypeDomain 0) (TcVariable IntegerLiteralDomain 1)
      liftInferenceOperationIntoTypeChecker (do
        openGeneralVariableId <- defaultOpenVariables
        generalVariableType <- tcTypeToLeafType (TcVariable AnyTypeDomain 0)
        pure (openGeneralVariableId, generalVariableType))) `shouldBe`
      Right (Nothing, i32Type)

  -- A general variable later fixed to a type

  test "a general variable unified with u8 is fixed to u8" $
    checkerResultFromEmptyState (do
      liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain])
      unify inferenceTestSpan (TcPrimitiveType TypPrimU8) (TcVariable AnyTypeDomain 0)
      liftInferenceOperationIntoTypeChecker (tcTypeToLeafType (TcVariable AnyTypeDomain 0))) `shouldBe`
      Right u8Type

  test "a general variable merged into an integer literal variable and later unified with u8 fixes both to u8" $
    checkerResultFromEmptyState (do
      liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain, IntegerLiteralDomain])
      unify inferenceTestSpan (TcVariable AnyTypeDomain 0) (TcVariable IntegerLiteralDomain 1)
      unify inferenceTestSpan (TcPrimitiveType TypPrimU8) (TcVariable AnyTypeDomain 0)
      liftInferenceOperationIntoTypeChecker (do
        openGeneralVariableId <- defaultOpenVariables
        variableTypes <- traverse tcTypeToLeafType [TcVariable AnyTypeDomain 0, TcVariable IntegerLiteralDomain 1]
        pure (openGeneralVariableId, variableTypes))) `shouldBe`
      Right (Nothing, [u8Type, u8Type])

  test "a general variable merged into an integer literal variable cannot later be fixed to bool" $
    checkerResultFromEmptyState (do
      liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain, IntegerLiteralDomain])
      unify inferenceTestSpan (TcVariable AnyTypeDomain 0) (TcVariable IntegerLiteralDomain 1)
      unify inferenceTestSpan (TcPrimitiveType TypPrimBool) (TcVariable AnyTypeDomain 0)) `shouldBe`
      Left (typeMismatchMessage (LeafPrimitiveType TypPrimBool) i32Type)

  test "a variable resolves through every variable it was merged into" $
    checkerResultFromEmptyState (do
      liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain, AnyTypeDomain, AnyTypeDomain])
      unify inferenceTestSpan (TcVariable AnyTypeDomain 1) (TcVariable AnyTypeDomain 2)
      unify inferenceTestSpan (TcVariable AnyTypeDomain 0) (TcVariable AnyTypeDomain 1)
      unify inferenceTestSpan (TcVariable AnyTypeDomain 0) (TcPrimitiveType TypPrimU8)
      liftInferenceOperationIntoTypeChecker (tcTypeToLeafType (TcArrayType (TcVariable AnyTypeDomain 2) 3))) `shouldBe`
      Right (LeafArrayType u8Type 3)

  test "a variable fixed to a type that holds an open variable follows that variable" $
    checkerResultFromEmptyState (do
      liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain, AnyTypeDomain])
      unify inferenceTestSpan (TcVariable AnyTypeDomain 0) (TcArrayType (TcVariable AnyTypeDomain 1) 3)
      unify inferenceTestSpan (TcVariable AnyTypeDomain 1) (TcPrimitiveType TypPrimU8)
      liftInferenceOperationIntoTypeChecker (tcTypeToLeafType (TcVariable AnyTypeDomain 0))) `shouldBe`
      Right (LeafArrayType u8Type 3)

  -- {integer} against {float}

  test "an expected integer literal variable against an actual float literal variable is a type mismatch" $
    checkerResultFromEmptyState (do
      liftInferenceOperationIntoTypeChecker (freshTypeVariables [IntegerLiteralDomain, FloatLiteralDomain])
      unify inferenceTestSpan (TcVariable IntegerLiteralDomain 0) (TcVariable FloatLiteralDomain 1)) `shouldBe`
      Left (typeMismatchMessage i32Type f64Type)

  test "an expected float literal variable against an actual integer literal variable is a type mismatch" $
    checkerResultFromEmptyState (do
      liftInferenceOperationIntoTypeChecker (freshTypeVariables [IntegerLiteralDomain, FloatLiteralDomain])
      unify inferenceTestSpan (TcVariable FloatLiteralDomain 1) (TcVariable IntegerLiteralDomain 0)) `shouldBe`
      Left (typeMismatchMessage f64Type i32Type)

  test "a general variable merged into an integer literal variable clashes with a float literal variable" $
    checkerResultFromEmptyState (do
      liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain, IntegerLiteralDomain, FloatLiteralDomain])
      unify inferenceTestSpan (TcVariable AnyTypeDomain 0) (TcVariable IntegerLiteralDomain 1)
      unify inferenceTestSpan (TcVariable AnyTypeDomain 0) (TcVariable FloatLiteralDomain 2)) `shouldBe`
      Left (typeMismatchMessage i32Type f64Type)

  -- Which of several merged variables stays open

  test "of two merged variables of one domain, the first created one stays open in either order" $
    ( checkerVariableStatesFromEmptyState (do
        liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain, AnyTypeDomain])
        unify inferenceTestSpan (TcVariable AnyTypeDomain 0) (TcVariable AnyTypeDomain 1))
    , checkerVariableStatesFromEmptyState (do
        liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain, AnyTypeDomain])
        unify inferenceTestSpan (TcVariable AnyTypeDomain 1) (TcVariable AnyTypeDomain 0)) ) `shouldBe`
      ( Right [(0, "open general"), (1, "merged into 0")]
      , Right [(0, "open general"), (1, "merged into 0")] )

  test "a variable created before two merged variables stays open when it is merged with them" $
    checkerVariableStatesFromEmptyState (do
      liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain, AnyTypeDomain, AnyTypeDomain])
      unify inferenceTestSpan (TcVariable AnyTypeDomain 1) (TcVariable AnyTypeDomain 2)
      unify inferenceTestSpan (TcVariable AnyTypeDomain 2) (TcVariable AnyTypeDomain 0)) `shouldBe`
      Right [(0, "open general"), (1, "merged into 0"), (2, "merged into 1")]

  test "unifying two variables that were merged into others merges the open ones" $
    checkerVariableStatesFromEmptyState (do
      liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain, AnyTypeDomain, AnyTypeDomain, AnyTypeDomain])
      unify inferenceTestSpan (TcVariable AnyTypeDomain 0) (TcVariable AnyTypeDomain 1)
      unify inferenceTestSpan (TcVariable AnyTypeDomain 2) (TcVariable AnyTypeDomain 3)
      unify inferenceTestSpan (TcVariable AnyTypeDomain 1) (TcVariable AnyTypeDomain 3)) `shouldBe`
      Right [(0, "open general"), (1, "merged into 0"), (2, "merged into 0"), (3, "merged into 2")]

  test "resolving a variable fixes every variable on the way directly to the open one" $
    checkerVariableStatesFromEmptyState (do
      liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain, AnyTypeDomain, AnyTypeDomain, AnyTypeDomain])
      unify inferenceTestSpan (TcVariable AnyTypeDomain 3) (TcVariable AnyTypeDomain 2)
      unify inferenceTestSpan (TcVariable AnyTypeDomain 2) (TcVariable AnyTypeDomain 1)
      unify inferenceTestSpan (TcVariable AnyTypeDomain 1) (TcVariable AnyTypeDomain 0)
      liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables (TcVariable AnyTypeDomain 3))) `shouldBe`
      Right [(0, "open general"), (1, "merged into 0"), (2, "merged into 0"), (3, "merged into 0")]

  -- Merged quantum usage variables

  test "unifying two qbits of unknown quantum usage merges their quantum usage variables" $
    checkerVariableStatesFromEmptyState (do
      _ <- liftInferenceOperationIntoTypeChecker freshQuantumUsageVariable
      _ <- liftInferenceOperationIntoTypeChecker freshQuantumUsageVariable
      unify inferenceTestSpan (qbitWithUnknownQuantumUsage 0) (qbitWithUnknownQuantumUsage 1)) `shouldBe`
      Right [(0, "open quantum usage"), (1, "merged into 0")]

  test "resolving a quantum usage variable fixes every variable on the way directly to the open one" $
    checkerVariableStatesFromEmptyState (do
      _ <- liftInferenceOperationIntoTypeChecker (traverse (\_ => freshQuantumUsageVariable) [the Nat 0, 1, 2, 3])
      unify inferenceTestSpan (qbitWithUnknownQuantumUsage 2) (qbitWithUnknownQuantumUsage 3)
      unify inferenceTestSpan (qbitWithUnknownQuantumUsage 1) (qbitWithUnknownQuantumUsage 2)
      unify inferenceTestSpan (qbitWithUnknownQuantumUsage 0) (qbitWithUnknownQuantumUsage 1)
      liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables (qbitWithUnknownQuantumUsage 3))) `shouldBe`
      Right [(0, "open quantum usage"), (1, "merged into 0"), (2, "merged into 0"), (3, "merged into 0")]

  test "fixing one of two merged quantum usage variables fixes both" $
    checkerResultFromEmptyState (do
      _ <- liftInferenceOperationIntoTypeChecker freshQuantumUsageVariable
      _ <- liftInferenceOperationIntoTypeChecker freshQuantumUsageVariable
      unify inferenceTestSpan (qbitWithUnknownQuantumUsage 0) (qbitWithUnknownQuantumUsage 1)
      unify inferenceTestSpan
        (TcQuantumQualifiedType (KnownQuantumUsage QuantumUsageAffine) (TcPrimitiveType TypPrimQbit))
        (qbitWithUnknownQuantumUsage 1)
      liftInferenceOperationIntoTypeChecker (traverse tcTypeToLeafType [qbitWithUnknownQuantumUsage 0, qbitWithUnknownQuantumUsage 1])) `shouldBe`
      Right [ LeafQuantumQualifiedType QuantumUsageAffine (LeafPrimitiveType TypPrimQbit)
            , LeafQuantumQualifiedType QuantumUsageAffine (LeafPrimitiveType TypPrimQbit)
            ]

  test "merged quantum usage variables default together to linear" $
    checkerResultFromEmptyState (do
      _ <- liftInferenceOperationIntoTypeChecker freshQuantumUsageVariable
      _ <- liftInferenceOperationIntoTypeChecker freshQuantumUsageVariable
      unify inferenceTestSpan (qbitWithUnknownQuantumUsage 0) (qbitWithUnknownQuantumUsage 1)
      liftInferenceOperationIntoTypeChecker (do
        _ <- defaultOpenVariables
        traverse tcTypeToLeafType [qbitWithUnknownQuantumUsage 0, qbitWithUnknownQuantumUsage 1])) `shouldBe`
      Right [ LeafQuantumQualifiedType QuantumUsageLinear (LeafPrimitiveType TypPrimQbit)
            , LeafQuantumQualifiedType QuantumUsageLinear (LeafPrimitiveType TypPrimQbit)
            ]

  -- Defaulting

  test "defaulting fixes integer literal variables to i32 and float literal variables to f64" $
    resultFromEmptyState (do
      freshTypeVariables [IntegerLiteralDomain, FloatLiteralDomain]
      openGeneralVariableId <- defaultOpenVariables
      defaultedType <- tcTypeToLeafType (TcTupleType (TcVariable IntegerLiteralDomain 0 ::: [TcVariable FloatLiteralDomain 1]))
      pure (openGeneralVariableId, defaultedType)) `shouldBe`
      Right (Nothing, LeafTupleType (i32Type ::: [f64Type]))

  test "defaulting leaves general variables open and returns the lowest-numbered one" $
    resultFromEmptyState (do
      freshTypeVariables [IntegerLiteralDomain, AnyTypeDomain, FloatLiteralDomain, AnyTypeDomain]
      defaultOpenVariables) `shouldBe`
      Right (Just 1)

  test "defaulting leaves the states of general variables unchanged" $
    variableStatesFromEmptyState (do
      freshTypeVariables [IntegerLiteralDomain, AnyTypeDomain]
      _ <- freshQuantumUsageVariable
      defaultOpenVariables) `shouldBe`
      Right [(0, "fixed type"), (1, "open general"), (2, "fixed quantum usage linear")]

  -- Variables that default to `!`

  test "defaulting fixes an open general variable that was given to a value of type `!` to `!`" $
    resultFromEmptyState (do
      freshTypeVariables [AnyTypeDomain, AnyTypeDomain]
      recordVariableDefaultsToNever 0
      openGeneralVariableId <- defaultOpenVariables
      defaultedType <- tcTypeToLeafType (TcVariable AnyTypeDomain 0)
      pure (openGeneralVariableId, defaultedType)) `shouldBe`
      Right (Just 1, LeafNeverType)

  test "a variable that defaults to `!` keeps the type it was fixed to before" $
    checkerResultFromEmptyState (do
      liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain])
      liftInferenceOperationIntoTypeChecker (recordVariableDefaultsToNever 0)
      unify inferenceTestSpan (TcPrimitiveType TypPrimU8) (TcVariable AnyTypeDomain 0)
      liftInferenceOperationIntoTypeChecker (do
        openGeneralVariableId <- defaultOpenVariables
        variableType <- tcTypeToLeafType (TcVariable AnyTypeDomain 0)
        pure (openGeneralVariableId, variableType))) `shouldBe`
      Right (Nothing, u8Type)

  test "of two merged general variables, either one makes both default to `!`" $
    (typesOfTwoMergedVariablesAfterDefaulting 0, typesOfTwoMergedVariablesAfterDefaulting 1) `shouldBe`
      ( Right (Nothing, [LeafNeverType, LeafNeverType])
      , Right (Nothing, [LeafNeverType, LeafNeverType]) )

  test "two merged variables may become a slice only when both could" $
    ( sliceTypeOfTwoMergedVariables (freshTypeVariableThatMayBecomeSlice inferenceTestSpan) True
    , sliceTypeOfTwoMergedVariables (freshTypeVariableThatMayBecomeSlice inferenceTestSpan) False
    , sliceTypeOfTwoMergedVariables (freshTypeVariable inferenceTestSpan AnyTypeDomain) True
    , sliceTypeOfTwoMergedVariables (freshTypeVariable inferenceTestSpan AnyTypeDomain) False
    ) `shouldBe`
      ( Right (LeafSliceType i32Type)
      , Right (LeafSliceType i32Type)
      , Left (show (UnsizedValue (LeafSliceType i32Type) inferenceTestSpan))
      , Left (show (UnsizedValue (LeafSliceType i32Type) inferenceTestSpan))
      )

  test "opening the type `!` gives a new variable that defaults to `!`" $
    ( variableStatesFromEmptyState (openTypeIfNever inferenceTestSpan TcNeverType)
    , resultFromEmptyState (do
        openedType <- openTypeIfNever inferenceTestSpan TcNeverType
        openGeneralVariableId <- defaultOpenVariables
        defaultedType <- tcTypeToLeafType openedType
        pure (openGeneralVariableId, defaultedType)) ) `shouldBe`
      ( Right [(0, "open general")]
      , Right (Nothing, LeafNeverType) )

  test "opening any other type leaves it as it is" $
    resultFromEmptyState (do
      freshTypeVariables [AnyTypeDomain]
      ignore (openTypeIfNever inferenceTestSpan (TcVariable AnyTypeDomain 0))
      openedTuple <- openTypeIfNever inferenceTestSpan (TcTupleType (TcNeverType ::: []))
      openGeneralVariableId <- defaultOpenVariables
      tupleType <- tcTypeToLeafType openedTuple
      pure (openGeneralVariableId, tupleType)) `shouldBe`
      Right (Just 0, LeafTupleType (LeafNeverType ::: []))

  test "an error shows every open part that has a default as its default, without deciding it" $
    ( resultFromEmptyState (do
        freshTypeVariables [AnyTypeDomain, IntegerLiteralDomain]
        recordVariableDefaultsToNever 0
        leafTypeToShowInError (TcTupleType (TcVariable AnyTypeDomain 0 ::: [TcVariable IntegerLiteralDomain 1])))
    , variableStatesFromEmptyState (do
        freshTypeVariables [AnyTypeDomain, IntegerLiteralDomain]
        recordVariableDefaultsToNever 0
        leafTypeToShowInError (TcVariable AnyTypeDomain 0)) ) `shouldBe`
      ( Right (Just (LeafTupleType (LeafNeverType ::: [i32Type])))
      , Right [(0, "open general"), (1, "open integer")] )

  test "an error cannot show a type with an open part that has no default" $
    resultFromEmptyState (do
      freshTypeVariables [AnyTypeDomain]
      leafTypeToShowInError (TcArrayType (TcVariable AnyTypeDomain 0) 2)) `shouldBe`
      Right Nothing

  -- The occurs check

  test "a variable inside its own array type is an infinite type" $
    resultFromEmptyState (do
      freshTypeVariables [AnyTypeDomain]
      checkVariableDoesNotOccurInType inferenceTestSpan 0 (TcArrayType (TcVariable AnyTypeDomain 0) 2)) `shouldBe`
      Left (show (CannotInferType inferenceTestSpan))

  test "a variable inside its own function type is an infinite type" $
    resultFromEmptyState (do
      freshTypeVariables [AnyTypeDomain]
      checkVariableDoesNotOccurInType inferenceTestSpan 0 (TcFunctionType EffectClassical [] [TcVariable AnyTypeDomain 0] TcUnitType)) `shouldBe`
      Left (show (CannotInferType inferenceTestSpan))

  test "the occurs check finds a variable merged with the one being fixed" $
    checkerResultFromEmptyState (do
      liftInferenceOperationIntoTypeChecker (freshTypeVariables [AnyTypeDomain, AnyTypeDomain])
      unify inferenceTestSpan (TcVariable AnyTypeDomain 0) (TcVariable AnyTypeDomain 1)
      unify inferenceTestSpan (TcVariable AnyTypeDomain 0) (TcTupleType (TcUnitType ::: [TcVariable AnyTypeDomain 1]))) `shouldBe`
      Left (show (CannotInferType inferenceTestSpan))

  test "the occurs check accepts a type that contains another variable" $
    resultFromEmptyState (do
      freshTypeVariables [AnyTypeDomain, AnyTypeDomain]
      checkVariableDoesNotOccurInType inferenceTestSpan 0 (TcArrayType (TcVariable AnyTypeDomain 1) 2)) `shouldBe`
      Right ()

  test "the occurs check accepts the variable itself" $
    resultFromEmptyState (do
      freshTypeVariables [AnyTypeDomain]
      checkVariableDoesNotOccurInType inferenceTestSpan 0 (TcVariable AnyTypeDomain 0)) `shouldBe`
      Right ()
