module TypeChecker.InferenceVariableTest

import Control.Monad.State
import Data.List
import Data.List1
import Data.SortedMap
import Data.SortedSet
import TestFramework

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.TypeChecker.ConstEval.Values
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.QbitArgumentRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator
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
    OpenGeneralTypeVariable _ => "open general"
    OpenIntegerLiteralVariable => "open integer"
    OpenFloatLiteralVariable => "open float"
    FixedTypeVariable (TcVariable _ otherVariableId) => "merged into " ++ show otherVariableId
    FixedTypeVariable _ => "fixed type"
    OpenQuantumUsage => "open quantum usage"
    FixedQuantumUsage (UnknownQuantumUsage otherVariableId) => "merged into " ++ show otherVariableId
    FixedQuantumUsage (KnownQuantumUsage quantumUsageQualifier) => "fixed quantum usage " ++ show quantumUsageQualifier

-- The operations run over the whole checker state. These tests need only its
-- inference state, so the tables and the other fields start empty.
emptyTypeTables : TypeTables
emptyTypeTables = MkTypeTables empty empty empty empty empty empty empty empty empty empty empty

-- Runs a checker operation from an empty checker state, and returns the final
-- inference state with the result.
runFromEmptyState : StateT TypeCheckerState (Either CheckFailure) a -> Either String (InferenceState, a)
runFromEmptyState checkerOperation =
  let emptyCheckerState =
        MkTypeCheckerState
          {typeTables = emptyTypeTables}
          {inferenceState = emptyInferenceState}
          {topLevelItems = empty}
          {checkedBodies = empty}
          {constExprs = empty}
          {evaluatedConstants = empty}
          {turnsDenominators = []}
  in case runStateT emptyCheckerState checkerOperation of
       Left (Failed typeError) => Left (show typeError)
       Left (Blocked (MkSymbolId symbolNumber)) => Left ("blocked on symbol " ++ show symbolNumber)
       Right (finalCheckerState, operationResult) => Right (finalCheckerState.inferenceState, operationResult)

resultFromEmptyState : StateT TypeCheckerState (Either CheckFailure) a -> Either String a
resultFromEmptyState checkerOperation = snd <$> runFromEmptyState checkerOperation

variableStatesFromEmptyState : StateT TypeCheckerState (Either CheckFailure) a -> Either String (List (Nat, String))
variableStatesFromEmptyState checkerOperation = do
  (finalInferenceState, _) <- runFromEmptyState checkerOperation
  pure (map (\(variableId, variableState) => (variableId, describeVariableState variableState))
            (Data.SortedMap.toList finalInferenceState.inferenceVariables))

freshTypeVariables : List TypeVariableDomain -> StateT TypeCheckerState (Either CheckFailure) ()
freshTypeVariables variableDomains = traverse_ (freshTypeVariable inferenceTestSpan) variableDomains

typesOfTwoMergedVariablesAfterDefaulting : (idOfVariableDefaultingToNever : Nat) -> Either String (Maybe Nat, List LeafType)
typesOfTwoMergedVariablesAfterDefaulting idOfVariableDefaultingToNever =
  resultFromEmptyState $ do
    freshTypeVariables [GeneralTypeDomain, GeneralTypeDomain]
    recordVariableDefaultsToNever idOfVariableDefaultingToNever
    unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcVariable GeneralTypeDomain 1)
    openGeneralVariableId <- defaultOpenVariables
    variableTypes <- traverse tcTypeToLeafType [TcVariable GeneralTypeDomain 0, TcVariable GeneralTypeDomain 1]
    pure (openGeneralVariableId, variableTypes)

||| Merges a variable for an indexing's result with another variable, then gives them a slice type.
sliceTypeOfTwoMergedVariables : (makeOtherVariable : StateT TypeCheckerState (Either CheckFailure) TcType) -> (indexingResultIsMergedFirst : Bool) -> Either String LeafType
sliceTypeOfTwoMergedVariables makeOtherVariable indexingResultIsMergedFirst =
  resultFromEmptyState $ do
    indexingResultType <- freshTypeVariableThatMayBecomeSlice inferenceTestSpan
    otherType <- makeOtherVariable
    if indexingResultIsMergedFirst
      then unify inferenceTestSpan indexingResultType otherType
      else unify inferenceTestSpan otherType indexingResultType
    unify inferenceTestSpan indexingResultType (TcSliceType (TcPrimitiveType TypPrimI32))
    tcTypeToLeafType otherType

qbitWithUnknownQuantumUsage : (quantumUsageVariableId : Nat) -> TcType
qbitWithUnknownQuantumUsage quantumUsageVariableId =
  TcQuantumQualifiedType (UnknownQuantumUsage quantumUsageVariableId) (TcPrimitiveType TypPrimQbit)

linearQbitType : TcType
linearQbitType = TcQuantumQualifiedType (KnownQuantumUsage QuantumUsageLinear) (TcPrimitiveType TypPrimQbit)

affineQbitType : TcType
affineQbitType = TcQuantumQualifiedType (KnownQuantumUsage QuantumUsageAffine) (TcPrimitiveType TypPrimQbit)

tcPairOf : (firstComponentType : TcType) -> (secondComponentType : TcType) -> TcType
tcPairOf firstComponentType secondComponentType = TcTupleType (firstComponentType ::: [secondComponentType])

openVariable : TcType
openVariable = TcVariable GeneralTypeDomain 0

i32Type : LeafType
i32Type = LeafPrimitiveType TypPrimI32

f64Type : LeafType
f64Type = LeafPrimitiveType TypPrimF64

u8Type : LeafType
u8Type = LeafPrimitiveType TypPrimU8

typeMismatchMessage : LeafType -> LeafType -> String
typeMismatchMessage expectedType actualType = show (TypeMismatch (leafTypeToTcType expectedType) (leafTypeToTcType actualType) inferenceTestSpan)

export
runInferenceVariableTests : IO Bool
runInferenceVariableTests = runTests $ Test.do

  -- Fresh variables

  test "fresh variables are open, numbered in creation order" $
    variableStatesFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, IntegerLiteralDomain, FloatLiteralDomain]
      freshQuantumUsageVariable) `shouldBe`
      Right [(0, "open general"), (1, "open integer"), (2, "open float"), (3, "open quantum usage")]

  -- Where an open general variable is reported

  test "an open general variable that no let's type holds is reported at the node that created it" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain]
      ignore (freshTypeVariable secondInferenceTestSpan GeneralTypeDomain)
      recordLetBindingType inferenceTestSpan (TcVariable GeneralTypeDomain 0)
      showSourceSpan <$> reportSpanOfOpenGeneralVariable 1) `shouldBe`
      Right (showSourceSpan secondInferenceTestSpan)

  test "an open general variable is reported at a let whose type came to hold it only later" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, GeneralTypeDomain]
      recordLetBindingType secondInferenceTestSpan (TcVariable GeneralTypeDomain 0)
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcArrayType (TcVariable GeneralTypeDomain 1) 0)
      showSourceSpan <$> reportSpanOfOpenGeneralVariable 1) `shouldBe`
      Right (showSourceSpan secondInferenceTestSpan)

  -- The first `let` only refers to variable 0 or names it in a function type; the second
  -- holds it by value.
  test "an open variable that would become a slice is reported at the first let that holds it by value" $
    map (\(typeOfFirstLet, typeOfSecondLet) =>
          resultFromEmptyState (do
            freshTypeVariables [GeneralTypeDomain]
            recordLetBindingType inferenceTestSpan typeOfFirstLet
            recordLetBindingType secondInferenceTestSpan typeOfSecondLet
            showSourceSpan <$> reportSpanOfUnsizedGeneralVariable 0))
      [ (TcReferenceType SharedBorrow openVariable, openVariable)
      , (TcReferenceType SharedBorrow openVariable, TcTupleType (TcUnitType ::: [openVariable]))
      , (TcReferenceType SharedBorrow openVariable, TcArrayType openVariable 2)
      , (TcReferenceType SharedBorrow openVariable, TcRangeType FullRange openVariable)
      , (TcReferenceType MutableBorrow openVariable, TcTupleType (TcArrayType openVariable 2 ::: []))
      , (TcFunctionType EffectClassical [] [openVariable] openVariable, TcTupleType (TcUnitType ::: [openVariable])) ]
      `shouldBe` replicate 6 (Right (showSourceSpan secondInferenceTestSpan))

  test "an open variable that would become a slice and that lets only refer to is reported at the first of them" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain]
      recordLetBindingType inferenceTestSpan TcUnitType
      recordLetBindingType secondInferenceTestSpan (TcReferenceType SharedBorrow openVariable)
      showSourceSpan <$> reportSpanOfUnsizedGeneralVariable 0) `shouldBe`
      Right (showSourceSpan secondInferenceTestSpan)

  test "an open variable that would become a slice and that several lets hold by value is reported at the first of them" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain]
      recordLetBindingType secondInferenceTestSpan openVariable
      recordLetBindingType inferenceTestSpan (TcTupleType (TcUnitType ::: [openVariable]))
      showSourceSpan <$> reportSpanOfUnsizedGeneralVariable 0) `shouldBe`
      Right (showSourceSpan secondInferenceTestSpan)

  -- Unifying a variable with itself

  test "unifying a type variable with itself leaves it open" $
    variableStatesFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain]
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcVariable GeneralTypeDomain 0)) `shouldBe`
      Right [(0, "open general")]

  test "unifying two type variables that are already merged changes nothing" $
    variableStatesFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, GeneralTypeDomain]
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcVariable GeneralTypeDomain 1)
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 1) (TcVariable GeneralTypeDomain 0)) `shouldBe`
      Right [(0, "open general"), (1, "merged into 0")]

  test "unifying a qualified qbit with itself leaves its quantum usage variable open" $
    variableStatesFromEmptyState (do
      _ <- freshQuantumUsageVariable
      unify inferenceTestSpan (qbitWithUnknownQuantumUsage 0) (qbitWithUnknownQuantumUsage 0)) `shouldBe`
      Right [(0, "open quantum usage")]

  -- A general variable merged with a literal variable

  test "a general variable is merged into an integer literal variable, on either side of the unification" $
    ( variableStatesFromEmptyState (do
        freshTypeVariables [GeneralTypeDomain, IntegerLiteralDomain]
        unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcVariable IntegerLiteralDomain 1))
    , variableStatesFromEmptyState (do
        freshTypeVariables [GeneralTypeDomain, IntegerLiteralDomain]
        unify inferenceTestSpan (TcVariable IntegerLiteralDomain 1) (TcVariable GeneralTypeDomain 0)) ) `shouldBe`
      ( Right [(0, "merged into 1"), (1, "open integer")]
      , Right [(0, "merged into 1"), (1, "open integer")] )

  test "a general variable is merged into a float literal variable, on either side of the unification" $
    ( variableStatesFromEmptyState (do
        freshTypeVariables [FloatLiteralDomain, GeneralTypeDomain]
        unify inferenceTestSpan (TcVariable GeneralTypeDomain 1) (TcVariable FloatLiteralDomain 0))
    , variableStatesFromEmptyState (do
        freshTypeVariables [FloatLiteralDomain, GeneralTypeDomain]
        unify inferenceTestSpan (TcVariable FloatLiteralDomain 0) (TcVariable GeneralTypeDomain 1)) ) `shouldBe`
      ( Right [(0, "open float"), (1, "merged into 0")]
      , Right [(0, "open float"), (1, "merged into 0")] )

  test "a general variable merged into an integer literal variable defaults to i32" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, IntegerLiteralDomain]
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcVariable IntegerLiteralDomain 1)
      openGeneralVariableId <- defaultOpenVariables
      generalVariableType <- tcTypeToLeafType (TcVariable GeneralTypeDomain 0)
      pure (openGeneralVariableId, generalVariableType)) `shouldBe`
      Right (Nothing, i32Type)

  -- A general variable later fixed to a type

  test "a general variable unified with u8 is fixed to u8" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain]
      unify inferenceTestSpan (TcPrimitiveType TypPrimU8) (TcVariable GeneralTypeDomain 0)
      tcTypeToLeafType (TcVariable GeneralTypeDomain 0)) `shouldBe`
      Right u8Type

  test "a general variable merged into an integer literal variable and later unified with u8 fixes both to u8" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, IntegerLiteralDomain]
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcVariable IntegerLiteralDomain 1)
      unify inferenceTestSpan (TcPrimitiveType TypPrimU8) (TcVariable GeneralTypeDomain 0)
      openGeneralVariableId <- defaultOpenVariables
      variableTypes <- traverse tcTypeToLeafType [TcVariable GeneralTypeDomain 0, TcVariable IntegerLiteralDomain 1]
      pure (openGeneralVariableId, variableTypes)) `shouldBe`
      Right (Nothing, [u8Type, u8Type])

  test "a general variable merged into an integer literal variable cannot later be fixed to bool" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, IntegerLiteralDomain]
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcVariable IntegerLiteralDomain 1)
      unify inferenceTestSpan (TcPrimitiveType TypPrimBool) (TcVariable GeneralTypeDomain 0)) `shouldBe`
      Left (typeMismatchMessage (LeafPrimitiveType TypPrimBool) i32Type)

  test "a variable resolves through every variable it was merged into" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, GeneralTypeDomain, GeneralTypeDomain]
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 1) (TcVariable GeneralTypeDomain 2)
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcVariable GeneralTypeDomain 1)
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcPrimitiveType TypPrimU8)
      tcTypeToLeafType (TcArrayType (TcVariable GeneralTypeDomain 2) 3)) `shouldBe`
      Right (LeafArrayType u8Type 3)

  test "a variable fixed to a type that holds an open variable follows that variable" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, GeneralTypeDomain]
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcArrayType (TcVariable GeneralTypeDomain 1) 3)
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 1) (TcPrimitiveType TypPrimU8)
      tcTypeToLeafType (TcVariable GeneralTypeDomain 0)) `shouldBe`
      Right (LeafArrayType u8Type 3)

  -- {integer} against {float}

  test "a variable that an earlier component fixed is followed in a later one, and so is a variable in its type" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, GeneralTypeDomain]
      unify inferenceTestSpan
        (TcTupleType (TcVariable GeneralTypeDomain 0 ::: [TcVariable GeneralTypeDomain 0]))
        (TcTupleType (tcPairOf (TcVariable GeneralTypeDomain 1) (TcVariable GeneralTypeDomain 1) ::: [tcPairOf (TcPrimitiveType TypPrimU8) (TcPrimitiveType TypPrimU8)]))
      traverse tcTypeToLeafType [TcVariable GeneralTypeDomain 0, TcVariable GeneralTypeDomain 1]) `shouldBe`
      Right [LeafTupleType (u8Type ::: [u8Type]), u8Type]

  test "a later component that does not fit the variables that earlier ones fixed is a type mismatch" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, GeneralTypeDomain]
      typesMatch <- unifyAndReturnWhetherTypesMatch inferenceTestSpan False
        (TcTupleType (TcVariable GeneralTypeDomain 0 ::: [TcVariable GeneralTypeDomain 0]))
        (TcTupleType (tcPairOf (TcVariable GeneralTypeDomain 1) (TcVariable GeneralTypeDomain 1) ::: [tcPairOf (TcPrimitiveType TypPrimU8) (TcPrimitiveType TypPrimBool)]))
      firstVariableType <- tcTypeToLeafType (TcVariable GeneralTypeDomain 0)
      pure (typesMatch, firstVariableType)) `shouldBe`
      Right (False, LeafTupleType (u8Type ::: [u8Type]))

  test "an expected integer literal variable against an actual float literal variable is a type mismatch" $
    resultFromEmptyState (do
      freshTypeVariables [IntegerLiteralDomain, FloatLiteralDomain]
      unify inferenceTestSpan (TcVariable IntegerLiteralDomain 0) (TcVariable FloatLiteralDomain 1)) `shouldBe`
      Left (typeMismatchMessage i32Type f64Type)

  test "an expected float literal variable against an actual integer literal variable is a type mismatch" $
    resultFromEmptyState (do
      freshTypeVariables [IntegerLiteralDomain, FloatLiteralDomain]
      unify inferenceTestSpan (TcVariable FloatLiteralDomain 1) (TcVariable IntegerLiteralDomain 0)) `shouldBe`
      Left (typeMismatchMessage f64Type i32Type)

  test "a general variable merged into an integer literal variable clashes with a float literal variable" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, IntegerLiteralDomain, FloatLiteralDomain]
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcVariable IntegerLiteralDomain 1)
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcVariable FloatLiteralDomain 2)) `shouldBe`
      Left (typeMismatchMessage i32Type f64Type)

  -- Which of several merged variables stays open

  test "of two merged variables of one domain, the first created one stays open in either order" $
    ( variableStatesFromEmptyState (do
        freshTypeVariables [GeneralTypeDomain, GeneralTypeDomain]
        unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcVariable GeneralTypeDomain 1))
    , variableStatesFromEmptyState (do
        freshTypeVariables [GeneralTypeDomain, GeneralTypeDomain]
        unify inferenceTestSpan (TcVariable GeneralTypeDomain 1) (TcVariable GeneralTypeDomain 0)) ) `shouldBe`
      ( Right [(0, "open general"), (1, "merged into 0")]
      , Right [(0, "open general"), (1, "merged into 0")] )

  test "a variable created before two merged variables stays open when it is merged with them" $
    variableStatesFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, GeneralTypeDomain, GeneralTypeDomain]
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 1) (TcVariable GeneralTypeDomain 2)
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 2) (TcVariable GeneralTypeDomain 0)) `shouldBe`
      Right [(0, "open general"), (1, "merged into 0"), (2, "merged into 1")]

  test "unifying two variables that were merged into others merges the open ones" $
    variableStatesFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, GeneralTypeDomain, GeneralTypeDomain, GeneralTypeDomain]
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcVariable GeneralTypeDomain 1)
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 2) (TcVariable GeneralTypeDomain 3)
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 1) (TcVariable GeneralTypeDomain 3)) `shouldBe`
      Right [(0, "open general"), (1, "merged into 0"), (2, "merged into 0"), (3, "merged into 2")]

  test "resolving a variable fixes every variable on the way directly to the open one" $
    variableStatesFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, GeneralTypeDomain, GeneralTypeDomain, GeneralTypeDomain]
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 3) (TcVariable GeneralTypeDomain 2)
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 2) (TcVariable GeneralTypeDomain 1)
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 1) (TcVariable GeneralTypeDomain 0)
      resolveTcTypeThroughFixedVariables (TcVariable GeneralTypeDomain 3)) `shouldBe`
      Right [(0, "open general"), (1, "merged into 0"), (2, "merged into 0"), (3, "merged into 0")]

  -- Merged quantum usage variables

  test "unifying two qbits of unknown quantum usage merges their quantum usage variables" $
    variableStatesFromEmptyState (do
      _ <- freshQuantumUsageVariable
      _ <- freshQuantumUsageVariable
      unify inferenceTestSpan (qbitWithUnknownQuantumUsage 0) (qbitWithUnknownQuantumUsage 1)) `shouldBe`
      Right [(0, "open quantum usage"), (1, "merged into 0")]

  test "resolving a quantum usage variable fixes every variable on the way directly to the open one" $
    variableStatesFromEmptyState (do
      _ <- traverse (\_ => freshQuantumUsageVariable) [the Nat 0, 1, 2, 3]
      unify inferenceTestSpan (qbitWithUnknownQuantumUsage 2) (qbitWithUnknownQuantumUsage 3)
      unify inferenceTestSpan (qbitWithUnknownQuantumUsage 1) (qbitWithUnknownQuantumUsage 2)
      unify inferenceTestSpan (qbitWithUnknownQuantumUsage 0) (qbitWithUnknownQuantumUsage 1)
      resolveTcTypeThroughFixedVariables (qbitWithUnknownQuantumUsage 3)) `shouldBe`
      Right [(0, "open quantum usage"), (1, "merged into 0"), (2, "merged into 0"), (3, "merged into 0")]

  test "fixing one of two merged quantum usage variables fixes both" $
    resultFromEmptyState (do
      _ <- freshQuantumUsageVariable
      _ <- freshQuantumUsageVariable
      unify inferenceTestSpan (qbitWithUnknownQuantumUsage 0) (qbitWithUnknownQuantumUsage 1)
      unify inferenceTestSpan
        (TcQuantumQualifiedType (KnownQuantumUsage QuantumUsageAffine) (TcPrimitiveType TypPrimQbit))
        (qbitWithUnknownQuantumUsage 1)
      traverse tcTypeToLeafType [qbitWithUnknownQuantumUsage 0, qbitWithUnknownQuantumUsage 1]) `shouldBe`
      Right [ LeafQuantumQualifiedType QuantumUsageAffine (LeafPrimitiveType TypPrimQbit)
            , LeafQuantumQualifiedType QuantumUsageAffine (LeafPrimitiveType TypPrimQbit)
            ]

  test "the quantum usages of qubits behind a reference are not compared, except in a function's signature" $
    map (\(expectedReferencedType, actualReferencedType) =>
          resultFromEmptyState (unifyAndReturnWhetherTypesMatch inferenceTestSpan False
            (TcReferenceType SharedBorrow expectedReferencedType)
            (TcReferenceType SharedBorrow actualReferencedType)))
      [ (linearQbitType, affineQbitType)
      , (TcTupleType (linearQbitType ::: []), TcTupleType (affineQbitType ::: []))
      , (linearQbitType, TcPrimitiveType TypPrimQbit)
      , (TcPrimitiveType TypPrimQbit, linearQbitType)
      , (TcFunctionType EffectClassical [] [linearQbitType] TcUnitType, TcFunctionType EffectClassical [] [affineQbitType] TcUnitType)
      , (TcFunctionType EffectClassical [] [] linearQbitType, TcFunctionType EffectClassical [] [] affineQbitType) ]
      `shouldBe` [Right True, Right True, Right True, Right True, Right False, Right False]

  test "two gate types are the same when their counts and effects are, and no gate type is a function type" $
    map (\actualType => resultFromEmptyState (unifyAndReturnWhetherTypesMatch inferenceTestSpan False (TcGateType 1 2 EffectUnitary) actualType))
      [ TcGateType 1 2 EffectUnitary, TcGateType 0 2 EffectUnitary, TcGateType 1 1 EffectUnitary, TcGateType 1 2 EffectUncompsafe
      , gateFunctionType EffectUnitary [TcPrimitiveType TypPrimAngle64] [linearQbitType, linearQbitType] ]
      `shouldBe` [Right True, Right False, Right False, Right False, Right False]

  test "an owned qubit parameter of a gate takes the quantum usage of its argument" $
    map (\argumentType =>
          resultFromEmptyState (do
            parameterType <- qbitParameterTypeForPassing ByValue
            unify inferenceTestSpan parameterType argumentType
            tcTypeToLeafType parameterType))
      [linearQbitType, affineQbitType]
      `shouldBe`
      [ Right (LeafQuantumQualifiedType QuantumUsageLinear (LeafPrimitiveType TypPrimQbit))
      , Right (LeafQuantumQualifiedType QuantumUsageAffine (LeafPrimitiveType TypPrimQbit)) ]

  test "writeback keeps the counts and the effect of a gate type" $
    resultFromEmptyState (tcTypeToLeafType (leafTypeToTcType (LeafGateType 1 2 EffectUncompsafe)))
      `shouldBe` Right (LeafGateType 1 2 EffectUncompsafe)

  test "a variable fixed behind a reference gives each qubit its value holds a quantum usage of its own to decide" $
    map (\typeAroundQbit =>
          resultFromEmptyState (do
            freshTypeVariables [GeneralTypeDomain]
            unify inferenceTestSpan (TcReferenceType SharedBorrow openVariable) (TcReferenceType SharedBorrow (typeAroundQbit (TcPrimitiveType TypPrimQbit)))
            unifyAndReturnWhetherTypesMatch inferenceTestSpan False (typeAroundQbit linearQbitType) openVariable))
      [ id
      , \qbitType => TcTupleType (TcUnitType ::: [qbitType])
      , \qbitType => TcArrayType qbitType 2
      , \qbitType => TcRangeType FullRange qbitType ]
      `shouldBe` [Right True, Right True, Right True, Right True]

  test "merged quantum usage variables default together to linear" $
    resultFromEmptyState (do
      _ <- freshQuantumUsageVariable
      _ <- freshQuantumUsageVariable
      unify inferenceTestSpan (qbitWithUnknownQuantumUsage 0) (qbitWithUnknownQuantumUsage 1)
      _ <- defaultOpenVariables
      traverse tcTypeToLeafType [qbitWithUnknownQuantumUsage 0, qbitWithUnknownQuantumUsage 1]) `shouldBe`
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
      freshTypeVariables [IntegerLiteralDomain, GeneralTypeDomain, FloatLiteralDomain, GeneralTypeDomain]
      defaultOpenVariables) `shouldBe`
      Right (Just 1)

  test "defaulting leaves the states of general variables unchanged" $
    variableStatesFromEmptyState (do
      freshTypeVariables [IntegerLiteralDomain, GeneralTypeDomain]
      _ <- freshQuantumUsageVariable
      defaultOpenVariables) `shouldBe`
      Right [(0, "fixed type"), (1, "open general"), (2, "fixed quantum usage linear")]

  -- Variables that default to `!`

  test "defaulting fixes an open general variable that was given to a value of type `!` to `!`" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, GeneralTypeDomain]
      recordVariableDefaultsToNever 0
      openGeneralVariableId <- defaultOpenVariables
      defaultedType <- tcTypeToLeafType (TcVariable GeneralTypeDomain 0)
      pure (openGeneralVariableId, defaultedType)) `shouldBe`
      Right (Just 1, LeafNeverType)

  test "a variable that defaults to `!` keeps the type it was fixed to before" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain]
      recordVariableDefaultsToNever 0
      unify inferenceTestSpan (TcPrimitiveType TypPrimU8) (TcVariable GeneralTypeDomain 0)
      openGeneralVariableId <- defaultOpenVariables
      variableType <- tcTypeToLeafType (TcVariable GeneralTypeDomain 0)
      pure (openGeneralVariableId, variableType)) `shouldBe`
      Right (Nothing, u8Type)

  test "of two merged general variables, either one makes both default to `!`" $
    (typesOfTwoMergedVariablesAfterDefaulting 0, typesOfTwoMergedVariablesAfterDefaulting 1) `shouldBe`
      ( Right (Nothing, [LeafNeverType, LeafNeverType])
      , Right (Nothing, [LeafNeverType, LeafNeverType]) )

  test "two merged variables may become a slice only when both could" $
    ( sliceTypeOfTwoMergedVariables (freshTypeVariableThatMayBecomeSlice inferenceTestSpan) True
    , sliceTypeOfTwoMergedVariables (freshTypeVariableThatMayBecomeSlice inferenceTestSpan) False
    , sliceTypeOfTwoMergedVariables (freshTypeVariable inferenceTestSpan GeneralTypeDomain) True
    , sliceTypeOfTwoMergedVariables (freshTypeVariable inferenceTestSpan GeneralTypeDomain) False
    ) `shouldBe`
      ( Right (LeafSliceType i32Type)
      , Right (LeafSliceType i32Type)
      , Left (show (UnsizedValue (TcSliceType (TcPrimitiveType TypPrimI32)) inferenceTestSpan))
      , Left (show (UnsizedValue (TcSliceType (TcPrimitiveType TypPrimI32)) inferenceTestSpan))
      )

  test "a variable that may not become a slice keeps a later one that could from becoming one" $
    resultFromEmptyState (do
      sizedType <- freshTypeVariable inferenceTestSpan GeneralTypeDomain
      indexingResultType <- freshTypeVariableThatMayBecomeSlice inferenceTestSpan
      unify inferenceTestSpan sizedType indexingResultType
      unify inferenceTestSpan indexingResultType (TcSliceType (TcPrimitiveType TypPrimI32))) `shouldBe`
      Left (show (UnsizedValue (TcSliceType (TcPrimitiveType TypPrimI32)) inferenceTestSpan))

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
      freshTypeVariables [GeneralTypeDomain]
      ignore (openTypeIfNever inferenceTestSpan (TcVariable GeneralTypeDomain 0))
      openedTuple <- openTypeIfNever inferenceTestSpan (TcTupleType (TcNeverType ::: []))
      openGeneralVariableId <- defaultOpenVariables
      tupleType <- tcTypeToLeafType openedTuple
      pure (openGeneralVariableId, tupleType)) `shouldBe`
      Right (Just 0, LeafTupleType (LeafNeverType ::: []))

  test "an error shows every open part that has a default as its default, without deciding it" $
    ( resultFromEmptyState (do
        freshTypeVariables [GeneralTypeDomain, IntegerLiteralDomain]
        recordVariableDefaultsToNever 0
        show <$> typeToShowInError (TcTupleType (TcVariable GeneralTypeDomain 0 ::: [TcVariable IntegerLiteralDomain 1])))
    , variableStatesFromEmptyState (do
        freshTypeVariables [GeneralTypeDomain, IntegerLiteralDomain]
        recordVariableDefaultsToNever 0
        typeToShowInError (TcVariable GeneralTypeDomain 0)) ) `shouldBe`
      ( Right "(!, i32)"
      , Right [(0, "open general"), (1, "open integer")] )

  test "an error shows an open part that has no default as `_`" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain]
      show <$> typeToShowInError (TcArrayType (TcVariable GeneralTypeDomain 0) 2)) `shouldBe`
      Right "[_; 2]"

  -- The occurs check

  test "a variable inside its own array type is an infinite type" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain]
      checkVariableDoesNotOccurInType inferenceTestSpan 0 (TcArrayType (TcVariable GeneralTypeDomain 0) 2)) `shouldBe`
      Left (show (CannotInferType inferenceTestSpan))

  test "a variable inside its own function type is an infinite type" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain]
      checkVariableDoesNotOccurInType inferenceTestSpan 0 (TcFunctionType EffectClassical [] [TcVariable GeneralTypeDomain 0] TcUnitType)) `shouldBe`
      Left (show (CannotInferType inferenceTestSpan))

  test "the occurs check finds a variable merged with the one being fixed" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, GeneralTypeDomain]
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcVariable GeneralTypeDomain 1)
      unify inferenceTestSpan (TcVariable GeneralTypeDomain 0) (TcTupleType (TcUnitType ::: [TcVariable GeneralTypeDomain 1]))) `shouldBe`
      Left (show (CannotInferType inferenceTestSpan))

  test "the occurs check accepts a type that contains another variable" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain, GeneralTypeDomain]
      checkVariableDoesNotOccurInType inferenceTestSpan 0 (TcArrayType (TcVariable GeneralTypeDomain 1) 2)) `shouldBe`
      Right ()

  test "the occurs check accepts the variable itself" $
    resultFromEmptyState (do
      freshTypeVariables [GeneralTypeDomain]
      checkVariableDoesNotOccurInType inferenceTestSpan 0 (TcVariable GeneralTypeDomain 0)) `shouldBe`
      Right ()
