module Compiler.Frontend.TypeChecker.Phases.BodyCheck.Writeback

import Compiler.Helper
import Data.SortedMap

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.OperatorRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.CastRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.AggregateRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ReferenceRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.AssignmentRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ControlFlowRules
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Pass B: writeback
--------------------------------------------------------------------------------

||| Writeback for the body, const initializer or isolated constant expression just
||| checked, in this order: default every open variable that has a default, and report a
||| general variable still open as CannotInferType at its report span; check the recorded
||| `linear` qualifiers, apply each deferred type rule check's rule to its operands' final
||| types, and range-check the integer literals typed by a variable, now that their types
||| are final; commit expression, pattern and binder types, and classify the storage of each
||| binder; then reset the inference state.
export
writeBackInferenceResults : StateT TypeCheckerState (Either CheckFailure) ()
writeBackInferenceResults = do
  openGeneralVariableId <- liftInferenceOperationIntoTypeChecker defaultOpenVariables
  checkerState <- get
  let inferenceState = checkerState.inferenceState
  case openGeneralVariableId of
    Nothing => pure ()
    Just variableId =>
      case lookup variableId inferenceState.anyTypeDomainVariableSpans of
        Just reportSpan => liftTypeError (CannotInferType reportSpan)
        Nothing => unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "general variable " ++ show variableId ++ " has no report span"}
  -- Each list was built by prepending, so reversing it runs its checks in the order they were recorded.
  traverse_ checkRecordedLinearQualifier (reverse inferenceState.linearQualifiers)
  traverse_ checkDeferredTypeRuleCheck (reverse inferenceState.deferredTypeRuleChecks)
  traverse_ rangeCheckRecordedIntegerLiteral (reverse inferenceState.integerLiterals)
  expressionLeafTypes <- traverse convertEntryToLeafType (Data.SortedMap.toList inferenceState.expressionTypes)
  patternLeafTypes <- traverse convertEntryToLeafType (Data.SortedMap.toList inferenceState.patternTypes)
  binderLeafTypes <- traverse convertEntryToLeafType (Data.SortedMap.toList inferenceState.binderTypes)
  modify $ \currentState =>
    { typeTables.expressionTypes := insertFrom expressionLeafTypes currentState.typeTables.expressionTypes
    , typeTables.patternTypes := insertFrom patternLeafTypes currentState.typeTables.patternTypes
    } currentState
  for_ binderLeafTypes $ \(binderSymbolId, binderLeafType) => do
    recordSymbolType binderSymbolId binderLeafType
    recordLocalStorage binderSymbolId binderLeafType
  modify $ \currentState => { inferenceState := emptyInferenceState } currentState
  where
    convertEntryToLeafType : (key, TcType) -> StateT TypeCheckerState (Either CheckFailure) (key, LeafType)
    convertEntryToLeafType (entryKey, entryType) = (entryKey,) <$> liftInferenceOperationIntoTypeChecker (tcTypeToLeafType entryType)

    -- `affine` is not supported yet, so every owned qbit is linear, and the qualifier only
    -- requires an owned qbit in the type.
    checkRecordedLinearQualifier : (SourceSpan, NodeId) -> StateT TypeCheckerState (Either CheckFailure) ()
    checkRecordedLinearQualifier (qualifierSpan, patternNodeId) = do
      checkerState <- get
      case lookup patternNodeId checkerState.inferenceState.patternTypes of
        Nothing => unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "a linear qualifier's pattern has no recorded type"}
        Just patternType => do
          patternLeafType <- liftInferenceOperationIntoTypeChecker (tcTypeToLeafType patternType)
          unless (hasOwnedQbit patternLeafType) $
            liftTypeError (InvalidQuantumQualifier "linear" patternLeafType qualifierSpan)

    -- Every variable has its final type by now, so the operator's own rule decides, and a
    -- deferred diagnostic is the same one the operator would have reported where it was applied.
    checkDeferredTypeRuleCheck : DeferredTypeRuleCheck -> StateT TypeCheckerState (Either CheckFailure) ()
    checkDeferredTypeRuleCheck (DeferredUnaryOperatorCheck operationSpan unaryOperator operandType) =
      case unaryOperator of
        UnaryNegate => ignore (typeNegation operationSpan operandType)
        UnaryLogicalNot => ignore (typeLogicalNot operationSpan operandType)
        UnaryBorrow MutableBorrow => checkMutablyBorrowedTypeHoldsNoQbit operationSpan operandType
        UnaryBorrow SharedBorrow => unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "a shared borrow is never a deferred type rule check"}
        UnaryDereference => ignore (typeDereference operationSpan operandType)
    checkDeferredTypeRuleCheck (DeferredBinaryOperatorCheck operationSpan writtenOperator binaryOperator leftType rightType) =
      if binaryOperator `elem` [BinaryAdd, BinarySubtract, BinaryMultiply, BinaryDivide, BinaryRemainder]
        then ignore (typeArithmeticOperation writtenOperator binaryOperator operationSpan leftType rightType)
        else if binaryOperator `elem` [BinaryShiftLeft, BinaryShiftRight]
          then ignore (typeShiftOperation writtenOperator binaryOperator operationSpan leftType rightType)
          else unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "only arithmetic operators and shifts record a deferred binary operator check"}
    checkDeferredTypeRuleCheck (DeferredCastCheck castSpan sourceType targetLeafType) =
      ignore (typeCast castSpan sourceType targetLeafType)
    -- The literal has the type of its suffix, the type expected of it or the type of its
    -- {float} variable, so its final type is f32, f64 or an angle.
    checkDeferredTypeRuleCheck (DeferredFloatLiteralRangeCheck literalSpan rawLiteralText literalType) = do
      resolvedLiteralType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables literalType)
      case resolvedLiteralType of
        TcPrimitiveType literalPrimitive =>
          case checkFloatLiteralRange literalPrimitive rawLiteralText literalSpan of
            Left typeError => liftTypeError typeError
            Right () => pure ()
        _ => unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "a float literal's final type is not a primitive"}
    checkDeferredTypeRuleCheck (DeferredConditionCheck constructName conditionSpan conditionNodeId conditionType) =
      checkConditionType constructName conditionSpan conditionNodeId conditionType
    checkDeferredTypeRuleCheck (DeferredRepeatedElementCheck elementSpan repeatCount elementType) =
      checkRepeatedElementTypeIsCopyable elementSpan repeatCount elementType
    checkDeferredTypeRuleCheck (DeferredForRangeCheck iterableSpan rangeType elementType) =
      checkForRangeElementType iterableSpan rangeType elementType
    checkDeferredTypeRuleCheck (DeferredUnsizedValueCheck valueSpan valueType) =
      checkValueTypeHoldsNoSliceByValue valueSpan valueType
    checkDeferredTypeRuleCheck (DeferredWriteThroughReferencesCheck targetSpan referenceTypesWrittenThrough) =
      checkWriteThroughReferences targetSpan referenceTypesWrittenThrough
    checkDeferredTypeRuleCheck (DeferredMutableBorrowThroughReferencesCheck borrowSpan referenceTypesBorrowedThrough) =
      checkMutableBorrowThroughReferences borrowSpan referenceTypesBorrowedThrough

    -- The literal's variable has the {integer} domain, so its final type is an integer primitive or bit.
    rangeCheckRecordedIntegerLiteral : (SourceSpan, NodeId, Integer) -> StateT TypeCheckerState (Either CheckFailure) ()
    rangeCheckRecordedIntegerLiteral (literalSpan, literalNodeId, literalValue) = do
      checkerState <- get
      case lookup literalNodeId checkerState.inferenceState.expressionTypes of
        Nothing => unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "a recorded integer literal has no expression type"}
        Just literalType => do
          resolvedLiteralType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables literalType)
          case resolvedLiteralType of
            TcPrimitiveType literalPrimitive =>
              case checkIntegerLiteralRange literalPrimitive literalValue literalSpan of
                Left typeError => liftTypeError typeError
                Right () => pure ()
            _ => unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "an integer literal's final type is not a primitive"}
