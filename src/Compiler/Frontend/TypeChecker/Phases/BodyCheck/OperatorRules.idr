module Compiler.Frontend.TypeChecker.Phases.BodyCheck.OperatorRules

import Compiler.Helper
import Data.Maybe
import Data.SortedMap

import Control.Monad.State
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Pass B: unary operators
--------------------------------------------------------------------------------

export
reportInvalidUnaryOperand : UnaryOperator -> (operationSpan : SourceSpan) -> (resolvedOperandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportInvalidUnaryOperand unaryOperator operationSpan resolvedOperandType = do
  checkerState <- get
  case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedOperandType of
    Just operandLeafType => liftTypeError (InvalidUnaryOperand (show unaryOperator) operandLeafType operationSpan)
    Nothing => liftTypeError (CannotInferType operationSpan)

||| The referent an operator reads through a reference: a classical primitive, or an
||| {integer} or {float} variable; checkOperandTypeCanBeInferred has already rejected an
||| open general one. Leaf's `&qbit` is exclusive, not shared, so a qubit is not read
||| through. Any other referent is not read through, and the operator rejects the
||| reference itself.
export
primitiveReadThroughReference : (resolvedReferencedType : TcType) -> Maybe TcType
primitiveReadThroughReference resolvedReferencedType =
  case resolvedReferencedType of
    TcPrimitiveType TypPrimQbit => Nothing
    TcPrimitiveType _ => Just resolvedReferencedType
    TcVariable _ => Just resolvedReferencedType
    _ => Nothing

||| Following Rust's operator implementations for references to primitives, an arithmetic,
||| bitwise, shift or unary operator reads through a shared reference to a primitive:
||| `r + 1` with `r: &i32` adds two `i32`s. The operator's rule, its deferred check and its
||| diagnostics then see the primitive, never the reference, since writeback expects the
||| final type of a recorded operand to be a primitive. A mutable reference is not read
||| through, as in Rust.
operandTypeReadThroughSharedReference : (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
operandTypeReadThroughSharedReference operandType = do
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences operandType)
  case resolvedOperandType of
    TcReferenceType SharedBorrow referencedType => pure (fromMaybe operandType (primitiveReadThroughReference referencedType))
    _ => pure operandType

||| `-e` has the type of `e`, which must be a signed integer, a float or an angle: `param`
||| is an opaque symbolic angle with no operators. Every type a {float} variable can take
||| is negatable. An {integer} variable may still become unsigned or bit, so the negation
||| is recorded and checked at writeback, once the variable's type is final. `-r` reads
||| through a shared reference to a primitive.
export
typeNegation : (negationSpan : SourceSpan) -> (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeNegation negationSpan operandType = do
  checkOperandTypeCanBeInferred operandType
  operandValueType <- operandTypeReadThroughSharedReference operandType
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences operandValueType)
  case resolvedOperandType of
    TcPrimitiveType operandPrimitive =>
      if isSignedInteger operandPrimitive || (operandPrimitive `elem` [TypPrimF32, TypPrimF64, TypPrimAngle32, TypPrimAngle64])
        then pure resolvedOperandType
        else reportInvalidUnaryOperand UnaryNegate negationSpan resolvedOperandType
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable IntegerLiteralDomain => do
          recordDeferredTypeRuleCheck (DeferredUnaryOperatorCheck negationSpan UnaryNegate resolvedOperandType)
          pure resolvedOperandType
        OpenTypeVariable FloatLiteralDomain => pure resolvedOperandType
        _ => unreachable __FILE__ {function = "typeNegation"} {reason = "type variable " ++ show rootId ++ " is not an open literal root after the operand check"}
    _ => reportInvalidUnaryOperand UnaryNegate negationSpan resolvedOperandType

||| `!e` has the type of `e`: it negates a bool, flips a bit (`!0` is `1`, a bit) and
||| complements an integer. `param` is an opaque symbolic angle with no operators. Every
||| type an {integer} variable can take accepts `!`, and no type a {float} variable can take does.
||| `!r` reads through a shared reference to a primitive.
export
typeLogicalNot : (logicalNotSpan : SourceSpan) -> (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeLogicalNot logicalNotSpan operandType = do
  checkOperandTypeCanBeInferred operandType
  operandValueType <- operandTypeReadThroughSharedReference operandType
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences operandValueType)
  case resolvedOperandType of
    TcPrimitiveType operandPrimitive =>
      if operandPrimitive == TypPrimBool || operandPrimitive == TypPrimBit || isJust (integerBitWidth operandPrimitive)
        then pure resolvedOperandType
        else reportInvalidUnaryOperand UnaryLogicalNot logicalNotSpan resolvedOperandType
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable IntegerLiteralDomain => pure resolvedOperandType
        OpenTypeVariable FloatLiteralDomain => reportInvalidUnaryOperand UnaryLogicalNot logicalNotSpan resolvedOperandType
        _ => unreachable __FILE__ {function = "typeLogicalNot"} {reason = "type variable " ++ show rootId ++ " is not an open literal root after the operand check"}
    _ => reportInvalidUnaryOperand UnaryLogicalNot logicalNotSpan resolvedOperandType

--------------------------------------------------------------------------------
-- Pass B: binary operators
--------------------------------------------------------------------------------

||| The diagnostic shows the operator as written: `+` for `a + b`, `+=` for `x += b`.
export
reportInvalidBinaryOperands : (writtenOperator : String) -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportInvalidBinaryOperands writtenOperator operationSpan leftType rightType = do
  resolvedLeftType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences leftType)
  resolvedRightType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences rightType)
  checkerState <- get
  let inferenceVariables = checkerState.inferenceState.inferenceVariables
  case (resolvedTcTypeToDiagnosticLeafType inferenceVariables resolvedLeftType,
        resolvedTcTypeToDiagnosticLeafType inferenceVariables resolvedRightType) of
    (Just leftLeafType, Just rightLeafType) => liftTypeError (InvalidBinaryOperands writtenOperator leftLeafType rightLeafType operationSpan)
    _ => liftTypeError (CannotInferType operationSpan)

||| `a + b`, `a - b`, `a * b`, `a / b` and `a % b` need operands of one type, the result's
||| type: nothing converts implicitly, so `i32 + i64` and `usize + u64` are
||| InvalidBinaryOperands. Integers and floats take all five operators; angles take `+`
||| and `-` only; `bit`, `bool`, `param` and every other type take none. An {integer}
||| variable may still become `bit`, and a {float} variable under `*`, `/` or `%` may still
||| become an angle, so those operations are recorded and checked at writeback. Each
||| operand reads through a shared reference to a primitive.
export
typeArithmeticOperation : (writtenOperator : String) -> BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeArithmeticOperation writtenOperator arithmeticOperator operationSpan leftType rightType = do
  checkOperandTypeCanBeInferred leftType
  checkOperandTypeCanBeInferred rightType
  leftValueType <- operandTypeReadThroughSharedReference leftType
  rightValueType <- operandTypeReadThroughSharedReference rightType
  operandTypesMatch <- unifyAndReturnWhetherTypesMatch operationSpan False leftValueType rightValueType
  unless operandTypesMatch $ reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences leftValueType)
  case resolvedOperandType of
    TcPrimitiveType operandPrimitive =>
      if isJust (integerBitWidth operandPrimitive)
           || (operandPrimitive `elem` [TypPrimF32, TypPrimF64])
           || ((operandPrimitive `elem` [TypPrimAngle32, TypPrimAngle64]) && (arithmeticOperator `elem` [BinaryAdd, BinarySubtract]))
        then pure resolvedOperandType
        else reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable IntegerLiteralDomain => do
          recordDeferredTypeRuleCheck (DeferredBinaryOperatorCheck operationSpan writtenOperator arithmeticOperator leftValueType rightValueType)
          pure resolvedOperandType
        OpenTypeVariable FloatLiteralDomain => do
          unless (arithmeticOperator `elem` [BinaryAdd, BinarySubtract]) $
            recordDeferredTypeRuleCheck (DeferredBinaryOperatorCheck operationSpan writtenOperator arithmeticOperator leftValueType rightValueType)
          pure resolvedOperandType
        _ => unreachable __FILE__ {function = "typeArithmeticOperation"} {reason = "type variable " ++ show rootId ++ " is not an open literal root after the operand checks"}
    _ => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType

||| `a & b`, `a | b` and `a ^ b` need operands of one type, the result's type, which must
||| be an integer, `bool` or `bit`. Every type an {integer} variable can take accepts them,
||| and no type a {float} variable can take does, so nothing is deferred. Each operand
||| reads through a shared reference to a primitive.
export
typeBitwiseOperation : (writtenOperator : String) -> BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeBitwiseOperation writtenOperator bitwiseOperator operationSpan leftType rightType = do
  checkOperandTypeCanBeInferred leftType
  checkOperandTypeCanBeInferred rightType
  leftValueType <- operandTypeReadThroughSharedReference leftType
  rightValueType <- operandTypeReadThroughSharedReference rightType
  operandTypesMatch <- unifyAndReturnWhetherTypesMatch operationSpan False leftValueType rightValueType
  unless operandTypesMatch $ reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences leftValueType)
  case resolvedOperandType of
    TcPrimitiveType operandPrimitive =>
      if isJust (integerBitWidth operandPrimitive) || (operandPrimitive `elem` [TypPrimBool, TypPrimBit])
        then pure resolvedOperandType
        else reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable IntegerLiteralDomain => pure resolvedOperandType
        OpenTypeVariable FloatLiteralDomain => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
        _ => unreachable __FILE__ {function = "typeBitwiseOperation"} {reason = "type variable " ++ show rootId ++ " is not an open literal root after the operand checks"}
    _ => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType

||| `a && b` and `a || b` need two `bool` operands and are `bool`; `bit` is not accepted.
||| As in Rust, an operand of type `!` is accepted: it never produces a value, so it fits
||| `bool`, as in `c || return false`.
export
typeLogicalOperation : BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeLogicalOperation logicalOperator operationSpan leftType rightType = do
  checkOperandTypeCanBeInferred leftType
  checkOperandTypeCanBeInferred rightType
  resolvedLeftType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences leftType)
  resolvedRightType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences rightType)
  let isBoolOrNever : TcType -> Bool
      isBoolOrNever resolvedOperandType =
        case resolvedOperandType of
          TcPrimitiveType TypPrimBool => True
          TcNeverType => True
          _ => False
  if isBoolOrNever resolvedLeftType && isBoolOrNever resolvedRightType
    then pure (TcPrimitiveType TypPrimBool)
    else reportInvalidBinaryOperands (show logicalOperator) operationSpan leftType rightType

||| Following Rust's comparison implementations for references, a comparison reads through
||| two references of one type, shared or mutable, to a primitive: `a == b` with `a, b:
||| &i32` compares two `i32`s, and the rule and its diagnostics see the primitives. A
||| reference and a value, or references of different borrow kinds, are not read through.
comparisonOperandTypesReadThroughReferences : (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) (TcType, TcType)
comparisonOperandTypesReadThroughReferences leftType rightType = do
  resolvedLeftType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences leftType)
  resolvedRightType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences rightType)
  case (resolvedLeftType, resolvedRightType) of
    (TcReferenceType leftBorrowKind leftReferencedType, TcReferenceType rightBorrowKind rightReferencedType) =>
      if leftBorrowKind == rightBorrowKind
        then
          case (primitiveReadThroughReference leftReferencedType, primitiveReadThroughReference rightReferencedType) of
            (Just leftPrimitiveType, Just rightPrimitiveType) => pure (leftPrimitiveType, rightPrimitiveType)
            _ => pure (leftType, rightType)
        else pure (leftType, rightType)
    _ => pure (leftType, rightType)

||| `==`, `!=`, `<`, `<=`, `>` and `>=` need operands of one type and are `bool`. Integers,
||| floats, angles, `bool` and `bit` compare with all six; `param`, owned qubits, unit,
||| tuples, arrays and every other type do not compare in stage 1. Every type an {integer}
||| or a {float} variable can take compares, so nothing is deferred. Two references of one
||| type read through to their primitives.
export
typeComparisonOperation : BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeComparisonOperation comparisonOperator operationSpan leftType rightType = do
  checkOperandTypeCanBeInferred leftType
  checkOperandTypeCanBeInferred rightType
  (leftValueType, rightValueType) <- comparisonOperandTypesReadThroughReferences leftType rightType
  operandTypesMatch <- unifyAndReturnWhetherTypesMatch operationSpan False leftValueType rightValueType
  unless operandTypesMatch $ reportInvalidBinaryOperands (show comparisonOperator) operationSpan leftValueType rightValueType
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences leftValueType)
  case resolvedOperandType of
    TcPrimitiveType operandPrimitive =>
      if isJust (integerBitWidth operandPrimitive)
           || (operandPrimitive `elem` [TypPrimF32, TypPrimF64, TypPrimAngle32, TypPrimAngle64, TypPrimBool, TypPrimBit])
        then pure (TcPrimitiveType TypPrimBool)
        else reportInvalidBinaryOperands (show comparisonOperator) operationSpan leftValueType rightValueType
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable IntegerLiteralDomain => pure (TcPrimitiveType TypPrimBool)
        OpenTypeVariable FloatLiteralDomain => pure (TcPrimitiveType TypPrimBool)
        _ => unreachable __FILE__ {function = "typeComparisonOperation"} {reason = "type variable " ++ show rootId ++ " is not an open literal root after the operand checks"}
    _ => reportInvalidBinaryOperands (show comparisonOperator) operationSpan leftValueType rightValueType

||| `a << b` and `a >> b` take integer operands whose widths and signedness may differ, and
||| have the left operand's type; `bit` is accepted on neither side. An {integer} variable
||| on either side may still become `bit`, so such a shift is recorded and checked at
||| writeback; no type a {float} variable can take is an integer. Each operand reads
||| through a shared reference to a primitive.
export
typeShiftOperation : (writtenOperator : String) -> BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeShiftOperation writtenOperator shiftOperator operationSpan leftType rightType = do
  checkOperandTypeCanBeInferred leftType
  checkOperandTypeCanBeInferred rightType
  leftValueType <- operandTypeReadThroughSharedReference leftType
  rightValueType <- operandTypeReadThroughSharedReference rightType
  -- An integer primitive passes; an {integer} variable passes for now and returns True.
  let checkShiftOperandAndReturnWhetherItIsIntegerVariable : (operandValueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
      checkShiftOperandAndReturnWhetherItIsIntegerVariable operandValueType = do
        resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences operandValueType)
        case resolvedOperandType of
          TcPrimitiveType operandPrimitive =>
            if isJust (integerBitWidth operandPrimitive)
              then pure False
              else reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
          TcVariable rootId => do
            (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
            case rootState of
              OpenTypeVariable IntegerLiteralDomain => pure True
              OpenTypeVariable FloatLiteralDomain => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
              _ => unreachable __FILE__ {function = "typeShiftOperation"} {reason = "type variable " ++ show rootId ++ " is not an open literal root after the operand checks"}
          _ => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
  leftOperandIsIntegerVariable <- checkShiftOperandAndReturnWhetherItIsIntegerVariable leftValueType
  rightOperandIsIntegerVariable <- checkShiftOperandAndReturnWhetherItIsIntegerVariable rightValueType
  when (leftOperandIsIntegerVariable || rightOperandIsIntegerVariable) $
    recordDeferredTypeRuleCheck (DeferredBinaryOperatorCheck operationSpan writtenOperator shiftOperator leftValueType rightValueType)
  liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences leftValueType)
