module Compiler.Frontend.TypeChecker.Phases.BodyCheck.OperatorRules

import Data.List1
import Data.Maybe

import Control.Monad.State
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Syntax.AST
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
reportInvalidUnaryOperand : (writtenOperator : String) -> (operationSpan : SourceSpan) -> (resolvedOperandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportInvalidUnaryOperand writtenOperator operationSpan resolvedOperandType = do
  shownOperandType <- typeToShowInError resolvedOperandType
  liftTypeError (InvalidUnaryOperand writtenOperator shownOperandType operationSpan)

||| The referent that an arithmetic, bitwise, shift or unary operator reads through a
||| reference: a classical primitive, or an {integer} or {float} variable. Leaf's `&qbit` is
||| exclusive, not shared, so a qubit is not read through. Any other referent is not read
||| through either, and the operator rejects the reference itself, once the referent's type
||| is known. A comparison reads through references by its own rule,
||| typeComparisonOperation.
primitiveReadThroughReference : (resolvedReferencedType : TcType) -> Maybe TcType
primitiveReadThroughReference resolvedReferencedType =
  case resolvedReferencedType of
    TcPrimitiveType TypPrimQbit => Nothing
    TcPrimitiveType _ => Just resolvedReferencedType
    TcVariable IntegerLiteralDomain _ => Just resolvedReferencedType
    TcVariable FloatLiteralDomain _ => Just resolvedReferencedType
    _ => Nothing

||| Following Rust's operator implementations for references to primitives, an arithmetic,
||| bitwise, shift or unary operator reads through a shared reference to a primitive:
||| `r + 1` with `r: &i32` adds two `i32`s. The operator's rule and its diagnostics then see
||| the primitive, never the reference. A mutable reference is not read through, as in Rust.
operandTypeReadThroughSharedReference : (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
operandTypeReadThroughSharedReference operandType = do
  resolvedOperandType <- resolveTcTypeThroughFixedVariables operandType
  case resolvedOperandType of
    TcReferenceType SharedBorrow referencedType => pure (fromMaybe operandType (primitiveReadThroughReference referencedType))
    _ => pure operandType

||| Whether `-` or `!` can apply its rule to an operand: False for one typed by a general
||| variable that is still open, or by a reference to one. As in Rust, a shared reference to an
||| unsuffixed literal is not known either, though a binary operator takes it: after `let r =
||| &5; let a = -r;`, the type of `a` stays open until other code or the default decides it.
unaryOperandTypeIsKnown : (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
unaryOperandTypeIsKnown operandType = do
  resolvedOperandType <- resolveTcTypeThroughFixedVariables operandType
  case resolvedOperandType of
    TcReferenceType SharedBorrow (TcVariable _ _) => pure False
    _ => operandTypeIsKnown resolvedOperandType

||| `-e` has the type of `e`, which must be a signed integer, a float or an angle: `param`
||| is an opaque symbolic angle with no operators. Every type a {float} variable can take
||| is negatable. An {integer} variable may still become unsigned or bit, so the type is
||| confirmed once that is final. `-r` reads through a shared reference to a primitive. As in
||| Rust, the type of `e` must be known here, but the type that a reference refers to may
||| still be open: the negation then waits for it, as unaryOperandTypeIsKnown says.
export
typeNegation : (negationSpan : SourceSpan) -> (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeNegation negationSpan operandType = do
  operandIsKnown <- unaryOperandTypeIsKnown operandType
  operandValueType <- operandTypeReadThroughSharedReference operandType
  resolvedOperandType <- resolveTcTypeThroughFixedVariables operandValueType
  case resolvedOperandType of
    TcVariable GeneralTypeDomain variableId => reportCouldNotInferOperandType variableId
    _ =>
      if operandIsKnown
        then
          case resolvedOperandType of
            TcPrimitiveType operandPrimitive =>
              if isSignedInteger operandPrimitive || (operandPrimitive `elem` [TypPrimF32, TypPrimF64, TypPrimAngle32, TypPrimAngle64])
                then pure (GivesType resolvedOperandType)
                else reportInvalidUnaryOperand (show UnaryNegate) negationSpan resolvedOperandType
            TcVariable IntegerLiteralDomain _ => pure (GivesTypeToConfirm resolvedOperandType)
            TcVariable FloatLiteralDomain _ => pure (GivesType resolvedOperandType)
            _ => reportInvalidUnaryOperand (show UnaryNegate) negationSpan resolvedOperandType
        else pure WaitsForAType

||| `!e` has the type of `e`: it negates a bool, flips a bit (`!0` is `1`, a bit) and
||| complements an integer. `param` is an opaque symbolic angle with no operators. Every
||| type an {integer} variable can take accepts `!`, and no type a {float} variable can take does.
||| `!r` reads through a shared reference to a primitive. As in Rust, an operand of type `!`,
||| as in `!return 1`, is accepted: it never produces a value, so the result is `!` too. An
||| open operand type is treated as by typeNegation.
export
typeLogicalNot : (logicalNotSpan : SourceSpan) -> (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeLogicalNot logicalNotSpan operandType = do
  operandIsKnown <- unaryOperandTypeIsKnown operandType
  operandValueType <- operandTypeReadThroughSharedReference operandType
  resolvedOperandType <- resolveTcTypeThroughFixedVariables operandValueType
  case resolvedOperandType of
    TcVariable GeneralTypeDomain variableId => reportCouldNotInferOperandType variableId
    _ =>
      if operandIsKnown
        then
          case resolvedOperandType of
            TcPrimitiveType operandPrimitive =>
              if operandPrimitive == TypPrimBool || operandPrimitive == TypPrimBit || isJust (integerBitWidth operandPrimitive)
                then pure (GivesType resolvedOperandType)
                else reportInvalidUnaryOperand (show UnaryLogicalNot) logicalNotSpan resolvedOperandType
            TcNeverType => pure (GivesType TcNeverType)
            TcVariable IntegerLiteralDomain _ => pure (GivesType resolvedOperandType)
            TcVariable FloatLiteralDomain _ => reportInvalidUnaryOperand (show UnaryLogicalNot) logicalNotSpan resolvedOperandType
            _ => reportInvalidUnaryOperand (show UnaryLogicalNot) logicalNotSpan resolvedOperandType
        else pure WaitsForAType

--------------------------------------------------------------------------------
-- Pass B: unary operators where a type is expected
--------------------------------------------------------------------------------

||| Whether the type that is expected of `-e` or `!e` is also expected of `e`: as in Rust, it
||| is when `e` is a block, a `loop` or another `-` or `!`, and when it is an `if`, provided
||| that the expected type is known.
export
typeExpectedOfUnaryOperationReachesOperand : (expectedTypeIsKnown : Bool) -> (operand : ResolvedExpr) -> Bool
typeExpectedOfUnaryOperationReachesOperand expectedTypeIsKnown (MkAstNode _ _ operandNode) =
  case operandNode of
    ExprBlock _ => True
    ExprIf _ => expectedTypeIsKnown
    ExprLoop _ => True
    ExprUnary (MkAstNode _ _ UnaryNegate) _ => True
    ExprUnary (MkAstNode _ _ UnaryLogicalNot) _ => True
    _ => False

mutual
  ||| Checks the `-` and `!` operations that produce the value of an expression standing where
  ||| a type is expected, known or not yet. The expression has been inferred. As in Rust, an
  ||| operand that the expected type reaches must have the type of the operation, so the
  ||| operator may not read through a reference there: with `r: &i32`, `let a = -{ r };` is a
  ||| TypeMismatch at the block, while `-r` and `-{ *r }` are accepted. What is expected of a
  ||| block is expected of its tail, and a known type is expected of each branch of an `if`. A
  ||| `break` in a `loop` has its own value checked.
  export
  checkUnaryOperationsWhereTypeIsExpected : (expectedTypeIsKnown : Bool) -> (inferredExpression : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) ()
  checkUnaryOperationsWhereTypeIsExpected expectedTypeIsKnown inferredExpression@(MkAstNode _ _ expressionNode) =
    case expressionNode of
      ExprUnary (MkAstNode _ _ UnaryNegate) operand => checkOperandHasTypeOfOperation expectedTypeIsKnown inferredExpression (assert_smaller inferredExpression operand)
      ExprUnary (MkAstNode _ _ UnaryLogicalNot) operand => checkOperandHasTypeOfOperation expectedTypeIsKnown inferredExpression (assert_smaller inferredExpression operand)
      ExprBlock block => checkUnaryOperationsInBlockTail expectedTypeIsKnown (assert_smaller inferredExpression block)
      ExprIf ifNode => when expectedTypeIsKnown $ checkUnaryOperationsInBranches (assert_smaller inferredExpression ifNode)
      _ => pure ()

  checkOperandHasTypeOfOperation : (expectedTypeIsKnown : Bool) -> (operation : ResolvedExpr) -> (operand : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) ()
  checkOperandHasTypeOfOperation expectedTypeIsKnown operation operand =
    when (typeExpectedOfUnaryOperationReachesOperand expectedTypeIsKnown operand) $ do
      operandType <- recordedResolvedExpressionType operand
      case operandType of
        TcReferenceType _ _ => do
          operationType <- recordedResolvedExpressionType operation
          reportTypeMismatch operand.astInfo.span operationType operandType
        _ => checkUnaryOperationsWhereTypeIsExpected expectedTypeIsKnown operand

  checkUnaryOperationsInBlockTail : (expectedTypeIsKnown : Bool) -> Block ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
  checkUnaryOperationsInBlockTail expectedTypeIsKnown block@(MkAstNode _ _ (MkBlockNode _ _ finalExpression)) =
    case finalExpression of
      Just tailExpression => checkUnaryOperationsWhereTypeIsExpected expectedTypeIsKnown (assert_smaller block tailExpression)
      Nothing => pure ()

  -- Only a known expected type reaches the branches of an `if`.
  checkUnaryOperationsInBranches : ClassicalIfNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
  checkUnaryOperationsInBranches (MkClassicalIfNode _ thenBlock elseBranch) = do
    checkUnaryOperationsInBlockTail True thenBlock
    case elseBranch of
      ElseBlock elseBlock => checkUnaryOperationsInBlockTail True elseBlock
      ElseChainedIf (MkAstNode _ _ chainedIfNode) => checkUnaryOperationsInBranches chainedIfNode

--------------------------------------------------------------------------------
-- Pass B: binary operators
--------------------------------------------------------------------------------

||| The diagnostic shows the operator as written: `+` for `a + b`, `+=` for `x += b`.
reportInvalidBinaryOperands : (writtenOperator : String) -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportInvalidBinaryOperands writtenOperator operationSpan leftType rightType = do
  shownLeftType <- typeToShowInError leftType
  shownRightType <- typeToShowInError rightType
  liftTypeError (InvalidBinaryOperands writtenOperator shownLeftType shownRightType operationSpan)

||| `a + b`, `a - b`, `a * b`, `a / b` and `a % b` need operands of one type, the result's
||| type: nothing converts implicitly, so `i32 + i64` and `usize + u64` are
||| InvalidBinaryOperands. Integers and floats take all five operators; angles take `+`
||| and `-` only; `bit`, `bool`, `param` and every other type take none. An {integer}
||| variable may still become `bit`, and a {float} variable under `*`, `/` or `%` may still
||| become an angle, so the type of those operations is confirmed once it is final. Each
||| operand reads through a shared reference to a primitive.
typeArithmeticOperation : (writtenOperator : String) -> BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeArithmeticOperation writtenOperator arithmeticOperator operationSpan leftType rightType = do
  leftValueType <- operandTypeReadThroughSharedReference leftType
  rightValueType <- operandTypeReadThroughSharedReference rightType
  operandTypesMatch <- unifyAndReturnWhetherTypesMatch operationSpan False leftValueType rightValueType
  unless operandTypesMatch $ reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
  resolvedOperandType <- resolveTcTypeThroughFixedVariables leftValueType
  case resolvedOperandType of
    TcPrimitiveType operandPrimitive =>
      if isJust (integerBitWidth operandPrimitive)
           || (operandPrimitive `elem` [TypPrimF32, TypPrimF64])
           || ((operandPrimitive `elem` [TypPrimAngle32, TypPrimAngle64]) && (arithmeticOperator `elem` [BinaryAdd, BinarySubtract]))
        then pure (GivesType resolvedOperandType)
        else reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
    TcVariable IntegerLiteralDomain _ => pure (GivesTypeToConfirm resolvedOperandType)
    TcVariable FloatLiteralDomain _ =>
      pure $
        if arithmeticOperator `elem` [BinaryAdd, BinarySubtract]
          then GivesType resolvedOperandType
          else GivesTypeToConfirm resolvedOperandType
    _ => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType

||| `a & b`, `a | b` and `a ^ b` need operands of one type, the result's type, which must
||| be an integer, `bool` or `bit`. Every type an {integer} variable can take accepts them,
||| and no type a {float} variable can take does, so nothing is left to confirm. Each operand
||| reads through a shared reference to a primitive.
typeBitwiseOperation : (writtenOperator : String) -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeBitwiseOperation writtenOperator operationSpan leftType rightType = do
  leftValueType <- operandTypeReadThroughSharedReference leftType
  rightValueType <- operandTypeReadThroughSharedReference rightType
  operandTypesMatch <- unifyAndReturnWhetherTypesMatch operationSpan False leftValueType rightValueType
  unless operandTypesMatch $ reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
  resolvedOperandType <- resolveTcTypeThroughFixedVariables leftValueType
  case resolvedOperandType of
    TcPrimitiveType operandPrimitive =>
      if isJust (integerBitWidth operandPrimitive) || (operandPrimitive `elem` [TypPrimBool, TypPrimBit])
        then pure (GivesType resolvedOperandType)
        else reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
    TcVariable IntegerLiteralDomain _ => pure (GivesType resolvedOperandType)
    TcVariable FloatLiteralDomain _ => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
    _ => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType

||| `a && b` and `a || b` need two `bool` operands and are `bool`; `bit` is not accepted.
||| As in Rust, an operand of type `!` is accepted: it never produces a value, so it fits
||| `bool`, as in `c || return false`.
typeLogicalOperation : BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeLogicalOperation logicalOperator operationSpan leftType rightType = do
  resolvedLeftType <- resolveTcTypeThroughFixedVariables leftType
  resolvedRightType <- resolveTcTypeThroughFixedVariables rightType
  let isBoolOrNever : TcType -> Bool
      isBoolOrNever resolvedOperandType =
        case resolvedOperandType of
          TcPrimitiveType TypPrimBool => True
          TcNeverType => True
          _ => False
  if isBoolOrNever resolvedLeftType && isBoolOrNever resolvedRightType
    then pure (GivesType (TcPrimitiveType TypPrimBool))
    else reportInvalidBinaryOperands (show logicalOperator) operationSpan leftType rightType

||| The left operand's type, with a fresh variable in place of a general variable that it
||| reaches through references alone. As in Rust, two references compare by `<`, `<=`, `>` and
||| `>=` when what they refer to does, so the right operand is a reference too, but what it
||| refers to does not decide the left one: with `let v = [];`, `&mut v[i] < m` leaves the type
||| of `v[i]` open. An open type inside a tuple, an array or a slice stays, since that compares
||| only with its own type. So does an unsuffixed literal's: unlike in Rust, `&1 < &v[i]` gives
||| `v[i]` the literal's type before that is known.
typeWithFreshVariableForOpenReferent : (rightOperandSpan : SourceSpan) -> (resolvedLeftType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeWithFreshVariableForOpenReferent rightOperandSpan resolvedLeftType =
  case resolvedLeftType of
    TcReferenceType borrowKind (TcVariable GeneralTypeDomain _) => do
      openReferencedType <- freshTypeVariableThatMayBecomeSlice rightOperandSpan
      pure (TcReferenceType borrowKind openReferencedType)
    TcReferenceType borrowKind referencedType => do
      referencedTypeWithFreshVariable <- typeWithFreshVariableForOpenReferent rightOperandSpan referencedType
      pure (TcReferenceType borrowKind referencedTypeWithFreshVariable)
    _ => pure resolvedLeftType

||| The type that a comparison expects of its right operand, or Nothing when the left
||| operand's type leaves several possible, or none. As in Rust, a value of a primitive type,
||| `!`, `()` or a tuple type compares only with its own type, and so does a range by `==`
||| and `!=`. An array, a slice and a reference compare only with their own type by `<`,
||| `<=`, `>` and `>=`, but by `==` and `!=` also with others, as typeComparisonOperation
||| says. A left operand that is an unsuffixed literal expects nothing until its own type is
||| known, and neither does a shared reference to a general variable, as in Rust, whose
||| library compares some shared references with other types too. Any other reference expects
||| one of its own kind, which refers to an open type of its own when the left one refers to an
||| open type.
typeExpectedOfRightOperandOfComparison : BinaryOperator -> (rightOperandSpan : SourceSpan) -> (resolvedLeftType : TcType) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TcType)
typeExpectedOfRightOperandOfComparison comparisonOperator rightOperandSpan resolvedLeftType =
  case resolvedLeftType of
    TcPrimitiveType _ => pure (Just resolvedLeftType)
    TcNeverType => pure (Just resolvedLeftType)
    TcUnitType => pure (Just resolvedLeftType)
    TcTupleType _ => pure (Just resolvedLeftType)
    TcRangeType _ _ => pure (if comparisonOperator `elem` [BinaryEqual, BinaryNotEqual] then Just resolvedLeftType else Nothing)
    TcArrayType _ _ => pure (if comparisonOperator `elem` [BinaryEqual, BinaryNotEqual] then Nothing else Just resolvedLeftType)
    TcSliceType _ => pure (if comparisonOperator `elem` [BinaryEqual, BinaryNotEqual] then Nothing else Just resolvedLeftType)
    TcReferenceType SharedBorrow (TcVariable GeneralTypeDomain _) => pure Nothing
    TcReferenceType _ _ =>
      if comparisonOperator `elem` [BinaryEqual, BinaryNotEqual]
        then pure Nothing
        else Just <$> typeWithFreshVariableForOpenReferent rightOperandSpan resolvedLeftType
    _ => pure Nothing

||| The type that the right operand of a comparison is checked against, so that it may be
||| coerced to it, or Nothing when it keeps its own type. As in Rust, a right operand is a
||| place where the type that the left one compares with is expected: with `r: &i32` and `m:
||| &mut i32`, `r < m` and `(r, 1) == (m, 1)` are accepted. A primitive and a slice are not
||| coerced to, so a right operand compared with one keeps its own type, and a mismatch is
||| reported at the comparison with both types. The type of a left operand of type `!` has
||| been opened, so nothing is expected of the right one.
export
typeRightOperandOfComparisonIsCheckedAgainst : BinaryOperator -> (rightOperandSpan : SourceSpan) -> (resolvedLeftType : TcType) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TcType)
typeRightOperandOfComparisonIsCheckedAgainst comparisonOperator rightOperandSpan resolvedLeftType =
  case resolvedLeftType of
    TcPrimitiveType _ => pure Nothing
    TcSliceType _ => pure Nothing
    _ => typeExpectedOfRightOperandOfComparison comparisonOperator rightOperandSpan resolvedLeftType

||| `==`, `!=`, `<`, `<=`, `>` and `>=` are `bool` and compare the types that Rust's
||| implementations for them do. Integers, floats, angles, `bool` and `bit` compare with their
||| own type, and so do `!` and `()`. Two tuples of one type, of any length, compare when each
||| of their components does. Two arrays of one length, and two slices, compare when their
||| elements do, and two references when what they refer to does. By `==` and `!=`, an array
||| also compares with a slice and with a slice reference, a `&T` with a `&mut T`, and a range
||| with a range of its own type. No other types compare: `param`, qubits and functions do not.
||| Every type an {integer} or a {float} variable can take compares, so nothing is left to
||| confirm.
||| A comparison that does not exist is reported with the innermost two types that do not
||| compare: comparing a `&i32` with a `&i64` shows `i32` and `i64`.
typeComparisonOperation : BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeComparisonOperation comparisonOperator operationSpan leftOperandType rightOperandType = do
  resolvedLeftOperandType <- resolveTcTypeThroughFixedVariables leftOperandType
  resolvedRightOperandType <- resolveTcTypeThroughFixedVariables rightOperandType
  checkTypesCompare resolvedLeftOperandType resolvedRightOperandType
  pure (GivesType (TcPrimitiveType TypPrimBool))
  where
    -- Both operand types are known, so only literal variables may still be fixed on the way.
    -- No part of the types becomes a compound type then, so the parts need no resolving.
    checkTypesCompare : (resolvedLeftType : TcType) -> (resolvedRightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
    checkTypesCompare resolvedLeftType resolvedRightType = do
      let comparedForEquality = comparisonOperator `elem` [BinaryEqual, BinaryNotEqual]
          checkPartsCompare : (leftPartType : TcType) -> (rightPartType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
          checkPartsCompare leftPartType rightPartType =
            checkTypesCompare (assert_smaller resolvedLeftType leftPartType) rightPartType
          reportTypesDoNotCompare : StateT TypeCheckerState (Either CheckFailure) ()
          reportTypesDoNotCompare = reportInvalidBinaryOperands (show comparisonOperator) operationSpan resolvedLeftType resolvedRightType
      case (resolvedLeftType, resolvedRightType) of
        (TcReferenceType leftBorrowKind leftReferencedType, TcReferenceType rightBorrowKind rightReferencedType) =>
          if comparedForEquality || leftBorrowKind == rightBorrowKind
            then checkPartsCompare leftReferencedType rightReferencedType
            else reportTypesDoNotCompare
        (TcArrayType leftElementType leftLength, TcArrayType rightElementType rightLength) =>
          if leftLength == rightLength
            then checkPartsCompare leftElementType rightElementType
            else reportTypesDoNotCompare
        (TcSliceType leftElementType, TcSliceType rightElementType) => checkPartsCompare leftElementType rightElementType
        (TcArrayType leftElementType _, TcSliceType rightElementType) =>
          if comparedForEquality then checkPartsCompare leftElementType rightElementType else reportTypesDoNotCompare
        (TcSliceType leftElementType, TcArrayType rightElementType _) =>
          if comparedForEquality then checkPartsCompare leftElementType rightElementType else reportTypesDoNotCompare
        (TcArrayType leftElementType _, TcReferenceType _ (TcSliceType rightElementType)) =>
          if comparedForEquality then checkPartsCompare leftElementType rightElementType else reportTypesDoNotCompare
        (TcReferenceType _ (TcSliceType leftElementType), TcArrayType rightElementType _) =>
          if comparedForEquality then checkPartsCompare leftElementType rightElementType else reportTypesDoNotCompare
        _ => do
          typesMatch <- unifyAndReturnWhetherTypesMatch operationSpan False resolvedLeftType resolvedRightType
          unless typesMatch reportTypesDoNotCompare
          case resolvedLeftType of
            TcPrimitiveType TypPrimParam => reportTypesDoNotCompare
            TcPrimitiveType TypPrimQbit => reportTypesDoNotCompare
            TcPrimitiveType _ => pure ()
            TcVariable IntegerLiteralDomain _ => pure ()
            TcVariable FloatLiteralDomain _ => pure ()
            TcNeverType => pure ()
            TcUnitType => pure ()
            TcTupleType componentTypes => traverse_ (\componentType => checkPartsCompare componentType componentType) (forget componentTypes)
            TcRangeType _ elementType =>
              if comparedForEquality then checkPartsCompare elementType elementType else reportTypesDoNotCompare
            _ => reportTypesDoNotCompare

||| `a << b` and `a >> b` take integer operands whose widths and signedness may differ, and
||| have the left operand's type; `bit` is accepted on neither side. An {integer} variable
||| on either side may still become `bit`, so the type of such a shift is confirmed once it is
||| final; no type a {float} variable can take is an integer. Each operand reads through a
||| shared reference to a primitive.
typeShiftOperation : (writtenOperator : String) -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeShiftOperation writtenOperator operationSpan leftType rightType = do
  leftValueType <- operandTypeReadThroughSharedReference leftType
  rightValueType <- operandTypeReadThroughSharedReference rightType
  -- An integer primitive passes; an {integer} variable passes for now and returns True.
  let checkShiftOperandAndReturnWhetherItIsIntegerVariable : (operandValueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
      checkShiftOperandAndReturnWhetherItIsIntegerVariable operandValueType = do
        resolvedOperandType <- resolveTcTypeThroughFixedVariables operandValueType
        case resolvedOperandType of
          TcPrimitiveType operandPrimitive =>
            if isJust (integerBitWidth operandPrimitive)
              then pure False
              else reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
          TcVariable IntegerLiteralDomain _ => pure True
          TcVariable FloatLiteralDomain _ => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
          _ => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
  leftOperandIsIntegerVariable <- checkShiftOperandAndReturnWhetherItIsIntegerVariable leftValueType
  rightOperandIsIntegerVariable <- checkShiftOperandAndReturnWhetherItIsIntegerVariable rightValueType
  resolvedLeftValueType <- resolveTcTypeThroughFixedVariables leftValueType
  pure $
    if leftOperandIsIntegerVariable || rightOperandIsIntegerVariable
      then GivesTypeToConfirm resolvedLeftValueType
      else GivesType resolvedLeftValueType

--------------------------------------------------------------------------------
-- Pass B: binary operators whose operand types may still be open
--------------------------------------------------------------------------------

||| As in Rust, the left operand of a comparison may decide open parts of the right operand's
||| type, once its own type is known: in `x == v[i]` with `x: i32`, the right operand becomes
||| an `i32`, and in `(x, 1) == v[i]` it becomes a tuple. What two references refer to, and by
||| `==` and `!=` the elements of two arrays or slices, are compared in turn: `&x == &v[i]`
||| makes `v[i]` an `i32`. Where the left operand compares with several types, nothing is
||| decided: with `r: &i32`, `r == v[i]` leaves `v[i]` open. A right operand in turn decides a
||| general variable in the left one's type only where the left one, or an element or a
||| referent of it, is known to compare with its own type alone: `(v[i], 1) == (x, 1)` and
||| `&[v[i]] < &[x]` make `v[i]` an `i32`, while `v[i] == x`, `&v[i] == &x` and `&v[i] < &x`
||| leave it open.
decideOpenRightOperandOfComparison : BinaryOperator -> (operationSpan : SourceSpan) -> (resolvedLeftType : TcType) -> (resolvedRightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
decideOpenRightOperandOfComparison comparisonOperator operationSpan resolvedLeftType resolvedRightType = do
  let decideOpenPart : (leftPartType : TcType) -> (rightPartType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
      decideOpenPart leftPartType rightPartType =
        decideOpenRightOperandOfComparison comparisonOperator operationSpan (assert_smaller resolvedLeftType leftPartType) rightPartType
  case (resolvedLeftType, resolvedRightType) of
    (TcReferenceType _ leftReferencedType, TcReferenceType _ rightReferencedType) => decideOpenPart leftReferencedType rightReferencedType
    _ => do
      maybeExpectedRightType <- typeExpectedOfRightOperandOfComparison comparisonOperator operationSpan resolvedLeftType
      case maybeExpectedRightType of
        -- Types that do not match are reported by typeComparisonOperation.
        Just expectedRightType => ignore (unifyAndReturnWhetherTypesMatch operationSpan False expectedRightType resolvedRightType)
        -- By `==` and `!=`, an array and a slice compare with several types.
        Nothing =>
          case (resolvedLeftType, resolvedRightType) of
            (TcArrayType leftElementType _, TcArrayType rightElementType _) => decideOpenPart leftElementType rightElementType
            (TcSliceType leftElementType, TcSliceType rightElementType) => decideOpenPart leftElementType rightElementType
            (TcArrayType leftElementType _, TcSliceType rightElementType) => decideOpenPart leftElementType rightElementType
            (TcSliceType leftElementType, TcArrayType rightElementType _) => decideOpenPart leftElementType rightElementType
            (TcArrayType leftElementType _, TcReferenceType _ (TcSliceType rightElementType)) => decideOpenPart leftElementType rightElementType
            (TcReferenceType _ (TcSliceType leftElementType), TcArrayType rightElementType _) => decideOpenPart leftElementType rightElementType
            _ => pure ()

||| Decides the open operand types that the operator itself decides, and returns whether both
||| operand types are then known. An open operand of `&&` and `||` becomes `bool`, and neither
||| takes a reference, whatever it refers to, so nothing is left open. What a comparison
||| decides, decideOpenRightOperandOfComparison says. A comparison compares the parts of its
||| operands too, so it needs every part of their types. As in Rust, every other operator
||| leaves an open operand to other code: `x + v[i]` with `x: i32` may add an `i32` or a
||| `&i32`.
decideOpenOperandTypesAndReturnWhetherBothAreKnown : BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
decideOpenOperandTypesAndReturnWhetherBothAreKnown binaryOperator operationSpan leftType rightType = do
  if binaryOperator `elem` [BinaryLogicalAnd, BinaryLogicalOr]
    then do
      giveExpectedTypeToOpenType operationSpan (TcPrimitiveType TypPrimBool) leftType
      giveExpectedTypeToOpenType operationSpan (TcPrimitiveType TypPrimBool) rightType
      pure True
    else if binaryOperator `elem` [BinaryEqual, BinaryNotEqual, BinaryLess, BinaryLessEqual, BinaryGreater, BinaryGreaterEqual]
    then do
      resolvedLeftType <- resolveTcTypeThroughFixedVariables leftType
      resolvedRightType <- resolveTcTypeThroughFixedVariables rightType
      decideOpenRightOperandOfComparison binaryOperator operationSpan resolvedLeftType resolvedRightType
      leftTypeIsKnown <- typeHoldsNoOpenGeneralVariable leftType
      rightTypeIsKnown <- typeHoldsNoOpenGeneralVariable rightType
      pure (leftTypeIsKnown && rightTypeIsKnown)
    else do
      leftTypeIsKnown <- operandTypeIsKnown leftType
      rightTypeIsKnown <- operandTypeIsKnown rightType
      pure (leftTypeIsKnown && rightTypeIsKnown)

||| The type of `a op b`. The operation waits while an operand's type is open.
export
typeBinaryOperation : (writtenOperator : String) -> BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeBinaryOperation writtenOperator binaryOperator operationSpan leftType rightType = do
  bothOperandTypesAreKnown <- decideOpenOperandTypesAndReturnWhetherBothAreKnown binaryOperator operationSpan leftType rightType
  if bothOperandTypesAreKnown
    then
      case binaryOperator of
        BinaryAdd => typeArithmeticOperation writtenOperator binaryOperator operationSpan leftType rightType
        BinarySubtract => typeArithmeticOperation writtenOperator binaryOperator operationSpan leftType rightType
        BinaryMultiply => typeArithmeticOperation writtenOperator binaryOperator operationSpan leftType rightType
        BinaryDivide => typeArithmeticOperation writtenOperator binaryOperator operationSpan leftType rightType
        BinaryRemainder => typeArithmeticOperation writtenOperator binaryOperator operationSpan leftType rightType
        BinaryBitAnd => typeBitwiseOperation writtenOperator operationSpan leftType rightType
        BinaryBitOr => typeBitwiseOperation writtenOperator operationSpan leftType rightType
        BinaryBitXor => typeBitwiseOperation writtenOperator operationSpan leftType rightType
        BinaryLogicalAnd => typeLogicalOperation binaryOperator operationSpan leftType rightType
        BinaryLogicalOr => typeLogicalOperation binaryOperator operationSpan leftType rightType
        BinaryEqual => typeComparisonOperation binaryOperator operationSpan leftType rightType
        BinaryNotEqual => typeComparisonOperation binaryOperator operationSpan leftType rightType
        BinaryGreater => typeComparisonOperation binaryOperator operationSpan leftType rightType
        BinaryGreaterEqual => typeComparisonOperation binaryOperator operationSpan leftType rightType
        BinaryLess => typeComparisonOperation binaryOperator operationSpan leftType rightType
        BinaryLessEqual => typeComparisonOperation binaryOperator operationSpan leftType rightType
        BinaryShiftLeft => typeShiftOperation writtenOperator operationSpan leftType rightType
        BinaryShiftRight => typeShiftOperation writtenOperator operationSpan leftType rightType
    else pure WaitsForAType

||| `x op= e` applies the operator's rule to the assigned place's type and the value's, once
||| both are known. The rule's result must fit the place: it is the place's own type unless
||| the rule reads through the place, so rejecting such a place, as `r += 1` with `r: &i32`,
||| is enough.
export
typeCompoundAssignment : (writtenOperator : String) -> BinaryOperator -> (assignmentSpan : SourceSpan) -> (placeType : TcType) -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeCompoundAssignment writtenOperator binaryOperator assignmentSpan placeType valueType = do
  placeTypeIsKnown <- operandTypeIsKnown placeType
  valueTypeIsKnown <- operandTypeIsKnown valueType
  if placeTypeIsKnown && valueTypeIsKnown
    then do
      resolvedPlaceType <- resolveTcTypeThroughFixedVariables placeType
      case resolvedPlaceType of
        TcReferenceType SharedBorrow referencedType =>
          when (isJust (primitiveReadThroughReference referencedType)) $
            reportInvalidBinaryOperands writtenOperator assignmentSpan placeType valueType
        _ => pure ()
      typeBinaryOperation writtenOperator binaryOperator assignmentSpan placeType valueType
    else pure WaitsForAType
