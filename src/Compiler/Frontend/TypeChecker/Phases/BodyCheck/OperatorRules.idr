module Compiler.Frontend.TypeChecker.Phases.BodyCheck.OperatorRules

import Data.List1
import Data.Maybe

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
  shownOperandType <- liftInferenceOperationIntoTypeChecker (leafTypeToShowInError resolvedOperandType)
  case shownOperandType of
    Just operandLeafType => liftTypeError (InvalidUnaryOperand (show unaryOperator) operandLeafType operationSpan)
    Nothing => liftTypeError (CannotInferType operationSpan)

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
||| `r + 1` with `r: &i32` adds two `i32`s. The operator's rule, its deferred check and its
||| diagnostics then see the primitive, never the reference. A mutable reference is not
||| read through, as in Rust.
operandTypeReadThroughSharedReference : (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
operandTypeReadThroughSharedReference operandType = do
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables operandType)
  case resolvedOperandType of
    TcReferenceType SharedBorrow referencedType => pure (fromMaybe operandType (primitiveReadThroughReference referencedType))
    _ => pure operandType

||| Whether `-` or `!` can apply its rule to an operand: False for one typed by a general
||| variable that is still open, or by a reference to one. As in Rust, a shared reference to an
||| unsuffixed literal is not known either, though a binary operator takes it: after `let r =
||| &5; let a = -r;`, the type of `a` stays open until other code or the default decides it.
export
unaryOperandTypeIsKnown : (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
unaryOperandTypeIsKnown operandType = do
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables operandType)
  case resolvedOperandType of
    TcReferenceType SharedBorrow (TcVariable _ _) => pure False
    _ => operandTypeIsKnown resolvedOperandType

-- The result type of a unary operation that waits until the type its operand refers to is known.
recordPendingUnaryOperationAndReturnResultType : UnaryOperator -> (operationSpan : SourceSpan) -> (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
recordPendingUnaryOperationAndReturnResultType unaryOperator operationSpan operandType = do
  openResultType <- liftInferenceOperationIntoTypeChecker (freshTypeVariable operationSpan AnyTypeDomain)
  recordPendingOperation (PendingUnaryOperation operationSpan unaryOperator operandType openResultType)
  pure openResultType

||| `-e` has the type of `e`, which must be a signed integer, a float or an angle: `param`
||| is an opaque symbolic angle with no operators. Every type a {float} variable can take
||| is negatable. An {integer} variable may still become unsigned or bit, so the negation
||| is recorded and checked at writeback, once the variable's type is final. `-r` reads
||| through a shared reference to a primitive. As in Rust, the type of `e` must be known here,
||| but the type that a reference refers to may still be open: the negation then waits for it,
||| as unaryOperandTypeIsKnown says.
export
typeNegation : (negationSpan : SourceSpan) -> (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeNegation negationSpan operandType = do
  operandIsKnown <- unaryOperandTypeIsKnown operandType
  operandValueType <- operandTypeReadThroughSharedReference operandType
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables operandValueType)
  case resolvedOperandType of
    TcVariable AnyTypeDomain variableId => reportCouldNotInferOperandType variableId
    _ =>
      if operandIsKnown
        then
          case resolvedOperandType of
            TcPrimitiveType operandPrimitive =>
              if isSignedInteger operandPrimitive || (operandPrimitive `elem` [TypPrimF32, TypPrimF64, TypPrimAngle32, TypPrimAngle64])
                then pure resolvedOperandType
                else reportInvalidUnaryOperand UnaryNegate negationSpan resolvedOperandType
            TcVariable IntegerLiteralDomain _ => do
              recordDeferredTypeRuleCheck (DeferredUnaryOperatorCheck negationSpan UnaryNegate resolvedOperandType)
              pure resolvedOperandType
            TcVariable FloatLiteralDomain _ => pure resolvedOperandType
            _ => reportInvalidUnaryOperand UnaryNegate negationSpan resolvedOperandType
        else recordPendingUnaryOperationAndReturnResultType UnaryNegate negationSpan operandType

||| `!e` has the type of `e`: it negates a bool, flips a bit (`!0` is `1`, a bit) and
||| complements an integer. `param` is an opaque symbolic angle with no operators. Every
||| type an {integer} variable can take accepts `!`, and no type a {float} variable can take does.
||| `!r` reads through a shared reference to a primitive. As in Rust, an operand of type `!`,
||| as in `!return 1`, is accepted: it never produces a value, so the result is `!` too. An
||| open operand type is treated as by typeNegation.
export
typeLogicalNot : (logicalNotSpan : SourceSpan) -> (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeLogicalNot logicalNotSpan operandType = do
  operandIsKnown <- unaryOperandTypeIsKnown operandType
  operandValueType <- operandTypeReadThroughSharedReference operandType
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables operandValueType)
  case resolvedOperandType of
    TcVariable AnyTypeDomain variableId => reportCouldNotInferOperandType variableId
    _ =>
      if operandIsKnown
        then
          case resolvedOperandType of
            TcPrimitiveType operandPrimitive =>
              if operandPrimitive == TypPrimBool || operandPrimitive == TypPrimBit || isJust (integerBitWidth operandPrimitive)
                then pure resolvedOperandType
                else reportInvalidUnaryOperand UnaryLogicalNot logicalNotSpan resolvedOperandType
            TcNeverType => pure TcNeverType
            TcVariable IntegerLiteralDomain _ => pure resolvedOperandType
            TcVariable FloatLiteralDomain _ => reportInvalidUnaryOperand UnaryLogicalNot logicalNotSpan resolvedOperandType
            _ => reportInvalidUnaryOperand UnaryLogicalNot logicalNotSpan resolvedOperandType
        else recordPendingUnaryOperationAndReturnResultType UnaryLogicalNot logicalNotSpan operandType

--------------------------------------------------------------------------------
-- Pass B: binary operators
--------------------------------------------------------------------------------

||| The diagnostic shows the operator as written: `+` for `a + b`, `+=` for `x += b`.
reportInvalidBinaryOperands : (writtenOperator : String) -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportInvalidBinaryOperands writtenOperator operationSpan leftType rightType = do
  shownLeftType <- liftInferenceOperationIntoTypeChecker (leafTypeToShowInError leftType)
  shownRightType <- liftInferenceOperationIntoTypeChecker (leafTypeToShowInError rightType)
  case (shownLeftType, shownRightType) of
    (Just leftLeafType, Just rightLeafType) => liftTypeError (InvalidBinaryOperands writtenOperator leftLeafType rightLeafType operationSpan)
    _ => liftTypeError (CannotInferType operationSpan)

||| `a + b`, `a - b`, `a * b`, `a / b` and `a % b` need operands of one type, the result's
||| type: nothing converts implicitly, so `i32 + i64` and `usize + u64` are
||| InvalidBinaryOperands. Integers and floats take all five operators; angles take `+`
||| and `-` only; `bit`, `bool`, `param` and every other type take none. An {integer}
||| variable may still become `bit`, and a {float} variable under `*`, `/` or `%` may still
||| become an angle, so those operations are recorded and checked at writeback. Each
||| operand reads through a shared reference to a primitive.
typeArithmeticOperation : (writtenOperator : String) -> BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeArithmeticOperation writtenOperator arithmeticOperator operationSpan leftType rightType = do
  leftValueType <- operandTypeReadThroughSharedReference leftType
  rightValueType <- operandTypeReadThroughSharedReference rightType
  operandTypesMatch <- unifyAndReturnWhetherTypesMatch operationSpan False leftValueType rightValueType
  unless operandTypesMatch $ reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables leftValueType)
  case resolvedOperandType of
    TcPrimitiveType operandPrimitive =>
      if isJust (integerBitWidth operandPrimitive)
           || (operandPrimitive `elem` [TypPrimF32, TypPrimF64])
           || ((operandPrimitive `elem` [TypPrimAngle32, TypPrimAngle64]) && (arithmeticOperator `elem` [BinaryAdd, BinarySubtract]))
        then pure resolvedOperandType
        else reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
    TcVariable IntegerLiteralDomain _ => do
      recordDeferredTypeRuleCheck (DeferredBinaryOperatorCheck operationSpan writtenOperator arithmeticOperator leftValueType rightValueType)
      pure resolvedOperandType
    TcVariable FloatLiteralDomain _ => do
      unless (arithmeticOperator `elem` [BinaryAdd, BinarySubtract]) $
        recordDeferredTypeRuleCheck (DeferredBinaryOperatorCheck operationSpan writtenOperator arithmeticOperator leftValueType rightValueType)
      pure resolvedOperandType
    _ => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType

||| `a & b`, `a | b` and `a ^ b` need operands of one type, the result's type, which must
||| be an integer, `bool` or `bit`. Every type an {integer} variable can take accepts them,
||| and no type a {float} variable can take does, so nothing is deferred. Each operand
||| reads through a shared reference to a primitive.
typeBitwiseOperation : (writtenOperator : String) -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeBitwiseOperation writtenOperator operationSpan leftType rightType = do
  leftValueType <- operandTypeReadThroughSharedReference leftType
  rightValueType <- operandTypeReadThroughSharedReference rightType
  operandTypesMatch <- unifyAndReturnWhetherTypesMatch operationSpan False leftValueType rightValueType
  unless operandTypesMatch $ reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables leftValueType)
  case resolvedOperandType of
    TcPrimitiveType operandPrimitive =>
      if isJust (integerBitWidth operandPrimitive) || (operandPrimitive `elem` [TypPrimBool, TypPrimBit])
        then pure resolvedOperandType
        else reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
    TcVariable IntegerLiteralDomain _ => pure resolvedOperandType
    TcVariable FloatLiteralDomain _ => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
    _ => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType

||| `a && b` and `a || b` need two `bool` operands and are `bool`; `bit` is not accepted.
||| As in Rust, an operand of type `!` is accepted: it never produces a value, so it fits
||| `bool`, as in `c || return false`.
typeLogicalOperation : BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeLogicalOperation logicalOperator operationSpan leftType rightType = do
  resolvedLeftType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables leftType)
  resolvedRightType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables rightType)
  let isBoolOrNever : TcType -> Bool
      isBoolOrNever resolvedOperandType =
        case resolvedOperandType of
          TcPrimitiveType TypPrimBool => True
          TcNeverType => True
          _ => False
  if isBoolOrNever resolvedLeftType && isBoolOrNever resolvedRightType
    then pure (TcPrimitiveType TypPrimBool)
    else reportInvalidBinaryOperands (show logicalOperator) operationSpan leftType rightType

||| The type that a comparison expects of its right operand, or Nothing when the left
||| operand's type leaves several possible, or none. As in Rust, a value of a primitive type,
||| `!`, `()` or a tuple type compares only with its own type, and so does a range by `==`
||| and `!=`. An array, a slice and a reference compare only with their own type by `<`,
||| `<=`, `>` and `>=`, but by `==` and `!=` also with others, as typeComparisonOperation
||| says. A left operand that is an unsuffixed literal expects nothing until its own type is
||| known.
typeExpectedOfRightOperandOfComparison : BinaryOperator -> (resolvedLeftType : TcType) -> Maybe TcType
typeExpectedOfRightOperandOfComparison comparisonOperator resolvedLeftType =
  case resolvedLeftType of
    TcPrimitiveType _ => Just resolvedLeftType
    TcNeverType => Just resolvedLeftType
    TcUnitType => Just resolvedLeftType
    TcTupleType _ => Just resolvedLeftType
    TcRangeType _ _ => if comparisonOperator `elem` [BinaryEqual, BinaryNotEqual] then Just resolvedLeftType else Nothing
    TcArrayType _ _ => if comparisonOperator `elem` [BinaryEqual, BinaryNotEqual] then Nothing else Just resolvedLeftType
    TcSliceType _ => if comparisonOperator `elem` [BinaryEqual, BinaryNotEqual] then Nothing else Just resolvedLeftType
    TcReferenceType _ _ => if comparisonOperator `elem` [BinaryEqual, BinaryNotEqual] then Nothing else Just resolvedLeftType
    _ => Nothing

||| The type that the right operand of a comparison is checked against, so that it may be
||| coerced to it, or Nothing when it keeps its own type. As in Rust, a right operand is a
||| place where the type that the left one compares with is expected: with `r: &i32` and `m:
||| &mut i32`, `r < m` and `(r, 1) == (m, 1)` are accepted. A primitive, a slice and `!` are not
||| coerced to, so a right operand compared with one keeps its own type, and a mismatch is
||| reported at the comparison with both types.
export
typeRightOperandOfComparisonIsCheckedAgainst : BinaryOperator -> (resolvedLeftType : TcType) -> Maybe TcType
typeRightOperandOfComparisonIsCheckedAgainst comparisonOperator resolvedLeftType =
  case resolvedLeftType of
    TcPrimitiveType _ => Nothing
    TcSliceType _ => Nothing
    TcNeverType => Nothing
    _ => typeExpectedOfRightOperandOfComparison comparisonOperator resolvedLeftType

||| `==`, `!=`, `<`, `<=`, `>` and `>=` are `bool` and compare the types that Rust's
||| implementations for them do. Integers, floats, angles, `bool` and `bit` compare with their
||| own type, and so do `!` and `()`. Two tuples of one type, of any length, compare when each
||| of their components does. Two arrays of one length, and two slices, compare when their
||| elements do, and two references when what they refer to does. By `==` and `!=`, an array
||| also compares with a slice and with a slice reference, a `&T` with a `&mut T`, and a range
||| with a range of its own type. No other types compare: `param`, qubits and functions do not.
||| Every type an {integer} or a {float} variable can take compares, so nothing is deferred.
||| A comparison that does not exist is reported with the innermost two types that do not
||| compare: comparing a `&i32` with a `&i64` shows `i32` and `i64`.
typeComparisonOperation : BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeComparisonOperation comparisonOperator operationSpan leftOperandType rightOperandType = do
  checkTypesCompare leftOperandType rightOperandType
  pure (TcPrimitiveType TypPrimBool)
  where
    checkTypesCompare : (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
    checkTypesCompare leftType rightType = do
      resolvedLeftType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables leftType)
      resolvedRightType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables rightType)
      let comparedForEquality = comparisonOperator `elem` [BinaryEqual, BinaryNotEqual]
          checkPartsCompare : (leftPartType : TcType) -> (rightPartType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
          checkPartsCompare leftPartType rightPartType =
            checkTypesCompare (assert_smaller leftType leftPartType) (assert_smaller rightType rightPartType)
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
||| on either side may still become `bit`, so such a shift is recorded and checked at
||| writeback; no type a {float} variable can take is an integer. Each operand reads
||| through a shared reference to a primitive.
typeShiftOperation : (writtenOperator : String) -> BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeShiftOperation writtenOperator shiftOperator operationSpan leftType rightType = do
  leftValueType <- operandTypeReadThroughSharedReference leftType
  rightValueType <- operandTypeReadThroughSharedReference rightType
  -- An integer primitive passes; an {integer} variable passes for now and returns True.
  let checkShiftOperandAndReturnWhetherItIsIntegerVariable : (operandValueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
      checkShiftOperandAndReturnWhetherItIsIntegerVariable operandValueType = do
        resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables operandValueType)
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
  when (leftOperandIsIntegerVariable || rightOperandIsIntegerVariable) $
    recordDeferredTypeRuleCheck (DeferredBinaryOperatorCheck operationSpan writtenOperator shiftOperator leftValueType rightValueType)
  liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables leftValueType)

--------------------------------------------------------------------------------
-- Pass B: binary operators whose operand types may still be open
--------------------------------------------------------------------------------

||| As in Rust, the left operand of a comparison may decide open parts of the right operand's
||| type, once its own type is known: in `x == v[i]` with `x: i32`, the right operand becomes
||| an `i32`, and in `(x, 1) == v[i]` it becomes a tuple. Where the left operand compares with
||| several types, as an array and a reference do by `==` and `!=`, only what their elements
||| or referents compare with is decided: `&x == &v[i]` makes `v[i]` an `i32`, and with
||| `r: &i32`, `r == v[i]` decides nothing. A right operand in turn decides a general variable
||| in the left one's type only where the left one, or an element or a referent of it, is
||| known to compare with its own type alone: `(v[i], 1) == (x, 1)` makes `v[i]` an `i32`,
||| while `v[i] == x` and `&v[i] == &x` leave it open.
decideOpenRightOperandOfComparison : BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
decideOpenRightOperandOfComparison comparisonOperator operationSpan leftType rightType = do
  resolvedLeftType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables leftType)
  resolvedRightType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables rightType)
  let decideOpenPart : (leftPartType : TcType) -> (rightPartType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
      decideOpenPart leftPartType rightPartType =
        decideOpenRightOperandOfComparison comparisonOperator operationSpan (assert_smaller leftType leftPartType) (assert_smaller rightType rightPartType)
  case (resolvedLeftType, resolvedRightType) of
    (TcReferenceType _ leftReferencedType, TcReferenceType _ rightReferencedType) => decideOpenPart leftReferencedType rightReferencedType
    (TcArrayType leftElementType _, TcArrayType rightElementType _) => decideOpenPart leftElementType rightElementType
    (TcSliceType leftElementType, TcSliceType rightElementType) => decideOpenPart leftElementType rightElementType
    (TcArrayType leftElementType _, TcSliceType rightElementType) => decideOpenPart leftElementType rightElementType
    (TcSliceType leftElementType, TcArrayType rightElementType _) => decideOpenPart leftElementType rightElementType
    (TcArrayType leftElementType _, TcReferenceType _ (TcSliceType rightElementType)) => decideOpenPart leftElementType rightElementType
    (TcReferenceType _ (TcSliceType leftElementType), TcArrayType rightElementType _) => decideOpenPart leftElementType rightElementType
    _ =>
      case typeExpectedOfRightOperandOfComparison comparisonOperator resolvedLeftType of
        -- Types that do not match are reported by typeComparisonOperation.
        Just expectedRightType => ignore (unifyAndReturnWhetherTypesMatch operationSpan False expectedRightType resolvedRightType)
        Nothing => pure ()

||| Decides the open operand types that the operator itself decides, and returns whether both
||| operand types are then known. An open operand of `&&` and `||` becomes `bool`, and
||| decideOpenRightOperandOfComparison says what a comparison decides. A comparison compares
||| the parts of its operands too, so it needs every part of their types. As in Rust, every
||| other operator leaves an open operand to other code: `x + v[i]` with `x: i32` may add an
||| `i32` or a `&i32`.
export
decideOpenOperandTypesAndReturnWhetherBothAreKnown : BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
decideOpenOperandTypesAndReturnWhetherBothAreKnown binaryOperator operationSpan leftType rightType = do
  when (binaryOperator `elem` [BinaryLogicalAnd, BinaryLogicalOr]) $ do
    giveExpectedTypeToOpenType operationSpan (TcPrimitiveType TypPrimBool) leftType
    giveExpectedTypeToOpenType operationSpan (TcPrimitiveType TypPrimBool) rightType
  if binaryOperator `elem` [BinaryEqual, BinaryNotEqual, BinaryLess, BinaryLessEqual, BinaryGreater, BinaryGreaterEqual]
    then do
      decideOpenRightOperandOfComparison binaryOperator operationSpan leftType rightType
      leftTypeIsKnown <- typeHoldsNoOpenGeneralVariable leftType
      rightTypeIsKnown <- typeHoldsNoOpenGeneralVariable rightType
      pure (leftTypeIsKnown && rightTypeIsKnown)
    else do
      leftTypeIsKnown <- operandTypeIsKnown leftType
      rightTypeIsKnown <- operandTypeIsKnown rightType
      pure (leftTypeIsKnown && rightTypeIsKnown)

||| The type of `a op b`. While an operand's type is open, the operation is recorded as a
||| pending one. Its type is then open too, except that a comparison, `&&` and `||` are `bool`
||| whatever their operands are.
export
typeBinaryOperation : (writtenOperator : String) -> BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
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
        BinaryShiftLeft => typeShiftOperation writtenOperator binaryOperator operationSpan leftType rightType
        BinaryShiftRight => typeShiftOperation writtenOperator binaryOperator operationSpan leftType rightType
    else do
      let resultIsAlwaysBool = binaryOperator `elem` [BinaryLogicalAnd, BinaryLogicalOr, BinaryEqual, BinaryNotEqual, BinaryLess, BinaryLessEqual, BinaryGreater, BinaryGreaterEqual]
      resultType : TcType <-
        if resultIsAlwaysBool
          then pure (TcPrimitiveType TypPrimBool)
          else liftInferenceOperationIntoTypeChecker (freshTypeVariable operationSpan AnyTypeDomain)
      recordPendingOperation (PendingBinaryOperation operationSpan writtenOperator binaryOperator leftType rightType resultType)
      pure resultType

||| `x op= e` applies the operator's rule to the assigned place's type and the value's, once
||| both are known. The rule's result must fit the place: it is the place's own type unless
||| the rule reads through the place, so rejecting such a place, as `r += 1` with `r: &i32`,
||| is enough.
export
checkCompoundAssignmentOperands : (writtenOperator : String) -> BinaryOperator -> (assignmentSpan : SourceSpan) -> (placeType : TcType) -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkCompoundAssignmentOperands writtenOperator binaryOperator assignmentSpan placeType valueType = do
  placeTypeIsKnown <- operandTypeIsKnown placeType
  valueTypeIsKnown <- operandTypeIsKnown valueType
  if placeTypeIsKnown && valueTypeIsKnown
    then do
      resolvedPlaceType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables placeType)
      case resolvedPlaceType of
        TcReferenceType SharedBorrow referencedType =>
          when (isJust (primitiveReadThroughReference referencedType)) $
            reportInvalidBinaryOperands writtenOperator assignmentSpan placeType valueType
        _ => pure ()
      ignore (typeBinaryOperation writtenOperator binaryOperator assignmentSpan placeType valueType)
    else recordPendingOperation (PendingCompoundAssignment assignmentSpan writtenOperator binaryOperator placeType valueType)
