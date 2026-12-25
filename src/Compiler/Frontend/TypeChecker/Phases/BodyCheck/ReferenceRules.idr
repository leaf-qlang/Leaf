module Compiler.Frontend.TypeChecker.Phases.BodyCheck.ReferenceRules

import Compiler.Helper
import Data.List1
import Data.SortedMap

import Control.Monad.State
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.OperatorRules
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Pass B: borrows
--------------------------------------------------------------------------------

||| `&mut e` is InvalidQbitReference at the borrow when `e`'s type holds a qubit, directly
||| or behind other references: `&mut q` with `q: qbit` or `q: &qbit`, and `&mut a` with
||| `a: [&qbit; 2]`. Qbit references are mutable by default, and a reference to a qbit
||| reference is a qbit reference, so `&q` is written instead. A type that still holds an
||| open general variable may yet hold a qubit, so the borrow is recorded and checked at
||| writeback, once the type is final.
export
checkMutablyBorrowedTypeHoldsNoQbit : (borrowSpan : SourceSpan) -> (borrowedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkMutablyBorrowedTypeHoldsNoQbit borrowSpan borrowedType = do
  resolvedBorrowedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables borrowedType)
  if resolvedTypeHoldsQbitEvenBehindReferences resolvedBorrowedType
    then liftTypeError (InvalidQbitReference borrowSpan)
    else
      -- The conversion fails exactly when the type still holds an open general variable.
      case resolvedTcTypeToDiagnosticLeafType resolvedBorrowedType of
        Just _ => pure ()
        Nothing => recordDeferredTypeRuleCheck (DeferredUnaryOperatorCheck borrowSpan (UnaryBorrow MutableBorrow) borrowedType)

||| `&e` is `&T` and `&mut e` is `&mut T` for `e: T`. `e` may be an unsized place, so
||| `&a[1..3]` is `&[i32]`. Whether a mutably borrowed place is mutable, whether a borrow
||| conflicts with another one, and whether it outlives its place are pass C's checks.
export
typeBorrow : (borrowSpan : SourceSpan) -> BorrowKind -> (borrowedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeBorrow borrowSpan borrowKind borrowedType = do
  when (borrowKind == MutableBorrow) $ checkMutablyBorrowedTypeHoldsNoQbit borrowSpan borrowedType
  resolvedBorrowedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables borrowedType)
  pure (TcReferenceType borrowKind (removeQuantumUsageFromResolvedType resolvedBorrowedType))

-- What expectedTypeOfBorrowedOperand returns once it knows the expected referenced type.
operandTypeFromExpectedReferencedType : (resolvedReferencedType : TcType) -> (operand : ResolvedExpr) -> Maybe TcType
operandTypeFromExpectedReferencedType resolvedReferencedType operand@(MkAstNode _ _ operandNode) =
  if resolvedTypeHoldsOwnedQbit resolvedReferencedType
    then Nothing
    else case (operandNode, resolvedReferencedType) of
      (ExprTuple elements, TcTupleType expectedComponentTypes) =>
        if length expectedComponentTypes == length elements then Just resolvedReferencedType else Nothing
      (ExprArray elements, TcArrayType expectedElementType _) => Just (TcArrayType expectedElementType (length elements))
      (ExprArray elements, TcSliceType expectedElementType) => Just (TcArrayType expectedElementType (length elements))
      (ExprRepeatedArray _ _, TcArrayType _ _) => Just resolvedReferencedType
      (ExprUnary (MkAstNode _ _ (UnaryBorrow innerBorrowKind)) innerOperand, TcReferenceType _ innerReferencedType) =>
        TcReferenceType innerBorrowKind <$> operandTypeFromExpectedReferencedType innerReferencedType (assert_smaller operand innerOperand)
      (_, TcSliceType _) => Nothing
      (ExprBlock _, _) => Just resolvedReferencedType
      (ExprIf _, _) => Just resolvedReferencedType
      (ExprLoop _, _) => Just resolvedReferencedType
      (ExprUnary (MkAstNode _ _ UnaryNegate) _, _) => Just resolvedReferencedType
      (ExprUnary (MkAstNode _ _ UnaryLogicalNot) _, _) => Just resolvedReferencedType
      (ExprMatch _, _) => notImplemented __FILE__ {function = "operandTypeFromExpectedReferencedType"} {feature = "match"}
      _ => Nothing

||| The type to check a borrow's operand against where `expectedType` is expected of the
||| borrow, or Nothing when the operand keeps the type inferred for it. As in Rust, a
||| borrow's operand is not coerced itself, but an operand that builds a new value takes the
||| expected types of its parts, so that each part may be coerced: with `&[&[i32]]`
||| expected, both elements of `&[&[1, 2], &[3]]` become `&[i32]`. A tuple takes its
||| component types, and an array the element type of an array or a slice type, whatever its
||| length. A repetition, a block, an `if`, a `loop`, a `-` and a `!` take the whole type,
||| unless it is a slice type, which none of them can have. An inner borrow does the same
||| for its own operand and keeps its own type: `& &[1, 2]` is a `& &[i32; 2]`, and no
||| `& &[i32]`. Every other operand, a place above all, keeps its own type. So does an
||| operand whose expected type holds an open general variable, which the operand's first
||| part would fix, or an owned qubit, whose quantum usage no referenced type states.
export
expectedTypeOfBorrowedOperand : (expectedType : TcType) -> (operand : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TcType)
expectedTypeOfBorrowedOperand expectedType operand = do
  resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables expectedType)
  expectedTypeIsKnown <- typeHoldsNoOpenGeneralVariable resolvedExpectedType
  case resolvedExpectedType of
    TcReferenceType _ resolvedReferencedType =>
      if expectedTypeIsKnown
        then pure (operandTypeFromExpectedReferencedType resolvedReferencedType operand)
        else pure Nothing
    _ => pure Nothing

--------------------------------------------------------------------------------
-- Pass B: places reached through references
--------------------------------------------------------------------------------

||| The type pass B recorded for an expression it has already typed, resolved.
export
recordedResolvedExpressionType : (typedExpression : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
recordedResolvedExpressionType typedExpression = do
  checkerState <- get
  case lookup typedExpression.astInfo.nodeId checkerState.inferenceState.expressionTypes of
    Just expressionType => liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables expressionType)
    Nothing => unreachable __FILE__ {function = "recordedResolvedExpressionType"} {reason = "an expression's type was asked for before the expression was typed"}

mutual
  ||| The reference types an element or a component of `placeObject` is reached through:
  ||| every reference around the object, which indexing and tuple indexing read through, then
  ||| the references the object's own place is reached through.
  export
  referenceTypesToReachPartOf : (placeObject : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) (List TcType)
  referenceTypesToReachPartOf placeObject = do
    objectType <- recordedResolvedExpressionType placeObject
    referenceTypesToReachObject <- referenceTypesToReachPlace placeObject
    pure (referenceTypesAround objectType ++ referenceTypesToReachObject)

  ||| The reference types the place an expression names is reached through, which a write to
  ||| the place or a mutable borrow of it goes through, as in Rust's place expressions: an
  ||| index or a tuple index reaches its place through its object, and a dereference through
  ||| the one reference it dereferences. Any other expression, such as a local's name or a
  ||| call, starts the path, so the references in its own type are not among them: `r = s;`
  ||| writes `r` itself.
  export
  referenceTypesToReachPlace : (placeExpression : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) (List TcType)
  referenceTypesToReachPlace (MkAstNode _ _ placeNode) =
    case placeNode of
      ExprIndex indexedObject _ => referenceTypesToReachPartOf indexedObject
      ExprTupleIndex tupleObject _ => referenceTypesToReachPartOf tupleObject
      ExprUnary (MkAstNode _ _ UnaryDereference) dereferencedReference => do
        referenceType <- recordedResolvedExpressionType dereferencedReference
        referenceTypesToReachReference <- referenceTypesToReachPlace dereferencedReference
        pure (referenceType :: referenceTypesToReachReference)
      _ => pure []

||| A qbit reference is a reference whose referent holds a qbit, directly or behind other
||| references: a reference to a qbit reference is treated as a qbit reference so `& &qbit`,
||| `&[&qbit]` and `&(&qbit, i32)` are qbit references, as `&qbit`, `&[qbit]` and `&(qbit, i32)` are.
||| Quantum operations update the qubits behind it, and nothing else may change what it reaches. Qbit
||| references are mutable by default, so a `&mut T` whose referent holds a qbit, even behind other
||| references (`&mut qbit`, `&mut &qbit`, `&mut [&qbit]`), is rejected.
export
isQbitReference : (resolvedReferenceType : TcType) -> Bool
isQbitReference resolvedReferenceType =
  case resolvedReferenceType of
    TcReferenceType _ referencedType => resolvedTypeHoldsQbitEvenBehindReferences referencedType
    _ => False

||| A mutable borrow of a place reached through a qbit reference would let the place
||| change, so it is AssignmentThroughQbitReference at the borrow, as a write would be
||| (`&mut p.1` with `p: &(qbit, i32)`). Through any other shared reference it is
||| MutableBorrowThroughSharedReference at the borrow, as in Rust (`&mut r.0` with `r:
||| &(i32, i32)`, `&mut *r` with `r: &i32`). The implicit reborrow of a place checked
||| against an expected `&mut T` is checked the same way at the place (`inc(rs[0])` with
||| `rs: &[&mut i32]`, see checkExpression), and so is a name that a pattern binds to a
||| `&mut` to a part of the value it matches (see recordLetPatternType). A borrow that goes
||| through both kinds is AssignmentThroughQbitReference. Whether a place reached only
||| through mutable references, or through none, may be borrowed mutably is pass C's check.
||| A referent that still holds an open general variable may yet hold a qbit, directly or
||| behind other references, so while no qbit reference is known, the check is recorded and
||| repeated at writeback, once every referent is final.
export
checkMutableBorrowThroughReferences : (borrowSpan : SourceSpan) -> (referenceTypesBorrowedThrough : List TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkMutableBorrowThroughReferences borrowSpan referenceTypesBorrowedThrough = do
  resolvedReferenceTypes <- liftInferenceOperationIntoTypeChecker (traverse resolveTcTypeThroughFixedVariables referenceTypesBorrowedThrough)
  if any isQbitReference resolvedReferenceTypes
    then liftTypeError (AssignmentThroughQbitReference borrowSpan)
    else do
      referenceTypesHoldNoOpenGeneralVariable <- traverse typeHoldsNoOpenGeneralVariable resolvedReferenceTypes
      if all id referenceTypesHoldNoOpenGeneralVariable
        then when (any isSharedReference resolvedReferenceTypes) $
          liftTypeError (MutableBorrowThroughSharedReference borrowSpan)
        else recordDeferredTypeRuleCheck (DeferredMutableBorrowThroughReferencesCheck borrowSpan referenceTypesBorrowedThrough)

||| Records that a value which is a reference is reborrowed, not moved, once it is typed.
||| The caller decides that, since the final types cannot show it: with `m: &mut i32` and
||| `n: &mut i32`, `let mut r; r = m; r = n;` moves `m`, because the type of `r` is still
||| open there, and reborrows `n`. A shared reference is copied in both cases, so only an
||| exclusive one is recorded, and one whose referent still holds an open general variable,
||| which may yet become a qbit. For a value that is not a place, such as a call's result,
||| a move and a reborrow do not differ.
export
recordReborrowOfExclusiveReference : (referenceNodeId : NodeId) -> StateT TypeCheckerState (Either CheckFailure) ()
recordReborrowOfExclusiveReference referenceNodeId = do
  checkerState <- get
  case lookup referenceNodeId checkerState.inferenceState.expressionTypes of
    Nothing => unreachable __FILE__ {function = "recordReborrowOfExclusiveReference"} {reason = "a reborrow was recorded before the reference was typed"}
    Just referenceType => do
      resolvedReferenceType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables referenceType)
      referenceTypeIsKnown <- typeHoldsNoOpenGeneralVariable resolvedReferenceType
      when (resolvedTypeHoldsExclusiveReference resolvedReferenceType || not referenceTypeIsKnown) $
        recordReborrow referenceNodeId

--------------------------------------------------------------------------------
-- Pass B: dereference
--------------------------------------------------------------------------------

||| `*e` with `e: &T` or `e: &mut T` is a `T` place, and with `e: &[T]` an unsized `[T]`
||| place, which the slice rules then govern. Every use of a dereferenced qubit would copy
||| it or move it out of a borrow, and each meaningful use has a direct spelling (`H(q)`,
||| `p.1`), so a referent that holds a qbit, directly or behind another reference, is
||| DereferenceOfQbitReference at the dereference. Any other operand type is
||| InvalidUnaryOperand, and an operand typed by an open general variable is CannotInferType
||| at that variable's report span. A referent that still holds an open general variable
||| may yet hold a qubit, so the dereference is recorded and checked at writeback, once
||| the referent is final.
export
typeDereference : (dereferenceSpan : SourceSpan) -> (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeDereference dereferenceSpan operandType = do
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables operandType)
  case resolvedOperandType of
    TcReferenceType _ referencedType =>
      if resolvedTypeHoldsQbitEvenBehindReferences referencedType
        then liftTypeError (DereferenceOfQbitReference dereferenceSpan)
        else do
          -- The conversion fails exactly when the type still holds an open general variable.
          case resolvedTcTypeToDiagnosticLeafType referencedType of
            Just _ => pure ()
            Nothing => recordDeferredTypeRuleCheck (DeferredUnaryOperatorCheck dereferenceSpan UnaryDereference operandType)
          pure referencedType
    TcVariable AnyTypeDomain variableId => reportCouldNotInferOperandType variableId
    _ => reportInvalidUnaryOperand UnaryDereference dereferenceSpan resolvedOperandType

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
      Nothing => pure ()
      Just (ElseBlock elseBlock) => checkUnaryOperationsInBlockTail True elseBlock
      Just (ElseChainedIf (MkAstNode _ _ chainedIfNode)) => checkUnaryOperationsInBranches chainedIfNode
