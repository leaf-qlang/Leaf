module Compiler.Frontend.TypeChecker.Phases.BodyCheck.ReferenceRules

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
||| reference is a qbit reference, so `&q` is written instead. A type
||| that still holds an open general variable may yet hold a qubit, so the borrow is
||| recorded and checked at writeback, once the type is final.
export
checkMutablyBorrowedTypeHoldsNoOwnedQbit : (borrowSpan : SourceSpan) -> (borrowedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkMutablyBorrowedTypeHoldsNoOwnedQbit borrowSpan borrowedType = do
  resolvedBorrowedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences borrowedType)
  if resolvedTypeHoldsQbitEvenBehindReferences resolvedBorrowedType
    then liftTypeError (InvalidQbitReference borrowSpan)
    else do
      checkerState <- get
      -- The conversion fails exactly when the type still holds an open general variable.
      case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedBorrowedType of
        Just _ => pure ()
        Nothing => recordDeferredTypeRuleCheck (DeferredUnaryOperatorCheck borrowSpan (UnaryBorrow MutableBorrow) borrowedType)

||| `&e` is `&T` and `&mut e` is `&mut T` for `e: T`. `e` may be an unsized place, so
||| `&a[1..3]` is `&[i32]`. Pass C checks that a mutable borrow's place is mutable, and
||| the place, loans and escape of every borrow.
export
typeBorrow : (borrowSpan : SourceSpan) -> BorrowKind -> (borrowedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeBorrow borrowSpan borrowKind borrowedType = do
  when (borrowKind == MutableBorrow) $ checkMutablyBorrowedTypeHoldsNoOwnedQbit borrowSpan borrowedType
  resolvedBorrowedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences borrowedType)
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
      _ => Nothing

||| The type to check a borrow's operand against where `expectedType` is expected of the
||| borrow, or Nothing when the operand keeps the type inferred for it. As in Rust, a
||| borrow's operand is not coerced itself, but an operand that builds a new value takes
||| the expected types of its parts, so that each part may be coerced: with `&[&[i32]]`
||| expected, both elements of `&[&[1, 2], &[3]]` become `&[i32]`. A tuple takes its
||| component types, and an array the element type of an array or a slice type, whatever
||| its length. A repetition, a block, an `if` and a `loop` take the whole type, unless it
||| is a slice type, which none of them can have. An inner borrow does the same for its own
||| operand and keeps its own type: `& &[1, 2]` is a `& &[i32; 2]`, and no `& &[i32]`.
||| Every other operand, a place above all, keeps its own type. So does an operand whose
||| expected type holds an open general variable, which the operand's first part would fix,
||| or an owned qubit, whose quantum usage no referenced type states.
export
expectedTypeOfBorrowedOperand : (expectedType : TcType) -> (operand : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TcType)
expectedTypeOfBorrowedOperand expectedType operand = do
  resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences expectedType)
  expectedTypeIsKnown <- typeHoldsNoOpenGeneralVariable resolvedExpectedType
  case resolvedExpectedType of
    TcReferenceType _ resolvedReferencedType =>
      if expectedTypeIsKnown
        then pure (operandTypeFromExpectedReferencedType resolvedReferencedType operand)
        else pure Nothing
    _ => pure Nothing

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
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences operandType)
  case resolvedOperandType of
    TcReferenceType _ referencedType =>
      if resolvedTypeHoldsQbitEvenBehindReferences referencedType
        then liftTypeError (DereferenceOfQbitReference dereferenceSpan)
        else do
          checkerState <- get
          -- The conversion fails exactly when the type still holds an open general variable.
          case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables referencedType of
            Just _ => pure ()
            Nothing => recordDeferredTypeRuleCheck (DeferredUnaryOperatorCheck dereferenceSpan UnaryDereference operandType)
          pure referencedType
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable AnyTypeDomain => reportCouldNotInferOperandType rootId
        _ => reportInvalidUnaryOperand UnaryDereference dereferenceSpan resolvedOperandType
    _ => reportInvalidUnaryOperand UnaryDereference dereferenceSpan resolvedOperandType
