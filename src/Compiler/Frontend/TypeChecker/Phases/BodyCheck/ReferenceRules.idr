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
||| open general variable may yet hold a qubit, so such a borrow is confirmed once the type is
||| final.
|||
||| `&e` is `&T` and `&mut e` is `&mut T` for `e: T`. `e` may be an unsized place, so
||| `&a[1..3]` is `&[i32]`. Whether a mutably borrowed place is mutable, whether a borrow
||| conflicts with another one, and whether it outlives its place are pass C's checks.
export
typeBorrow : (borrowSpan : SourceSpan) -> BorrowKind -> (borrowedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeBorrow borrowSpan borrowKind borrowedType = do
  resolvedBorrowedType <- resolveTcTypeThroughFixedVariables borrowedType
  let referenceType = TcReferenceType borrowKind (removeQuantumUsageFromResolvedType resolvedBorrowedType)
  case borrowKind of
    SharedBorrow => pure (GivesType referenceType)
    MutableBorrow =>
      if resolvedTypeHoldsQbitEvenBehindReferences resolvedBorrowedType
        then liftTypeError (InvalidQbitReference borrowSpan)
        else do
          borrowedTypeIsKnown <- typeHoldsNoOpenGeneralVariable resolvedBorrowedType
          pure (if borrowedTypeIsKnown then GivesType referenceType else GivesTypeToConfirm referenceType)

-- The type that typeExpectationOfBorrowedOperand expects of the operand, if any, once it knows
-- the expected referenced type.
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

||| What is expected of a borrow's operand where `expected` is expected of the borrow.
||| As in Rust, the operand is not coerced itself and keeps its own type, but an operand that
||| builds a new value takes the expected types of its parts, so that each part may be
||| coerced: with `&[&[i32]]` expected, both elements of `&[&[1, 2], &[3]]` become `&[i32]`.
||| A tuple takes its component types, and an array the element type of an array or a slice
||| type, whatever its length. A repetition, a block, an `if`, a `loop`, a `-` and a `!` take
||| the whole type, unless it is a slice type, which none of them can have. An inner borrow
||| does the same for its own operand: `& &[1, 2]` is a `& &[i32; 2]`, and no `& &[i32]`.
||| Nothing is expected of any other operand, a place above all, nor of an operand whose
||| expected type holds an open general variable, which the operand's first part would fix,
||| or an owned qubit, whose quantum usage no referenced type states. In a condition, nothing is
||| expected of the operand either, since no reference is a condition, nor where a tuple or an
||| array is expected.
export
typeExpectationOfBorrowedOperand : (expected : TypeExpectation) -> (operand : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
typeExpectationOfBorrowedOperand expected operand =
  case expected of
    TypeExpected expectedType => do
      resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
      pure $ case resolvedExpectedType of
        TcReferenceType _ resolvedReferencedType =>
          if resolvedTypeHoldsOpenGeneralVariable resolvedReferencedType
            then NoTypeExpected
            else maybe NoTypeExpected TypeExpected (operandTypeFromExpectedReferencedType resolvedReferencedType operand)
        _ => NoTypeExpected
    ReferenceExpected expectedOfOperand => pure expectedOfOperand
    NoTypeExpected => pure NoTypeExpected
    ConditionExpected => pure NoTypeExpected
    TupleExpected _ => pure NoTypeExpected
    ArrayExpected _ => pure NoTypeExpected

--------------------------------------------------------------------------------
-- Pass B: places reached through references
--------------------------------------------------------------------------------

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

  ||| The reference types a typed place is reached through, which a write to the place or a
  ||| mutable borrow of it goes through, as in Rust's place expressions: an index or a tuple
  ||| index reaches its place through its object, and a dereference through the one reference
  ||| it dereferences. A name starts the path, so the references in its own type are not
  ||| among them: `r = s;` writes `r` itself.
  export
  referenceTypesToReachPlaceNode : PlaceNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) (List TcType)
  referenceTypesToReachPlaceNode placeNode =
    case placeNode of
      PlaceName _ => pure []
      PlaceIndex indexedObject _ => referenceTypesToReachPartOf indexedObject
      PlaceTupleIndex indexedTuple _ => referenceTypesToReachPartOf indexedTuple
      PlaceField _ _ => unreachable __FILE__ {function = "referenceTypesToReachPlaceNode"} {reason = "typing a field place never succeeds"}
      PlaceDereference dereferencedReference => do
        referenceType <- recordedResolvedExpressionType dereferencedReference
        referenceTypesToReachReference <- referenceTypesToReachPlace dereferencedReference
        pure (referenceType :: referenceTypesToReachReference)

  ||| referenceTypesToReachPlaceNode for the place a typed expression names. An expression
  ||| that names no place, such as a call, is reached through no reference, as a name is.
  export
  referenceTypesToReachPlace : (placeExpression : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) (List TcType)
  referenceTypesToReachPlace (MkAstNode _ _ expressionNode) =
    case expressionNode of
      ExprPlace placeNode => referenceTypesToReachPlaceNode placeNode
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
||| `rs: &[&mut i32]`, see coerceExpressionToExpectedType), and so are a value that a join
||| reborrows mutably (see checkReborrowsOfCompletedJoin) and a name that a pattern binds to a
||| `&mut` to a part of the value it matches (see recordLetPatternType). A borrow that goes
||| through both kinds is AssignmentThroughQbitReference. Whether a place reached only
||| through mutable references, or through none, may be borrowed mutably is pass C's check.
||| Each of these borrows is recorded while the body is typed and checked at writeback, once
||| every referent is final: one whose type was open at the borrow may have become a qbit reference,
||| and rustc too reports a type error anywhere in the body before such a borrow.
export
checkMutableBorrowThroughReferences : (borrowSpan : SourceSpan) -> (referenceTypesBorrowedThrough : List TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkMutableBorrowThroughReferences borrowSpan referenceTypesBorrowedThrough = do
  resolvedReferenceTypes <- traverse resolveTcTypeThroughFixedVariables referenceTypesBorrowedThrough
  if any isQbitReference resolvedReferenceTypes
    then liftTypeError (AssignmentThroughQbitReference borrowSpan)
    else when (any isSharedReference resolvedReferenceTypes) $
      liftTypeError (MutableBorrowThroughSharedReference borrowSpan)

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
      resolvedReferenceType <- resolveTcTypeThroughFixedVariables referenceType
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
||| may yet hold a qubit, so the dereference is confirmed once the referent is final.
export
typeDereference : (dereferenceSpan : SourceSpan) -> (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeDereference dereferenceSpan operandType = do
  resolvedOperandType <- resolveTcTypeThroughFixedVariables operandType
  case resolvedOperandType of
    TcReferenceType _ referencedType =>
      if resolvedTypeHoldsQbitEvenBehindReferences referencedType
        then liftTypeError (DereferenceOfQbitReference dereferenceSpan)
        else do
          referencedTypeIsKnown <- typeHoldsNoOpenGeneralVariable referencedType
          pure (if referencedTypeIsKnown then GivesType referencedType else GivesTypeToConfirm referencedType)
    TcVariable GeneralTypeDomain variableId => reportCouldNotInferOperandType variableId
    _ => reportInvalidUnaryOperand "*" dereferenceSpan resolvedOperandType
