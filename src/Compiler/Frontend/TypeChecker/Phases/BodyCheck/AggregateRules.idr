module Compiler.Frontend.TypeChecker.Phases.BodyCheck.AggregateRules

import Data.List1

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Helper
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Pass B: indexing and tuple projection
--------------------------------------------------------------------------------

reportNotIndexable : (indexingSpan : SourceSpan) -> (resolvedIndexedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportNotIndexable indexingSpan resolvedIndexedType = do
  shownIndexedType <- liftInferenceOperationIntoTypeChecker (leafTypeToShowInError resolvedIndexedType)
  case shownIndexedType of
    Just indexedLeafType => liftTypeError (NotIndexable indexedLeafType indexingSpan)
    Nothing => liftTypeError (CannotInferType indexingSpan)

||| The value of an index or slice endpoint written as an integer literal, such as `3`
||| or `3usize`. Only such an index is checked against a known array length here.
integerLiteralIndexValue : ResolvedExpr -> Maybe Nat
integerLiteralIndexValue (MkAstNode _ _ (ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)))) =
  integerLiteralValue rawLiteralText
integerLiteralIndexValue _ = Nothing

||| `a[i]` indexes an array or a slice, behind any number of references. The index is
||| decided by its type, not its syntax, since a range may be stored in a local first: a
||| range index must have `usize` endpoints and yields the unsized slice `[T]`; any other
||| index is an element index that must be `usize` and yields `T`. As in Rust, endpoints
||| that all have type `!`, as in `&a[(return 1)..]`, fit a range index too. A range that
||| `rev` reversed selects no slice, so it is a TypeMismatch with `usize`. So is an index of
||| type `!`, although `!` fits where a type is expected: as in Rust, `a[return 1]` is
||| rejected and `a[{ return 1; 0 }]` is not. An index does not decide its own open type,
||| which may still become `usize` or a range, so the indexing is then a pending operation
||| with an open result type, which becomes a slice type when the index turns out to be a
||| range. On an array, whose length is known, an integer-literal index or slice endpoint
||| past the end is IndexOutOfBounds at the whole indexing expression, where rustc reports a
||| failed index, and literal endpoints that run backwards are BackwardsRange at the range.
||| Leaf is stricter than Rust here, which accepts such an index in code that never runs,
||| and such endpoints anywhere. Constant evaluation checks every index and range that it
||| runs. In a function's body, KnownValuesCheck checks an element index of an array when
||| its value is known, and any other index or range is checked as the program runs.
export
typeIndexing : (indexingSpan : SourceSpan) -> (indexedType : TcType) -> (index : ResolvedExpr) -> (indexType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeIndexing indexingSpan indexedType index indexType = do
  resolvedIndexedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables indexedType)
  (elementType, knownArrayLength) <- case typeBehindAllReferences resolvedIndexedType of
    TcArrayType elementType arrayLength => pure (elementType, Just arrayLength)
    TcSliceType elementType => pure (elementType, Nothing)
    TcVariable AnyTypeDomain variableId => reportCouldNotInferOperandType variableId
    _ => reportNotIndexable indexingSpan resolvedIndexedType
  resolvedIndexType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables indexType)
  case resolvedIndexType of
    TcVariable AnyTypeDomain _ => do
      openResultType <- liftInferenceOperationIntoTypeChecker (freshTypeVariableThatMayBecomeSlice indexingSpan)
      recordPendingOperation (PendingIndexing indexingSpan indexedType index indexType openResultType)
      pure openResultType
    TcNeverType => liftTypeError (TypeMismatch (LeafPrimitiveType TypPrimUsize) LeafNeverType index.astInfo.span)
    TcRangeType (ReversedRange _) _ => do
      checkAssignabilityAndRecordCoercions index.astInfo.span index.astInfo.nodeId (TcPrimitiveType TypPrimUsize) resolvedIndexType
      pure elementType
    TcRangeType rangeShape _ => do
      checkAssignabilityAndRecordCoercions index.astInfo.span index.astInfo.nodeId (TcRangeType rangeShape (TcPrimitiveType TypPrimUsize)) resolvedIndexType
      case (knownArrayLength, index.nodeValue) of
        (Just arrayLength, ExprRange maybeStart (MkAstNode _ _ rangeOperator) maybeEnd) =>
          case checkSliceRangeBounds indexingSpan index.astInfo.span arrayLength
                 (maybeStart >>= integerLiteralIndexValue) rangeOperator (maybeEnd >>= integerLiteralIndexValue) of
            Left typeError => liftTypeError typeError
            Right _ => pure ()
        _ => pure ()
      pure (TcSliceType elementType)
    _ => do
      checkAssignabilityAndRecordCoercions index.astInfo.span index.astInfo.nodeId (TcPrimitiveType TypPrimUsize) resolvedIndexType
      case (knownArrayLength, integerLiteralIndexValue index) of
        (Just arrayLength, Just indexValue) =>
          when (indexValue >= arrayLength) $
            liftTypeError (IndexOutOfBounds (cast indexValue) arrayLength indexingSpan)
        _ => pure ()
      pure elementType

||| A tuple index is written as a decimal integer without leading zeros: `t.0` and `t.12`,
||| but not `t.01`.
export
tupleComponentIndex : (tupleSpan : SourceSpan) -> (indexText : String) -> StateT TypeCheckerState (Either CheckFailure) Nat
tupleComponentIndex tupleSpan indexText =
  if isNonNegativeDecimal indexText
    then pure (cast indexText)
    else liftTypeError (DecimalLiteralExpected indexText tupleSpan)
  where
    isNonNegativeDecimal : String -> Bool
    isNonNegativeDecimal text =
      case unpack text of
        [] => False
        ['0'] => True
        firstDigit :: otherDigits => firstDigit /= '0' && all isDigit (firstDigit :: otherDigits)

||| `t.k` is component `k` of a tuple, behind any number of references. A component past
||| the tuple's last one is IndexOutOfBounds.
export
typeTupleIndexing : (tupleIndexingSpan : SourceSpan) -> (tupleType : TcType) -> (componentIndex : Nat) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeTupleIndexing tupleIndexingSpan tupleType componentIndex = do
  resolvedTupleType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables tupleType)
  case typeBehindAllReferences resolvedTupleType of
    TcTupleType componentTypes =>
      case getAt componentIndex (forget componentTypes) of
        Just componentType => pure componentType
        Nothing => liftTypeError (IndexOutOfBounds (cast componentIndex) (length componentTypes) tupleIndexingSpan)
    TcVariable AnyTypeDomain variableId => reportCouldNotInferOperandType variableId
    _ => reportNotIndexable tupleIndexingSpan resolvedTupleType

--------------------------------------------------------------------------------
-- Pass B: array lengths
--------------------------------------------------------------------------------

reportIncorrectArrayLengthType : (lengthSpan : SourceSpan) -> (resolvedLengthType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportIncorrectArrayLengthType lengthSpan resolvedLengthType = do
  shownLengthType <- liftInferenceOperationIntoTypeChecker (leafTypeToShowInError resolvedLengthType)
  case shownLengthType of
    Just lengthLeafType => liftTypeError (IncorrectArrayLengthType lengthLeafType lengthSpan)
    Nothing => liftTypeError (CannotInferType lengthSpan)

||| An array length, a repeat count and a qubit count have type `usize`. As in Rust, a type
||| that is still open becomes `usize`, so an unsuffixed literal needs no suffix, but no other
||| type is converted: even a `u64` needs `as usize`. A length of type `!` never produces a
||| value, so it fits, as it does wherever a type is expected.
export
checkArrayLengthType : (lengthSpan : SourceSpan) -> (lengthType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkArrayLengthType lengthSpan lengthType = do
  resolvedLengthType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables lengthType)
  case resolvedLengthType of
    TcNeverType => pure ()
    _ => do
      lengthTypeIsUsize <- unifyAndReturnWhetherTypesMatch lengthSpan False (TcPrimitiveType TypPrimUsize) resolvedLengthType
      unless lengthTypeIsUsize $ reportIncorrectArrayLengthType lengthSpan resolvedLengthType

--------------------------------------------------------------------------------
-- Pass B: repeat expressions
--------------------------------------------------------------------------------

||| `[e; n]` copies the value of `e` into each of its `n` elements. As in Rust, where `e`
||| must then be `Copy`, a value that cannot be copied may fill at most one element. A
||| qubit cannot be copied, and neither can an exclusive reference, a `&mut T` or a qbit
||| reference, so with more than one element the element type may hold neither an owned
||| qubit nor an exclusive reference (`[r; 3]` with `r: &qbit`). An element type that still
||| holds an open general variable may yet become a qubit or reach one, so it is recorded
||| and checked at writeback, once it is final.
export
checkRepeatedElementTypeIsCopyable : (elementSpan : SourceSpan) -> (repeatCount : Nat) -> (elementType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkRepeatedElementTypeIsCopyable elementSpan repeatCount elementType =
  when (repeatCount > 1) $ do
    resolvedElementType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables elementType)
    -- The conversion fails exactly when the type still holds an open general variable.
    case resolvedTcTypeToDiagnosticLeafType resolvedElementType of
      Just elementLeafType =>
        when (resolvedTypeHoldsOwnedQbit resolvedElementType || resolvedTypeHoldsExclusiveReference resolvedElementType) $
          liftTypeError (RepeatedElementNotCopyable elementLeafType elementSpan)
      Nothing => recordDeferredTypeRuleCheck (DeferredRepeatedElementCheck elementSpan repeatCount elementType)
