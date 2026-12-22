module Compiler.Frontend.TypeChecker.Phases.BodyCheck.AggregateRules

import Data.List1

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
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

%default total

--------------------------------------------------------------------------------
-- Pass B: indexing and tuple projection
--------------------------------------------------------------------------------

reportNotIndexable : (indexingSpan : SourceSpan) -> (resolvedIndexedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportNotIndexable indexingSpan resolvedIndexedType = do
  checkerState <- get
  case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedIndexedType of
    Just indexedLeafType => liftTypeError (NotIndexable indexedLeafType indexingSpan)
    Nothing => liftTypeError (CannotInferType indexingSpan)

||| The value of an index or slice endpoint written as an integer literal, such as `3`
||| or `3usize`. Only such an index is checked against a known array length here.
integerLiteralIndexValue : ResolvedExpr -> Maybe Nat
integerLiteralIndexValue (MkAstNode _ _ (ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)))) =
  integerLiteralValue rawLiteralText
integerLiteralIndexValue _ = Nothing

||| A slice range's literal endpoints must lie within a known array length. The start and
||| an exclusive end may equal the length, which gives an empty slice at the end; an
||| inclusive end may not. An endpoint past the length is IndexOutOfBounds at the whole
||| indexing expression, as rustc reports a failed element index, and a range that runs
||| backwards is BackwardsRange at the range. As in Rust, a start past the length is
||| reported first, then an end past the length, and then a backwards range. A range stored
||| in a local first is checked at run time.
checkLiteralSliceRangeBounds : (indexingSpan : SourceSpan) -> (arrayLength : Nat) -> (rangeIndex : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) ()
checkLiteralSliceRangeBounds indexingSpan arrayLength (MkAstNode rangeInfo _ (ExprRange maybeStart (MkAstNode _ _ rangeOperator) maybeEnd)) = do
  let literalStartValue = maybeStart >>= integerLiteralIndexValue
      literalEndValue = maybeEnd >>= integerLiteralIndexValue
      -- An inclusive end e stops the slice where the exclusive end e + 1 would.
      sliceEndOf : Nat -> Nat
      sliceEndOf endValue = if rangeOperator == RangeInclusive then S endValue else endValue
  case literalStartValue of
    Just startValue =>
      when (startValue > arrayLength) $
        liftTypeError (IndexOutOfBounds (cast startValue) arrayLength indexingSpan)
    Nothing => pure ()
  case literalEndValue of
    Just endValue =>
      when (sliceEndOf endValue > arrayLength) $
        liftTypeError (IndexOutOfBounds (cast endValue) arrayLength indexingSpan)
    Nothing => pure ()
  case (literalStartValue, literalEndValue) of
    (Just startValue, Just endValue) =>
      when (startValue > sliceEndOf endValue) $
        liftTypeError (BackwardsRange (cast startValue) rangeOperator (cast endValue) rangeInfo.span)
    _ => pure ()
checkLiteralSliceRangeBounds _ _ _ = pure ()

||| `a[i]` indexes an array or a slice, behind any number of references. The index is
||| decided by its type, not its syntax, since a range may be stored in a local first: a
||| range index must have `usize` endpoints and yields the unsized slice `[T]`; any other
||| index is an element index that must be `usize` and yields `T`. An integer-literal
||| index or slice endpoint outside a known array length is IndexOutOfBounds at the whole
||| indexing expression, where rustc reports a failed index; every other index is checked
||| at run time.
export
typeIndexing : (indexingSpan : SourceSpan) -> (indexedType : TcType) -> (index : ResolvedExpr) -> (indexType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeIndexing indexingSpan indexedType index indexType = do
  resolvedIndexedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences indexedType)
  (elementType, knownArrayLength) <-
    case typeBehindAllReferences resolvedIndexedType of
      TcArrayType elementType arrayLength => pure (elementType, Just arrayLength)
      TcSliceType elementType => pure (elementType, Nothing)
      TcVariable rootId => do
        (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
        case rootState of
          OpenTypeVariable AnyTypeDomain _ => reportCouldNotInferOperandType rootId
          _ => reportNotIndexable indexingSpan resolvedIndexedType
      _ => reportNotIndexable indexingSpan resolvedIndexedType
  resolvedIndexType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences indexType)
  case resolvedIndexType of
    TcRangeType rangeShape _ => do
      isAssignableTo index.astInfo.span index.astInfo.nodeId resolvedIndexType (TcRangeType rangeShape (TcPrimitiveType TypPrimUsize))
      case knownArrayLength of
        Just arrayLength => checkLiteralSliceRangeBounds indexingSpan arrayLength index
        Nothing => pure ()
      pure (TcSliceType elementType)
    _ => do
      isAssignableTo index.astInfo.span index.astInfo.nodeId resolvedIndexType (TcPrimitiveType TypPrimUsize)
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
  resolvedTupleType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences tupleType)
  case typeBehindAllReferences resolvedTupleType of
    TcTupleType componentTypes =>
      case getAt componentIndex (forget componentTypes) of
        Just componentType => pure componentType
        Nothing => liftTypeError (IndexOutOfBounds (cast componentIndex) (length componentTypes) tupleIndexingSpan)
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable AnyTypeDomain _ => reportCouldNotInferOperandType rootId
        _ => reportNotIndexable tupleIndexingSpan resolvedTupleType
    _ => reportNotIndexable tupleIndexingSpan resolvedTupleType

--------------------------------------------------------------------------------
-- Pass B: array lengths
--------------------------------------------------------------------------------

reportIncorrectArrayLengthType : (lengthSpan : SourceSpan) -> (resolvedLengthType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportIncorrectArrayLengthType lengthSpan resolvedLengthType = do
  checkerState <- get
  case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedLengthType of
    Just lengthLeafType => liftTypeError (IncorrectArrayLengthType lengthLeafType lengthSpan)
    Nothing => liftTypeError (CannotInferType lengthSpan)

||| An array length, a repeat count and a qubit count have type `usize`. As in Rust, a type
||| that is still open becomes `usize`, so an unsuffixed literal needs no suffix, but no other
||| type is converted: even a `u64` needs `as usize`. A length of type `!` never produces a
||| value, so it fits, as it does wherever a type is expected.
export
checkArrayLengthType : (lengthSpan : SourceSpan) -> (lengthType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkArrayLengthType lengthSpan lengthType = do
  resolvedLengthType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences lengthType)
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
    resolvedElementType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences elementType)
    checkerState <- get
    -- The conversion fails exactly when the type still holds an open general variable.
    case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedElementType of
      Just elementLeafType =>
        when (resolvedTypeHoldsOwnedQbit resolvedElementType || resolvedTypeHoldsExclusiveReference resolvedElementType) $
          liftTypeError (RepeatedElementNotCopyable elementLeafType elementSpan)
      Nothing => recordDeferredTypeRuleCheck (DeferredRepeatedElementCheck elementSpan repeatCount elementType)
