module Compiler.Frontend.TypeChecker.Phases.BodyCheck.AggregateRules

import Compiler.Helper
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
-- Pass B: types expected of the parts of a tuple or an array
--------------------------------------------------------------------------------

||| What is expected of each component of a tuple expression: what an expected tuple type, or a
||| tuple that is expected only in part, has at its position. As in Rust, this holds also when the
||| tuple has another number of components, and nothing is expected of a component beyond them:
||| `let e: (i32, i32) = (true, 1, 2);` is a TypeMismatch at `true`, and with `1` for `true` at
||| the whole tuple. Any other expected type says nothing about the components.
export
typeExpectationsOfTupleComponents : (expected : TypeExpectation) -> (components : List1 ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) (List1 TypeExpectation)
typeExpectationsOfTupleComponents expected components = do
  expectedAtPositions : List TypeExpectation <-
    case expected of
      TypeExpected expectedType => do
        resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
        pure $ case resolvedExpectedType of
          TcTupleType expectedComponentTypes => map TypeExpected (forget expectedComponentTypes)
          _ => []
      TupleExpected expectedOfComponents => forget <$> traverse resolveTypeExpectationThroughFixedVariables expectedOfComponents
      OpenTypeExpected _ => pure []
      NoTypeExpected => pure []
      ConditionExpected => pure []
      ArrayExpected _ _ => pure []
      SliceElementsExpected _ => pure []
  -- There may be fewer expected positions than components, so the list is extended until it is at
  -- least as long as the tuple. `zipWith` leaves out what is beyond the last component.
  let noTypeExpectedOfAnyComponent = map (\_ => NoTypeExpected) components
  let expectedAtEnoughPositions = lappend expectedAtPositions noTypeExpectedOfAnyComponent
  pure (zipWith (\expectedOfComponent, _ => expectedOfComponent) expectedAtEnoughPositions components)

||| What is expected of every element of an array expression: the element type of an expected
||| array type of any length, as in Rust, so `let e: [i32; 2] = [true];` is a TypeMismatch at
||| `true`, and `[1]` one at the whole array. As in Rust, an element type that is still open expects
||| nothing of the elements: checking them in turn would fix it to the first one's type, where
||| a join finds the type they share. With a `k` whose type is open, `a: &[i32; 1]` and
||| `s: &[i32]`, `[[k; 2], [a, s]]` makes `k` a `&[i32]`. An element type with only an open
||| part is still expected of them: `a` is coerced in `[[(s, k)], [(a, k)]]`. Both hold also where
||| the array is expected only in part.
export
typeExpectationOfArrayElements : (expected : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
typeExpectationOfArrayElements expected =
  case expected of
    TypeExpected expectedType => do
      resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
      pure $ case resolvedExpectedType of
        TcArrayType (TcVariable GeneralTypeDomain _) _ => NoTypeExpected
        TcArrayType expectedElementType _ => TypeExpected expectedElementType
        _ => NoTypeExpected
    ArrayExpected expectedOfElements _ => typeExpectationUnlessOpenAsAWhole expectedOfElements
    SliceElementsExpected expectedOfElements => typeExpectationUnlessOpenAsAWhole expectedOfElements
    OpenTypeExpected _ => pure NoTypeExpected
    NoTypeExpected => pure NoTypeExpected
    ConditionExpected => pure NoTypeExpected
    TupleExpected _ => pure NoTypeExpected
  where
    typeExpectationUnlessOpenAsAWhole : (expectedOfElement : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
    typeExpectationUnlessOpenAsAWhole expectedOfElement = do
      resolvedExpectedOfElement <- resolveTypeExpectationThroughFixedVariables expectedOfElement
      pure $ case resolvedExpectedOfElement of
        TypeExpected (TcVariable GeneralTypeDomain _) => NoTypeExpected
        OpenTypeExpected _ => NoTypeExpected
        _ => resolvedExpectedOfElement

||| What is expected of the element of a repetition `[element; count]`: the element type of an
||| expected array type of any length, also when that type is still open. As in Rust, the elements
||| of an expected slice are not expected of it.
|||
||| The expected type is not resolved here. As in Rust, a tuple, an array, an `if`, a `loop` and a
||| borrow look up what is known by now of the type that is expected of them, and a repetition
||| does not: it takes nothing from a type that was open when one of them last looked it up, or
||| when the assignment around it began. With `a: &[i32; 2]`, `s: &[i32]` and an `x` whose type is
||| open, after `let mut y = (x, x);`, `y = ([s], [a; 1]);` is a TypeMismatch at `[a; 1]`, though
||| `[s]` has decided the expected type, and `y = ([s], [a]);` is accepted.
export
typeExpectationOfRepeatedElement : (expected : TypeExpectation) -> TypeExpectation
typeExpectationOfRepeatedElement expected =
  case expected of
    TypeExpected (TcArrayType expectedElementType _) => TypeExpected expectedElementType
    TypeExpected _ => NoTypeExpected
    OpenTypeExpected _ => NoTypeExpected
    ArrayExpected expectedOfElement _ => expectedOfElement
    NoTypeExpected => NoTypeExpected
    ConditionExpected => NoTypeExpected
    TupleExpected _ => NoTypeExpected
    SliceElementsExpected _ => NoTypeExpected

||| `expectedWithFilledHoles` is `expected` after the type of the first value filled its holes, as
||| fillHolesWithTypeOfFirstValue says. Here each array type that filled a hole is put behind a
||| new variable that is fixed to it. A repetition then takes nothing from it, as
||| typeExpectationOfRepeatedElement says, since that part was still open when the code around the
||| values looked up their expected type, and every other expression finds the array type. So with
||| `a: &[i32; 2]`, `s: &[i32]` and an `x` whose type is open, after `let mut y = [x];`, `y = if c
||| { [[s]] } else { [[a; 1]; 1] };` is a TypeMismatch at `[a; 1]`, and `[[a]; 1]` and `[[a; 1]]`
||| are accepted in its place. A part whose type was open as a whole counts as a hole too.
export
hideArrayTypesInFilledHolesFromRepetitions : (valueSpan : SourceSpan) -> (expected : TypeExpectation) -> (expectedWithFilledHoles : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
hideArrayTypesInFilledHolesFromRepetitions valueSpan expected expectedWithFilledHoles =
  case (expected, expectedWithFilledHoles) of
    (NoTypeExpected, TypeExpected arrayType@(TcArrayType _ _)) => expectVariableFixedTo arrayType
    (TypeExpected (TcVariable GeneralTypeDomain _), TypeExpected arrayType@(TcArrayType _ _)) => expectVariableFixedTo arrayType
    (OpenTypeExpected _, TypeExpected arrayType@(TcArrayType _ _)) => expectVariableFixedTo arrayType
    (TupleExpected expectedOfComponents, TupleExpected filledExpectedOfComponents) =>
      TupleExpected <$> traverse (\(expectedOfComponent, filledExpectedOfComponent) => recur expectedOfComponent filledExpectedOfComponent) (zip expectedOfComponents filledExpectedOfComponents)
    (ArrayExpected expectedOfElements _, ArrayExpected filledExpectedOfElements arrayLength) => do
      expectedOfElementsForRepetitions <- recur expectedOfElements filledExpectedOfElements
      pure (ArrayExpected expectedOfElementsForRepetitions arrayLength)
    (SliceElementsExpected expectedOfElements, SliceElementsExpected filledExpectedOfElements) => SliceElementsExpected <$> recur expectedOfElements filledExpectedOfElements
    _ => pure expectedWithFilledHoles
  where
    recur : TypeExpectation -> TypeExpectation -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
    recur expectedOfPart filledExpectedOfPart =
      hideArrayTypesInFilledHolesFromRepetitions valueSpan expectedOfPart (assert_smaller expectedWithFilledHoles filledExpectedOfPart)

    expectVariableFixedTo : (arrayType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
    expectVariableFixedTo arrayType = do
      variableForArrayType <- freshTypeVariable valueSpan GeneralTypeDomain
      case variableForArrayType of
        TcVariable _ variableId => recordInferenceVariableState variableId (FixedTypeVariable arrayType)
        _ => unreachable __FILE__ {function = "hideArrayTypesInFilledHolesFromRepetitions"} {reason = "a fresh type variable is a type variable"}
      pure (TypeExpected variableForArrayType)

--------------------------------------------------------------------------------
-- Pass B: indexing and tuple projection
--------------------------------------------------------------------------------

reportNotIndexable : (indexingSpan : SourceSpan) -> (resolvedIndexedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportNotIndexable indexingSpan resolvedIndexedType = do
  shownIndexedType <- typeToShowInError resolvedIndexedType
  liftTypeError (NotIndexable shownIndexedType indexingSpan)

||| The type whose elements or components an indexing or a tuple indexing reads: the type of
||| the indexed value itself, or the type behind all the references around it. As in Rust, an
||| element or a component has the same type whether or not it is reached through a reference:
||| with `r: &[qbit; 3]`, `r[0]` is a `linear qbit`. A reference type states no quantum usage
||| for the qubits it refers to, so each of them gets an unknown one here. Moving such a qubit
||| out through the reference is MoveOutOfBorrow, which is pass C's check.
typeOfIndexedAggregate : (resolvedIndexedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeOfIndexedAggregate resolvedIndexedType =
  case resolvedIndexedType of
    TcReferenceType _ referencedType => addUnknownQuantumUsageToBareOwnedQbits (typeBehindAllReferences referencedType)
    _ => pure resolvedIndexedType

||| The value of an index or slice endpoint written as an integer literal, such as `3`
||| or `3usize`. Only such an index is checked against a known array length here. A literal
||| beyond the `usize` range has none, since writeback reports the literal itself, as in Rust.
integerLiteralIndexValue : ResolvedExpr -> Maybe Nat
integerLiteralIndexValue (MkAstNode _ _ (ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)))) = do
  literalValue <- integerLiteralValue rawLiteralText
  guard (literalValue <= usizeMaximum)
  pure literalValue
integerLiteralIndexValue _ = Nothing

||| `a[i]` indexes an array or a slice, behind any number of references. The index is
||| decided by its type, not its syntax, since a range may be stored in a local first: a
||| range index must have `usize` endpoints and yields the unsized slice `[T]`; any other
||| index is an element index that must be `usize` and yields `T`. As in Rust, endpoints
||| that all have type `!`, as in `&a[(return 1)..]`, fit a range index too. A range that
||| `rev` reversed selects no slice, so it is a TypeMismatch with `usize`. So is an index of
||| type `!`, although `!` fits where a type is expected: as in Rust, `a[return 1]` is
||| rejected and `a[{ return 1; 0 }]` is not. An index does not decide its own open type,
||| which may still become `usize` or a range, so the indexing then waits for it. No reference
||| is an index, so a reference to a value of open type is rejected at once.
|||
||| On an array, whose length is known, an integer-literal index or slice endpoint past the
||| end is IndexOutOfBounds at the whole indexing expression, where rustc reports a failed
||| index, and literal endpoints that run backwards are BackwardsRange at the range. Leaf is
||| stricter than Rust here, which accepts such an index in code that never runs, and such
||| endpoints anywhere. Constant evaluation checks every index and range that it runs. In a
||| function's body, KnownValuesCheck checks an element index of an array when its value is
||| known, and any other index or range is checked as the program runs.
export
typeIndexing : (indexingSpan : SourceSpan) -> (indexedType : TcType) -> (index : ResolvedExpr) -> (indexType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeIndexing indexingSpan indexedType index indexType = do
  resolvedIndexedType <- resolveTcTypeThroughFixedVariables indexedType
  indexedAggregateType <- typeOfIndexedAggregate resolvedIndexedType
  (elementType, knownArrayLength) <- case the TcType indexedAggregateType of
    TcArrayType elementType arrayLength => pure (elementType, Just arrayLength)
    TcSliceType elementType => pure (elementType, Nothing)
    TcVariable GeneralTypeDomain variableId => reportCouldNotInferOperandType variableId
    _ => reportNotIndexable indexingSpan resolvedIndexedType
  resolvedIndexType <- resolveTcTypeThroughFixedVariables indexType
  case resolvedIndexType of
    TcVariable GeneralTypeDomain _ => pure WaitsForAType
    TcNeverType => liftTypeError (TypeMismatch (TcPrimitiveType TypPrimUsize) TcNeverType index.astInfo.span)
    TcRangeType (ReversedRange _) _ => do
      checkAssignabilityAndRecordCoercions index.astInfo.span index.astInfo.nodeId (TcPrimitiveType TypPrimUsize) resolvedIndexType
      pure (GivesType elementType)
    TcRangeType rangeShape _ => do
      checkAssignabilityAndRecordCoercions index.astInfo.span index.astInfo.nodeId (TcRangeType rangeShape (TcPrimitiveType TypPrimUsize)) resolvedIndexType
      case (knownArrayLength, index.nodeValue) of
        (Just arrayLength, ExprRange maybeStart (MkAstNode _ _ rangeOperator) maybeEnd) =>
          case checkSliceRangeBounds indexingSpan index.astInfo.span arrayLength
                 (maybeStart >>= integerLiteralIndexValue) rangeOperator (maybeEnd >>= integerLiteralIndexValue) of
            Left typeError => liftTypeError typeError
            Right _ => pure ()
        _ => pure ()
      pure (GivesType (TcSliceType elementType))
    _ => do
      checkAssignabilityAndRecordCoercions index.astInfo.span index.astInfo.nodeId (TcPrimitiveType TypPrimUsize) resolvedIndexType
      case (knownArrayLength, integerLiteralIndexValue index) of
        (Just arrayLength, Just indexValue) =>
          when (indexValue >= arrayLength) $
            liftTypeError (IndexOutOfBounds (cast indexValue) arrayLength indexingSpan)
        _ => pure ()
      pure (GivesType elementType)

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
  resolvedTupleType <- resolveTcTypeThroughFixedVariables tupleType
  indexedAggregateType <- typeOfIndexedAggregate resolvedTupleType
  case indexedAggregateType of
    TcTupleType componentTypes =>
      case getAt componentIndex (forget componentTypes) of
        Just componentType => pure componentType
        Nothing => liftTypeError (IndexOutOfBounds (cast componentIndex) (length componentTypes) tupleIndexingSpan)
    TcVariable GeneralTypeDomain variableId => reportCouldNotInferOperandType variableId
    _ => reportNotIndexable tupleIndexingSpan resolvedTupleType

--------------------------------------------------------------------------------
-- Pass B: array lengths
--------------------------------------------------------------------------------

reportIncorrectArrayLengthType : (lengthSpan : SourceSpan) -> (resolvedLengthType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportIncorrectArrayLengthType lengthSpan resolvedLengthType = do
  shownLengthType <- typeToShowInError resolvedLengthType
  liftTypeError (IncorrectArrayLengthType shownLengthType lengthSpan)

||| An array length, a repeat count and a qubit count have type `usize`. As in Rust, a type
||| that is still open becomes `usize`, so an unsuffixed literal needs no suffix, but no other
||| type is converted: even a `u64` needs `as usize`. A length of type `!` never produces a
||| value, so it fits, as it does wherever a type is expected.
export
checkArrayLengthType : (lengthSpan : SourceSpan) -> (lengthType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkArrayLengthType lengthSpan lengthType = do
  resolvedLengthType <- resolveTcTypeThroughFixedVariables lengthType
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
||| qubit nor an exclusive reference (`[r; 3]` with `r: &qbit`). As in Rust, it is checked at
||| writeback, once the element type is final.
export
checkRepeatedElementTypeIsCopyable : (elementSpan : SourceSpan) -> (repeatCount : Nat) -> (elementType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkRepeatedElementTypeIsCopyable elementSpan repeatCount elementType =
  when (repeatCount > 1) $ do
    resolvedElementType <- resolveTcTypeThroughFixedVariables elementType
    when (resolvedTypeHoldsOwnedQbit resolvedElementType || resolvedTypeHoldsExclusiveReference resolvedElementType) $ do
      elementLeafType <- tcTypeToLeafType elementType
      liftTypeError (RepeatedElementNotCopyable elementLeafType elementSpan)
