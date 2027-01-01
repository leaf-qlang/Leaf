module Compiler.Frontend.TypeChecker.Phases.BodyCheck.TypeExpectations

import Compiler.Helper
import Data.List1

import Control.Monad.State
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification

%default total

--------------------------------------------------------------------------------
-- Pass B: types that are expected only in part
--------------------------------------------------------------------------------

||| What is expected of a value where `resolvedType` is expected of it except for some parts,
||| which become holes: a part that `typeNeedsHole` holds for is one, unless it is a tuple or an
||| array, whose own parts are then looked at. A reference type is always expected whole, as in
||| Rust: after `let mut y = &[[]][0..1];`, `y = if c { &[[1; 0]] } else { &[[1; 0], [1; 0]] };`
||| is accepted, since each branch is checked against the slice reference and they are not joined.
export
typeExpectationWithHoles : (typeNeedsHole : TcType -> Bool) -> (resolvedType : TcType) -> TypeExpectation
typeExpectationWithHoles typeNeedsHole resolvedType =
  case resolvedType of
    TcReferenceType _ _ => TypeExpected resolvedType
    _ =>
      if typeNeedsHole resolvedType
        then case resolvedType of
          TcTupleType componentTypes => TupleExpected (map recur componentTypes)
          TcArrayType elementType arrayLength => ArrayExpected (recur elementType) arrayLength
          _ => NoTypeExpected
        else TypeExpected resolvedType
  where
    recur : TcType -> TypeExpectation
    recur partType = typeExpectationWithHoles typeNeedsHole (assert_smaller resolvedType partType)

||| What is expected of a value that may decide the open parts of `resolvedType`, such as the first
||| branch of an `if` or the operand of a borrow: as typeExpectationWithHoles says, but a part that
||| is still open is an OpenTypeExpected. As in Rust, the value's own part decides it while
||| the rest of the value is checked: with `b: [&[i32]; 1]`, `i: usize` and a `k` whose type is open,
||| after `let mut t = (k, b[k]);`, the first `i` in `t = if c { (i, &[1]) } else { (i, &[1, 2]) };`
||| decides the type of `k`, and so the one expected of `&[1]`.
typeExpectationWithOpenParts : (typeNeedsHole : TcType -> Bool) -> (resolvedType : TcType) -> TypeExpectation
typeExpectationWithOpenParts typeNeedsHole resolvedType =
  case resolvedType of
    TcReferenceType _ _ => TypeExpected resolvedType
    TcVariable GeneralTypeDomain _ => OpenTypeExpected resolvedType
    _ =>
      if typeNeedsHole resolvedType || resolvedTypeHoldsOpenGeneralVariable resolvedType
        then case resolvedType of
          TcTupleType componentTypes => TupleExpected (map recur componentTypes)
          TcArrayType elementType arrayLength => ArrayExpected (recur elementType) arrayLength
          _ => if typeNeedsHole resolvedType then NoTypeExpected else TypeExpected resolvedType
        else TypeExpected resolvedType
  where
    recur : TcType -> TypeExpectation
    recur partType = typeExpectationWithOpenParts typeNeedsHole (assert_smaller resolvedType partType)

||| What is expected of a value that is joined with the values before it, where a type is expected
||| of all of them only in part. As in Rust, each hole takes the type that the first value has
||| there: after `let mut y = (v[i], r);`, where the type of `v[i]` is open, `y = if c { (s, r) }
||| else { (&[1], r) };` with `s: &[i32]` is accepted. A function in that type stays a hole, since
||| functions are joined. So does a part that is `!`, which tells nothing: a first value that never
||| finishes, such as `{ return }`, leaves `expected` as it is.
|||
||| A part of the first value that is still open fills its hole with that open type, as an
||| OpenTypeExpected, so that a part of a later value may decide it: with `b: [&[i32]; 1]`, `i:
||| usize` and a `k` whose type is open, after `let mut t = (k, b[k]);`, the `i` in `t = loop { if c
||| { break (k, b[k]); } break (i, &[1]); };` decides the type of `k`, and so the one expected of
||| `&[1]`.
fillHolesWithTypeOfFirstValue : (expected : TypeExpectation) -> (resolvedTypeOfFirstValue : TcType) -> TypeExpectation
fillHolesWithTypeOfFirstValue expected resolvedTypeOfFirstValue =
  case (expected, resolvedTypeOfFirstValue) of
    (NoTypeExpected, TcNeverType) => NoTypeExpected
    (NoTypeExpected, _) => typeExpectationWithOpenParts resolvedTypeHoldsFunctionValue resolvedTypeOfFirstValue
    (TupleExpected expectedOfComponents, TcTupleType componentTypes) =>
      if length expectedOfComponents == length componentTypes
        then TupleExpected (zipWith recur expectedOfComponents componentTypes)
        else expected
    (ArrayExpected expectedOfElements arrayLength, TcArrayType elementType _) => ArrayExpected (recur expectedOfElements elementType) arrayLength
    (SliceElementsExpected expectedOfElements, TcArrayType elementType _) => SliceElementsExpected (recur expectedOfElements elementType)
    _ => expected
  where
    recur : TypeExpectation -> TcType -> TypeExpectation
    recur expectedOfPart partType = fillHolesWithTypeOfFirstValue expectedOfPart (assert_smaller resolvedTypeOfFirstValue partType)

||| Resolves every type that is expected, as a whole or of a part, as
||| resolveTcTypeThroughFixedVariables does. An open type that is decided by now is a TypeExpected.
resolveTypeExpectationThroughFixedVariables : (expected : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
resolveTypeExpectationThroughFixedVariables expected =
  case expected of
    NoTypeExpected => pure NoTypeExpected
    TypeExpected expectedType => TypeExpected <$> resolveTcTypeThroughFixedVariables expectedType
    OpenTypeExpected expectedType => do
      resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
      pure $ case resolvedExpectedType of
        TcVariable GeneralTypeDomain _ => OpenTypeExpected resolvedExpectedType
        _ => TypeExpected resolvedExpectedType
    ConditionExpected => pure ConditionExpected
    TupleExpected expectedOfComponents =>
      TupleExpected <$> traverse (\expectedOfComponent => resolveTypeExpectationThroughFixedVariables (assert_smaller expectedOfComponents expectedOfComponent)) expectedOfComponents
    ArrayExpected expectedOfElements arrayLength => do
      resolvedExpectedOfElements <- resolveTypeExpectationThroughFixedVariables expectedOfElements
      pure (ArrayExpected resolvedExpectedOfElements arrayLength)
    SliceElementsExpected expectedOfElements => SliceElementsExpected <$> resolveTypeExpectationThroughFixedVariables expectedOfElements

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
-- Pass B: types expected of a borrow's operand
--------------------------------------------------------------------------------

||| What is expected of a borrow's operand where `expected` is expected of the borrow.
||| As in Rust, the operand is not coerced itself and keeps its own type, but an operand that
||| builds a new value takes the expected types of its parts, so that each part may be
||| coerced: with `&[&[i32]]` expected, both elements of `&[&[1, 2], &[3]]` become `&[i32]`.
||| An inner borrow does the same for its own operand: `& &[1, 2]` is a `& &[i32; 2]`, and no
||| `& &[i32]`. Nothing is expected of any other operand, a place above all.
|||
||| An owned qubit is a hole, since no referenced type states its quantum usage. An open part is
||| decided by the operand's own part, as typeExpectationWithOpenParts says, and so is a referenced
||| type that is open as a whole: with `a: &[i32; 2]` and a `y` whose type is open, after `let mut t =
||| &y;`, `t = &loop { if c { break a; } let w: &[i32] = *t; break a; };` is accepted. The elements of
||| a slice are expected of an array of any length, as SliceElementsExpected says.
|||
||| In a condition, nothing is expected of the operand, since no reference is a condition, nor
||| where a tuple or an array is expected.
export
typeExpectationOfBorrowedOperand : (expected : TypeExpectation) -> (operand : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
typeExpectationOfBorrowedOperand expected (MkAstNode _ _ operandNode) =
  case expected of
    TypeExpected expectedType => do
      resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
      pure $ case resolvedExpectedType of
        TcReferenceType _ resolvedReferencedType =>
          let expectedOfNewValue : TypeExpectation
              expectedOfNewValue =
                case resolvedReferencedType of
                  TcSliceType elementType => SliceElementsExpected (typeExpectationWithOpenParts resolvedTypeHoldsOwnedQbit elementType)
                  TcVariable GeneralTypeDomain _ => TypeExpected resolvedReferencedType
                  _ => typeExpectationWithOpenParts resolvedTypeHoldsOwnedQbit resolvedReferencedType
          in case operandNode of
            ExprTuple _ => expectedOfNewValue
            ExprArray _ => expectedOfNewValue
            ExprRepeatedArray _ _ => expectedOfNewValue
            ExprBlock _ => expectedOfNewValue
            ExprIf _ => expectedOfNewValue
            ExprLoop _ => expectedOfNewValue
            ExprUnary _ _ => expectedOfNewValue
            ExprMatch _ => notImplemented __FILE__ {function = "typeExpectationOfBorrowedOperand"} {feature = "match"}
            _ => NoTypeExpected
        _ => NoTypeExpected
    OpenTypeExpected _ => pure NoTypeExpected
    NoTypeExpected => pure NoTypeExpected
    ConditionExpected => pure NoTypeExpected
    TupleExpected _ => pure NoTypeExpected
    ArrayExpected _ _ => pure NoTypeExpected
    SliceElementsExpected _ => pure NoTypeExpected

--------------------------------------------------------------------------------
-- Pass B: types expected of the parts of an `if`, a `loop` or a block
--------------------------------------------------------------------------------

||| Whether a type is expected that is still open as a whole, so that other code decides it.
export
expectedTypeIsOpenAsAWhole : (expected : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) Bool
expectedTypeIsOpenAsAWhole expected =
  case expected of
    TypeExpected expectedType => typeIsOpenAsAWhole expectedType
    OpenTypeExpected expectedType => typeIsOpenAsAWhole expectedType
    NoTypeExpected => pure False
    ConditionExpected => pure False
    TupleExpected _ => pure False
    ArrayExpected _ _ => pure False
    SliceElementsExpected _ => pure False
  where
    typeIsOpenAsAWhole : (expectedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
    typeIsOpenAsAWhole expectedType = do
      resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
      pure $ case resolvedExpectedType of
        TcVariable GeneralTypeDomain _ => True
        _ => False

||| What is expected of the branches of an `if` of which `expected` is expected. Where that type is
||| open as a whole, nothing is expected of them: checking them in turn would fix it to the first
||| one's type, where a join finds the type they share (for functions, with the least effect that
||| allows them all). A type with an open part is expected of them part by part, and they are joined
||| as well. The first branch decides the open parts, as typeExpectationWithOpenParts says, and
||| typeExpectationOfNextJoinedValue says what a later one takes.
export
typeExpectationOfBranches : (expected : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
typeExpectationOfBranches expected = do
  expectedTypeIsOpen <- expectedTypeIsOpenAsAWhole expected
  if expectedTypeIsOpen
    then pure NoTypeExpected
    else typeExpectationOfPart expected
  where
    typeExpectationOfPart : (expectedOfPart : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
    typeExpectationOfPart expectedOfPart =
      case expectedOfPart of
        TypeExpected expectedType => typeExpectationWithOpenParts (const False) <$> resolveTcTypeThroughFixedVariables expectedType
        OpenTypeExpected expectedType => typeExpectationWithOpenParts (const False) <$> resolveTcTypeThroughFixedVariables expectedType
        NoTypeExpected => pure NoTypeExpected
        ConditionExpected => pure ConditionExpected
        TupleExpected expectedOfComponents =>
          TupleExpected <$> traverse (\expectedOfComponent => typeExpectationOfPart (assert_smaller expectedOfComponents expectedOfComponent)) expectedOfComponents
        ArrayExpected expectedOfElements arrayLength => do
          expectedOfElementsOfBranches <- typeExpectationOfPart expectedOfElements
          pure (ArrayExpected expectedOfElementsOfBranches arrayLength)
        SliceElementsExpected expectedOfElements => SliceElementsExpected <$> typeExpectationOfPart expectedOfElements

||| `expected` with a hole for each part that is still open. With `k: classical fn()` and `h: fn()`,
||| `[(h, []), if c { (h, [k; 0]) } else { (h, [h; 0]) }]` is accepted in either order of the
||| branches: the element type of `[]` is open, and the first branch does not decide it, since its
||| own element type is a function, which is joined with that of the second one.
export
typeExpectationWithHolesForOpenParts : (expected : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
typeExpectationWithHolesForOpenParts expected =
  case expected of
    TypeExpected expectedType => typeExpectationWithHoles resolvedTypeHoldsOpenGeneralVariable <$> resolveTcTypeThroughFixedVariables expectedType
    OpenTypeExpected expectedType => typeExpectationWithHoles resolvedTypeHoldsOpenGeneralVariable <$> resolveTcTypeThroughFixedVariables expectedType
    NoTypeExpected => pure NoTypeExpected
    ConditionExpected => pure ConditionExpected
    TupleExpected expectedOfComponents =>
      TupleExpected <$> traverse (\expectedOfComponent => typeExpectationWithHolesForOpenParts (assert_smaller expectedOfComponents expectedOfComponent)) expectedOfComponents
    ArrayExpected expectedOfElements arrayLength => do
      expectedOfElementsWithHoles <- typeExpectationWithHolesForOpenParts expectedOfElements
      pure (ArrayExpected expectedOfElementsWithHoles arrayLength)
    SliceElementsExpected expectedOfElements => SliceElementsExpected <$> typeExpectationWithHolesForOpenParts expectedOfElements

||| What is expected of the next one of several joined values, where `expectedOfValues` is expected
||| of all of them, only in part, and `typeOfFirstValue` is the type of the first one, or `!` before
||| it. A first value decides the open parts, except one where it holds a function, which is a hole
||| for a later value, as fillHolesWithTypeOfFirstValue says. A first value of type `!`, or of a type
||| that is still open as a whole, as that of `{ return }` is, decides nothing, so the next one counts
||| as the first.
export
typeExpectationOfNextJoinedValue : (expectedOfValues : TypeExpectation) -> (typeOfFirstValue : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
typeExpectationOfNextJoinedValue expectedOfValues typeOfFirstValue = do
  resolvedTypeOfFirstValue <- resolveTcTypeThroughFixedVariables typeOfFirstValue
  case resolvedTypeOfFirstValue of
    TcNeverType => pure expectedOfValues
    TcVariable GeneralTypeDomain _ => pure expectedOfValues
    _ => do
      expectedWithHoles <- typeExpectationWithHolesForOpenParts expectedOfValues
      pure (fillHolesWithTypeOfFirstValue expectedWithHoles resolvedTypeOfFirstValue)

||| What is expected of the next branch of an `if`, where `expectedOfBranches` is expected of all
||| of them and `typeOfFirstBranch` is the type of the first one, or `!` before it, as
||| typeExpectationOfNextJoinedValue says. Both are resolved anew for each `if` of a chain, since the
||| branch before may have decided an open part of them.
export
typeExpectationOfNextBranch : (expectedOfBranches : TypeExpectation) -> (typeOfFirstBranch : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
typeExpectationOfNextBranch expectedOfBranches typeOfFirstBranch =
  case expectedOfBranches of
    NoTypeExpected => pure NoTypeExpected
    _ => do
      resolvedExpectedOfBranches <- resolveTypeExpectationThroughFixedVariables expectedOfBranches
      typeExpectationOfNextJoinedValue resolvedExpectedOfBranches typeOfFirstBranch

||| Whether a value leaves the type expected of it open: that type is still open, and so is the
||| value's own type, or the value has type `!`, or it holds a function or a gate. The value may
||| be joined with another one, to the least effect that allows both, so the type of the joined
||| values decides: with `k: classical fn()` and `h: fn()`, `let g = loop { if c { break { k }; }
||| break h; };` is accepted.
export
valueLeavesExpectedTypeOpen : (expectedType : TcType) -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
valueLeavesExpectedTypeOpen expectedType valueType = do
  resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
  resolvedValueType <- resolveTcTypeThroughFixedVariables valueType
  pure $ case (resolvedExpectedType, resolvedValueType) of
    (TcVariable GeneralTypeDomain _, TcVariable GeneralTypeDomain _) => True
    (TcVariable GeneralTypeDomain _, TcNeverType) => True
    (TcVariable GeneralTypeDomain _, _) => resolvedTypeHoldsFunctionValue resolvedValueType
    _ => False

||| Whether a part of a value leaves the type open that is expected of it. A function or a gate
||| does, since it may be joined with another one, to the least effect that allows both, and so does
||| an owned qubit, since the type may be that of a borrow's operand, which states no quantum usage.
export
partLeavesExpectedTypeOpen : (partType : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
partLeavesExpectedTypeOpen partType = do
  resolvedPartType <- resolveTcTypeThroughFixedVariables partType
  pure (resolvedTypeHoldsFunctionValue resolvedPartType || resolvedTypeHoldsOwnedQbit resolvedPartType)

||| The type that is made of the parts of `expected`, with a new variable for each part of which nothing
||| is expected.
typeMadeOfExpectedParts : (valueSpan : SourceSpan) -> (expected : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeMadeOfExpectedParts valueSpan expected =
  case expected of
    NoTypeExpected => freshTypeVariable valueSpan GeneralTypeDomain
    TypeExpected expectedType => pure expectedType
    OpenTypeExpected expectedType => pure expectedType
    TupleExpected expectedOfComponents =>
      TcTupleType <$> traverse (\expectedOfComponent => typeMadeOfExpectedParts valueSpan (assert_smaller expectedOfComponents expectedOfComponent)) expectedOfComponents
    ArrayExpected expectedOfElements arrayLength => do
      elementType <- typeMadeOfExpectedParts valueSpan expectedOfElements
      pure (TcArrayType elementType arrayLength)
    ConditionExpected => unreachable __FILE__ {function = "typeMadeOfExpectedParts"} {reason = "a condition is not expected of a part of a tuple or an array"}
    SliceElementsExpected _ => unreachable __FILE__ {function = "typeMadeOfExpectedParts"} {reason = "the elements of a slice are expected only of a borrow's operand, not of a part of a tuple or an array"}

||| Lets a value that is typed decide the open parts of a type that is expected of it only in part,
||| for the code after it: with `p: [usize; 1]`, `b: [&[i32]; 1]` and a `k` whose type is open, after
||| `let mut t = ([k], b[k]);`, the `p` in `t = if c { (p, &[1]) } else { (p, &[1, 2]) };` decides
||| the type of `k`, and so the one expected of `&[1]`. As in Rust, a part that does not fit is a
||| TypeMismatch at the value. A part of type `!` decides nothing, and neither does a function or an
||| owned qubit, as partLeavesExpectedTypeOpen says.
|||
||| A value whose type is open as a whole takes the type that is made of the expected parts, as in Rust.
||| The code after the value then finds these parts: with `y` and `z` of open type, after `let mut e =
||| [y];`, `e = if c { z } else { let w: &[i32] = z[0]; [&[1]] };` is accepted. A part of which nothing is
||| expected, such as a function, is left to the join with the other values. Where the elements of a slice
||| are expected, the length of the array is not known, so the type of the value stays open.
export
decideOpenPartsOfExpectedType : (valueSpan : SourceSpan) -> (expected : TypeExpectation) -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
decideOpenPartsOfExpectedType valueSpan expected valueType = do
  resolvedValueType <- resolveTcTypeThroughFixedVariables valueType
  case (expected, resolvedValueType) of
    (_, TcNeverType) => pure ()
    (TypeExpected expectedType, _) => decideOpenPartsOfType expectedType resolvedValueType
    (OpenTypeExpected expectedType, _) => decideOpenPartsOfType expectedType resolvedValueType
    (TupleExpected _, TcVariable GeneralTypeDomain _) => giveExpectedPartsToOpenType resolvedValueType
    (ArrayExpected _ _, TcVariable GeneralTypeDomain _) => giveExpectedPartsToOpenType resolvedValueType
    (TupleExpected expectedOfComponents, TcTupleType componentTypes) =>
      when (length expectedOfComponents == length componentTypes) $
        traverse_
          (\(expectedOfComponent, componentType) => decideOpenPartsOfExpectedType valueSpan (assert_smaller expected expectedOfComponent) componentType)
          (zip expectedOfComponents componentTypes)
    (ArrayExpected expectedOfElements _, TcArrayType elementType _) => decideOpenPartsOfExpectedType valueSpan (assert_smaller expected expectedOfElements) elementType
    _ => pure ()
  where
    giveExpectedPartsToOpenType : (openValueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
    giveExpectedPartsToOpenType openValueType = do
      typeOfExpectedParts <- typeMadeOfExpectedParts valueSpan expected
      unify valueSpan typeOfExpectedParts openValueType

    decideOpenPartsOfType : (expectedType : TcType) -> (resolvedTypeOfPart : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
    decideOpenPartsOfType expectedType resolvedTypeOfPart = do
      expectedTypeIsKnown <- typeHoldsNoOpenGeneralVariable expectedType
      expectedTypeIsLeftOpen <- partLeavesExpectedTypeOpen resolvedTypeOfPart
      unless (expectedTypeIsKnown || expectedTypeIsLeftOpen) $
        unify valueSpan expectedType resolvedTypeOfPart

||| The type of the first branch of an `if` for the branches after a `then` block of type
||| `thenType`. `typeOfFirstBranch` is that type before the block, or `!` when there is none. It
||| stays, unless it tells nothing: when it is `!`, or still open as a whole, as that of `{ return }`
||| is, the `then` block counts as the first branch.
export
typeOfFirstBranchAfterThenBlock : (typeOfFirstBranch : TcType) -> (thenType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeOfFirstBranchAfterThenBlock typeOfFirstBranch thenType = do
  resolvedTypeOfFirstBranch <- resolveTcTypeThroughFixedVariables typeOfFirstBranch
  pure $ case resolvedTypeOfFirstBranch of
    TcNeverType => thenType
    TcVariable GeneralTypeDomain _ => thenType
    _ => typeOfFirstBranch

||| What is expected of the `break` values of a `loop` of which `expected` is expected, when no type
||| is suggested to it: what is expected of the branches of an `if`, but, as in Rust, the elements of
||| an expected slice do not reach them.
export
typeExpectationOfBreakValues : (expected : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
typeExpectationOfBreakValues expected =
  case expected of
    SliceElementsExpected _ => pure NoTypeExpected
    _ => typeExpectationOfBranches expected

||| What is expected of the next `break` value of a `loop`, where `expectedOfBreakValues` is expected
||| of all of them only in part, as typeExpectationOfNextJoinedValue says. It is NoTypeExpected where
||| a type is expected of them as a whole or not at all. An array type that the first value gives to a
||| hole is hidden from a repetition, as hideArrayTypesInFilledHolesFromRepetitions says.
export
partialTypeExpectationOfNextBreakValue : (breakValueSpan : SourceSpan) -> (expectedOfBreakValues : TypeExpectation) -> (earlierBreakValues : ValuesJoinedSoFar) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
partialTypeExpectationOfNextBreakValue breakValueSpan expectedOfBreakValues earlierBreakValues =
  case expectedOfBreakValues of
    NoTypeExpected => pure NoTypeExpected
    ConditionExpected => pure NoTypeExpected
    TypeExpected _ => pure NoTypeExpected
    _ => do
      expectedWithFilledHoles <- typeExpectationOfNextJoinedValue expectedOfBreakValues earlierBreakValues.typeOfFirstValue
      hideArrayTypesInFilledHolesFromRepetitions breakValueSpan expectedOfBreakValues expectedWithFilledHoles

||| The type that is suggested to a `loop` of which `expected` is expected, if any: the first
||| `break` value must fit it, as LoopContext says. A known type is suggested, and, as in Rust,
||| so is a reference type with an open part. Any other type with an open part is not: that part,
||| or the type itself where it is open as a whole, may be a function, and functions are joined.
||| Nor is one that is expected only in part.
export
suggestedTypeOfLoop : (expected : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TcType)
suggestedTypeOfLoop expected =
  case expected of
    TypeExpected expectedType => do
      resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
      pure $ case resolvedExpectedType of
        TcReferenceType _ _ => Just resolvedExpectedType
        _ => if resolvedTypeHoldsOpenGeneralVariable resolvedExpectedType then Nothing else Just resolvedExpectedType
    OpenTypeExpected _ => pure Nothing
    NoTypeExpected => pure Nothing
    ConditionExpected => pure Nothing
    TupleExpected _ => pure Nothing
    ArrayExpected _ _ => pure Nothing
    SliceElementsExpected _ => pure Nothing

||| Whether a `break` value must fit `expectedType`, the type that its `loop` expects of it as
||| it was when the `loop` began, so that the value cannot change the type of the `loop`. As in
||| Rust, a value with another type changes it only when both types are references. A type with a
||| part that was open was not expected of the `loop`: it is that of a value before it, with
||| which any type may still be joined.
export
breakValueMustFitExpectedType : (expectedType : TcType) -> Bool
breakValueMustFitExpectedType expectedType =
  case expectedType of
    TcReferenceType _ _ => False
    _ => not (resolvedTypeHoldsOpenGeneralVariable expectedType)

||| What is expected of the final expression of a block of which `expectedOfBlock` is expected,
||| once the statements of the block are checked. A statement may decide a type that was open as
||| a whole before the block, as a `break` of the loop around it does. That type is then expected
||| of the final expression too, unless it holds a function or a gate, since a join finds the
||| least effect that allows all the functions: with `k: classical fn()`, `h: fn()` and an `e`
||| whose type is open, `loop { if c { break e; } break { e = k; h }; };` is accepted.
export
typeExpectationOfBlockTail : (expectedOfBlock : TypeExpectation) -> (expectedTypeWasOpenBeforeBlock : Bool) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
typeExpectationOfBlockTail expectedOfBlock expectedTypeWasOpenBeforeBlock =
  case expectedOfBlock of
    TypeExpected expectedType => do
      resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
      pure (if expectedTypeWasOpenBeforeBlock && resolvedTypeHoldsFunctionValue resolvedExpectedType then NoTypeExpected else expectedOfBlock)
    OpenTypeExpected _ => pure expectedOfBlock
    NoTypeExpected => pure NoTypeExpected
    ConditionExpected => pure ConditionExpected
    TupleExpected _ => pure expectedOfBlock
    ArrayExpected _ _ => pure expectedOfBlock
    SliceElementsExpected _ => pure expectedOfBlock
