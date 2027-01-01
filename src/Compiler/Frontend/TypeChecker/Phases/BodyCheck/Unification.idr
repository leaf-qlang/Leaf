module Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification

import Compiler.Helper
import Data.List1
import Data.Maybe
import Data.SortedMap

import Control.Monad.State
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token

%default total

--------------------------------------------------------------------------------
-- Pass B: unification
--------------------------------------------------------------------------------

export
typeIsInVariableDomain : TcType -> TypeVariableDomain -> Bool
typeIsInVariableDomain _ GeneralTypeDomain = True
typeIsInVariableDomain (TcPrimitiveType primitiveName) IntegerLiteralDomain =
  isJust (integerBitWidth primitiveName) || primitiveName == TypPrimBit
typeIsInVariableDomain (TcPrimitiveType primitiveName) FloatLiteralDomain =
  primitiveName `elem` [TypPrimF32, TypPrimF64, TypPrimAngle32, TypPrimAngle64]
typeIsInVariableDomain _ _ = False

supportKindListsAreEqualAsSets : List SupportKind -> List SupportKind -> Bool
supportKindListsAreEqualAsSets firstSupportKinds secondSupportKinds =
  all (`elem` secondSupportKinds) firstSupportKinds && all (`elem` firstSupportKinds) secondSupportKinds

||| Whether a type, once resolved, holds no open general variable, so that every part of it
||| is known (an open `{integer}` or `{float}` variable counts as known).
export
typeHoldsNoOpenGeneralVariable : TcType -> StateT TypeCheckerState (Either CheckFailure) Bool
typeHoldsNoOpenGeneralVariable tcType = do
  resolvedType <- resolveTcTypeThroughFixedVariables tcType
  pure (not (resolvedTypeHoldsOpenGeneralVariable resolvedType))

||| The type pass B recorded for an expression it has already typed, resolved.
export
recordedResolvedExpressionType : (typedExpression : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
recordedResolvedExpressionType typedExpression = do
  checkerState <- get
  case lookup typedExpression.astInfo.nodeId checkerState.inferenceState.expressionTypes of
    Just expressionType => resolveTcTypeThroughFixedVariables expressionType
    Nothing => unreachable __FILE__ {function = "recordedResolvedExpressionType"} {reason = "an expression's type was asked for before the expression was typed"}

export
reportTypeMismatch : SourceSpan -> (expected : TcType) -> (actual : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportTypeMismatch sourceSpan expectedType actualType = do
  shownExpectedType <- typeToShowInError expectedType
  shownActualType <- typeToShowInError actualType
  liftTypeError (TypeMismatch shownExpectedType shownActualType sourceSpan)

reportUnsizedValue : (valueSpan : SourceSpan) -> (resolvedSliceType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportUnsizedValue valueSpan resolvedSliceType = do
  shownSliceType <- typeToShowInError resolvedSliceType
  liftTypeError (UnsizedValue shownSliceType valueSpan)

||| A general variable stands for the type of a value: an empty array's element, a pattern
||| component or a local without a written type. A value is held by value, so its type may
||| not be or hold a slice, which a reference annotation could otherwise give it: in `let x;
||| let r: &[i32] = &x;` the variable would make `x` a `[i32]`. Only a variable made by
||| freshTypeVariableThatMayBecomeSlice may become a slice type itself, as `y[a]` does in `let
||| r: &[i32] = &y[a];` when the type of `a` is still open.
checkGeneralVariableTypeHoldsNoSliceByValue : (variableId : Nat) -> (candidateType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkGeneralVariableTypeHoldsNoSliceByValue variableId candidateType =
  case candidateType of
    TcSliceType elementType => do
      variableInfo <- infoOfOpenGeneralTypeVariable variableId
      reportSliceHeldByValueIn (if variableInfo.mayBecomeSlice then elementType else candidateType)
    _ => reportSliceHeldByValueIn candidateType
  where
    reportSliceHeldByValueIn : TcType -> StateT TypeCheckerState (Either CheckFailure) ()
    reportSliceHeldByValueIn typeThatHoldsNoSlice =
      case firstSliceTypeHeldByValue typeThatHoldsNoSlice of
        Nothing => pure ()
        Just sliceType => do
          reportSpan <- reportSpanOfUnsizedGeneralVariable variableId
          reportUnsizedValue reportSpan sliceType

unifyQuantumUsagesAndReturnWhetherTheyMatch : (expected : TcQuantumUsage) -> (actual : TcQuantumUsage) -> StateT TypeCheckerState (Either CheckFailure) Bool
unifyQuantumUsagesAndReturnWhetherTheyMatch expectedQuantumUsage actualQuantumUsage = do
  resolvedExpectedQuantumUsage <- resolveQuantumUsageThroughFixedVariables expectedQuantumUsage
  resolvedActualQuantumUsage <- resolveQuantumUsageThroughFixedVariables actualQuantumUsage
  case (resolvedExpectedQuantumUsage, resolvedActualQuantumUsage) of
    (KnownQuantumUsage expectedQualifier, KnownQuantumUsage actualQualifier) =>
      pure (expectedQualifier == actualQualifier)
    (UnknownQuantumUsage expectedVariableId, KnownQuantumUsage _) => do
      recordInferenceVariableState expectedVariableId (FixedQuantumUsage resolvedActualQuantumUsage)
      pure True
    (KnownQuantumUsage _, UnknownQuantumUsage actualVariableId) => do
      recordInferenceVariableState actualVariableId (FixedQuantumUsage resolvedExpectedQuantumUsage)
      pure True
    (UnknownQuantumUsage expectedVariableId, UnknownQuantumUsage actualVariableId) => do
      unless (expectedVariableId == actualVariableId) $
        recordInferenceVariableState actualVariableId (FixedQuantumUsage resolvedExpectedQuantumUsage)
      pure True

||| Gives every bare qubit, one without a quantum usage qualifier, in an owned position of
||| the type, one not behind a reference or inside a function type, a fresh unknown
||| quantum usage qualifier.
export
addUnknownQuantumUsageToBareOwnedQbits : (resolvedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
addUnknownQuantumUsageToBareOwnedQbits resolvedType =
  case resolvedType of
    TcPrimitiveType TypPrimQbit => do
      unknownQuantumUsage <- freshQuantumUsageVariable
      pure (TcQuantumQualifiedType unknownQuantumUsage resolvedType)
    TcTupleType componentTypes => TcTupleType <$> traverse recur componentTypes
    TcArrayType elementType arrayLength => (\qualifiedElementType => TcArrayType qualifiedElementType arrayLength) <$> recur elementType
    TcSliceType elementType => TcSliceType <$> recur elementType
    TcRangeType rangeShape elementType => TcRangeType rangeShape <$> recur elementType
    _ => pure resolvedType
  where
    recur : TcType -> StateT TypeCheckerState (Either CheckFailure) TcType
    recur componentType = addUnknownQuantumUsageToBareOwnedQbits (assert_smaller resolvedType componentType)

-- Two merged general variables stand for one type, so it defaults to `!` when either did,
-- and it may become a slice only when both could. Merging never fails, so this is always
-- True, which unifyWithFuel returns for two types that unify.
export
mergeTypeVariableInto : (variableThatStaysOpen : TcType) -> (mergedVariableId : Nat) -> StateT TypeCheckerState (Either CheckFailure) Bool
mergeTypeVariableInto variableThatStaysOpen mergedVariableId = do
  case variableThatStaysOpen of
    TcVariable GeneralTypeDomain openVariableId => do
      openVariableInfo <- infoOfOpenGeneralTypeVariable openVariableId
      mergedVariableInfo <- infoOfOpenGeneralTypeVariable mergedVariableId
      recordInferenceVariableState openVariableId $
        OpenGeneralTypeVariable
          ({ defaultsToNever := openVariableInfo.defaultsToNever || mergedVariableInfo.defaultsToNever
           , mayBecomeSlice := openVariableInfo.mayBecomeSlice && mergedVariableInfo.mayBecomeSlice
           } openVariableInfo)
    _ => pure ()
  recordInferenceVariableState mergedVariableId (FixedTypeVariable variableThatStaysOpen)
  pure True

-- Unifying compares two types part by part. A part may be a variable that is already fixed,
-- even by an earlier part of the same two types: unifying `(a, a)` with `([i32; 1], b)`
-- fixes `a` at the first component. Going on with the type that such a variable is fixed to
-- takes one unit of fuel. Both types are resolved then, so the next unit can only be taken
-- for a variable that was still open at this one. No variable takes two units on the way to
-- a part, and unifying creates no type variables, so as many units as there are variables
-- always suffice.
unifyWithFuel : (fuel : Nat) -> SourceSpan -> (comparingReferencedTypes : Bool) -> (expected : TcType) -> (actual : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
unifyWithFuel fuel sourceSpan comparingReferencedTypes expectedType actualType = do
  expectedTypeIsFixedVariable <- typeIsFixedVariable expectedType
  actualTypeIsFixedVariable <- typeIsFixedVariable actualType
  if expectedTypeIsFixedVariable || actualTypeIsFixedVariable
    then
      case fuel of
        Z => unreachable __FILE__ {function = "unifyWithFuel"} {reason = "more fixed variables were followed than there are variables"}
        S remainingFuel => do
          resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
          resolvedActualType <- resolveTcTypeThroughFixedVariables actualType
          unifyWithFuel remainingFuel sourceSpan comparingReferencedTypes resolvedExpectedType resolvedActualType
    else
      case (expectedType, actualType) of
        (TcVariable expectedDomain expectedVariableId, TcVariable actualDomain actualVariableId) =>
          case (expectedDomain, actualDomain) of
            (IntegerLiteralDomain, FloatLiteralDomain) => pure False
            (FloatLiteralDomain, IntegerLiteralDomain) => pure False
            (GeneralTypeDomain, IntegerLiteralDomain) => mergeTypeVariableInto actualType expectedVariableId
            (GeneralTypeDomain, FloatLiteralDomain) => mergeTypeVariableInto actualType expectedVariableId
            (IntegerLiteralDomain, GeneralTypeDomain) => mergeTypeVariableInto expectedType actualVariableId
            (FloatLiteralDomain, GeneralTypeDomain) => mergeTypeVariableInto expectedType actualVariableId
            -- Both have the same domain. Variables are numbered in creation order, and the first
            -- created one stays open whatever the order of the merges. A CannotInferType is
            -- reported at its report span, so it does not depend on that order either.
            _ =>
              case compare expectedVariableId actualVariableId of
                LT => mergeTypeVariableInto expectedType actualVariableId
                GT => mergeTypeVariableInto actualType expectedVariableId
                EQ => pure True
        (TcVariable expectedDomain expectedVariableId, _) => fixTypeVariableIfTypeIsInItsDomain expectedDomain expectedVariableId actualType
        (_, TcVariable actualDomain actualVariableId) => fixTypeVariableIfTypeIsInItsDomain actualDomain actualVariableId expectedType
        (TcPrimitiveType expectedPrimitive, TcPrimitiveType actualPrimitive) => pure (expectedPrimitive == actualPrimitive)
        (TcNamedType expectedSymbolId, TcNamedType actualSymbolId) => pure (expectedSymbolId == actualSymbolId)
        (TcUnitType, TcUnitType) => pure True
        (TcTupleType expectedElementTypes, TcTupleType actualElementTypes) =>
          unifyComponentLists comparingReferencedTypes (forget expectedElementTypes) (forget actualElementTypes)
        -- The element types are unified even when the lengths differ, so the element
        -- variable of an empty array is solved and the mismatch can show both types.
        (TcArrayType expectedElementType expectedLength, TcArrayType actualElementType actualLength) => do
          elementTypesMatch <- unifyComponents comparingReferencedTypes expectedElementType actualElementType
          pure (elementTypesMatch && expectedLength == actualLength)
        (TcSliceType expectedElementType, TcSliceType actualElementType) =>
          unifyComponents comparingReferencedTypes expectedElementType actualElementType
        (TcRangeType expectedRangeShape expectedElementType, TcRangeType actualRangeShape actualElementType) =>
          if expectedRangeShape == actualRangeShape
            then unifyComponents comparingReferencedTypes expectedElementType actualElementType
            else pure False
        (TcReferenceType expectedBorrowKind expectedReferencedType, TcReferenceType actualBorrowKind actualReferencedType) =>
          if expectedBorrowKind == actualBorrowKind
            then unifyComponents True expectedReferencedType actualReferencedType
            else pure False
        -- A function type's parameter and result types are its own owned positions, so their
        -- qualifiers are compared even when the function type is behind a reference.
        (TcFunctionType expectedEffect expectedSupportKinds expectedParameterTypes expectedResultType,
         TcFunctionType actualEffect actualSupportKinds actualParameterTypes actualResultType) =>
          if expectedEffect == actualEffect && supportKindListsAreEqualAsSets expectedSupportKinds actualSupportKinds
            then do
              parameterTypesMatch <- unifyComponentLists False expectedParameterTypes actualParameterTypes
              if parameterTypesMatch
                then unifyComponents False expectedResultType actualResultType
                else pure False
            else pure False
        (TcGateType expectedAngleCount expectedQbitCount expectedEffect, TcGateType actualAngleCount actualQbitCount actualEffect) =>
          pure (expectedAngleCount == actualAngleCount && expectedQbitCount == actualQbitCount && expectedEffect == actualEffect)
        (TcQuantumQualifiedType expectedQuantumUsage expectedQualifiedType, TcQuantumQualifiedType actualQuantumUsage actualQualifiedType) =>
          if comparingReferencedTypes
            then unifyComponents True expectedQualifiedType actualQualifiedType
            else do
              quantumUsagesMatch <- unifyQuantumUsagesAndReturnWhetherTheyMatch expectedQuantumUsage actualQuantumUsage
              if quantumUsagesMatch
                then unifyComponents False expectedQualifiedType actualQualifiedType
                else pure False
        (TcQuantumQualifiedType _ expectedQualifiedType, _) =>
          if comparingReferencedTypes
            then unifyWithFuel fuel sourceSpan True (assert_smaller expectedType expectedQualifiedType) actualType
            else pure False
        (_, TcQuantumQualifiedType _ actualQualifiedType) =>
          if comparingReferencedTypes
            then unifyWithFuel fuel sourceSpan True expectedType (assert_smaller actualType actualQualifiedType)
            else pure False
        (TcNeverType, TcNeverType) => pure True
        (TcStringLiteralType, TcStringLiteralType) => pure True
        _ => pure False
  where
    unifyComponents : (comparingReferencedComponents : Bool) -> (expectedComponent : TcType) -> (actualComponent : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
    unifyComponents comparingReferencedComponents expectedComponent actualComponent =
      unifyWithFuel fuel sourceSpan comparingReferencedComponents
        (assert_smaller expectedType expectedComponent)
        (assert_smaller actualType actualComponent)

    -- Lists of different lengths never match: the tuple arity or the parameter count differs.
    unifyComponentLists : (comparingReferencedComponents : Bool) -> (expectedComponents : List TcType) -> (actualComponents : List TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
    unifyComponentLists _ [] [] = pure True
    unifyComponentLists comparingReferencedComponents (expectedComponent :: remainingExpectedComponents) (actualComponent :: remainingActualComponents) = do
      componentsMatch <- unifyComponents comparingReferencedComponents expectedComponent actualComponent
      if componentsMatch
        then unifyComponentLists comparingReferencedComponents remainingExpectedComponents remainingActualComponents
        else pure False
    unifyComponentLists _ _ _ = pure False

    -- The occurs check runs before the variable is fixed, so no variable stands for an infinite type.
    fixTypeVariableIfTypeIsInItsDomain : TypeVariableDomain -> (variableId : Nat) -> (candidateType : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
    fixTypeVariableIfTypeIsInItsDomain variableDomain variableId candidateType =
      if typeIsInVariableDomain candidateType variableDomain
        then do
          resolvedCandidateType <- resolveTcTypeThroughFixedVariables candidateType
          checkGeneralVariableTypeHoldsNoSliceByValue variableId resolvedCandidateType
          fixedType <-
            if comparingReferencedTypes
              then addUnknownQuantumUsageToBareOwnedQbits resolvedCandidateType
              else pure resolvedCandidateType
          checkVariableDoesNotOccurInType sourceSpan variableId fixedType
          recordInferenceVariableState variableId (FixedTypeVariable fixedType)
          pure True
        else pure False

||| A referenced type holds no quantum usage qualifier, so qualifiers are not compared when
||| `comparingReferencedTypes`: `&[linear qbit; 0]` and `&[qbit; 0]` are the same type. A
||| borrow drops the qualifiers its referent has, but a variable in the referent is shared
||| with the borrowed place's type and may be fixed after the borrow, from either side.
||| Fixed from a referenced type, it must not decide the place's qualifiers, so each
||| unqualified owned qubit in its type gets an unknown qualifier, which the place's type
||| may fix and which writeback otherwise defaults to `linear`.
export
unifyAndReturnWhetherTypesMatch : SourceSpan -> (comparingReferencedTypes : Bool) -> (expected : TcType) -> (actual : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
unifyAndReturnWhetherTypesMatch sourceSpan comparingReferencedTypes expectedType actualType = do
  checkerState <- get
  unifyWithFuel checkerState.inferenceState.nextInferenceVariableId sourceSpan comparingReferencedTypes expectedType actualType

export
unify : SourceSpan -> (expected : TcType) -> (actual : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
unify sourceSpan expectedType actualType = do
  typesMatch <- unifyAndReturnWhetherTypesMatch sourceSpan False expectedType actualType
  unless typesMatch $ reportTypeMismatch sourceSpan expectedType actualType

--------------------------------------------------------------------------------
-- Pass B: types that cannot be inferred
--------------------------------------------------------------------------------

||| Reports an operand whose type must be known where it is used, such as the operand of `-`
||| and `*`, a callee or an indexed value: it is CannotInferType at its open general
||| variable's report span, the binding whose type needs an annotation.
export
reportCouldNotInferOperandType : (variableId : Nat) -> StateT TypeCheckerState (Either CheckFailure) a
reportCouldNotInferOperandType variableId = do
  reportSpan <- reportSpanOfOpenGeneralVariable variableId
  liftTypeError (CannotInferType reportSpan)

--------------------------------------------------------------------------------
-- Pass B: values held by value
--------------------------------------------------------------------------------

||| A range index yields an unsized slice, which must be used through a reference. A value
||| stored in a local, an assigned place, a tuple, an array or a range, given to a math
||| function, iterated by a `for`, discarded by `;`, produced by a block (so also by an `if`
||| branch) or carried by a `break` out of a `loop` is held by value, so it may not be or
||| hold such a slice. The initializer of a `let _` is not, since `_` stores nothing. A type
||| that still holds an open general variable is confirmed once it is final, since what an
||| indexing yields may yet turn out to be a slice. The diagnostic of a slice whose element
||| type is open then does not depend on where a later annotation fixes that type, and an
||| operation left to confirm earlier, such as a dereference that may yet find a qubit, is
||| still reported first.
export
typeValueHeldByValue : (valueSpan : SourceSpan) -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeValueHeldByValue valueSpan valueType = do
  valueTypeIsKnown <- typeHoldsNoOpenGeneralVariable valueType
  if valueTypeIsKnown
    then do
      resolvedValueType <- resolveTcTypeThroughFixedVariables valueType
      case firstSliceTypeHeldByValue resolvedValueType of
        Just sliceType => reportUnsizedValue valueSpan sliceType
        Nothing => pure (GivesType valueType)
    else pure (GivesTypeToConfirm valueType)
