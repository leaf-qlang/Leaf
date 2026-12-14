module Compiler.Frontend.TypeChecker.Phases.BodyCheck

import Compiler.Helper
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.SortedSet

import Control.Monad.State
import Compiler.Frontend.ScopeAndNameResolver.Data
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Helper
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.Phases.ConstEval
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.Attribute
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Contract
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Doc
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Syntax.Pattern
import Compiler.Frontend.Syntax.Type
import Compiler.Frontend.Token

%default total

export
evalConstExprNat : Expr ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) Nat
evalConstExprNat (MkAstNode astInfo metadata expressionNode) =
  case expressionNode of
    ExprLiteral (MkAstNode literalAstInfo literalMetadata literalNode) =>
      case literalNode of
        LiteralIntegerRaw raw =>
          case integerLiteralValue raw of
            Nothing => unreachable __FILE__ {function = "evalConstExprNat"} {reason = "the lexer accepted a malformed integer literal: " ++ raw}
            Just _ =>
              case arrayLengthProblem raw of
                Just (NonUsizeLengthSuffix suffixType) => liftTypeError (IncorrectArrayLengthType (LeafPrimitiveType suffixType) astInfo.span)
                _ =>
                  case inferIntegerLiteral (Just TypPrimUsize) raw astInfo.span of
                    Left typeError => liftTypeError typeError
                    Right (primitive, value) =>
                      case checkArrayLength (LeafPrimitiveType primitive) value astInfo.span of
                        Left typeError => liftTypeError typeError
                        Right count => pure count
        LiteralFloatRaw rawLiteralText =>
          let floatLiteralType = fromMaybe TypPrimF64 (floatLiteralSuffixType rawLiteralText)
          in liftTypeError (IncorrectArrayLengthType (LeafPrimitiveType floatLiteralType) astInfo.span)
        LiteralStringRaw rawSpelling => liftTypeError (UnsupportedFeature "string literal" literalAstInfo.span)
        LiteralByteRaw rawSpelling => notImplemented __FILE__ {function = "evalConstExprNat"} {feature = "byte literals"}
        LiteralByteStringRaw rawSpelling => notImplemented __FILE__ {function = "evalConstExprNat"} {feature = "byte string literals"}
        LiteralBasisStringRaw rawSpelling => liftTypeError (UnsupportedFeature "basis-string value" literalAstInfo.span)
        LiteralBoolean value => liftTypeError (IncorrectArrayLengthType (LeafPrimitiveType TypPrimBool) astInfo.span)
        LiteralUnit => liftTypeError (IncorrectArrayLengthType LeafUnitType astInfo.span)
        LiteralQuantumState basisStateName => notImplemented __FILE__ {function = "evalConstExprNat"} {feature = "quantum state literals"}
    ExprName name => notImplemented __FILE__ {function = "evalConstExprNat"} {feature = "names in constant expressions"}
    ExprPath path => notImplemented __FILE__ {function = "evalConstExprNat"} {feature = "paths in constant expressions"}
    ExprBuiltin builtin =>
      case builtin of
        BuiltinBarrier => ?evalConstExprNatBuiltinBarrierHole
        BuiltinCtrl => ?evalConstExprNatBuiltinCtrlHole
        BuiltinOn => ?evalConstExprNatBuiltinOnHole
        BuiltinApply => ?evalConstExprNatBuiltinApplyHole
        BuiltinBasis => ?evalConstExprNatBuiltinBasisHole
        BuiltinClean => ?evalConstExprNatBuiltinCleanHole
        BuiltinDiscard => ?evalConstExprNatBuiltinDiscardHole
        BuiltinIsolated => ?evalConstExprNatBuiltinIsolatedHole
        BuiltinLen => ?evalConstExprNatBuiltinLenHole
        BuiltinMeasr => ?evalConstExprNatBuiltinMeasrHole
        BuiltinProduct => ?evalConstExprNatBuiltinProductHole
        BuiltinQAlloc => ?evalConstExprNatBuiltinQAllocHole
        BuiltinReset => ?evalConstExprNatBuiltinResetHole
        BuiltinRev => ?evalConstExprNatBuiltinRevHole
        BuiltinTensor => ?evalConstExprNatBuiltinTensorHole
        BuiltinSeparable => ?evalConstExprNatBuiltinSeparableHole
        BuiltinStabilized => ?evalConstExprNatBuiltinStabilizedHole
        BuiltinUncompute => ?evalConstExprNatBuiltinUncomputeHole
        BuiltinWeaken => ?evalConstExprNatBuiltinWeakenHole
    ExprSelf selfReceiver => notImplemented __FILE__ {function = "evalConstExprNat"} {feature = "self in constant expressions"}
    ExprParenthesized inner => unreachable __FILE__ {function = "evalConstExprNat"} {reason = "parenthesized expressions should have been removed during the desugaring phase"}
    ExprTuple elements => ?evalConstExprNatTupleHole
    ExprArray elements => ?evalConstExprNatArrayHole
    ExprRepeatedArray element count => ?evalConstExprNatRepeatedArrayHole
    ExprStructLiteral path fields => notImplemented __FILE__ {function = "evalConstExprNat"} {feature = "struct literals in constant expressions"}
    ExprCall callee arguments => ?evalConstExprNatCallHole
    ExprMethodCall receiver name arguments => notImplemented __FILE__ {function = "evalConstExprNat"} {feature = "method calls in constant expressions"}
    ExprField object name => notImplemented __FILE__ {function = "evalConstExprNat"} {feature = "field access in constant expressions"}
    ExprTupleIndex tuple indexText => ?evalConstExprNatTupleIndexHole
    ExprIndex object index => ?evalConstExprNatIndexHole
    ExprUnary operator operand => ?evalConstExprNatUnaryHole
    ExprBinary operator left right => ?evalConstExprNatBinaryHole
    ExprRange start operator end => ?evalConstExprNatRangeHole
    ExprCast operand target => ?evalConstExprNatCastHole
    ExprBlock block => ?evalConstExprNatBlockHole
    ExprIf ifNode => ?evalConstExprNatIfHole
    ExprQIf ifNode => notImplemented __FILE__ {function = "evalConstExprNat"} {feature = "qif in constant expressions"}
    ExprSIf ifNode => notImplemented __FILE__ {function = "evalConstExprNat"} {feature = "sif in constant expressions"}
    ExprMatch matchNode => notImplemented __FILE__ {function = "evalConstExprNat"} {feature = "match in constant expressions"}
    ExprQMatch matchNode => notImplemented __FILE__ {function = "evalConstExprNat"} {feature = "qmatch in constant expressions"}
    ExprSMatch matchNode => notImplemented __FILE__ {function = "evalConstExprNat"} {feature = "smatch in constant expressions"}
    ExprLoop body => ?evalConstExprNatLoopHole
    ExprWhile condition body => ?evalConstExprNatWhileHole
    ExprFor pattern iterator body => ?evalConstExprNatForHole
    ExprBreak value => ?evalConstExprNatBreakHole
    ExprContinue => ?evalConstExprNatContinueHole
    ExprReturn value => ?evalConstExprNatReturnHole
    ExprCtrl control => ?evalConstExprNatCtrlHole
    ExprAdjoint adjoint => ?evalConstExprNatAdjointHole

||| A slice type [T] has no length known at compile time, so it can't be a parameter, result or constant type on its own. 
||| A reference to a slice, &[T], is fine, a slice reference carries both a pointer to its first element and its length.
export
checkWrittenTypeIsSizedAndSupported : ResolvedTy -> StateT TypeCheckerState (Either CheckFailure) ()
checkWrittenTypeIsSizedAndSupported = walk False
  where
    walk : (unsizedAllowed : Bool) -> ResolvedTy -> StateT TypeCheckerState (Either CheckFailure) ()
    walk unsizedAllowed typeAstNode@(MkAstNode astInfo metadata typeNode) =
      case typeNode of
        TyPrimitive primitiveName => pure ()
        TyPath typePath => notImplemented __FILE__ {function = "checkWrittenTypeIsSizedAndSupported"} {feature = "structs, enums or qenums"}
        TyUnit => pure ()
        TyParenthesized innerType => unreachable __FILE__ {function = "checkWrittenTypeIsSizedAndSupported"} {reason = "parenthesized types should have been removed during the desugaring phase."}
        TyTuple elementTypes => traverse_ (\element => walk False (assert_smaller typeNode element)) elementTypes
        TyArray elementType sizeExpression => walk False (assert_smaller typeNode elementType)
        TySlice elementType =>
          if unsizedAllowed
            then walk False (assert_smaller typeNode elementType)
            else do
              leafType <- writtenLeafTypeM evalConstExprNat typeAstNode
              liftTypeError (UnsizedValue leafType astInfo.span)
        TyReference borrowKind referencedType => walk True (assert_smaller typeNode referencedType)
        TyQualified (MkAstNode qualifierInfo _ quantumUsageQualifier) qualifiedType =>
          case quantumUsageQualifier of
            QuantumUsageAffine => liftTypeError (UnsupportedFeature "affine" qualifierInfo.span)
            QuantumUsageLinear => walk unsizedAllowed (assert_smaller typeNode qualifiedType)
        TyFunction functionEffect functionParameters returnType => do
          traverse_ (\parameter => walk False (assert_smaller typeNode parameter.nodeValue.parameterType)) functionParameters
          traverse_ (\result => walk False (assert_smaller typeNode result)) returnType

isPreludeParamFunction : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) Bool
isPreludeParamFunction (MkAstNode calleeInfo calleeMetadata (ExprName (MkAstNode nameInfo nameMetadata calleeName))) = do
  checkerState <- get
  case lookup calleeName.nameNodeSymbolId checkerState.typeTables.symbols of
    Just symbolInfo =>
      case symbolInfo.origin of
        PreludeSymbol => pure (symbolInfo.declaredName == "Param")
        _ => pure False
    Nothing => pure False
isPreludeParamFunction _ = pure False

typeIsInVariableDomain : TcType -> TypeVariableDomain -> Bool
typeIsInVariableDomain _ AnyTypeDomain = True
typeIsInVariableDomain (TcPrimitiveType primitiveName) IntegerLiteralDomain =
  isJust (integerBitWidth primitiveName) || primitiveName == TypPrimBit
typeIsInVariableDomain (TcPrimitiveType primitiveName) FloatLiteralDomain =
  primitiveName `elem` [TypPrimF32, TypPrimF64, TypPrimAngle32, TypPrimAngle64]
typeIsInVariableDomain _ _ = False

supportKindListsAreEqualAsSets : List SupportKind -> List SupportKind -> Bool
supportKindListsAreEqualAsSets firstSupportKinds secondSupportKinds =
  all (`elem` secondSupportKinds) firstSupportKinds && all (`elem` firstSupportKinds) secondSupportKinds

resolvedTcTypeToDiagnosticLeafType : SortedMap Nat InferenceVariableState -> TcType -> Maybe LeafType
resolvedTcTypeToDiagnosticLeafType inferenceVariables tcType =
  case tcType of
    TcPrimitiveType primitiveName => Just (LeafPrimitiveType primitiveName)
    TcNamedType symbolId => Just (LeafNamedType symbolId)
    TcUnitType => Just LeafUnitType
    TcTupleType elementTypes => LeafTupleType <$> traverse recur elementTypes
    TcArrayType elementType arrayLength => (\elementLeafType => LeafArrayType elementLeafType arrayLength) <$> recur elementType
    TcSliceType elementType => LeafSliceType <$> recur elementType
    TcRangeType rangeShape elementType => LeafRangeType rangeShape <$> recur elementType
    TcReferenceType borrowKind referencedType => quantumUsageFreeReference borrowKind <$> recur referencedType
    TcFunctionType functionEffect supportKinds parameterTypes resultType =>
      LeafFunctionType functionEffect supportKinds <$> traverse recur parameterTypes <*> recur resultType
    TcQuantumQualifiedType (KnownQuantumUsage quantumUsageQualifier) qualifiedType =>
      LeafQuantumQualifiedType quantumUsageQualifier <$> recur qualifiedType
    TcQuantumQualifiedType (UnknownQuantumUsage _) qualifiedType =>
      LeafQuantumQualifiedType QuantumUsageLinear <$> recur qualifiedType
    TcNeverType => Just LeafNeverType
    TcStringLiteralType => Just LeafStringLiteralType
    TcVariable rootId =>
      case lookup rootId inferenceVariables of
        Just (OpenTypeVariable IntegerLiteralDomain _) => Just (LeafPrimitiveType TypPrimI32)
        Just (OpenTypeVariable FloatLiteralDomain _) => Just (LeafPrimitiveType TypPrimF64)
        Just (OpenTypeVariable AnyTypeDomain _) => Nothing
        _ =>
          unreachable __FILE__
            {function = "resolvedTcTypeToDiagnosticLeafType"}
            {reason = "type variable " ++ show rootId ++ " is not an open root after resolution"}
  where
    recur : TcType -> Maybe LeafType
    recur componentType = resolvedTcTypeToDiagnosticLeafType inferenceVariables (assert_smaller tcType componentType)

||| Whether a type, once resolved, holds no open general variable, so that every part of it is known
||| (an open `{integer}` or `{float}` variable counts as known).
typeHoldsNoOpenGeneralVariable : TcType -> StateT TypeCheckerState (Either CheckFailure) Bool
typeHoldsNoOpenGeneralVariable tcType = do
  resolvedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences tcType)
  checkerState <- get
  pure (isJust (resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedType))

reportTypeMismatch : SourceSpan -> (expected : TcType) -> (actual : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportTypeMismatch sourceSpan expectedType actualType = do
  resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences expectedType)
  resolvedActualType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences actualType)
  checkerState <- get
  let inferenceVariables = checkerState.inferenceState.inferenceVariables
  case (resolvedTcTypeToDiagnosticLeafType inferenceVariables resolvedExpectedType,
        resolvedTcTypeToDiagnosticLeafType inferenceVariables resolvedActualType) of
    (Just expectedLeafType, Just actualLeafType) => liftTypeError (TypeMismatch expectedLeafType actualLeafType sourceSpan)
    _ => liftTypeError (CannotInferType sourceSpan)

||| Held by value means the resolved type is not behind a reference
firstSliceTypeHeldByValue : (resolvedType : TcType) -> Maybe TcType
firstSliceTypeHeldByValue resolvedType =
  case resolvedType of
    TcSliceType _ => Just resolvedType
    TcTupleType componentTypes => choiceMap recur (forget componentTypes)
    TcArrayType elementType _ => recur elementType
    TcRangeType _ elementType => recur elementType
    TcQuantumQualifiedType _ qualifiedType => recur qualifiedType
    _ => Nothing
  where
    recur : TcType -> Maybe TcType
    recur componentType = firstSliceTypeHeldByValue (assert_smaller resolvedType componentType)

reportUnsizedValue : (valueSpan : SourceSpan) -> (resolvedSliceType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportUnsizedValue valueSpan resolvedSliceType = do
  checkerState <- get
  case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedSliceType of
    Just sliceLeafType => liftTypeError (UnsizedValue sliceLeafType valueSpan)
    Nothing => liftTypeError (CannotInferType valueSpan)

||| A general variable stands for the type of a value: an empty array's element, a pattern
||| component or a local without a written type. A value is held by value, so its type may
||| not be or hold a slice, which a reference annotation could otherwise give it: in `let x;
||| let r: &[i32] = &x;` the variable would make `x` a `[i32]`.
checkGeneralVariableTypeHoldsNoSliceByValue : (rootId : Nat) -> (candidateType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkGeneralVariableTypeHoldsNoSliceByValue rootId candidateType =
  case firstSliceTypeHeldByValue candidateType of
    Nothing => pure ()
    Just sliceType => do
      checkerState <- get
      case lookup rootId checkerState.inferenceState.anyTypeDomainVariableSpans of
        Just reportSpan => reportUnsizedValue reportSpan sliceType
        Nothing => unreachable __FILE__ {function = "checkGeneralVariableTypeHoldsNoSliceByValue"} {reason = "general variable " ++ show rootId ++ " has no report span"}

unifyQuantumUsagesAndReturnWhetherTheyMatch : (expected : TcQuantumUsage) -> (actual : TcQuantumUsage) -> StateT TypeCheckerState (Either CheckFailure) Bool
unifyQuantumUsagesAndReturnWhetherTheyMatch expectedQuantumUsage actualQuantumUsage =
  case (expectedQuantumUsage, actualQuantumUsage) of
    (KnownQuantumUsage expectedQualifier, KnownQuantumUsage actualQualifier) =>
      pure (expectedQualifier == actualQualifier)
    (UnknownQuantumUsage expectedRootId, KnownQuantumUsage actualQualifier) => do
      liftInferenceOperationIntoTypeChecker (recordInferenceVariableState expectedRootId (FixedQuantumUsage actualQualifier))
      pure True
    (KnownQuantumUsage expectedQualifier, UnknownQuantumUsage actualRootId) => do
      liftInferenceOperationIntoTypeChecker (recordInferenceVariableState actualRootId (FixedQuantumUsage expectedQualifier))
      pure True
    (UnknownQuantumUsage expectedRootId, UnknownQuantumUsage actualRootId) => do
      liftInferenceOperationIntoTypeChecker (mergeQuantumUsageVariables expectedRootId actualRootId)
      pure True

||| Gives every bare qubit, one without a quantum usage qualifier, in an owned position of
||| the type, one not behind a reference or inside a function type, a fresh unknown
||| quantum usage qualifier.
addUnknownQuantumUsageToBareOwnedQbits : (resolvedType : TcType) -> StateT InferenceState (Either TypeError) TcType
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
    recur : TcType -> StateT InferenceState (Either TypeError) TcType
    recur componentType = addUnknownQuantumUsageToBareOwnedQbits (assert_smaller resolvedType componentType)

||| A referenced type holds no quantum usage qualifier, so qualifiers are not compared when
||| `comparingReferencedTypes`: `&[linear qbit; 0]` and `&[qbit; 0]` are the same type. A
||| borrow drops the qualifiers its referent has, but a variable in the referent is shared
||| with the borrowed place's type and may be fixed after the borrow, from either side.
||| Fixed from a referenced type, it must not decide the place's qualifiers, so each
||| unqualified owned qubit in its type gets an unknown qualifier, which the place's type
||| may fix and which writeback otherwise defaults to `linear`.
unifyAndReturnWhetherTypesMatch : SourceSpan -> (comparingReferencedTypes : Bool) -> (expected : TcType) -> (actual : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
unifyAndReturnWhetherTypesMatch sourceSpan comparingReferencedTypes expectedType actualType = do
  resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences expectedType)
  resolvedActualType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences actualType)
  case (resolvedExpectedType, resolvedActualType) of
    (TcVariable expectedRootId, TcVariable actualRootId) =>
      mergeTypeVariablesUnlessLiteralDomainsClash expectedRootId actualRootId
    (TcVariable expectedRootId, _) => fixTypeVariableIfTypeIsInItsDomain expectedRootId resolvedActualType
    (_, TcVariable actualRootId) => fixTypeVariableIfTypeIsInItsDomain actualRootId resolvedExpectedType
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
        then unifyComponents True expectedQualifiedType resolvedActualType
        else pure False
    (_, TcQuantumQualifiedType _ actualQualifiedType) =>
      if comparingReferencedTypes
        then unifyComponents True resolvedExpectedType actualQualifiedType
        else pure False
    (TcNeverType, TcNeverType) => pure True
    (TcStringLiteralType, TcStringLiteralType) => pure True
    _ => pure False
  where
    unifyComponents : (comparingReferencedComponents : Bool) -> (expectedComponent : TcType) -> (actualComponent : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
    unifyComponents comparingReferencedComponents expectedComponent actualComponent =
      unifyAndReturnWhetherTypesMatch sourceSpan comparingReferencedComponents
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

    -- An {integer} and a {float} variable share no type. Checking it here, rather than
    -- letting mergeTypeVariables report it, keeps the report on the whole types.
    mergeTypeVariablesUnlessLiteralDomainsClash : (expectedRootId : Nat) -> (actualRootId : Nat) -> StateT TypeCheckerState (Either CheckFailure) Bool
    mergeTypeVariablesUnlessLiteralDomainsClash expectedRootId actualRootId = do
      (_, expectedRootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath expectedRootId)
      (_, actualRootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath actualRootId)
      case (expectedRootState, actualRootState) of
        (OpenTypeVariable IntegerLiteralDomain _, OpenTypeVariable FloatLiteralDomain _) => pure False
        (OpenTypeVariable FloatLiteralDomain _, OpenTypeVariable IntegerLiteralDomain _) => pure False
        _ => do
          liftInferenceOperationIntoTypeChecker (mergeTypeVariables sourceSpan expectedRootId actualRootId)
          pure True

    -- The occurs check runs before the root is fixed, so no variable stands for an infinite type.
    fixTypeVariableIfTypeIsInItsDomain : (rootId : Nat) -> (candidateType : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
    fixTypeVariableIfTypeIsInItsDomain rootId candidateType = do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable variableDomain _ =>
          if typeIsInVariableDomain candidateType variableDomain
            then do
              checkGeneralVariableTypeHoldsNoSliceByValue rootId candidateType
              fixedType <-
                if comparingReferencedTypes
                  then liftInferenceOperationIntoTypeChecker (addUnknownQuantumUsageToBareOwnedQbits candidateType)
                  else pure candidateType
              liftInferenceOperationIntoTypeChecker (checkVariableDoesNotOccurInType sourceSpan rootId fixedType)
              liftInferenceOperationIntoTypeChecker (recordInferenceVariableState rootId (FixedTypeVariable fixedType))
              pure True
            else pure False
        _ =>
          unreachable __FILE__
            {function = "unifyAndReturnWhetherTypesMatch"}
            {reason = "type variable " ++ show rootId ++ " is not an open root after resolution"}

export
unify : SourceSpan -> (expected : TcType) -> (actual : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
unify sourceSpan expectedType actualType = do
  typesMatch <- unifyAndReturnWhetherTypesMatch sourceSpan False expectedType actualType
  unless typesMatch $ reportTypeMismatch sourceSpan expectedType actualType

||| Checks that a value of the actual type may be used where the expected type is required.
||| Besides what `unify` accepts, a `!` fits any type, and a function value fits a function
||| type whose effect is at least its own when it provides every support kind that type
||| requires. A reference coerces as in Rust: `&mut T` to `&T`, and `&[T; n]` or `&mut [T; n]`
||| to a slice reference. The coercions are recorded at the value's node, in the order they
||| apply: `&mut [T; n]` passed as `&[T]` records `MutableToSharedReference`, then `ArrayToSlice n`.
isAssignableTo : SourceSpan -> (valueNodeId : NodeId) -> (actual : TcType) -> (expected : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
isAssignableTo sourceSpan valueNodeId actualType expectedType = do
  let resolveAssignedValueType = resolveTcTypeThroughParentReferences actualType
  let resolveExpectedType = resolveTcTypeThroughParentReferences expectedType
  resolvedAssignedValueType <- liftInferenceOperationIntoTypeChecker resolveAssignedValueType
  resolvedExpectedType <- liftInferenceOperationIntoTypeChecker resolveExpectedType
  case (resolvedAssignedValueType, resolvedExpectedType) of
    (TcNeverType, _) => pure ()
    (TcFunctionType actualEffect actualSupportKinds actualParameterTypes actualResultType,
     TcFunctionType expectedEffect expectedSupportKinds expectedParameterTypes expectedResultType) => do
      let providesEveryRequiredSupportKind = all (`elem` actualSupportKinds) expectedSupportKinds
      if isEffectAtMost actualEffect expectedEffect && providesEveryRequiredSupportKind
        then do
          -- The effect and support kinds fit, so only the parameter and result types are left to compare
          parameterAndResultTypesMatch <-
            unifyAndReturnWhetherTypesMatch sourceSpan False
              resolvedExpectedType
              (TcFunctionType expectedEffect expectedSupportKinds actualParameterTypes actualResultType)
          unless parameterAndResultTypesMatch $ reportTypeMismatch sourceSpan expectedType actualType
        else reportTypeMismatch sourceSpan expectedType actualType
    (TcReferenceType actualBorrowKind actualReferencedType, TcReferenceType expectedBorrowKind expectedReferencedType) => do
      let (borrowKindCoercions, coercedBorrowKind) =
            case (actualBorrowKind, expectedBorrowKind) of
              (MutableBorrow, SharedBorrow) => ([MutableToSharedReference], SharedBorrow)
              _ => ([], actualBorrowKind)
      let (referencedTypeCoercions, coercedReferencedType) =
            case (actualReferencedType, expectedReferencedType) of
              (TcArrayType elementType arrayLength, TcSliceType _) => ([ArrayToSlice arrayLength], TcSliceType elementType)
              _ => ([], actualReferencedType)
      let coercions = borrowKindCoercions ++ referencedTypeCoercions
      if null coercions
        then unify sourceSpan expectedType actualType
        else do
          -- The coerced type must still match the expected one: `&[T; n]` keeps its kind, so it does not fit `&mut [T]`
          coercedTypeMatches <-
            unifyAndReturnWhetherTypesMatch sourceSpan False
              resolvedExpectedType
              (TcReferenceType coercedBorrowKind coercedReferencedType)
          unless coercedTypeMatches $ reportTypeMismatch sourceSpan expectedType actualType
          traverse_ (recordCoercion valueNodeId) coercions
    _ => unify sourceSpan expectedType actualType

joinTypesAndReturnNothingIfIncompatible : SourceSpan -> (firstAlternative : TcType) -> (secondAlternative : TcType) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TcType)
joinTypesAndReturnNothingIfIncompatible sourceSpan firstAlternativeType secondAlternativeType = do
  resolvedFirstAlternativeType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences firstAlternativeType)
  resolvedSecondAlternativeType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences secondAlternativeType)
  case (resolvedFirstAlternativeType, resolvedSecondAlternativeType) of
    (TcNeverType, _) => pure (Just resolvedSecondAlternativeType)
    (_, TcNeverType) => pure (Just resolvedFirstAlternativeType)
    (TcTupleType (firstHeadType ::: firstTailTypes), TcTupleType (secondHeadType ::: secondTailTypes)) => do
      joinedHeadType <- joinComponents firstHeadType secondHeadType
      joinedTailTypes <- joinComponentLists firstTailTypes secondTailTypes
      pure (TcTupleType <$> ((:::) <$> joinedHeadType <*> joinedTailTypes))
    (TcArrayType firstElementType firstLength, TcArrayType secondElementType secondLength) =>
      if firstLength == secondLength
        then map (\joinedElementType => TcArrayType joinedElementType firstLength) <$> joinComponents firstElementType secondElementType
        else pure Nothing
    (TcFunctionType firstEffect firstSupportKinds firstParameterTypes firstResultType,
     TcFunctionType secondEffect secondSupportKinds secondParameterTypes secondResultType) => do
      -- Parameter and result types stay invariant: unify them by giving the second
      -- function the first one's effect and support kinds, which are joined separately.
      parameterAndResultTypesMatch <-
        unifyAndReturnWhetherTypesMatch sourceSpan False
          resolvedFirstAlternativeType
          (TcFunctionType firstEffect firstSupportKinds secondParameterTypes secondResultType)
      let supportKindsOfBothFunctions = filter (`elem` secondSupportKinds) firstSupportKinds
      pure $ if parameterAndResultTypesMatch
        then Just (TcFunctionType (joinEffects firstEffect secondEffect) supportKindsOfBothFunctions firstParameterTypes firstResultType)
        else Nothing
    _ => do
      alternativesMatch <- unifyAndReturnWhetherTypesMatch sourceSpan False resolvedFirstAlternativeType resolvedSecondAlternativeType
      pure $ if alternativesMatch then Just resolvedFirstAlternativeType else Nothing
  where
    joinComponents : (firstComponent : TcType) -> (secondComponent : TcType) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TcType)
    joinComponents firstComponent secondComponent =
      joinTypesAndReturnNothingIfIncompatible sourceSpan
        (assert_smaller firstAlternativeType firstComponent)
        (assert_smaller secondAlternativeType secondComponent)

    -- Lists of different lengths never join: the tuple arity differs.
    joinComponentLists : (firstComponents : List TcType) -> (secondComponents : List TcType) -> StateT TypeCheckerState (Either CheckFailure) (Maybe (List TcType))
    joinComponentLists [] [] = pure (Just [])
    joinComponentLists (firstComponent :: remainingFirstComponents) (secondComponent :: remainingSecondComponents) = do
      joinedComponent <- joinComponents firstComponent secondComponent
      case joinedComponent of
        Nothing => pure Nothing
        Just joinedComponentType => map (joinedComponentType ::) <$> joinComponentLists remainingFirstComponents remainingSecondComponents
    joinComponentLists _ _ = pure Nothing

joinTypes : SourceSpan -> TcType -> TcType -> StateT TypeCheckerState (Either CheckFailure) TcType
joinTypes sourceSpan firstAlternativeType secondAlternativeType = do
  joinedType <- joinTypesAndReturnNothingIfIncompatible sourceSpan firstAlternativeType secondAlternativeType
  case joinedType of
    Just commonType => pure commonType
    Nothing => reportTypeMismatch sourceSpan firstAlternativeType secondAlternativeType

--------------------------------------------------------------------------------
-- Pass B: literals and names
--------------------------------------------------------------------------------

||| The primitive an expected type resolves to, which checking mode passes to a literal.
resolvedExpectedPrimitive : (expected : TcType) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TypPrimName)
resolvedExpectedPrimitive expectedType = do
  resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences expectedType)
  pure $ case resolvedExpectedType of
    TcPrimitiveType primitiveName => Just primitiveName
    _ => Nothing

typeIntegerLiteral : (isNegated : Bool) -> AstInfo -> (rawLiteralText : String) -> (expectedPrimitive : Maybe TypPrimName) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeIntegerLiteral isNegated literalInfo rawLiteralText expectedPrimitive =
  case (expectedPrimitive, integerLiteralSuffixType rawLiteralText) of
    (Nothing, Nothing) =>
      case integerLiteralValue rawLiteralText of
        Nothing => unreachable __FILE__ {function = "typeIntegerLiteral"} {reason = "the lexer accepted a malformed integer literal: " ++ rawLiteralText}
        Just literalMagnitude => do
          let literalValue = if isNegated then negate (cast literalMagnitude) else cast literalMagnitude
          literalVariable <- liftInferenceOperationIntoTypeChecker (freshTypeVariable literalInfo.span IntegerLiteralDomain)
          recordIntegerLiteral literalInfo.span literalInfo.nodeId literalValue
          when isNegated $ recordDeferredTypeRuleCheck (DeferredUnaryOperatorCheck literalInfo.span UnaryNegate literalVariable)
          pure literalVariable
    _ => do
      let literalTypeResult : Either TypeError (TypPrimName, Integer)
          literalTypeResult =
            if isNegated
              then inferNegatedIntegerLiteral expectedPrimitive rawLiteralText literalInfo.span
              else inferIntegerLiteral expectedPrimitive rawLiteralText literalInfo.span
      case literalTypeResult of
        Left typeError => liftTypeError typeError
        Right (literalType, _) => pure (TcPrimitiveType literalType)

||| Types a float literal: its suffix type, else the expected float primitive of
||| checking mode, else a fresh {float} variable.
typeFloatLiteral : (literalSpan : SourceSpan) -> (rawLiteralText : String) -> (expectedPrimitive : Maybe TypPrimName) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeFloatLiteral literalSpan rawLiteralText expectedPrimitive =
  case (floatLiteralSuffixType rawLiteralText, expectedPrimitive) of
    (Just suffixType, _) => pure (TcPrimitiveType suffixType)
    (Nothing, Just primitiveName) =>
      if typeIsInVariableDomain (TcPrimitiveType primitiveName) FloatLiteralDomain
        then pure (TcPrimitiveType primitiveName)
        else liftInferenceOperationIntoTypeChecker (freshTypeVariable literalSpan FloatLiteralDomain)
    (Nothing, Nothing) => liftInferenceOperationIntoTypeChecker (freshTypeVariable literalSpan FloatLiteralDomain)

||| A local of this body has the type its binding recorded; any other symbol has the
||| type pass A recorded. The prelude `phase` and `Param` have no value type: `phase`
||| is excluded, and `Param` is valid only as a direct callee.
inferNameType : (nameSpan : SourceSpan) -> SymbolId -> StateT TypeCheckerState (Either CheckFailure) TcType
inferNameType nameSpan symbolId = do
  checkerState <- get
  case lookup symbolId checkerState.typeTables.symbols of
    Nothing => unreachable __FILE__ {function = "inferNameType"} {reason = "the resolved name's symbol is not in the symbol table"}
    Just symbolInfo =>
      case symbolInfo.symbolKind of
        SymbolLocalBinding =>
          case lookup symbolId checkerState.inferenceState.binderTypes of
            Just binderType => pure binderType
            Nothing => unreachable __FILE__ {function = "inferNameType"} {reason = "the local " ++ symbolInfo.declaredName ++ " is used before its binding recorded a type"}
        _ =>
          case symbolInfo.symbolType of
            ResolvedType leafType => pure (leafTypeToTcType leafType)
            TypeNotYetResolved => blocked symbolId
            NoValueType =>
              case symbolInfo.origin of
                PreludeSymbol =>
                  if symbolInfo.declaredName == "phase"
                    then liftTypeError (UnsupportedFeature "phase" nameSpan)
                    else if symbolInfo.declaredName == "Param"
                      then liftTypeError (InvalidBuiltinContext "Param" nameSpan)
                      else notImplemented __FILE__ {function = "inferNameType"} {feature = "prelude symbol without a value type: " ++ symbolInfo.declaredName}
                _ => notImplemented __FILE__ {function = "inferNameType"} {feature = "modules used as values"}

--------------------------------------------------------------------------------
-- Pass B: unary operators
--------------------------------------------------------------------------------

reportInvalidUnaryOperand : UnaryOperator -> (operationSpan : SourceSpan) -> (resolvedOperandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportInvalidUnaryOperand unaryOperator operationSpan resolvedOperandType = do
  checkerState <- get
  case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedOperandType of
    Just operandLeafType => liftTypeError (InvalidUnaryOperand (show unaryOperator) operandLeafType operationSpan)
    Nothing => liftTypeError (CannotInferType operationSpan)

reportCouldNotInferOperandType : (rootId : Nat) -> StateT TypeCheckerState (Either CheckFailure) a
reportCouldNotInferOperandType rootId = do
  checkerState <- get
  case lookup rootId checkerState.inferenceState.anyTypeDomainVariableSpans of
    Just reportSpan => liftTypeError (CannotInferType reportSpan)
    Nothing => unreachable __FILE__ {function = "reportCouldNotInferOperandType"} {reason = "general variable " ++ show rootId ++ " has no report span"}

||| An operand typed by a general variable that is still open, or by a reference to one,
||| is CannotInferType at that variable's report span, the binding whose type needs an
||| annotation, as rustc reports it. This holds whether or not the operator would read
||| through the reference: `r == 1`, `r + 1` with `r: &mut T` and `r && true` are reported
||| there too. Any other operand type passes.
checkOperandTypeCanBeInferred : (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkOperandTypeCanBeInferred operandType = do
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences operandType)
  case resolvedOperandType of
    TcVariable rootId => reportIfGeneralVariableIsOpen rootId
    TcReferenceType _ (TcVariable rootId) => reportIfGeneralVariableIsOpen rootId
    _ => pure ()
  where
    reportIfGeneralVariableIsOpen : (rootId : Nat) -> StateT TypeCheckerState (Either CheckFailure) ()
    reportIfGeneralVariableIsOpen rootId = do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable AnyTypeDomain _ => reportCouldNotInferOperandType rootId
        _ => pure ()

||| The referent an operator reads through a reference: a classical primitive, or an
||| {integer} or {float} variable; checkOperandTypeCanBeInferred has already rejected an
||| open general one. Leaf's `&qbit` is exclusive, not shared, so a qubit is not read
||| through. Any other referent is not read through, and the operator rejects the
||| reference itself.
primitiveReadThroughReference : (resolvedReferencedType : TcType) -> Maybe TcType
primitiveReadThroughReference resolvedReferencedType =
  case resolvedReferencedType of
    TcPrimitiveType TypPrimQbit => Nothing
    TcPrimitiveType _ => Just resolvedReferencedType
    TcVariable _ => Just resolvedReferencedType
    _ => Nothing

||| Following Rust's operator implementations for references to primitives, an arithmetic,
||| bitwise, shift or unary operator reads through a shared reference to a primitive:
||| `r + 1` with `r: &i32` adds two `i32`s. The operator's rule, its deferred check and its
||| diagnostics then see the primitive, never the reference, since writeback expects the
||| final type of a recorded operand to be a primitive. A mutable reference is not read
||| through, as in Rust.
operandTypeReadThroughSharedReference : (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
operandTypeReadThroughSharedReference operandType = do
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences operandType)
  case resolvedOperandType of
    TcReferenceType SharedBorrow referencedType => pure (fromMaybe operandType (primitiveReadThroughReference referencedType))
    _ => pure operandType

||| `-e` has the type of `e`, which must be a signed integer, a float or an angle: `param`
||| is an opaque symbolic angle with no operators. Every type a {float} variable can take
||| is negatable. An {integer} variable may still become unsigned or bit, so the negation
||| is recorded and checked at writeback, once the variable's type is final. `-r` reads
||| through a shared reference to a primitive.
typeNegation : (negationSpan : SourceSpan) -> (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeNegation negationSpan operandType = do
  checkOperandTypeCanBeInferred operandType
  operandValueType <- operandTypeReadThroughSharedReference operandType
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences operandValueType)
  case resolvedOperandType of
    TcPrimitiveType operandPrimitive =>
      if isSignedInteger operandPrimitive || (operandPrimitive `elem` [TypPrimF32, TypPrimF64, TypPrimAngle32, TypPrimAngle64])
        then pure resolvedOperandType
        else reportInvalidUnaryOperand UnaryNegate negationSpan resolvedOperandType
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable IntegerLiteralDomain _ => do
          recordDeferredTypeRuleCheck (DeferredUnaryOperatorCheck negationSpan UnaryNegate resolvedOperandType)
          pure resolvedOperandType
        OpenTypeVariable FloatLiteralDomain _ => pure resolvedOperandType
        _ => unreachable __FILE__ {function = "typeNegation"} {reason = "type variable " ++ show rootId ++ " is not an open literal root after the operand check"}
    _ => reportInvalidUnaryOperand UnaryNegate negationSpan resolvedOperandType

||| `!e` has the type of `e`: it negates a bool, flips a bit (`!0` is `1`, a bit) and
||| complements an integer. `param` is an opaque symbolic angle with no operators. Every
||| type an {integer} variable can take accepts `!`, and no type a {float} variable can take does.
||| `!r` reads through a shared reference to a primitive.
typeLogicalNot : (logicalNotSpan : SourceSpan) -> (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeLogicalNot logicalNotSpan operandType = do
  checkOperandTypeCanBeInferred operandType
  operandValueType <- operandTypeReadThroughSharedReference operandType
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences operandValueType)
  case resolvedOperandType of
    TcPrimitiveType operandPrimitive =>
      if operandPrimitive == TypPrimBool || operandPrimitive == TypPrimBit || isJust (integerBitWidth operandPrimitive)
        then pure resolvedOperandType
        else reportInvalidUnaryOperand UnaryLogicalNot logicalNotSpan resolvedOperandType
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable IntegerLiteralDomain _ => pure resolvedOperandType
        OpenTypeVariable FloatLiteralDomain _ => reportInvalidUnaryOperand UnaryLogicalNot logicalNotSpan resolvedOperandType
        _ => unreachable __FILE__ {function = "typeLogicalNot"} {reason = "type variable " ++ show rootId ++ " is not an open literal root after the operand check"}
    _ => reportInvalidUnaryOperand UnaryLogicalNot logicalNotSpan resolvedOperandType

--------------------------------------------------------------------------------
-- Pass B: binary operators
--------------------------------------------------------------------------------

||| The diagnostic shows the operator as written: `+` for `a + b`, `+=` for `x += b`.
reportInvalidBinaryOperands : (writtenOperator : String) -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportInvalidBinaryOperands writtenOperator operationSpan leftType rightType = do
  resolvedLeftType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences leftType)
  resolvedRightType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences rightType)
  checkerState <- get
  let inferenceVariables = checkerState.inferenceState.inferenceVariables
  case (resolvedTcTypeToDiagnosticLeafType inferenceVariables resolvedLeftType,
        resolvedTcTypeToDiagnosticLeafType inferenceVariables resolvedRightType) of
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
  checkOperandTypeCanBeInferred leftType
  checkOperandTypeCanBeInferred rightType
  leftValueType <- operandTypeReadThroughSharedReference leftType
  rightValueType <- operandTypeReadThroughSharedReference rightType
  operandTypesMatch <- unifyAndReturnWhetherTypesMatch operationSpan False leftValueType rightValueType
  unless operandTypesMatch $ reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences leftValueType)
  case resolvedOperandType of
    TcPrimitiveType operandPrimitive =>
      if isJust (integerBitWidth operandPrimitive)
           || (operandPrimitive `elem` [TypPrimF32, TypPrimF64])
           || ((operandPrimitive `elem` [TypPrimAngle32, TypPrimAngle64]) && (arithmeticOperator `elem` [BinaryAdd, BinarySubtract]))
        then pure resolvedOperandType
        else reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable IntegerLiteralDomain _ => do
          recordDeferredTypeRuleCheck (DeferredBinaryOperatorCheck operationSpan writtenOperator arithmeticOperator leftValueType rightValueType)
          pure resolvedOperandType
        OpenTypeVariable FloatLiteralDomain _ => do
          unless (arithmeticOperator `elem` [BinaryAdd, BinarySubtract]) $
            recordDeferredTypeRuleCheck (DeferredBinaryOperatorCheck operationSpan writtenOperator arithmeticOperator leftValueType rightValueType)
          pure resolvedOperandType
        _ => unreachable __FILE__ {function = "typeArithmeticOperation"} {reason = "type variable " ++ show rootId ++ " is not an open literal root after the operand checks"}
    _ => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType

||| `a & b`, `a | b` and `a ^ b` need operands of one type, the result's type, which must
||| be an integer, `bool` or `bit`. Every type an {integer} variable can take accepts them,
||| and no type a {float} variable can take does, so nothing is deferred. Each operand
||| reads through a shared reference to a primitive.
typeBitwiseOperation : (writtenOperator : String) -> BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeBitwiseOperation writtenOperator bitwiseOperator operationSpan leftType rightType = do
  checkOperandTypeCanBeInferred leftType
  checkOperandTypeCanBeInferred rightType
  leftValueType <- operandTypeReadThroughSharedReference leftType
  rightValueType <- operandTypeReadThroughSharedReference rightType
  operandTypesMatch <- unifyAndReturnWhetherTypesMatch operationSpan False leftValueType rightValueType
  unless operandTypesMatch $ reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences leftValueType)
  case resolvedOperandType of
    TcPrimitiveType operandPrimitive =>
      if isJust (integerBitWidth operandPrimitive) || (operandPrimitive `elem` [TypPrimBool, TypPrimBit])
        then pure resolvedOperandType
        else reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable IntegerLiteralDomain _ => pure resolvedOperandType
        OpenTypeVariable FloatLiteralDomain _ => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
        _ => unreachable __FILE__ {function = "typeBitwiseOperation"} {reason = "type variable " ++ show rootId ++ " is not an open literal root after the operand checks"}
    _ => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType

||| `a && b` and `a || b` need two `bool` operands and are `bool`; `bit` is not accepted.
||| As in Rust, an operand of type `!` is accepted: it never produces a value, so it fits
||| `bool`, as in `c || return false`.
typeLogicalOperation : BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeLogicalOperation logicalOperator operationSpan leftType rightType = do
  checkOperandTypeCanBeInferred leftType
  checkOperandTypeCanBeInferred rightType
  resolvedLeftType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences leftType)
  resolvedRightType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences rightType)
  let isBoolOrNever : TcType -> Bool
      isBoolOrNever resolvedOperandType =
        case resolvedOperandType of
          TcPrimitiveType TypPrimBool => True
          TcNeverType => True
          _ => False
  if isBoolOrNever resolvedLeftType && isBoolOrNever resolvedRightType
    then pure (TcPrimitiveType TypPrimBool)
    else reportInvalidBinaryOperands (show logicalOperator) operationSpan leftType rightType

||| Following Rust's comparison implementations for references, a comparison reads through
||| two references of one type, shared or mutable, to a primitive: `a == b` with `a, b:
||| &i32` compares two `i32`s, and the rule and its diagnostics see the primitives. A
||| reference and a value, or references of different borrow kinds, are not read through.
comparisonOperandTypesReadThroughReferences : (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) (TcType, TcType)
comparisonOperandTypesReadThroughReferences leftType rightType = do
  resolvedLeftType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences leftType)
  resolvedRightType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences rightType)
  case (resolvedLeftType, resolvedRightType) of
    (TcReferenceType leftBorrowKind leftReferencedType, TcReferenceType rightBorrowKind rightReferencedType) =>
      if leftBorrowKind == rightBorrowKind
        then
          case (primitiveReadThroughReference leftReferencedType, primitiveReadThroughReference rightReferencedType) of
            (Just leftPrimitiveType, Just rightPrimitiveType) => pure (leftPrimitiveType, rightPrimitiveType)
            _ => pure (leftType, rightType)
        else pure (leftType, rightType)
    _ => pure (leftType, rightType)

||| `==`, `!=`, `<`, `<=`, `>` and `>=` need operands of one type and are `bool`. Integers,
||| floats, angles, `bool` and `bit` compare with all six; `param`, owned qubits, unit,
||| tuples, arrays and every other type do not compare in stage 1. Every type an {integer}
||| or a {float} variable can take compares, so nothing is deferred. Two references of one
||| type read through to their primitives.
typeComparisonOperation : BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeComparisonOperation comparisonOperator operationSpan leftType rightType = do
  checkOperandTypeCanBeInferred leftType
  checkOperandTypeCanBeInferred rightType
  (leftValueType, rightValueType) <- comparisonOperandTypesReadThroughReferences leftType rightType
  operandTypesMatch <- unifyAndReturnWhetherTypesMatch operationSpan False leftValueType rightValueType
  unless operandTypesMatch $ reportInvalidBinaryOperands (show comparisonOperator) operationSpan leftValueType rightValueType
  resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences leftValueType)
  case resolvedOperandType of
    TcPrimitiveType operandPrimitive =>
      if isJust (integerBitWidth operandPrimitive)
           || (operandPrimitive `elem` [TypPrimF32, TypPrimF64, TypPrimAngle32, TypPrimAngle64, TypPrimBool, TypPrimBit])
        then pure (TcPrimitiveType TypPrimBool)
        else reportInvalidBinaryOperands (show comparisonOperator) operationSpan leftValueType rightValueType
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable IntegerLiteralDomain _ => pure (TcPrimitiveType TypPrimBool)
        OpenTypeVariable FloatLiteralDomain _ => pure (TcPrimitiveType TypPrimBool)
        _ => unreachable __FILE__ {function = "typeComparisonOperation"} {reason = "type variable " ++ show rootId ++ " is not an open literal root after the operand checks"}
    _ => reportInvalidBinaryOperands (show comparisonOperator) operationSpan leftValueType rightValueType

||| `a << b` and `a >> b` take integer operands whose widths and signedness may differ, and
||| have the left operand's type; `bit` is accepted on neither side. An {integer} variable
||| on either side may still become `bit`, so such a shift is recorded and checked at
||| writeback; no type a {float} variable can take is an integer. Each operand reads
||| through a shared reference to a primitive.
typeShiftOperation : (writtenOperator : String) -> BinaryOperator -> (operationSpan : SourceSpan) -> (leftType : TcType) -> (rightType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeShiftOperation writtenOperator shiftOperator operationSpan leftType rightType = do
  checkOperandTypeCanBeInferred leftType
  checkOperandTypeCanBeInferred rightType
  leftValueType <- operandTypeReadThroughSharedReference leftType
  rightValueType <- operandTypeReadThroughSharedReference rightType
  -- An integer primitive passes; an {integer} variable passes for now and returns True.
  let checkShiftOperandAndReturnWhetherItIsIntegerVariable : (operandValueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) Bool
      checkShiftOperandAndReturnWhetherItIsIntegerVariable operandValueType = do
        resolvedOperandType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences operandValueType)
        case resolvedOperandType of
          TcPrimitiveType operandPrimitive =>
            if isJust (integerBitWidth operandPrimitive)
              then pure False
              else reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
          TcVariable rootId => do
            (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
            case rootState of
              OpenTypeVariable IntegerLiteralDomain _ => pure True
              OpenTypeVariable FloatLiteralDomain _ => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
              _ => unreachable __FILE__ {function = "typeShiftOperation"} {reason = "type variable " ++ show rootId ++ " is not an open literal root after the operand checks"}
          _ => reportInvalidBinaryOperands writtenOperator operationSpan leftValueType rightValueType
  leftOperandIsIntegerVariable <- checkShiftOperandAndReturnWhetherItIsIntegerVariable leftValueType
  rightOperandIsIntegerVariable <- checkShiftOperandAndReturnWhetherItIsIntegerVariable rightValueType
  when (leftOperandIsIntegerVariable || rightOperandIsIntegerVariable) $
    recordDeferredTypeRuleCheck (DeferredBinaryOperatorCheck operationSpan writtenOperator shiftOperator leftValueType rightValueType)
  liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences leftValueType)

--------------------------------------------------------------------------------
-- Pass B: casts
--------------------------------------------------------------------------------

castIsPermitted : (sourcePrimitive : TypPrimName) -> (targetPrimitive : TypPrimName) -> Bool
castIsPermitted sourcePrimitive targetPrimitive =
  let sourceIsInteger = isJust (integerBitWidth sourcePrimitive)
      sourceIsFloat = sourcePrimitive `elem` [TypPrimF32, TypPrimF64]
      targetIsInteger = isJust (integerBitWidth targetPrimitive)
      targetIsFloat = targetPrimitive `elem` [TypPrimF32, TypPrimF64]
      targetIsAngle = targetPrimitive `elem` [TypPrimAngle32, TypPrimAngle64]
  in (sourcePrimitive == targetPrimitive)
       || ((sourceIsInteger || sourceIsFloat) && (targetIsInteger || targetIsFloat || targetIsAngle))
       || ((sourcePrimitive `elem` [TypPrimBool, TypPrimBit]) && targetIsInteger)

reportInvalidCast : (castSpan : SourceSpan) -> (sourceType : TcType) -> (targetType : LeafType) -> StateT TypeCheckerState (Either CheckFailure) a
reportInvalidCast castSpan sourceType targetLeafType = do
  resolvedSourceType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences sourceType)
  checkerState <- get
  case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedSourceType of
    Just sourceLeafType => liftTypeError (InvalidCast sourceLeafType targetLeafType castSpan)
    Nothing => liftTypeError (CannotInferType castSpan)

||| `e as T` has the type `T` when castIsPermitted allows the conversion, and is
||| InvalidCast otherwise; no cast is implicit. A source typed by an open literal variable
||| is rejected when no type of its domain may be cast to `T`. A cast to an integer is
||| accepted for every type of the {integer} domain. Every other accepted cast from an open
||| literal variable is a deferred type rule check, since the variable may still become a
||| type that does not cast to `T`: an {integer} source may become `bit`, and a {float}
||| source an angle. As in Rust, a source of type `!` never produces a value, so it casts
||| to every primitive type, as in `(return 1) as i32`.
typeCast : (castSpan : SourceSpan) -> (sourceType : TcType) -> (targetType : LeafType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeCast castSpan sourceType targetLeafType = do
  checkOperandTypeCanBeInferred sourceType
  resolvedSourceType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences sourceType)
  case (resolvedSourceType, targetLeafType) of
    (TcPrimitiveType sourcePrimitive, LeafPrimitiveType targetPrimitive) =>
      if castIsPermitted sourcePrimitive targetPrimitive
        then pure (leafTypeToTcType targetLeafType)
        else reportInvalidCast castSpan sourceType targetLeafType
    (TcQuantumQualifiedType sourceQuantumUsage (TcPrimitiveType TypPrimQbit), LeafQuantumQualifiedType targetQualifier (LeafPrimitiveType TypPrimQbit)) => do
      quantumUsagesMatch <- unifyQuantumUsagesAndReturnWhetherTheyMatch (KnownQuantumUsage targetQualifier) sourceQuantumUsage
      if quantumUsagesMatch
        then pure (leafTypeToTcType targetLeafType)
        else reportInvalidCast castSpan sourceType targetLeafType
    (TcVariable rootId, LeafPrimitiveType targetPrimitive) => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable IntegerLiteralDomain _ =>
          if isJust (integerBitWidth targetPrimitive)
            then pure (leafTypeToTcType targetLeafType)
            else if castIsPermitted TypPrimI32 targetPrimitive || targetPrimitive == TypPrimBit
              then do
                recordDeferredTypeRuleCheck (DeferredCastCheck castSpan sourceType targetLeafType)
                pure (leafTypeToTcType targetLeafType)
              else reportInvalidCast castSpan sourceType targetLeafType
        OpenTypeVariable FloatLiteralDomain _ =>
          if castIsPermitted TypPrimF64 targetPrimitive
            then do
              recordDeferredTypeRuleCheck (DeferredCastCheck castSpan sourceType targetLeafType)
              pure (leafTypeToTcType targetLeafType)
            else reportInvalidCast castSpan sourceType targetLeafType
        _ => unreachable __FILE__ {function = "typeCast"} {reason = "type variable " ++ show rootId ++ " is not an open literal root after the operand check"}
    (TcNeverType, LeafPrimitiveType _) => pure (leafTypeToTcType targetLeafType)
    (TcNeverType, LeafQuantumQualifiedType _ (LeafPrimitiveType TypPrimQbit)) => pure (leafTypeToTcType targetLeafType)
    _ => reportInvalidCast castSpan sourceType targetLeafType

--------------------------------------------------------------------------------
-- Pass B: indexing and tuple projection
--------------------------------------------------------------------------------

reportNotIndexable : (indexingSpan : SourceSpan) -> (resolvedIndexedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportNotIndexable indexingSpan resolvedIndexedType = do
  checkerState <- get
  case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedIndexedType of
    Just indexedLeafType => liftTypeError (NotIndexable indexedLeafType indexingSpan)
    Nothing => liftTypeError (CannotInferType indexingSpan)

typeBehindAllReferences : (resolvedType : TcType) -> TcType
typeBehindAllReferences (TcReferenceType _ referencedType) = typeBehindAllReferences referencedType
typeBehindAllReferences resolvedType = resolvedType

||| The value of an index or slice endpoint written as an integer literal, such as `3`
||| or `3usize`. Only such an index is checked against a known array length here.
integerLiteralIndexValue : ResolvedExpr -> Maybe Nat
integerLiteralIndexValue (MkAstNode _ _ (ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)))) =
  integerLiteralValue rawLiteralText
integerLiteralIndexValue _ = Nothing

||| A slice range's literal endpoints must lie within a known array length. The start and
||| an exclusive end may equal the length, which gives an empty slice at the end; an
||| inclusive end may not. As in Rust, a range that runs backwards is reported before an
||| end past the length. A range stored in a local first is checked at run time.
checkLiteralSliceRangeBounds : (arrayLength : Nat) -> (rangeIndex : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) ()
checkLiteralSliceRangeBounds arrayLength (MkAstNode rangeInfo _ (ExprRange maybeStart (MkAstNode _ _ rangeOperator) maybeEnd)) = do
  let literalStartValue = maybeStart >>= integerLiteralIndexValue
      literalEndValue = maybeEnd >>= integerLiteralIndexValue
      -- An inclusive end e stops the slice where the exclusive end e + 1 would.
      sliceEndOf : Nat -> Nat
      sliceEndOf endValue = if rangeOperator == RangeInclusive then S endValue else endValue
  case (literalStartValue, literalEndValue) of
    (Just startValue, Just endValue) =>
      when (startValue > sliceEndOf endValue) $
        liftTypeError (BackwardsRange (cast startValue) rangeOperator (cast endValue) rangeInfo.span)
    _ => pure ()
  case (maybeEnd, literalEndValue) of
    (Just end, Just endValue) =>
      when (sliceEndOf endValue > arrayLength) $
        liftTypeError (IndexOutOfBounds (cast endValue) arrayLength end.astInfo.span)
    _ => pure ()
  case (maybeStart, literalStartValue) of
    (Just start, Just startValue) =>
      when (startValue > arrayLength) $
        liftTypeError (IndexOutOfBounds (cast startValue) arrayLength start.astInfo.span)
    _ => pure ()
checkLiteralSliceRangeBounds _ _ = pure ()

||| `a[i]` indexes an array or a slice, behind any number of references. The index is
||| decided by its type, not its syntax, since a range may be stored in a local first: a
||| range index must have `usize` endpoints and yields the unsized slice `[T]`; any other
||| index is an element index that must be `usize` and yields `T`. An integer-literal
||| index or slice endpoint outside a known array length is IndexOutOfBounds; every
||| other index is checked at run time.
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
        Just arrayLength => checkLiteralSliceRangeBounds arrayLength index
        Nothing => pure ()
      pure (TcSliceType elementType)
    _ => do
      isAssignableTo index.astInfo.span index.astInfo.nodeId resolvedIndexType (TcPrimitiveType TypPrimUsize)
      case (knownArrayLength, integerLiteralIndexValue index) of
        (Just arrayLength, Just indexValue) =>
          when (indexValue >= arrayLength) $
            liftTypeError (IndexOutOfBounds (cast indexValue) arrayLength index.astInfo.span)
        _ => pure ()
      pure elementType

||| A tuple index is written as a decimal integer without leading zeros: `t.0` and `t.12`,
||| but not `t.01`.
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

||| A range index yields an unsized slice, which must be used through a reference. A value
||| stored in a local, a tuple, an array or a range, discarded by `;`, produced by a block
||| (so also by an `if` branch) or carried by a `break` out of a `loop` is held by value, so
||| it may not be or hold such a slice. A slice whose element type still holds an open
||| general variable cannot be shown yet, so the value is recorded and checked at
||| writeback, once the element type is final. The diagnostic then does not depend on where
||| a later annotation fixes the element type, and a check recorded earlier, such as a
||| dereference that may yet find a qubit, still runs first.
checkValueTypeHoldsNoSliceByValue : (valueSpan : SourceSpan) -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkValueTypeHoldsNoSliceByValue valueSpan valueType = do
  resolvedValueType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences valueType)
  case firstSliceTypeHeldByValue resolvedValueType of
    Just sliceType => do
      checkerState <- get
      -- The conversion fails exactly when the type still holds an open general variable.
      case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables sliceType of
        Just sliceLeafType => liftTypeError (UnsizedValue sliceLeafType valueSpan)
        Nothing => recordDeferredTypeRuleCheck (DeferredUnsizedValueCheck valueSpan valueType)
    Nothing => pure ()

--------------------------------------------------------------------------------
-- Pass B: repeat expressions
--------------------------------------------------------------------------------

||| Whether a resolved type holds an owned qubit, one that is not behind a reference.
resolvedTypeHoldsOwnedQbit : (resolvedType : TcType) -> Bool
resolvedTypeHoldsOwnedQbit resolvedType =
  case resolvedType of
    TcPrimitiveType TypPrimQbit => True
    TcTupleType componentTypes => any recur (forget componentTypes)
    TcArrayType elementType _ => recur elementType
    TcSliceType elementType => recur elementType
    TcRangeType _ elementType => recur elementType
    TcQuantumQualifiedType _ qualifiedType => recur qualifiedType
    _ => False
  where
    recur : TcType -> Bool
    recur componentType = resolvedTypeHoldsOwnedQbit (assert_smaller resolvedType componentType)

||| `[e; n]` copies the value of `e` into each of its `n` elements. As in Rust, where `e`
||| must then be `Copy`, a value that cannot be copied may fill at most one element. A
||| qubit cannot be copied, so with more than one element the element type may not hold an
||| owned qubit. An element type that still holds an open general variable may yet become
||| a qubit, so it is recorded and checked at writeback, once it is final.
checkRepeatedElementTypeIsCopyable : (elementSpan : SourceSpan) -> (repeatCount : Nat) -> (elementType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkRepeatedElementTypeIsCopyable elementSpan repeatCount elementType =
  when (repeatCount > 1) $ do
    resolvedElementType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences elementType)
    checkerState <- get
    -- The conversion fails exactly when the type still holds an open general variable.
    case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedElementType of
      Just elementLeafType =>
        when (resolvedTypeHoldsOwnedQbit resolvedElementType) $
          liftTypeError (RepeatedElementNotCopyable elementLeafType elementSpan)
      Nothing => recordDeferredTypeRuleCheck (DeferredRepeatedElementCheck elementSpan repeatCount elementType)

--------------------------------------------------------------------------------
-- Pass B: borrows
--------------------------------------------------------------------------------

removeQuantumUsageFromResolvedType : (resolvedType : TcType) -> TcType
removeQuantumUsageFromResolvedType resolvedType =
  case resolvedType of
    TcQuantumQualifiedType _ qualifiedType => qualifiedType
    TcTupleType componentTypes => TcTupleType (map recur componentTypes)
    TcArrayType elementType arrayLength => TcArrayType (recur elementType) arrayLength
    TcSliceType elementType => TcSliceType (recur elementType)
    TcRangeType rangeShape elementType => TcRangeType rangeShape (recur elementType)
    _ => resolvedType
  where
    recur : TcType -> TcType
    recur componentType = removeQuantumUsageFromResolvedType (assert_smaller resolvedType componentType)

checkMutablyBorrowedTypeHoldsNoOwnedQbit : (borrowSpan : SourceSpan) -> (borrowedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkMutablyBorrowedTypeHoldsNoOwnedQbit borrowSpan borrowedType = do
  resolvedBorrowedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences borrowedType)
  if resolvedTypeHoldsOwnedQbit resolvedBorrowedType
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
typeBorrow : (borrowSpan : SourceSpan) -> BorrowKind -> (borrowedType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeBorrow borrowSpan borrowKind borrowedType = do
  when (borrowKind == MutableBorrow) $ checkMutablyBorrowedTypeHoldsNoOwnedQbit borrowSpan borrowedType
  resolvedBorrowedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences borrowedType)
  pure (TcReferenceType borrowKind (removeQuantumUsageFromResolvedType resolvedBorrowedType))

--------------------------------------------------------------------------------
-- Pass B: dereference
--------------------------------------------------------------------------------

||| Whether a resolved type holds a qubit anywhere, behind references too. A function type
||| holds none: its parameter and result types describe its calls, not a value it holds.
resolvedTypeHoldsQbitEvenBehindReferences : (resolvedType : TcType) -> Bool
resolvedTypeHoldsQbitEvenBehindReferences resolvedType =
  case resolvedType of
    TcPrimitiveType TypPrimQbit => True
    TcTupleType componentTypes => any recur (forget componentTypes)
    TcArrayType elementType _ => recur elementType
    TcSliceType elementType => recur elementType
    TcRangeType _ elementType => recur elementType
    TcReferenceType _ referencedType => recur referencedType
    TcQuantumQualifiedType _ qualifiedType => recur qualifiedType
    _ => False
  where
    recur : TcType -> Bool
    recur componentType = resolvedTypeHoldsQbitEvenBehindReferences (assert_smaller resolvedType componentType)

||| `*e` with `e: &T` or `e: &mut T` is a `T` place, and with `e: &[T]` an unsized `[T]`
||| place, which the slice rules then govern. Every use of a dereferenced qubit would copy
||| it or move it out of a borrow, and each meaningful use has a direct spelling (`H(q)`,
||| `p.1`), so a referent that holds a qbit, directly or behind another reference, is
||| DereferenceOfQbitReference at the dereference. Any other operand type is
||| InvalidUnaryOperand, and an operand typed by an open general variable is CannotInferType
||| at that variable's report span. A referent that still holds an open general variable
||| may yet hold a qubit, so the dereference is recorded and checked at writeback, once
||| the referent is final.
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
        OpenTypeVariable AnyTypeDomain _ => reportCouldNotInferOperandType rootId
        _ => reportInvalidUnaryOperand UnaryDereference dereferenceSpan resolvedOperandType
    _ => reportInvalidUnaryOperand UnaryDereference dereferenceSpan resolvedOperandType

--------------------------------------------------------------------------------
-- Pass B: conditionals
--------------------------------------------------------------------------------

reportInvalidConditionType : (constructName : String) -> (conditionSpan : SourceSpan) -> (conditionType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportInvalidConditionType constructName conditionSpan conditionType = do
  resolvedConditionType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences conditionType)
  checkerState <- get
  case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedConditionType of
    Just conditionLeafType => liftTypeError (InvalidConditionType constructName conditionLeafType conditionSpan)
    Nothing => liftTypeError (CannotInferType conditionSpan)

checkConditionType : (constructName : String) ->
                     (conditionSpan : SourceSpan) ->
                     (conditionNodeId : NodeId) ->
                     (conditionType : TcType) ->
                     StateT TypeCheckerState (Either CheckFailure) ()
checkConditionType constructName conditionSpan conditionNodeId conditionType = do
  checkOperandTypeCanBeInferred conditionType
  resolvedConditionType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences conditionType)
  case resolvedConditionType of
    TcPrimitiveType TypPrimBool => pure ()
    TcPrimitiveType TypPrimBit => recordCoercion conditionNodeId BitToBool
    TcNeverType => pure ()
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable IntegerLiteralDomain _ =>
          recordDeferredTypeRuleCheck (DeferredConditionCheck constructName conditionSpan conditionNodeId resolvedConditionType)
        OpenTypeVariable FloatLiteralDomain _ => reportInvalidConditionType constructName conditionSpan conditionType
        _ => unreachable __FILE__ {function = "checkConditionType"} {reason = "type variable " ++ show rootId ++ " is not an open literal root after the operand check"}
    _ => reportInvalidConditionType constructName conditionSpan conditionType

||| Where a block's value comes from, for a diagnostic about that value: its tail expression, or the whole block when it has no tail.
blockTailSpanOrBlockSpan : Block ResolvedAstPhase -> SourceSpan
blockTailSpanOrBlockSpan (MkAstNode blockInfo _ (MkBlockNode _ _ finalExpression)) =
  case finalExpression of
    Just (MkAstNode tailInfo _ _) => tailInfo.span
    Nothing => blockInfo.span

||| The node of a block's value, where a coercion of that value is recorded: its tail expression, or the whole block when it has no tail.
blockTailNodeIdOrBlockNodeId : Block ResolvedAstPhase -> NodeId
blockTailNodeIdOrBlockNodeId (MkAstNode blockInfo _ (MkBlockNode _ _ finalExpression)) =
  case finalExpression of
    Just (MkAstNode tailInfo _ _) => tailInfo.nodeId
    Nothing => blockInfo.nodeId

||| Where an else branch's value comes from: the else block's tail or block, or the chained `if`.
elseBranchValueSpan : ClassicalElseNode ResolvedAstPhase -> SourceSpan
elseBranchValueSpan elseBranch =
  case elseBranch of
    ElseBlock elseBlock => blockTailSpanOrBlockSpan elseBlock
    ElseChainedIf chainedIf => chainedIf.astInfo.span

--------------------------------------------------------------------------------
-- Pass B: for loops
--------------------------------------------------------------------------------

reportNotIterable : (iterableSpan : SourceSpan) -> (iterableType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportNotIterable iterableSpan iterableType = do
  resolvedIterableType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences iterableType)
  checkerState <- get
  case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedIterableType of
    Just iterableLeafType => liftTypeError (NotIterable iterableLeafType iterableSpan)
    Nothing => liftTypeError (CannotInferType iterableSpan)

||| As in Rust, only a range of integers can be iterated: a range of floats, angles, `bool`
||| or `bit` is NotIterable. An {integer} element may still become `bit`, so it is recorded
||| and checked at writeback, once its type is final.
checkForRangeElementType : (iterableSpan : SourceSpan) -> (rangeType : TcType) -> (elementType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkForRangeElementType iterableSpan rangeType elementType = do
  resolvedElementType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences elementType)
  case resolvedElementType of
    TcPrimitiveType elementPrimitive =>
      unless (isJust (integerBitWidth elementPrimitive)) $ reportNotIterable iterableSpan rangeType
    TcNeverType => pure ()
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable AnyTypeDomain _ => reportCouldNotInferOperandType rootId
        OpenTypeVariable IntegerLiteralDomain _ =>
          recordDeferredTypeRuleCheck (DeferredForRangeCheck iterableSpan rangeType elementType)
        OpenTypeVariable FloatLiteralDomain _ => reportNotIterable iterableSpan rangeType
        _ => unreachable __FILE__ {function = "checkForRangeElementType"} {reason = "type variable " ++ show rootId ++ " is not an open root after resolution"}
    _ => reportNotIterable iterableSpan rangeType

||| The type a `for` binder takes from the value it iterates. A range with a start gives its
||| integer elements, and an owned array its elements, which the loop takes over. A reference
||| to an array or a slice gives references of the same kind to its elements: `&T`, or
||| `&mut T` through a mutable reference, which is always classical; qbit elements give
||| Leaf's exclusive `&qbit`. A range without a start is MissingRangeEndpoint "for", and any
||| other type is NotIterable at the iterable expression. A value of type `!` never exists,
||| so the binder gets `!`.
forLoopElementType : (iterableSpan : SourceSpan) -> (iterableType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
forLoopElementType iterableSpan iterableType = do
  resolvedIterableType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences iterableType)
  case resolvedIterableType of
    TcRangeType (BoundedRange _) elementType => do
      checkForRangeElementType iterableSpan resolvedIterableType elementType
      pure elementType
    TcRangeType FromRange elementType => do
      checkForRangeElementType iterableSpan resolvedIterableType elementType
      pure elementType
    TcRangeType (ToRange _) _ => liftTypeError (MissingRangeEndpoint "for" iterableSpan)
    TcRangeType FullRange _ => liftTypeError (MissingRangeEndpoint "for" iterableSpan)
    TcArrayType elementType _ => pure elementType
    TcNeverType => pure TcNeverType
    TcReferenceType borrowKind referencedType =>
      case referencedType of
        TcArrayType elementType _ => pure (TcReferenceType borrowKind (removeQuantumUsageFromResolvedType elementType))
        TcSliceType elementType => pure (TcReferenceType borrowKind (removeQuantumUsageFromResolvedType elementType))
        TcVariable rootId => do
          (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
          case rootState of
            OpenTypeVariable AnyTypeDomain _ => reportCouldNotInferOperandType rootId
            _ => reportNotIterable iterableSpan resolvedIterableType
        _ => reportNotIterable iterableSpan resolvedIterableType
    TcVariable rootId => do
      (_, rootState) <- liftInferenceOperationIntoTypeChecker (findInferenceVariableRootAndShortenPath rootId)
      case rootState of
        OpenTypeVariable AnyTypeDomain _ => reportCouldNotInferOperandType rootId
        _ => reportNotIterable iterableSpan resolvedIterableType
    _ => reportNotIterable iterableSpan resolvedIterableType

--------------------------------------------------------------------------------
-- Pass B: returns
--------------------------------------------------------------------------------

||| Whether a return value is the `()` of the `return ();` that desugaring appends to a
||| function body without a final expression. Written code never carries these provenances.
isUnitValueOfDesugaredReturn : ResolvedExpr -> Bool
isUnitValueOfDesugaredReturn returnValue =
  case returnValue of
    MkAstNode _ (MkProvenanceMetadata DesugaredExpression) (ExprLiteral (MkAstNode _ (MkProvenanceMetadata DesugaredUnitValue) LiteralUnit)) => True
    _ => False

--------------------------------------------------------------------------------
-- Pass B: let bindings
--------------------------------------------------------------------------------

reportPatternShapeMismatch : (patternKind : String) -> SourceSpan -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportPatternShapeMismatch patternKind sourceSpan valueType = do
  resolvedValueType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences valueType)
  checkerState <- get
  case resolvedTcTypeToDiagnosticLeafType checkerState.inferenceState.inferenceVariables resolvedValueType of
    Just valueLeafType => liftTypeError (PatternShapeMismatch patternKind valueLeafType sourceSpan)
    Nothing => liftTypeError (CannotInferType sourceSpan)

||| A name that resolved to a constant, written where a binder could stand (in a `let`
||| pattern, as a `for` binder or as a parameter name), is a pattern that compares the
||| value with the constant. As in Rust, the constant must have the value's type, and the
||| pattern must match every value: only a unit constant does, so any other is
||| RefutableBindingPattern. It introduces no local and never retypes the constant. A
||| value of type `!` never exists, so it is not compared with the constant's type.
checkConstantPattern : (patternSpan : SourceSpan) -> (constantSymbolId : SymbolId) -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkConstantPattern patternSpan constantSymbolId valueType = do
  constantType <- inferNameType patternSpan constantSymbolId
  resolvedValueType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences valueType)
  case resolvedValueType of
    TcNeverType => pure ()
    _ => unify patternSpan valueType constantType
  case constantType of
    TcUnitType => pure ()
    _ => liftTypeError (RefutableBindingPattern patternSpan)

||| Gives a `let` pattern the type of the value it binds. A tuple or array pattern splits
||| that type across its sub-patterns, which must match the value's element count, and a
||| unit pattern matches only `()`. A value whose type is still open takes the pattern's
||| shape, with fresh variables for the parts, and a value of any other shape is
||| `PatternShapeMismatch`. As in Rust, a value of type `!` matches every pattern, since it
||| never exists, and each sub-pattern then gets `!` too. A `for` binder, a bare name, gets
||| its element type the same way.
recordLetPatternType : Pattern ResolvedAstPhase -> TcType -> StateT TypeCheckerState (Either CheckFailure) ()
recordLetPatternType (MkAstNode patternInfo patternMetadata patternNode) bindingType =
  case patternNode of
    PatternWildcard => recordPatternType patternInfo.nodeId bindingType
    PatternName mutability (MkAstNode binderInfo binderMetadata binderName) => do
      recordPatternType patternInfo.nodeId bindingType
      recordBinderType binderName.nameNodeSymbolId bindingType
    PatternPath (MkAstNode _ _ constantPath) => do
      recordPatternType patternInfo.nodeId bindingType
      checkConstantPattern patternInfo.span constantPath.referencedSymbolId bindingType
    PatternLiteral (MkAstNode _ _ LiteralUnit) => do
      recordPatternType patternInfo.nodeId bindingType
      resolvedBindingType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences bindingType)
      case resolvedBindingType of
        TcNeverType => pure ()
        _ => unify patternInfo.span bindingType TcUnitType
    PatternLiteral _ => liftTypeError (RefutableBindingPattern patternInfo.span)
    PatternParenthesized innerPattern => unreachable __FILE__ {function = "recordLetPatternType"} {reason = "parenthesized patterns should have been removed during the desugaring phase"}
    PatternTuple elementPatterns => do
      recordPatternType patternInfo.nodeId bindingType
      resolvedBindingType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences bindingType)
      case resolvedBindingType of
        TcTupleType componentTypes =>
          if length componentTypes == length elementPatterns
            then traverse_ recordElementPatternType (zip elementPatterns componentTypes)
            else liftTypeError (WrongPatternArity (length componentTypes) (length elementPatterns) patternInfo.span)
        TcNeverType => traverse_ (\elementPattern => recordElementPatternType (elementPattern, TcNeverType)) elementPatterns
        _ => do
          componentTypes <- traverse (\_ => liftInferenceOperationIntoTypeChecker (freshTypeVariable patternInfo.span AnyTypeDomain)) elementPatterns
          valueTakesTheTupleShape <- unifyAndReturnWhetherTypesMatch patternInfo.span False bindingType (TcTupleType componentTypes)
          unless valueTakesTheTupleShape $ reportPatternShapeMismatch "tuple" patternInfo.span bindingType
          traverse_ recordElementPatternType (zip elementPatterns componentTypes)
    PatternArray elementPatterns => do
      recordPatternType patternInfo.nodeId bindingType
      resolvedBindingType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences bindingType)
      case resolvedBindingType of
        TcArrayType elementType arrayLength =>
          if arrayLength == length elementPatterns
            then traverse_ (\elementPattern => recordElementPatternType (elementPattern, elementType)) elementPatterns
            else liftTypeError (WrongPatternArity arrayLength (length elementPatterns) patternInfo.span)
        TcNeverType => traverse_ (\elementPattern => recordElementPatternType (elementPattern, TcNeverType)) elementPatterns
        _ => do
          elementType <- liftInferenceOperationIntoTypeChecker (freshTypeVariable patternInfo.span AnyTypeDomain)
          valueTakesTheArrayShape <- unifyAndReturnWhetherTypesMatch patternInfo.span False bindingType (TcArrayType elementType (length elementPatterns))
          unless valueTakesTheArrayShape $ reportPatternShapeMismatch "array" patternInfo.span bindingType
          traverse_ (\elementPattern => recordElementPatternType (elementPattern, elementType)) elementPatterns
    PatternStruct structPath fieldPatterns => notImplemented __FILE__ {function = "recordLetPatternType"} {feature = "struct patterns"}
    PatternEnumTuple variantPath argumentPatterns => notImplemented __FILE__ {function = "recordLetPatternType"} {feature = "enum tuple patterns"}
  where
    recordElementPatternType : (Pattern ResolvedAstPhase, TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
    recordElementPatternType (elementPattern, elementType) =
      recordLetPatternType (assert_smaller patternNode elementPattern) elementType

checkStageOneLetQualifier: (patternNodeId : NodeId) -> AstNode ResolvedAstPhase QuantumStorageQualifier -> StateT TypeCheckerState (Either CheckFailure) ()
checkStageOneLetQualifier patternNodeId (MkAstNode qualifierInfo qualifierMetadata qualifier) =
  case qualifier of
    QualifierLinear => recordLinearQualifier qualifierInfo.span patternNodeId
    QualifierAffine => liftTypeError (UnsupportedFeature "affine" qualifierInfo.span)
    QualifierScratch => liftTypeError (UnsupportedFeature "scratch" qualifierInfo.span)

checkStageOneInitializerMarker : LetInitializerNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
checkStageOneInitializerMarker (MkLetInitializerNode (MkAstNode markerInfo markerMetadata marker) initializerValue) =
  case marker of
    InitializerEquals => pure ()
    InitializerAutoUncompute => liftTypeError (UnsupportedFeature ":=" markerInfo.span)

--------------------------------------------------------------------------------
-- Pass B: assignment
--------------------------------------------------------------------------------

||| Each reference around a resolved type, outermost first: `&&mut [i32]` gives `&&mut [i32]`
||| and `&mut [i32]`.
referenceTypesAround : (resolvedType : TcType) -> List TcType
referenceTypesAround resolvedType =
  case resolvedType of
    TcReferenceType _ referencedType => resolvedType :: referenceTypesAround referencedType
    _ => []

||| The type pass B recorded for an expression it has already typed, resolved.
recordedResolvedExpressionType : (typedExpression : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
recordedResolvedExpressionType typedExpression = do
  checkerState <- get
  case lookup typedExpression.astInfo.nodeId checkerState.inferenceState.expressionTypes of
    Just expressionType => liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences expressionType)
    Nothing => unreachable __FILE__ {function = "recordedResolvedExpressionType"} {reason = "an expression on an assignment target's path was not typed before the path"}

mutual
  ||| The reference types a write to an element or a component of `placeObject` goes
  ||| through: every reference around the object, which indexing and tuple indexing read
  ||| through, then the references the object's own place is reached through.
  referenceTypesWrittenThroughToReachPartOf : (placeObject : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) (List TcType)
  referenceTypesWrittenThroughToReachPartOf placeObject = do
    objectType <- recordedResolvedExpressionType placeObject
    referenceTypesToReachObject <- referenceTypesWrittenThroughToReachPlace placeObject
    pure (referenceTypesAround objectType ++ referenceTypesToReachObject)

  ||| The reference types a write to the place an expression names goes through, as in
  ||| Rust's place expressions: an index or a tuple index reaches its place through its
  ||| object, and a dereference through the one reference it dereferences. Any other
  ||| expression, such as a local's name or a call, starts the path, so the references in
  ||| its own type are not written through: `r = s;` writes `r` itself.
  referenceTypesWrittenThroughToReachPlace : (placeExpression : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) (List TcType)
  referenceTypesWrittenThroughToReachPlace (MkAstNode _ _ placeNode) =
    case placeNode of
      ExprIndex indexedObject _ => referenceTypesWrittenThroughToReachPartOf indexedObject
      ExprTupleIndex tupleObject _ => referenceTypesWrittenThroughToReachPartOf tupleObject
      ExprUnary (MkAstNode _ _ UnaryDereference) dereferencedReference => do
        referenceType <- recordedResolvedExpressionType dereferencedReference
        referenceTypesToReachReference <- referenceTypesWrittenThroughToReachPlace dereferencedReference
        pure (referenceType :: referenceTypesToReachReference)
      _ => pure []

||| The reference types a write to an assignment target goes through, once the target and
||| the assigned value are typed.
referenceTypesWrittenThroughToReachAssignmentTarget : AssignmentTargetNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) (List TcType)
referenceTypesWrittenThroughToReachAssignmentTarget targetNode =
  case targetNode of
    AssignTargetName _ => pure []
    AssignTargetIndex indexedObject _ => referenceTypesWrittenThroughToReachPartOf indexedObject
    AssignTargetTupleIndex tupleObject _ => referenceTypesWrittenThroughToReachPartOf tupleObject
    AssignTargetField _ _ => unreachable __FILE__ {function = "referenceTypesWrittenThroughToReachAssignmentTarget"} {reason = "typing a field target never succeeds"}
    AssignTargetDereference dereferencedReference => do
      referenceType <- recordedResolvedExpressionType dereferencedReference
      referenceTypesToReachReference <- referenceTypesWrittenThroughToReachPlace dereferencedReference
      pure (referenceType :: referenceTypesToReachReference)

--------------------------------------------------------------------------------
-- Pass B: expressions and statements
--------------------------------------------------------------------------------

mutual
  ||| Infers an expression's type and records it for the expression's node. An expression
  ||| of type `!` never finishes, so the path through it has diverged, as in Rust.
  inferExpression : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferExpression (MkAstNode expressionInfo expressionMetadata expressionNode) = do
    expressionType <- inferExpressionNodeType expressionInfo expressionNode
    recordExpressionType expressionInfo.nodeId expressionType
    case expressionType of
      TcNeverType => setCurrentPathDiverges True
      _ => pure ()
    pure expressionType

  ||| The type of one expression node; inferExpression records it.
  inferExpressionNodeType : AstInfo -> ExpressionNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferExpressionNodeType expressionInfo expressionNode =
    case expressionNode of
      ExprLiteral (MkAstNode literalInfo literalMetadata literalNode) =>
        case literalNode of
          LiteralIntegerRaw rawLiteralText => typeIntegerLiteral False expressionInfo rawLiteralText Nothing
          LiteralFloatRaw rawLiteralText => typeFloatLiteral expressionInfo.span rawLiteralText Nothing
          -- A direct Param("name") argument is typed in inferPreludeParamCall without
          -- reaching this point, so any string literal here is used in another context.
          LiteralStringRaw rawSpelling => liftTypeError (UnsupportedFeature "string literal" literalInfo.span)
          LiteralByteRaw rawSpelling => notImplemented __FILE__ {function = "inferExpression"} {feature = "byte literals"}
          LiteralByteStringRaw rawSpelling => notImplemented __FILE__ {function = "inferExpression"} {feature = "byte string literals"}
          LiteralBasisStringRaw rawSpelling => liftTypeError (UnsupportedFeature "basis-string value" literalInfo.span)
          LiteralBoolean value => pure (TcPrimitiveType TypPrimBool)
          LiteralUnit => pure TcUnitType
          LiteralQuantumState basisStateName => notImplemented __FILE__ {function = "inferExpression"} {feature = "quantum state literals"}
      ExprName (MkAstNode nameInfo nameMetadata resolvedName) => inferNameType expressionInfo.span resolvedName.nameNodeSymbolId
      ExprPath path => notImplemented __FILE__ {function = "inferExpression"} {feature = "expression paths"}
      ExprBuiltin builtin =>
        case builtin of
          BuiltinBarrier => ?inferExpressionBuiltinBarrierHole
          BuiltinCtrl => ?inferExpressionBuiltinCtrlHole
          BuiltinOn => ?inferExpressionBuiltinOnHole
          BuiltinApply => ?inferExpressionBuiltinApplyHole
          BuiltinBasis => notImplemented __FILE__ {function = "inferExpression"} {feature = "basis builtin function"}
          BuiltinClean => notImplemented __FILE__ {function = "inferExpression"} {feature = "clean builtin function"}
          BuiltinDiscard => ?inferExpressionBuiltinDiscardHole
          BuiltinIsolated => notImplemented __FILE__ {function = "inferExpression"} {feature = "isolated builtin function"}
          BuiltinLen => ?inferExpressionBuiltinLenHole
          BuiltinMeasr => ?inferExpressionBuiltinMeasrHole
          BuiltinProduct => notImplemented __FILE__ {function = "inferExpression"} {feature = "product builtin function"}
          BuiltinQAlloc => ?inferExpressionBuiltinQAllocHole
          BuiltinReset => ?inferExpressionBuiltinResetHole
          BuiltinRev => ?inferExpressionBuiltinRevHole
          BuiltinTensor => notImplemented __FILE__ {function = "inferExpression"} {feature = "tensor builtin function"}
          BuiltinSeparable => notImplemented __FILE__ {function = "inferExpression"} {feature = "separable builtin function"}
          BuiltinStabilized => notImplemented __FILE__ {function = "inferExpression"} {feature = "stabilized builtin function"}
          BuiltinUncompute => notImplemented __FILE__ {function = "inferExpression"} {feature = "uncompute builtin function"}
          BuiltinWeaken => notImplemented __FILE__ {function = "inferExpression"} {feature = "weaken builtin function"}
      ExprSelf selfReceiver => notImplemented __FILE__ {function = "inferExpression"} {feature = "self"}
      ExprParenthesized inner => unreachable __FILE__ {function = "inferExpression"} {reason = "parenthesized expressions should have been removed during the desugaring phase"}
      ExprTuple elements => TcTupleType <$> traverse inferSizedNestedExpression elements
      -- An empty array gets a general element variable, which an expected type or a
      -- later use may solve. Otherwise the elements' types are joined, so a mismatch
      -- is reported at the first element that does not fit the ones before it.
      ExprArray elements =>
        case elements of
          [] => do
            elementType <- liftInferenceOperationIntoTypeChecker (freshTypeVariable expressionInfo.span AnyTypeDomain)
            pure (TcArrayType elementType 0)
          firstElement :: remainingElements => do
            firstElementType <- inferSizedNestedExpression firstElement
            joinedElementType <-
              foldlM
                (\joinedElementType, element => do
                  elementType <- inferSizedNestedExpression element
                  joinTypes element.astInfo.span joinedElementType elementType)
                firstElementType
                remainingElements
            pure (TcArrayType joinedElementType (length elements))
      ExprRepeatedArray element count => do
        elementType <- inferSizedNestedExpression element
        repeatCount <- evalConstExprNat count
        recordExpressionType count.astInfo.nodeId (TcPrimitiveType TypPrimUsize)
        checkRepeatedElementTypeIsCopyable element.astInfo.span repeatCount elementType
        pure (TcArrayType elementType repeatCount)
      ExprStructLiteral path fields => notImplemented __FILE__ {function = "inferExpression"} {feature = "struct literals"}
      ExprCall callee arguments => do
        calleeIsPreludeParam <- isPreludeParamFunction callee
        if calleeIsPreludeParam
          then inferPreludeParamCall callee arguments
          else ?inferExpressionCallHole
      ExprMethodCall receiver name arguments => ?inferExpressionMethodCallHole
      ExprField object name => ?inferExpressionFieldHole
      ExprTupleIndex tuple indexText => do
        componentIndex <- tupleComponentIndex tuple.astInfo.span indexText
        tupleType <- inferNestedExpression tuple
        typeTupleIndexing expressionInfo.span tupleType componentIndex
      ExprIndex indexedObject index => do
        indexedType <- inferNestedExpression indexedObject
        indexType <- inferNestedExpression index
        typeIndexing expressionInfo.span indexedType index indexType
      ExprUnary operatorNode operand =>
        case (operatorNode.nodeValue, operand) of
          (UnaryNegate, MkAstNode operandInfo _ (ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)))) => do
            negatedLiteralType <- typeIntegerLiteral True expressionInfo rawLiteralText Nothing
            recordExpressionType operandInfo.nodeId negatedLiteralType
            pure negatedLiteralType
          (UnaryNegate, MkAstNode operandInfo _ (ExprLiteral (MkAstNode _ _ (LiteralFloatRaw rawLiteralText)))) => do
            negatedLiteralType <- typeFloatLiteral expressionInfo.span rawLiteralText Nothing
            recordExpressionType operandInfo.nodeId negatedLiteralType
            pure negatedLiteralType
          (UnaryNegate, _) => do
            operandType <- inferNestedExpression operand
            typeNegation expressionInfo.span operandType
          (UnaryLogicalNot, _) => do
            operandType <- inferNestedExpression operand
            typeLogicalNot expressionInfo.span operandType
          (UnaryBorrow borrowKind, _) => do
            borrowedType <- inferNestedExpression operand
            typeBorrow expressionInfo.span borrowKind borrowedType
          (UnaryDereference, _) => do
            operandType <- inferNestedExpression operand
            typeDereference expressionInfo.span operandType
      -- The right operand of `&&` and `||` may not run, so, as in Rust, the path after the
      -- operator has diverged only when it had diverged after the left operand.
      ExprBinary (MkAstNode _ _ binaryOperator) left right => do
        leftType <- inferNestedExpression left
        checkerStateAfterLeftOperand <- get
        let pathDivergedAfterLeftOperand = checkerStateAfterLeftOperand.inferenceState.currentPathDiverges
        rightType <- inferNestedExpression right
        when (binaryOperator `elem` [BinaryLogicalAnd, BinaryLogicalOr]) $
          setCurrentPathDiverges pathDivergedAfterLeftOperand
        case binaryOperator of
          BinaryAdd => typeArithmeticOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinarySubtract => typeArithmeticOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinaryMultiply => typeArithmeticOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinaryDivide => typeArithmeticOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinaryRemainder => typeArithmeticOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinaryBitAnd => typeBitwiseOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinaryBitOr => typeBitwiseOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinaryBitXor => typeBitwiseOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinaryLogicalAnd => typeLogicalOperation binaryOperator expressionInfo.span leftType rightType
          BinaryLogicalOr => typeLogicalOperation binaryOperator expressionInfo.span leftType rightType
          BinaryEqual => typeComparisonOperation binaryOperator expressionInfo.span leftType rightType
          BinaryNotEqual => typeComparisonOperation binaryOperator expressionInfo.span leftType rightType
          BinaryGreater => typeComparisonOperation binaryOperator expressionInfo.span leftType rightType
          BinaryGreaterEqual => typeComparisonOperation binaryOperator expressionInfo.span leftType rightType
          BinaryLess => typeComparisonOperation binaryOperator expressionInfo.span leftType rightType
          BinaryLessEqual => typeComparisonOperation binaryOperator expressionInfo.span leftType rightType
          BinaryShiftLeft => typeShiftOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinaryShiftRight => typeShiftOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
      -- As in Rust, both endpoints have one type, the range's element type: the end is
      -- checked against the start's type. Endpoints may have any type; `for` and
      -- indexing constrain it where the range is used. The parser rejects `a..=` and
      -- `..=` without an end, so an inclusive operator always has one. A range holds its
      -- endpoints by value, and checking the end may still make an open start's type a slice.
      ExprRange maybeStart (MkAstNode _ _ rangeOperator) maybeEnd =>
        case (maybeStart, maybeEnd) of
          (Just start, Just end) => do
            startType <- inferSizedNestedExpression start
            resolvedStartType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences startType)
            case resolvedStartType of
              -- A start of type `!` never produces a value, so, as in Rust, the end alone
              -- gives the element type: `(return 1)..5` has the type of `5`.
              TcNeverType => do
                endType <- inferSizedNestedExpression end
                pure (TcRangeType (BoundedRange rangeOperator) endType)
              _ => do
                checkNestedExpression startType end
                checkValueTypeHoldsNoSliceByValue end.astInfo.span startType
                pure (TcRangeType (BoundedRange rangeOperator) startType)
          (Just start, Nothing) => do
            startType <- inferSizedNestedExpression start
            pure (TcRangeType FromRange startType)
          (Nothing, Just end) => do
            endType <- inferSizedNestedExpression end
            pure (TcRangeType (ToRange rangeOperator) endType)
          -- `..` has no endpoint to give it an element type. Its only use is as a slice
          -- index, so its element type is the index type `usize`.
          (Nothing, Nothing) => pure (TcRangeType FullRange (TcPrimitiveType TypPrimUsize))
      ExprCast operand target => do
        sourceType <- inferNestedExpression operand
        checkWrittenTypeIsSizedAndSupported target
        targetLeafType <- writtenLeafTypeM evalConstExprNat target
        typeCast expressionInfo.span sourceType targetLeafType
      ExprBlock block => inferBlockType block
      ExprIf ifNode => inferClassicalIfType ifNode
      ExprQIf ifNode => notImplemented __FILE__ {function = "inferExpression"} {feature = "qif"}
      ExprSIf ifNode => notImplemented __FILE__ {function = "inferExpression"} {feature = "sif"}
      ExprMatch matchNode => notImplemented __FILE__ {function = "inferExpression"} {feature = "match"}
      ExprQMatch matchNode => notImplemented __FILE__ {function = "inferExpression"} {feature = "qmatch"}
      ExprSMatch matchNode => notImplemented __FILE__ {function = "inferExpression"} {feature = "smatch"}
      -- A `loop` has the join of the values of its reachable breaks, `()` for a bare `break`.
      -- With no reachable break it never finishes: it is `!` and the path after it has
      -- diverged. Its body must be `()` or `!`, as in Rust. Reachability is measured from the
      -- loop's start, so an unreachable loop still has its own type, as an unreachable block does.
      ExprLoop loopBody => do
        checkerStateBeforeLoop <- get
        let pathDivergedBeforeLoop = checkerStateBeforeLoop.inferenceState.currentPathDiverges
        let enclosingBlockStartedOnDivergedPathBeforeLoop = checkerStateBeforeLoop.inferenceState.enclosingBlockStartedOnDivergedPath
        setEnclosingBlockStartedOnDivergedPath False
        setCurrentPathDiverges False
        pushEnclosingLoop (ValueLoop Nothing)
        bodyType <- inferBlockType loopBody
        isAssignableTo (blockTailSpanOrBlockSpan loopBody) (blockTailNodeIdOrBlockNodeId loopBody) bodyType TcUnitType
        checkerStateAfterBody <- get
        popEnclosingLoop
        setEnclosingBlockStartedOnDivergedPath enclosingBlockStartedOnDivergedPathBeforeLoop
        case checkerStateAfterBody.inferenceState.enclosingLoops of
          ValueLoop (Just joinedBreakValueType) :: _ => do
            setCurrentPathDiverges pathDivergedBeforeLoop
            pure joinedBreakValueType
          ValueLoop Nothing :: _ => do
            setCurrentPathDiverges True
            pure TcNeverType
          _ => unreachable __FILE__ {function = "inferExpression"} {reason = "the loop's own ValueLoop is not the innermost enclosing loop after its body"}
      -- A `while` body may run zero times, so the loop diverges only when its condition does,
      -- as in Rust. Its body must be `()` or `!`, and a `break` inside it takes no value.
      ExprWhile whileCondition whileBody => do
        checkCondition "while" whileCondition
        checkerStateAfterCondition <- get
        let pathDivergedAfterCondition = checkerStateAfterCondition.inferenceState.currentPathDiverges
        pushEnclosingLoop UnitLoop
        bodyType <- inferBlockType whileBody
        isAssignableTo (blockTailSpanOrBlockSpan whileBody) (blockTailNodeIdOrBlockNodeId whileBody) bodyType TcUnitType
        popEnclosingLoop
        setCurrentPathDiverges pathDivergedAfterCondition
        pure TcUnitType
      -- The iterated value is held by value. As with `while`, the body may run zero times,
      -- so the loop diverges only when its iterable does. Its body must be `()` or `!`,
      -- and a `break` inside it takes no value.
      ExprFor forPattern iterable forBody => do
        iterableType <- inferSizedNestedExpression iterable
        checkerStateAfterIterable <- get
        let pathDivergedAfterIterable = checkerStateAfterIterable.inferenceState.currentPathDiverges
        elementType <- forLoopElementType iterable.astInfo.span iterableType
        recordLetPatternType forPattern elementType
        pushEnclosingLoop UnitLoop
        bodyType <- inferBlockType forBody
        isAssignableTo (blockTailSpanOrBlockSpan forBody) (blockTailNodeIdOrBlockNodeId forBody) bodyType TcUnitType
        popEnclosingLoop
        setCurrentPathDiverges pathDivergedAfterIterable
        pure TcUnitType
      -- A `break` never finishes, so it is `!`. It is reached when the path to it has not
      -- diverged, a block around it inside the loop included, and its value finishes. Only
      -- a reached break's value, `()` when it has none, joins the innermost loop's break
      -- values; an unreachable break is still checked. A `while` or `for` takes no break
      -- value. In a `loop` checked against an expected type, a break whose path has not
      -- diverged has its value checked against that type instead, and a bare one has `()`
      -- checked against it at the `break`, as in Rust; an unreachable one is only typed.
      ExprBreak breakValue => do
        checkerStateBeforeBreak <- get
        let breakValueSpan = maybe expressionInfo.span (\value => value.astInfo.span) breakValue
        let pathDivergedBeforeBreak =
              checkerStateBeforeBreak.inferenceState.currentPathDiverges
                || checkerStateBeforeBreak.inferenceState.enclosingBlockStartedOnDivergedPath
        case checkerStateBeforeBreak.inferenceState.enclosingLoops of
          [] => unreachable __FILE__ {function = "inferExpression"} {reason = "post-parse validation rejects a break outside a loop"}
          UnitLoop :: _ =>
            case breakValue of
              Nothing => pure TcNeverType
              Just _ => liftTypeError (BreakValueInUnitLoop expressionInfo.span)
          ValueLoopWithExpectedType expectedBreakValueType _ :: _ => do
            if pathDivergedBeforeBreak
              then do
                breakValueType <- maybe (pure TcUnitType) inferNestedExpression breakValue
                checkValueTypeHoldsNoSliceByValue breakValueSpan breakValueType
              else do
                case breakValue of
                  Just value => checkBreakValueAgainstLoopTypeUnlessItNeverFinishes expectedBreakValueType value
                  Nothing => isAssignableTo expressionInfo.span expressionInfo.nodeId TcUnitType expectedBreakValueType
                checkerStateAfterBreakValue <- get
                unless checkerStateAfterBreakValue.inferenceState.currentPathDiverges $ do
                  popEnclosingLoop
                  pushEnclosingLoop (ValueLoopWithExpectedType expectedBreakValueType True)
            pure TcNeverType
          ValueLoop _ :: _ => do
            breakValueType <- maybe (pure TcUnitType) inferNestedExpression breakValue
            checkValueTypeHoldsNoSliceByValue breakValueSpan breakValueType
            checkerStateAfterBreakValue <- get
            unless (pathDivergedBeforeBreak || checkerStateAfterBreakValue.inferenceState.currentPathDiverges) $
              case checkerStateAfterBreakValue.inferenceState.enclosingLoops of
                ValueLoop Nothing :: _ => do
                  popEnclosingLoop
                  pushEnclosingLoop (ValueLoop (Just breakValueType))
                ValueLoop (Just joinedBreakValueType) :: _ => do
                  newJoinedBreakValueType <- joinTypes breakValueSpan joinedBreakValueType breakValueType
                  popEnclosingLoop
                  pushEnclosingLoop (ValueLoop (Just newJoinedBreakValueType))
                _ => unreachable __FILE__ {function = "inferExpression"} {reason = "checking a break value changed the innermost enclosing loop"}
            pure TcNeverType
      ExprContinue => pure TcNeverType
      ExprReturn returnValue => do
        checkerState <- get
        case checkerState.enclosingFunctionReturnType of
          Nothing => unreachable __FILE__ {function = "inferExpression"} {reason = "post-parse validation rejects a return outside a function body"}
          -- Desugaring appends `return ();` to a body without a final expression, even when
          -- the body has already returned on every path. When it is unreachable, its `()` is
          -- recorded but not compared with the function's result type.
          Just returnLeafType => do
            let returnType = leafTypeToTcType returnLeafType
            case returnValue of
              Just value =>
                if isUnitValueOfDesugaredReturn value && checkerState.inferenceState.currentPathDiverges
                  then ignore (inferNestedExpression value)
                  else checkNestedExpression returnType value
              Nothing => isAssignableTo expressionInfo.span expressionInfo.nodeId TcUnitType returnType
            pure TcNeverType
      ExprCtrl control => ?inferExpressionCtrlHole
      ExprAdjoint adjoint => ?inferExpressionAdjointHole
    where
      inferNestedExpression : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) TcType
      inferNestedExpression nestedExpression = inferExpression (assert_smaller expressionNode nestedExpression)

      checkNestedExpression : TcType -> ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) ()
      checkNestedExpression expectedType nestedExpression = checkExpression expectedType (assert_smaller expressionNode nestedExpression)

      -- A break is reached only when its value finishes. The value is checked against the
      -- loop's expected type, so that it may be coerced. When that check fails, the value is
      -- typed again from the state before it, without the expected type: if it then never
      -- finishes, the break is not reached and constrains nothing, as a join leaves out such
      -- a value, so the failure is dropped. Otherwise the failure is reported.
      checkBreakValueAgainstLoopTypeUnlessItNeverFinishes : TcType -> ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) ()
      checkBreakValueAgainstLoopTypeUnlessItNeverFinishes expectedBreakValueType breakValue = do
        checkerStateBeforeValue <- get
        case runStateT checkerStateBeforeValue (checkNestedExpression expectedBreakValueType breakValue) of
          Right (checkerStateAfterCheckedValue, ()) => put checkerStateAfterCheckedValue
          Left checkFailure =>
            case runStateT checkerStateBeforeValue (inferNestedExpression breakValue) of
              Right (checkerStateAfterInferredValue, inferredBreakValueType) =>
                if checkerStateAfterInferredValue.inferenceState.currentPathDiverges
                  then do
                    put checkerStateAfterInferredValue
                    checkValueTypeHoldsNoSliceByValue breakValue.astInfo.span inferredBreakValueType
                  else lift (Left checkFailure)
              Left _ => lift (Left checkFailure)

      -- A tuple or array element, a repeated element and a range endpoint are held by value.
      inferSizedNestedExpression : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) TcType
      inferSizedNestedExpression nestedExpression = do
        nestedExpressionType <- inferNestedExpression nestedExpression
        checkValueTypeHoldsNoSliceByValue nestedExpression.astInfo.span nestedExpressionType
        pure nestedExpressionType

      -- Param("name") has the type param. The Param symbol has no value type, so its
      -- callee node is given the function type directly. Any argument other than a
      -- direct string literal is checked against the string literal type, which
      -- reports a nested string literal as unsupported and anything else as a mismatch.
      inferPreludeParamCall : (callee : ResolvedExpr) -> (callArguments : List ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
      inferPreludeParamCall callee callArguments =
        case (callee, callArguments) of
          (MkAstNode calleeInfo _ (ExprName (MkAstNode _ _ paramName)), [argument]) => do
            case argument of
              MkAstNode argumentInfo _ (ExprLiteral (MkAstNode _ _ (LiteralStringRaw _))) =>
                recordExpressionType argumentInfo.nodeId TcStringLiteralType
              _ => checkNestedExpression TcStringLiteralType argument
            recordExpressionType calleeInfo.nodeId (TcFunctionType EffectClassical [] [TcStringLiteralType] (TcPrimitiveType TypPrimParam))
            recordCallResolution expressionInfo.nodeId (MkCallResolution (FunctionCall paramName.nameNodeSymbolId) [ByValue])
            pure (TcPrimitiveType TypPrimParam)
          (MkAstNode _ _ (ExprName _), _) => liftTypeError (WrongArgumentCount 1 (length callArguments) expressionInfo.span)
          _ => unreachable __FILE__ {function = "inferExpression"} {reason = "isPreludeParamFunction recognizes only a name as the Param callee"}

  ||| As in Rust, a block with a tail has the tail's type, even when the tail is unreachable.
  ||| A block without a tail is `!` when its path has diverged, and `()` otherwise. A block
  ||| starts on a path that has not diverged, so an unreachable block still has its own type;
  ||| a block that starts on a diverged path sets enclosingBlockStartedOnDivergedPath until it
  ||| ends, so the breaks inside it stay unreachable. The block produces its tail's value, so
  ||| the tail may not be an unsized slice.
  inferBlockType : Block ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferBlockType block@(MkAstNode _ _ (MkBlockNode _ blockStatements finalExpression)) = do
    checkerStateBeforeBlock <- get
    let pathDivergedBeforeBlock = checkerStateBeforeBlock.inferenceState.currentPathDiverges
    let enclosingBlockStartedOnDivergedPathBeforeBlock = checkerStateBeforeBlock.inferenceState.enclosingBlockStartedOnDivergedPath
    setEnclosingBlockStartedOnDivergedPath (enclosingBlockStartedOnDivergedPathBeforeBlock || pathDivergedBeforeBlock)
    setCurrentPathDiverges False
    traverse_ (\statement => checkStatement (assert_smaller block statement)) blockStatements
    blockType <-
      case finalExpression of
        Just tailExpression => do
          tailType <- inferExpression (assert_smaller block tailExpression)
          checkValueTypeHoldsNoSliceByValue tailExpression.astInfo.span tailType
          pure tailType
        Nothing => do
          checkerStateAfterStatements <- get
          pure (if checkerStateAfterStatements.inferenceState.currentPathDiverges then TcNeverType else TcUnitType)
    checkerStateAfterBlock <- get
    let blockDiverged = checkerStateAfterBlock.inferenceState.currentPathDiverges
    setEnclosingBlockStartedOnDivergedPath enclosingBlockStartedOnDivergedPathBeforeBlock
    setCurrentPathDiverges (pathDivergedBeforeBlock || blockDiverged)
    pure blockType

  checkCondition : (constructName : String) -> (condition : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) ()
  checkCondition constructName condition@(MkAstNode conditionInfo _ _) = do
    conditionType <- inferExpression condition
    checkConditionType constructName conditionInfo.span conditionInfo.nodeId conditionType

  ||| An `if` with an `else` joins the types of its branches, reporting a mismatch at the
  ||| else branch's value. Desugaring gives an `if` without `else` an `else { () }` block
  ||| marked DesugaredElseBlock. Such an `if` has type `()`, so its block must be `()` or
  ||| `!`, as in Rust. The path after the `if` has diverged when the condition diverged or
  ||| every branch did; an `if` without `else` may skip its block.
  inferClassicalIfType : ClassicalIfNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferClassicalIfType (MkClassicalIfNode ifCondition ifThenBlock ifElseBranch) = do
    checkCondition "if" ifCondition
    checkerStateAfterCondition <- get
    let pathDivergedAfterCondition = checkerStateAfterCondition.inferenceState.currentPathDiverges
    thenType <- inferBlockType ifThenBlock
    checkerStateAfterThenBlock <- get
    let pathDivergedAfterThenBlock = checkerStateAfterThenBlock.inferenceState.currentPathDiverges
    case ifElseBranch of
      Nothing => unreachable __FILE__ {function = "inferClassicalIfType"} {reason = "desugaring gives every if without else an else { () } block"}
      Just (ElseBlock desugaredElseBlock@(MkAstNode _ (MkProvenanceMetadata DesugaredElseBlock) _)) => do
        ignore (inferBlockType desugaredElseBlock)
        isAssignableTo (blockTailSpanOrBlockSpan ifThenBlock) (blockTailNodeIdOrBlockNodeId ifThenBlock) thenType TcUnitType
        setCurrentPathDiverges pathDivergedAfterCondition
        pure TcUnitType
      Just elseBranch => do
        setCurrentPathDiverges pathDivergedAfterCondition
        elseType <-
          case elseBranch of
            ElseBlock elseBlock => inferBlockType elseBlock
            ElseChainedIf (MkAstNode _ _ chainedIfNode) => inferClassicalIfType chainedIfNode
        checkerStateAfterElseBranch <- get
        let pathDivergedAfterElseBranch = checkerStateAfterElseBranch.inferenceState.currentPathDiverges
        setCurrentPathDiverges (pathDivergedAfterCondition || (pathDivergedAfterThenBlock && pathDivergedAfterElseBranch))
        joinTypes (elseBranchValueSpan elseBranch) thenType elseType

  ||| Checks a block against an expected type, as in Rust: the tail is checked against it, so
  ||| its value may be coerced and a mismatch is reported at the tail. A block without a tail
  ||| is `!` when its path has diverged and `()` otherwise, and that type is checked against
  ||| the expected one at the block. Returns the block's type: the expected type when the
  ||| block has a tail. The path is tracked as in inferBlockType.
  checkBlockAgainstExpectedType : (expected : TcType) -> Block ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  checkBlockAgainstExpectedType expectedType block@(MkAstNode blockInfo _ (MkBlockNode _ blockStatements finalExpression)) = do
    checkerStateBeforeBlock <- get
    let pathDivergedBeforeBlock = checkerStateBeforeBlock.inferenceState.currentPathDiverges
    let enclosingBlockStartedOnDivergedPathBeforeBlock = checkerStateBeforeBlock.inferenceState.enclosingBlockStartedOnDivergedPath
    setEnclosingBlockStartedOnDivergedPath (enclosingBlockStartedOnDivergedPathBeforeBlock || pathDivergedBeforeBlock)
    setCurrentPathDiverges False
    traverse_ (\statement => checkStatement (assert_smaller block statement)) blockStatements
    blockType <-
      case finalExpression of
        Just tailExpression => do
          checkExpression expectedType (assert_smaller block tailExpression)
          pure expectedType
        Nothing => do
          checkerStateAfterStatements <- get
          let blockTypeWithoutTail = if checkerStateAfterStatements.inferenceState.currentPathDiverges then TcNeverType else TcUnitType
          isAssignableTo blockInfo.span blockInfo.nodeId blockTypeWithoutTail expectedType
          pure blockTypeWithoutTail
    checkerStateAfterBlock <- get
    let blockDiverged = checkerStateAfterBlock.inferenceState.currentPathDiverges
    setEnclosingBlockStartedOnDivergedPath enclosingBlockStartedOnDivergedPathBeforeBlock
    setCurrentPathDiverges (pathDivergedBeforeBlock || blockDiverged)
    pure blockType

  ||| Checks an `if` against an expected type, which reaches each branch's block and each
  ||| chained `if`, as in Rust, instead of joining the branch types. An `if` without `else`
  ||| has type `()` whatever is expected, so it is typed as by inferClassicalIfType and its
  ||| `()` is then checked against the expected type at the `if`. The path is tracked as in
  ||| inferClassicalIfType. Returns the `if`'s type: the expected type when it has an `else`.
  checkClassicalIfAgainstExpectedType : (expected : TcType) -> (ifInfo : AstInfo) -> ClassicalIfNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  checkClassicalIfAgainstExpectedType expectedType ifInfo ifNode@(MkClassicalIfNode ifCondition ifThenBlock ifElseBranch) =
    case ifElseBranch of
      Nothing => unreachable __FILE__ {function = "checkClassicalIfAgainstExpectedType"} {reason = "desugaring gives every if without else an else { () } block"}
      Just (ElseBlock (MkAstNode _ (MkProvenanceMetadata DesugaredElseBlock) _)) => do
        ifType <- inferClassicalIfType ifNode
        isAssignableTo ifInfo.span ifInfo.nodeId ifType expectedType
        pure ifType
      Just elseBranch => do
        checkCondition "if" ifCondition
        checkerStateAfterCondition <- get
        let pathDivergedAfterCondition = checkerStateAfterCondition.inferenceState.currentPathDiverges
        ignore (checkBlockAgainstExpectedType expectedType ifThenBlock)
        checkerStateAfterThenBlock <- get
        let pathDivergedAfterThenBlock = checkerStateAfterThenBlock.inferenceState.currentPathDiverges
        setCurrentPathDiverges pathDivergedAfterCondition
        case elseBranch of
          ElseBlock elseBlock => ignore (checkBlockAgainstExpectedType expectedType elseBlock)
          ElseChainedIf (MkAstNode chainedIfInfo _ chainedIfNode) => ignore (checkClassicalIfAgainstExpectedType expectedType chainedIfInfo chainedIfNode)
        checkerStateAfterElseBranch <- get
        let pathDivergedAfterElseBranch = checkerStateAfterElseBranch.inferenceState.currentPathDiverges
        setCurrentPathDiverges (pathDivergedAfterCondition || (pathDivergedAfterThenBlock && pathDivergedAfterElseBranch))
        pure expectedType

  ||| Checks an expression against an expected type and records the expression's own
  ||| type. A literal, possibly under a unary minus, takes the expected primitive when
  ||| it can. A tuple checked against a tuple type of the same arity checks each element
  ||| against its component type, and has the expected type; an array checked against an
  ||| array type of the same length does the same with the element type. A repetition
  ||| checked against an array type checks its element against the element type. A block,
  ||| an `if` and a `loop` pass the expected type into each block's tail, each branch and
  ||| each reachable `break` value, as in Rust, so that each of them may be coerced; their
  ||| types are not joined. An `if` and a `loop` do so only when the expected type holds no
  ||| open general variable. Every other construct is inferred and then checked with
  ||| isAssignableTo.
  checkExpression : (expected : TcType) -> ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) ()
  checkExpression expectedType resolvedExpression@(MkAstNode expressionInfo expressionMetadata expressionNode) =
    case expressionNode of
      ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)) => do
        expectedPrimitive <- resolvedExpectedPrimitive expectedType
        literalType <- typeIntegerLiteral False expressionInfo rawLiteralText expectedPrimitive
        recordExpressionType expressionInfo.nodeId literalType
        isAssignableTo expressionInfo.span expressionInfo.nodeId literalType expectedType
      ExprLiteral (MkAstNode _ _ (LiteralFloatRaw rawLiteralText)) => do
        expectedPrimitive <- resolvedExpectedPrimitive expectedType
        literalType <- typeFloatLiteral expressionInfo.span rawLiteralText expectedPrimitive
        recordExpressionType expressionInfo.nodeId literalType
        isAssignableTo expressionInfo.span expressionInfo.nodeId literalType expectedType
      ExprUnary (MkAstNode _ _ UnaryNegate) (MkAstNode operandInfo _ (ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)))) => do
        expectedPrimitive <- resolvedExpectedPrimitive expectedType
        negatedLiteralType <- typeIntegerLiteral True expressionInfo rawLiteralText expectedPrimitive
        recordExpressionType expressionInfo.nodeId negatedLiteralType
        recordExpressionType operandInfo.nodeId negatedLiteralType
        isAssignableTo expressionInfo.span expressionInfo.nodeId negatedLiteralType expectedType
      ExprUnary (MkAstNode _ _ UnaryNegate) (MkAstNode operandInfo _ (ExprLiteral (MkAstNode _ _ (LiteralFloatRaw rawLiteralText)))) => do
        expectedPrimitive <- resolvedExpectedPrimitive expectedType
        negatedLiteralType <- typeFloatLiteral expressionInfo.span rawLiteralText expectedPrimitive
        recordExpressionType expressionInfo.nodeId negatedLiteralType
        recordExpressionType operandInfo.nodeId negatedLiteralType
        isAssignableTo expressionInfo.span expressionInfo.nodeId negatedLiteralType expectedType
      ExprTuple elements => do
        resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences expectedType)
        case resolvedExpectedType of
          TcTupleType expectedComponentTypes =>
            if length expectedComponentTypes == length elements
              then do
                traverse_
                  (\(expectedComponentType, element) => checkExpression expectedComponentType (assert_smaller resolvedExpression element))
                  (zip expectedComponentTypes elements)
                recordExpressionType expressionInfo.nodeId resolvedExpectedType
              else do
                inferredType <- inferExpression resolvedExpression
                isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType
          _ => do
            inferredType <- inferExpression resolvedExpression
            isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType
      ExprArray elements => do
        resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences expectedType)
        case resolvedExpectedType of
          TcArrayType expectedElementType expectedLength =>
            if expectedLength == length elements
              then do
                traverse_ (\element => checkExpression expectedElementType (assert_smaller resolvedExpression element)) elements
                recordExpressionType expressionInfo.nodeId resolvedExpectedType
              else do
                inferredType <- inferExpression resolvedExpression
                isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType
          _ => do
            inferredType <- inferExpression resolvedExpression
            isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType
      ExprRepeatedArray element count => do
        resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences expectedType)
        case resolvedExpectedType of
          TcArrayType expectedElementType _ => do
            checkExpression expectedElementType (assert_smaller resolvedExpression element)
            repeatCount <- evalConstExprNat count
            recordExpressionType count.astInfo.nodeId (TcPrimitiveType TypPrimUsize)
            checkRepeatedElementTypeIsCopyable element.astInfo.span repeatCount expectedElementType
            let repeatedArrayType = TcArrayType expectedElementType repeatCount
            recordExpressionType expressionInfo.nodeId repeatedArrayType
            isAssignableTo expressionInfo.span expressionInfo.nodeId repeatedArrayType expectedType
          _ => do
            inferredType <- inferExpression resolvedExpression
            isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType
      ExprBlock block => do
        blockType <- checkBlockAgainstExpectedType expectedType block
        recordExpressionType expressionInfo.nodeId blockType
      -- An expected type that still holds an open general variable is not passed into the
      -- branches: checking them in turn would fix that variable to the first branch's type,
      -- where a join finds the type they share (with a function type, the weaker effect).
      ExprIf ifNode => do
        expectedTypeIsKnown <- typeHoldsNoOpenGeneralVariable expectedType
        if expectedTypeIsKnown
          then do
            ifType <- checkClassicalIfAgainstExpectedType expectedType expressionInfo ifNode
            recordExpressionType expressionInfo.nodeId ifType
          else do
            inferredType <- inferExpression resolvedExpression
            isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType
      -- As without an expected type, the body must be `()` or `!`, a loop without a reachable
      -- break never finishes, so it is `!` and the path after it has diverged, and reachability
      -- is measured from the loop's start. As for an `if`, an expected type that still holds
      -- an open general variable is not passed into the break values, which are then joined.
      ExprLoop loopBody => do
        expectedTypeIsKnown <- typeHoldsNoOpenGeneralVariable expectedType
        if expectedTypeIsKnown
          then do
            checkerStateBeforeLoop <- get
            let pathDivergedBeforeLoop = checkerStateBeforeLoop.inferenceState.currentPathDiverges
            let enclosingBlockStartedOnDivergedPathBeforeLoop = checkerStateBeforeLoop.inferenceState.enclosingBlockStartedOnDivergedPath
            setEnclosingBlockStartedOnDivergedPath False
            setCurrentPathDiverges False
            pushEnclosingLoop (ValueLoopWithExpectedType expectedType False)
            bodyType <- inferBlockType loopBody
            isAssignableTo (blockTailSpanOrBlockSpan loopBody) (blockTailNodeIdOrBlockNodeId loopBody) bodyType TcUnitType
            checkerStateAfterBody <- get
            popEnclosingLoop
            setEnclosingBlockStartedOnDivergedPath enclosingBlockStartedOnDivergedPathBeforeLoop
            case checkerStateAfterBody.inferenceState.enclosingLoops of
              ValueLoopWithExpectedType _ True :: _ => do
                setCurrentPathDiverges pathDivergedBeforeLoop
                recordExpressionType expressionInfo.nodeId expectedType
              ValueLoopWithExpectedType _ False :: _ => do
                setCurrentPathDiverges True
                recordExpressionType expressionInfo.nodeId TcNeverType
              _ => unreachable __FILE__ {function = "checkExpression"} {reason = "the loop's own ValueLoopWithExpectedType is not the innermost enclosing loop after its body"}
          else do
            inferredType <- inferExpression resolvedExpression
            isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType
      _ => do
        inferredType <- inferExpression resolvedExpression
        isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType

  ||| The qualifiers and the initializer marker are checked before the initializer. With an
  ||| annotation, the initializer is checked against it; without one, the initializer's type
  ||| is inferred. A binding without an initializer takes its annotation, or else a fresh
  ||| general variable that later uses may constrain.
  checkLetStatement : LetBindingNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
  checkLetStatement (MkLetBindingNode letQualifiers letPattern letTypeAnnotation letInitializer) = do
    traverse_ (checkStageOneLetQualifier letPattern.astInfo.nodeId) letQualifiers
    traverse_ checkStageOneInitializerMarker letInitializer
    annotatedType <- for letTypeAnnotation $ \typeAnnotation => do
      checkWrittenTypeIsSizedAndSupported typeAnnotation
      leafTypeToTcType <$> writtenLeafTypeM evalConstExprNat typeAnnotation
    bindingType <-
      case (annotatedType, letInitializer) of
        (Just expectedType, Just initializer) => do
          checkExpression expectedType (assert_smaller letInitializer initializer.initializerValue)
          pure expectedType
        -- A range index yields an unsized slice, which a local cannot hold: it must be
        -- used through a reference.
        (Nothing, Just initializer) => do
          initializerType <- inferExpression (assert_smaller letInitializer initializer.initializerValue)
          checkValueTypeHoldsNoSliceByValue initializer.initializerValue.astInfo.span initializerType
          pure initializerType
        (Just expectedType, Nothing) => pure expectedType
        (Nothing, Nothing) => liftInferenceOperationIntoTypeChecker (freshTypeVariable letPattern.astInfo.span AnyTypeDomain)
    recordLetPatternType letPattern bindingType
    liftInferenceOperationIntoTypeChecker (moveOpenAnyTypeDomainVariableSpansToLetPattern letPattern.astInfo.span bindingType)

  ||| The type of the place an assignment target names. Each of the target's components is
  ||| typed once, so an indexed target is never duplicated.
  typeAssignmentTargetPlace : (targetSpan : SourceSpan) -> AssignmentTargetNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  typeAssignmentTargetPlace targetSpan targetNode =
    case targetNode of
      AssignTargetName (MkAstNode _ _ resolvedName) => inferNameType targetSpan resolvedName.nameNodeSymbolId
      AssignTargetIndex indexedObject index => do
        indexedType <- inferExpression indexedObject
        indexType <- inferExpression index
        typeIndexing targetSpan indexedType index indexType
      AssignTargetTupleIndex tupleObject indexText => do
        componentIndex <- tupleComponentIndex tupleObject.astInfo.span indexText
        tupleType <- inferExpression tupleObject
        typeTupleIndexing targetSpan tupleType componentIndex
      AssignTargetField targetObject fieldName => ?checkAssignmentFieldTargetHole
      AssignTargetDereference targetReference => ?checkAssignmentDereferenceTargetHole

  ||| `target = value` checks the value against the place's type, so the value may be
  ||| coerced; as in Rust, the place may not be an unsized slice, since the value is stored
  ||| in it. `target op= value` reads and writes one place: the operator's rule applies to
  ||| the place's type and the value, which may be a shared reference to a primitive. The
  ||| rule's result is never a reference, so a place that is a shared reference to a
  ||| primitive cannot take it: `r += 1` with `r: &i32` is InvalidBinaryOperands on `&i32`.
  ||| The value runs before the target, as in Rust, so it is reached from the path before
  ||| the assignment. The target is typed first so that the value can be checked against
  ||| the place's type, and a break in it still counts as reached when the value diverges:
  ||| both break values join, as every break value does in Rust. A write through a shared
  ||| reference whose referent holds no owned qubit is then AssignmentThroughSharedReference
  ||| at the target; a reference whose referent holds an owned qubit is exclusive, not
  ||| shared. Whether the place is initialized, mutable or holds an unconsumed qubit is pass
  ||| C's check.
  checkAssignmentStatement : (statementSpan : SourceSpan) -> AssignmentNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
  checkAssignmentStatement statementSpan (MkAssignmentNode (MkAstNode targetInfo _ targetNode) (MkAstNode _ _ assignmentOperator) assignmentValue) = do
    checkerStateBeforeAssignment <- get
    let pathDivergedBeforeAssignment = checkerStateBeforeAssignment.inferenceState.currentPathDiverges
    placeType <- typeAssignmentTargetPlace targetInfo.span targetNode
    checkerStateAfterTarget <- get
    let pathDivergedAfterTarget = checkerStateAfterTarget.inferenceState.currentPathDiverges
    setCurrentPathDiverges pathDivergedBeforeAssignment
    case assignmentOperator of
      AssignValue => do
        checkValueTypeHoldsNoSliceByValue targetInfo.span placeType
        checkExpression placeType assignmentValue
      AssignAdd => checkCompoundAssignment typeArithmeticOperation BinaryAdd placeType
      AssignSubtract => checkCompoundAssignment typeArithmeticOperation BinarySubtract placeType
      AssignMultiply => checkCompoundAssignment typeArithmeticOperation BinaryMultiply placeType
      AssignDivide => checkCompoundAssignment typeArithmeticOperation BinaryDivide placeType
      AssignRemainder => checkCompoundAssignment typeArithmeticOperation BinaryRemainder placeType
      AssignBitAnd => checkCompoundAssignment typeBitwiseOperation BinaryBitAnd placeType
      AssignBitOr => checkCompoundAssignment typeBitwiseOperation BinaryBitOr placeType
      AssignBitXor => checkCompoundAssignment typeBitwiseOperation BinaryBitXor placeType
      AssignShiftLeft => checkCompoundAssignment typeShiftOperation BinaryShiftLeft placeType
      AssignShiftRight => checkCompoundAssignment typeShiftOperation BinaryShiftRight placeType
    checkerStateAfterValue <- get
    setCurrentPathDiverges (pathDivergedAfterTarget || checkerStateAfterValue.inferenceState.currentPathDiverges)
    referenceTypesWrittenThrough <- referenceTypesWrittenThroughToReachAssignmentTarget targetNode
    let isSharedReferenceWhoseReferentHoldsNoOwnedQbit : TcType -> Bool
        isSharedReferenceWhoseReferentHoldsNoOwnedQbit referenceType =
          case referenceType of
            TcReferenceType SharedBorrow referencedType => not (resolvedTypeHoldsOwnedQbit referencedType)
            _ => False
    when (any isSharedReferenceWhoseReferentHoldsNoOwnedQbit referenceTypesWrittenThrough) $
      liftTypeError (AssignmentThroughSharedReference targetInfo.span)
    where
      -- The operand checks come first, so an open variable is reported at its binding, as
      -- the rule would report it. The rule's result is the place's own type unless the
      -- rule reads through the place, so rejecting such a place is enough for it to fit.
      checkCompoundAssignment :
           (operatorRule : String -> BinaryOperator -> SourceSpan -> TcType -> TcType -> StateT TypeCheckerState (Either CheckFailure) TcType)
        -> BinaryOperator
        -> (placeType : TcType)
        -> StateT TypeCheckerState (Either CheckFailure) ()
      checkCompoundAssignment operatorRule binaryOperator placeType = do
        valueType <- inferExpression assignmentValue
        checkOperandTypeCanBeInferred placeType
        checkOperandTypeCanBeInferred valueType
        resolvedPlaceType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences placeType)
        case resolvedPlaceType of
          TcReferenceType SharedBorrow referencedType =>
            when (isJust (primitiveReadThroughReference referencedType)) $
              reportInvalidBinaryOperands (show assignmentOperator) statementSpan placeType valueType
          _ => pure ()
        ignore (operatorRule (show assignmentOperator) binaryOperator statementSpan placeType valueType)

  checkStatement : Statement ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
  checkStatement (MkAstNode statementAstInfo (MkProvenanceMetadata provenance) statementNode) = do
    case statementNode of
      StatementLet letBinding => checkLetStatement letBinding
      StatementAssignment assignment => checkAssignmentStatement statementAstInfo.span assignment
      -- A value discarded by `;` is still held by value until it is dropped, so it may not be
      -- an unsized slice: `a[1..3];` is rejected.
      StatementSemiExpression statementExpression => do
        statementType <- inferExpression statementExpression
        checkValueTypeHoldsNoSliceByValue statementExpression.astInfo.span statementType
      -- A block-like expression without `;` before the end of its block must be `()` or `!`, as in Rust.
      StatementExpression statementExpression => checkExpression TcUnitType statementExpression

checkBlock : Block ResolvedAstPhase ->  StateT TypeCheckerState (Either CheckFailure) ()
checkBlock (MkAstNode blockAstInfo (MkProvenanceMetadata provenance) (MkBlockNode blockInnerDocs blockStatements finalExpression)) = do
  traverse_ checkStatement blockStatements
  traverse_ (\finalExpressionNode => ignore (inferExpression finalExpressionNode)) finalExpression

--------------------------------------------------------------------------------
-- Pass B: writeback
--------------------------------------------------------------------------------

||| Writeback for the body or const initializer just checked, in this order: default
||| every open variable that has a default, and report a general variable still open
||| as CannotInferType at its report span; check the recorded `linear` qualifiers, apply
||| each deferred type rule check's rule to its operands' final types, and range-check the
||| integer literals typed by a variable, now that their types are final; commit
||| expression, pattern and binder types, and classify the storage of each binder; then
||| reset the inference state and the enclosing return type.
writeBackInferenceResults : StateT TypeCheckerState (Either CheckFailure) ()
writeBackInferenceResults = do
  openGeneralVariableId <- liftInferenceOperationIntoTypeChecker defaultOpenVariables
  checkerState <- get
  let inferenceState = checkerState.inferenceState
  case openGeneralVariableId of
    Nothing => pure ()
    Just variableId =>
      case lookup variableId inferenceState.anyTypeDomainVariableSpans of
        Just reportSpan => liftTypeError (CannotInferType reportSpan)
        Nothing => unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "general variable " ++ show variableId ++ " has no report span"}
  -- These lists were built by prepending, so reversing them reports the first error in source order.
  traverse_ checkRecordedLinearQualifier (reverse inferenceState.linearQualifiers)
  traverse_ checkDeferredTypeRuleCheck (reverse inferenceState.deferredTypeRuleChecks)
  traverse_ rangeCheckRecordedIntegerLiteral (reverse inferenceState.integerLiterals)
  expressionLeafTypes <- traverse convertEntryToLeafType (Data.SortedMap.toList inferenceState.expressionTypes)
  patternLeafTypes <- traverse convertEntryToLeafType (Data.SortedMap.toList inferenceState.patternTypes)
  binderLeafTypes <- traverse convertEntryToLeafType (Data.SortedMap.toList inferenceState.binderTypes)
  modify $ \currentState =>
    { typeTables.expressionTypes := insertFrom expressionLeafTypes currentState.typeTables.expressionTypes
    , typeTables.patternTypes := insertFrom patternLeafTypes currentState.typeTables.patternTypes
    } currentState
  for_ binderLeafTypes $ \(binderSymbolId, binderLeafType) => do
    recordSymbolType binderSymbolId binderLeafType
    recordLocalStorage binderSymbolId binderLeafType
  modify $ \currentState => { inferenceState := emptyInferenceState, enclosingFunctionReturnType := Nothing } currentState
  where
    convertEntryToLeafType : (key, TcType) -> StateT TypeCheckerState (Either CheckFailure) (key, LeafType)
    convertEntryToLeafType (entryKey, entryType) = (entryKey,) <$> liftInferenceOperationIntoTypeChecker (tcTypeToLeafType entryType)

    -- In stage 1 every qbit is linear, so the qualifier only requires an owned qbit in the type.
    checkRecordedLinearQualifier : (SourceSpan, NodeId) -> StateT TypeCheckerState (Either CheckFailure) ()
    checkRecordedLinearQualifier (qualifierSpan, patternNodeId) = do
      checkerState <- get
      case lookup patternNodeId checkerState.inferenceState.patternTypes of
        Nothing => unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "a linear qualifier's pattern has no recorded type"}
        Just patternType => do
          patternLeafType <- liftInferenceOperationIntoTypeChecker (tcTypeToLeafType patternType)
          unless (hasOwnedQbit patternLeafType) $
            liftTypeError (InvalidQuantumQualifier "linear" patternLeafType qualifierSpan)

    -- Every variable has its final type by now, so the operator's own rule decides, and a
    -- deferred diagnostic is the same one the operator would have reported where it was applied.
    checkDeferredTypeRuleCheck : DeferredTypeRuleCheck -> StateT TypeCheckerState (Either CheckFailure) ()
    checkDeferredTypeRuleCheck (DeferredUnaryOperatorCheck operationSpan unaryOperator operandType) =
      case unaryOperator of
        UnaryNegate => ignore (typeNegation operationSpan operandType)
        UnaryLogicalNot => ignore (typeLogicalNot operationSpan operandType)
        UnaryBorrow MutableBorrow => checkMutablyBorrowedTypeHoldsNoOwnedQbit operationSpan operandType
        UnaryBorrow SharedBorrow => unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "a shared borrow is never a deferred type rule check"}
        UnaryDereference => ignore (typeDereference operationSpan operandType)
    checkDeferredTypeRuleCheck (DeferredBinaryOperatorCheck operationSpan writtenOperator binaryOperator leftType rightType) =
      if binaryOperator `elem` [BinaryAdd, BinarySubtract, BinaryMultiply, BinaryDivide, BinaryRemainder]
        then ignore (typeArithmeticOperation writtenOperator binaryOperator operationSpan leftType rightType)
        else if binaryOperator `elem` [BinaryShiftLeft, BinaryShiftRight]
          then ignore (typeShiftOperation writtenOperator binaryOperator operationSpan leftType rightType)
          else unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "only arithmetic operators and shifts record a deferred binary operator check"}
    checkDeferredTypeRuleCheck (DeferredCastCheck castSpan sourceType targetLeafType) =
      ignore (typeCast castSpan sourceType targetLeafType)
    checkDeferredTypeRuleCheck (DeferredConditionCheck constructName conditionSpan conditionNodeId conditionType) =
      checkConditionType constructName conditionSpan conditionNodeId conditionType
    checkDeferredTypeRuleCheck (DeferredRepeatedElementCheck elementSpan repeatCount elementType) =
      checkRepeatedElementTypeIsCopyable elementSpan repeatCount elementType
    checkDeferredTypeRuleCheck (DeferredForRangeCheck iterableSpan rangeType elementType) =
      checkForRangeElementType iterableSpan rangeType elementType
    checkDeferredTypeRuleCheck (DeferredUnsizedValueCheck valueSpan valueType) =
      checkValueTypeHoldsNoSliceByValue valueSpan valueType

    -- The literal's variable has the {integer} domain, so its final type is an integer primitive or bit.
    rangeCheckRecordedIntegerLiteral : (SourceSpan, NodeId, Integer) -> StateT TypeCheckerState (Either CheckFailure) ()
    rangeCheckRecordedIntegerLiteral (literalSpan, literalNodeId, literalValue) = do
      checkerState <- get
      case lookup literalNodeId checkerState.inferenceState.expressionTypes of
        Nothing => unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "a recorded integer literal has no expression type"}
        Just literalType => do
          resolvedLiteralType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences literalType)
          case resolvedLiteralType of
            TcPrimitiveType literalPrimitive =>
              case checkIntegerLiteralRange literalPrimitive literalValue literalSpan of
                Left typeError => liftTypeError typeError
                Right () => pure ()
            _ => unreachable __FILE__ {function = "writeBackInferenceResults"} {reason = "an integer literal's final type is not a primitive"}

--------------------------------------------------------------------------------
-- Pass B: function bodies and const initializers
--------------------------------------------------------------------------------

||| Checks a function's body from an empty inference state, with `return` checked against
||| the return type pass A recorded, then runs writeback. A function that is not a
||| `const fn` is then added to checkedBodies; for a `const fn`, membership will also
||| certify its const eligibility, which is not checked yet.
checkFunctionBody : FunctionDeclarationNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
checkFunctionBody
    (MkFunctionDeclarationNode
      functionDocs
      functionAttributes
      functionVisibility
      functionConstness
      functionEffect
      functionName
      functionParameters
      returnType
      supportClause
      contractClauses
      functionBody
    ) = do
  let functionSymbolId = functionName.nodeValue.nameNodeSymbolId
  checkerState <- get
  case map (.symbolType) (lookup functionSymbolId checkerState.typeTables.symbols) of
    Just (ResolvedType (LeafFunctionType _ _ parameterTypes functionResultType)) => do
      modify $ \currentState => { enclosingFunctionReturnType := Just functionResultType, inferenceState := emptyInferenceState } currentState
      traverse_ checkConstantNamedParameter (zip functionParameters parameterTypes)
      checkBlock functionBody
      writeBackInferenceResults
      when (isNothing functionConstness) $
        modify $ \currentState => { checkedBodies := insert functionSymbolId currentState.checkedBodies } currentState
    Just TypeNotYetResolved => blocked functionSymbolId
    _ => unreachable __FILE__ {function = "checkFunctionBody"} {reason = "pass A records a function type for every function"}
  where
    -- Pass A records types only for real parameters. A parameter whose name resolved to
    -- a constant is a constant pattern, checked against the parameter's written type.
    checkConstantNamedParameter : (AstNode ResolvedAstPhase (FunctionParameterNode ResolvedAstPhase), LeafType) -> StateT TypeCheckerState (Either CheckFailure) ()
    checkConstantNamedParameter (MkAstNode _ _ parameterNode, parameterType) =
      case parameterNode of
        NormalParameter _ _ (MkAstNode parameterNameInfo _ parameterName) _ => do
          checkerState <- get
          case map (.symbolKind) (lookup parameterName.nameNodeSymbolId checkerState.typeTables.symbols) of
            Just SymbolConstant => checkConstantPattern parameterNameInfo.span parameterName.nameNodeSymbolId (leafTypeToTcType parameterType)
            Just _ => pure ()
            Nothing => unreachable __FILE__ {function = "checkFunctionBody"} {reason = "a parameter name's symbol is not in the symbol table"}
        ReceiverParameter _ _ => notImplemented __FILE__ {function = "checkFunctionBody"} {feature = "receiver parameters"}

||| Checks a const item's initializer against its declared type from an empty inference
||| state, outside any function, then runs writeback. It records no value yet.
checkConstInitializer : ConstDeclarationNode ResolvedAstPhase ->  StateT TypeCheckerState (Either CheckFailure) ()
checkConstInitializer (MkConstDeclarationNode constDocs constVisibility constName constType constValue) = do
  let constSymbolId = constName.nodeValue.nameNodeSymbolId
  checkerState <- get
  case map (.symbolType) (lookup constSymbolId checkerState.typeTables.symbols) of
    Just (ResolvedType constLeafType) => do
      modify $ \currentState => { enclosingFunctionReturnType := Nothing, inferenceState := emptyInferenceState } currentState
      checkExpression (leafTypeToTcType constLeafType) constValue
      writeBackInferenceResults
    Just TypeNotYetResolved => blocked constSymbolId
    _ => unreachable __FILE__ {function = "checkConstInitializer"} {reason = "pass A records a type for every constant"}

export
checkBody : ResolvedItem -> StateT TypeCheckerState (Either CheckFailure) ()
checkBody (MkAstNode itemInfo metadata item) = do
  case item of
      ItemModule declaration => notImplemented __FILE__ {function = "checkBody"} {feature = "ItemModule"}
      ItemUse declaration => notImplemented __FILE__ {function = "checkBody"} {feature = "ItemUse"}
      ItemConst declaration => checkConstInitializer declaration
      ItemEnum declaration => notImplemented __FILE__ {function = "checkBody"} {feature = "ItemEnum"}
      ItemQEnum declaration => notImplemented __FILE__ {function = "checkBody"} {feature = "ItemQEnum"}
      ItemStruct declaration => notImplemented __FILE__ {function = "checkBody"} {feature = "ItemStruct"}
      ItemImpl declaration => notImplemented __FILE__ {function = "checkBody"} {feature = "ItemImpl"}
      ItemFunction declaration => checkFunctionBody declaration

