module Compiler.Frontend.TypeChecker.Phases.BodyCheck.CastRules

import Data.Maybe

import Control.Monad.State
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.TypeError

%default total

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
  shownSourceType <- liftInferenceOperationIntoTypeChecker (leafTypeToShowInError sourceType)
  case shownSourceType of
    Just sourceLeafType => liftTypeError (InvalidCast sourceLeafType targetLeafType castSpan)
    Nothing => liftTypeError (CannotInferType castSpan)

-- Whether an expression is an unsuffixed integer literal, `-` or `!` applied to one, or a
-- block whose tail is one.
hasTypeOfUnsuffixedIntegerLiteral : ResolvedExpr -> Bool
hasTypeOfUnsuffixedIntegerLiteral (MkAstNode _ _ expressionNode) =
  case expressionNode of
    ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)) => isNothing (integerLiteralSuffixType rawLiteralText)
    ExprUnary (MkAstNode _ _ UnaryNegate) operand => hasTypeOfUnsuffixedIntegerLiteral operand
    ExprUnary (MkAstNode _ _ UnaryLogicalNot) operand => hasTypeOfUnsuffixedIntegerLiteral operand
    ExprBlock (MkAstNode _ _ (MkBlockNode _ _ (Just tailExpression))) => hasTypeOfUnsuffixedIntegerLiteral tailExpression
    _ => False

||| As in Rust, an unsuffixed integer literal takes the integer type it is cast to, also
||| under `-` or `!` and as the tail of a block. So `3000000000 as u64` is valid, while
||| writeback reports `300 as u8` as IntegerLiteralOutOfRange and `-1 as usize` as
||| InvalidUnaryOperand. A literal with a suffix, or inside any other expression, keeps its
||| own type: `-1i32 as usize` and `(-1 + 0) as usize` convert an `i32`, which wraps.
export
giveUnsuffixedIntegerLiteralItsCastTargetType : (castOperand : ResolvedExpr) -> (sourceType : TcType) -> (targetType : LeafType) -> StateT TypeCheckerState (Either CheckFailure) ()
giveUnsuffixedIntegerLiteralItsCastTargetType castOperand sourceType targetLeafType =
  case targetLeafType of
    LeafPrimitiveType targetPrimitive =>
      when (isJust (integerBitWidth targetPrimitive) && hasTypeOfUnsuffixedIntegerLiteral castOperand) $
        unify castOperand.astInfo.span (leafTypeToTcType targetLeafType) sourceType
    _ => pure ()

-- Whether an expression is an unsuffixed float literal, `-` applied to one, or a block
-- whose tail is one.
hasTypeOfUnsuffixedFloatLiteral : ResolvedExpr -> Bool
hasTypeOfUnsuffixedFloatLiteral (MkAstNode _ _ expressionNode) =
  case expressionNode of
    ExprLiteral (MkAstNode _ _ (LiteralFloatRaw rawLiteralText)) => isNothing (floatLiteralSuffixType rawLiteralText)
    ExprUnary (MkAstNode _ _ UnaryNegate) operand => hasTypeOfUnsuffixedFloatLiteral operand
    ExprBlock (MkAstNode _ _ (MkBlockNode _ _ (Just tailExpression))) => hasTypeOfUnsuffixedFloatLiteral tailExpression
    _ => False

||| As in Rust, an unsuffixed float literal takes the `f32` or `f64` it is cast to, also
||| under `-` and as the tail of a block. So `0.1 as f32` is rounded once, and writeback
||| reports `1e39 as f32` as FloatLiteralOutOfRange. A literal with a suffix, inside any
||| other expression, or cast to an integer or an angle keeps its own type:
||| `1e39f64 as f32` and `(1e39 + 0.0) as f32` convert an `f64`, which gives an infinity.
export
giveUnsuffixedFloatLiteralItsCastTargetType : (castOperand : ResolvedExpr) -> (sourceType : TcType) -> (targetType : LeafType) -> StateT TypeCheckerState (Either CheckFailure) ()
giveUnsuffixedFloatLiteralItsCastTargetType castOperand sourceType targetLeafType =
  case targetLeafType of
    LeafPrimitiveType targetPrimitive =>
      when ((targetPrimitive `elem` [TypPrimF32, TypPrimF64]) && hasTypeOfUnsuffixedFloatLiteral castOperand) $
        unify castOperand.astInfo.span (leafTypeToTcType targetLeafType) sourceType
    _ => pure ()

||| `e as T` has the type `T` when castIsPermitted allows the conversion, and is
||| InvalidCast otherwise; no cast is implicit. An owned qubit casts only to a qubit of
||| its own quantum usage. A source typed by an open literal variable is rejected when no
||| type of its domain may be cast to `T`. A cast to an integer is accepted for every type
||| of the {integer} domain. Every other accepted cast from an open literal variable is a
||| deferred type rule check, since the variable may still become a type that does not
||| cast to `T`: an {integer} source may become `bit`, and a {float} source an angle. As
||| in Rust, a source of type `!` never produces a value, so it casts to every primitive
||| type, as in `(return 1) as i32`, and to an owned qubit. A source typed by an open general
||| variable, or by a reference to one, is a deferred check too: later code may still decide
||| its type, and the cast itself does not.
export
typeCast : (castSpan : SourceSpan) -> (sourceType : TcType) -> (targetType : LeafType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeCast castSpan sourceType targetLeafType = do
  resolvedSourceType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables sourceType)
  case (resolvedSourceType, targetLeafType) of
    (TcVariable AnyTypeDomain _, _) => do
      recordDeferredTypeRuleCheck (DeferredCastCheck castSpan sourceType targetLeafType)
      pure (leafTypeToTcType targetLeafType)
    (TcReferenceType _ (TcVariable AnyTypeDomain _), _) => do
      recordDeferredTypeRuleCheck (DeferredCastCheck castSpan sourceType targetLeafType)
      pure (leafTypeToTcType targetLeafType)
    (TcPrimitiveType sourcePrimitive, LeafPrimitiveType targetPrimitive) =>
      if castIsPermitted sourcePrimitive targetPrimitive
        then pure (leafTypeToTcType targetLeafType)
        else reportInvalidCast castSpan sourceType targetLeafType
    (TcQuantumQualifiedType sourceQuantumUsage (TcPrimitiveType TypPrimQbit), LeafQuantumQualifiedType targetQualifier (LeafPrimitiveType TypPrimQbit)) => do
      quantumUsagesMatch <- unifyQuantumUsagesAndReturnWhetherTheyMatch (KnownQuantumUsage targetQualifier) sourceQuantumUsage
      if quantumUsagesMatch
        then pure (leafTypeToTcType targetLeafType)
        else reportInvalidCast castSpan sourceType targetLeafType
    (TcVariable IntegerLiteralDomain _, LeafPrimitiveType targetPrimitive) =>
      if isJust (integerBitWidth targetPrimitive)
        then pure (leafTypeToTcType targetLeafType)
        else if castIsPermitted TypPrimI32 targetPrimitive || targetPrimitive == TypPrimBit
          then do
            recordDeferredTypeRuleCheck (DeferredCastCheck castSpan sourceType targetLeafType)
            pure (leafTypeToTcType targetLeafType)
          else reportInvalidCast castSpan sourceType targetLeafType
    (TcVariable FloatLiteralDomain _, LeafPrimitiveType targetPrimitive) =>
      if castIsPermitted TypPrimF64 targetPrimitive
        then do
          recordDeferredTypeRuleCheck (DeferredCastCheck castSpan sourceType targetLeafType)
          pure (leafTypeToTcType targetLeafType)
        else reportInvalidCast castSpan sourceType targetLeafType
    (TcNeverType, LeafPrimitiveType _) => pure (leafTypeToTcType targetLeafType)
    (TcNeverType, LeafQuantumQualifiedType _ (LeafPrimitiveType TypPrimQbit)) => pure (leafTypeToTcType targetLeafType)
    _ => reportInvalidCast castSpan sourceType targetLeafType
