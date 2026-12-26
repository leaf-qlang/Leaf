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

-- The rule of a cast on its final types; checkCast's comment describes it.
castIsPermitted : (sourceType : LeafType) -> (targetType : LeafType) -> Bool
castIsPermitted sourceType targetType =
  case (sourceType, targetType) of
    (LeafPrimitiveType sourcePrimitive, LeafPrimitiveType targetPrimitive) =>
      let sourceIsInteger = isJust (integerBitWidth sourcePrimitive)
          sourceIsFloat = sourcePrimitive `elem` [TypPrimF32, TypPrimF64]
          targetIsInteger = isJust (integerBitWidth targetPrimitive)
          targetIsFloat = targetPrimitive `elem` [TypPrimF32, TypPrimF64]
          targetIsAngle = targetPrimitive `elem` [TypPrimAngle32, TypPrimAngle64]
      in (sourcePrimitive == targetPrimitive)
           || ((sourceIsInteger || sourceIsFloat) && (targetIsInteger || targetIsFloat || targetIsAngle))
           || ((sourcePrimitive `elem` [TypPrimBool, TypPrimBit]) && targetIsInteger)
    (LeafQuantumQualifiedType sourceQualifier (LeafPrimitiveType TypPrimQbit), LeafQuantumQualifiedType targetQualifier (LeafPrimitiveType TypPrimQbit)) =>
      sourceQualifier == targetQualifier
    (LeafNeverType, LeafPrimitiveType _) => True
    (LeafNeverType, LeafQuantumQualifiedType _ (LeafPrimitiveType TypPrimQbit)) => True
    _ => False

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

||| `e as T` has the type `T` whatever the type of `e` is, and decides no type but that of an
||| unsuffixed literal, so, as in Rust, the conversion is checked at writeback, once the type
||| of `e` is final. A cast converts between integers and floats, from either to an angle,
||| from `bool` and `bit` to an integer, and from a primitive type to itself; any other is
||| InvalidCast. An owned qubit casts only to a qubit of its own quantum usage. A source of
||| type `!` never produces a value, so, as in Rust, it casts to every primitive type, as in
||| `(return 1) as i32`, and to an owned qubit.
export
checkCast : (castSpan : SourceSpan) -> (sourceType : TcType) -> (targetType : LeafType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkCast castSpan sourceType targetLeafType = do
  sourceLeafType <- tcTypeToLeafType sourceType
  unless (castIsPermitted sourceLeafType targetLeafType) $
    liftTypeError (InvalidCast sourceLeafType targetLeafType castSpan)
