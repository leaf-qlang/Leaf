module Compiler.Frontend.TypeChecker.Phases.BodyCheck.LiteralAndNameRules

import Compiler.Helper
import Data.SortedMap

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.Prelude
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Pass B: literals and names
--------------------------------------------------------------------------------

||| The primitive an expected type resolves to, which checking mode passes to a literal.
export
resolvedExpectedPrimitive : (expected : TcType) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TypPrimName)
resolvedExpectedPrimitive expectedType = do
  resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables expectedType)
  pure $ case resolvedExpectedType of
    TcPrimitiveType primitiveName => Just primitiveName
    _ => Nothing

export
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

||| Types a float literal: its suffix type, else the type that checking mode expects when
||| that is `f32`, `f64` or an angle, else a fresh {float} variable. Its range is checked at
||| writeback, even when its type is already known, so that a type mismatch is reported
||| first, as in Rust.
export
typeFloatLiteral : (literalSpan : SourceSpan) -> (rawLiteralText : String) -> (expectedPrimitive : Maybe TypPrimName) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeFloatLiteral literalSpan rawLiteralText expectedPrimitive = do
  literalType <-
    case (floatLiteralSuffixType rawLiteralText, expectedPrimitive) of
      (Just suffixType, _) => pure (TcPrimitiveType suffixType)
      (Nothing, Just primitiveName) =>
        if typeIsInVariableDomain (TcPrimitiveType primitiveName) FloatLiteralDomain
          then pure (TcPrimitiveType primitiveName)
          else liftInferenceOperationIntoTypeChecker (freshTypeVariable literalSpan FloatLiteralDomain)
      (Nothing, Nothing) => liftInferenceOperationIntoTypeChecker (freshTypeVariable literalSpan FloatLiteralDomain)
  recordDeferredTypeRuleCheck (DeferredFloatLiteralRangeCheck literalSpan rawLiteralText literalType)
  pure literalType

||| A local of this body has the type its binding recorded; any other symbol has the
||| type in the symbol table, which pass A records for a declared item or a parameter, and
||| which a prelude function has from the start. The prelude `phase` and `Param` have no
||| value type: `phase` is not supported, and `Param` is valid only as a direct callee.
export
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
                PreludeSymbol PreludePhase => liftTypeError (UnsupportedFeature "phase" nameSpan)
                PreludeSymbol PreludeParam => liftTypeError (InvalidBuiltinContext "Param" nameSpan)
                PreludeSymbol _ => unreachable __FILE__ {function = "inferNameType"} {reason = "every prelude function other than phase and Param has a value type, but " ++ symbolInfo.declaredName ++ " has none"}
                _ => notImplemented __FILE__ {function = "inferNameType"} {feature = "modules used as values"}
