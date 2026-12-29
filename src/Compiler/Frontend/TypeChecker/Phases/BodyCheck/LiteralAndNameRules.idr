module Compiler.Frontend.TypeChecker.Phases.BodyCheck.LiteralAndNameRules

import Compiler.Helper
import Data.SortedMap

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.Prelude
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.Literal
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
  resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
  pure $ case resolvedExpectedType of
    TcPrimitiveType primitiveName => Just primitiveName
    _ => Nothing

||| The primitive that is expected of a literal, if any. That a condition is expected gives a
||| literal no type.
export
expectedPrimitiveOfLiteral : (expected : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TypPrimName)
expectedPrimitiveOfLiteral expected =
  case expected of
    TypeExpected expectedType => resolvedExpectedPrimitive expectedType
    NoTypeExpected => pure Nothing
    ConditionExpected => pure Nothing

||| Types an integer literal: its suffix type, else the type that checking mode expects when
||| that is an integer type or `bit`, else a fresh {integer} variable. Its range is checked at
||| writeback, even when its type is already known, so that a type mismatch is reported
||| first, as in Rust. A literal under a minus is one signed number, so `-128i8` is in range;
||| `literalInfo` is then the negation's, and the caller applies the negation's own rule.
export
typeIntegerLiteral : (isNegated : Bool) -> AstInfo -> (rawLiteralText : String) -> (expectedPrimitive : Maybe TypPrimName) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeIntegerLiteral isNegated literalInfo rawLiteralText expectedPrimitive = do
  literalType <-
    case (integerLiteralSuffixType rawLiteralText, expectedPrimitive) of
      (Just suffixType, _) => pure (TcPrimitiveType suffixType)
      (Nothing, Just primitiveName) =>
        if typeIsInVariableDomain (TcPrimitiveType primitiveName) IntegerLiteralDomain
          then pure (TcPrimitiveType primitiveName)
          else freshTypeVariable literalInfo.span IntegerLiteralDomain
      (Nothing, Nothing) => freshTypeVariable literalInfo.span IntegerLiteralDomain
  case integerLiteralValue rawLiteralText of
    Nothing => unreachable __FILE__ {function = "typeIntegerLiteral"} {reason = "the lexer accepted a malformed integer literal: " ++ rawLiteralText}
    Just literalMagnitude => do
      let literalValue = if isNegated then negate (cast literalMagnitude) else cast literalMagnitude
      recordLiteralRangeCheck (IntegerLiteralRangeCheck literalInfo.span literalValue literalType)
  pure literalType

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
          else freshTypeVariable literalSpan FloatLiteralDomain
      (Nothing, Nothing) => freshTypeVariable literalSpan FloatLiteralDomain
  recordLiteralRangeCheck (FloatLiteralRangeCheck literalSpan rawLiteralText literalType)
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
