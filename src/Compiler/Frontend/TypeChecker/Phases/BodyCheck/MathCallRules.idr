module Compiler.Frontend.TypeChecker.Phases.BodyCheck.MathCallRules

import Compiler.Helper
import Data.SortedMap

import Control.Monad.State
import Compiler.Frontend.TypeChecker.ConstEval
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Prelude
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Token
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification

%default total

--------------------------------------------------------------------------------
-- Pass B: calls of math functions and `turns`
--------------------------------------------------------------------------------

||| The rule of an argument of a math function, whose type selects the overload: the
||| parameters and the result of the call have that type too. As in Rust, where such a function
||| is generic over the types that implement a trait, later code may still decide the type, so
||| an unsuffixed literal and a value whose type is open are confirmed once their type is
||| final: after `let x = 1; let y = abs(x);`, `let z: u8 = x;` selects an overload that `abs`
||| does not have. A type without an overload, a reference to one that has an overload
||| included, is InvalidMathArgument, with the function's name, at the argument. When only
||| values of type `!` were given and nothing else decides the type, as in `let x =
||| abs(return);`, no overload is selected: CannotInferType at the argument.
export
typeMathArgument : (argumentSpan : SourceSpan) ->
                   (functionName : String) ->
                   (overloadTypes : List TypPrimName) ->
                   (argumentType : TcType) ->
                   StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeMathArgument argumentSpan functionName overloadTypes argumentType = do
  resolvedArgumentType <- resolveTcTypeThroughFixedVariables argumentType
  case resolvedArgumentType of
    TcPrimitiveType argumentPrimitive =>
      if argumentPrimitive `elem` overloadTypes
        then pure (GivesType resolvedArgumentType)
        else reportInvalidArgument resolvedArgumentType
    TcVariable variableDomain _ =>
      if any (\overloadType => typeIsInVariableDomain (TcPrimitiveType overloadType) variableDomain) overloadTypes
        then pure (GivesTypeToConfirm resolvedArgumentType)
        else reportInvalidArgument resolvedArgumentType
    TcNeverType => liftTypeError (CannotInferType argumentSpan)
    _ => reportInvalidArgument resolvedArgumentType
  where
    reportInvalidArgument : (resolvedArgumentType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
    reportInvalidArgument resolvedArgumentType = do
      shownArgumentType <- typeToShowInError resolvedArgumentType
      liftTypeError (InvalidMathArgument functionName shownArgumentType argumentSpan)

||| The rule of an argument of `turns`, which gives the type of its parameter. The numerator
||| and the denominator may each have any integer type and keep their own. Any other argument
||| must fit `i64`, so an unsuffixed integer literal, and a local whose type is still an open
||| `{integer}`, become an `i64` at the call: `i32`, the usual default, could not hold every
||| valid denominator. An argument whose type is still open may turn out to have any integer
||| type, so the rule waits for it, as typeGateAngle does.
export
typeTurnsArgument : (argumentSpan : SourceSpan) ->
                    (integerTypes : List TypPrimName) ->
                    (argumentType : TcType) ->
                    StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeTurnsArgument argumentSpan integerTypes argumentType = do
  let defaultIntegerType = TcPrimitiveType TypPrimI64
  resolvedArgumentType <- resolveTcTypeThroughFixedVariables argumentType
  case resolvedArgumentType of
    TcVariable GeneralTypeDomain _ => pure WaitsForAType
    TcPrimitiveType argumentPrimitive =>
      if argumentPrimitive `elem` integerTypes
        then pure (GivesType resolvedArgumentType)
        else reportTypeMismatch argumentSpan defaultIntegerType resolvedArgumentType
    TcNeverType => pure (GivesType defaultIntegerType)
    _ => do
      unify argumentSpan defaultIntegerType resolvedArgumentType
      pure (GivesType defaultIntegerType)

||| The type of an expression that is checked against a type, or joined with a first value of
||| that type, given the type it has where none is expected. A direct call of `turns` returns the
||| `angle32` or `angle64` that is expected of it, and an `angle32` where neither is. It was thus
||| inferred as an `angle32`, so where an `angle64` is expected, that is recorded as the type of
||| the call and as the result type of its callee. Any other expression keeps its type: `let a =
||| turns(1, 4); let b: angle64 = a;` is a TypeMismatch.
export
giveTurnsCallItsExpectedAngleType : (expectedType : TcType) ->
                                    (inferredExpression : ResolvedExpr) ->
                                    (inferredType : TcType) ->
                                    StateT TypeCheckerState (Either CheckFailure) TcType
giveTurnsCallItsExpectedAngleType expectedType inferredExpression inferredType =
  case inferredExpression of
    MkAstNode callInfo _ (ExprCall callee@(MkAstNode calleeInfo _ (ExprPlace (PlaceName (MkAstNode _ _ calleeName)))) _) => do
      resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
      checkerState <- get
      case (map (.origin) (lookup calleeName.nameNodeSymbolId checkerState.typeTables.symbols), resolvedExpectedType) of
        (Just (PreludeSymbol PreludeTurns), TcPrimitiveType TypPrimAngle64) => do
          calleeType <- recordedResolvedExpressionType callee
          case calleeType of
            TcFunctionType calleeEffect calleeSupportKinds parameterTypes _ => do
              recordExpressionType calleeInfo.nodeId (TcFunctionType calleeEffect calleeSupportKinds parameterTypes resolvedExpectedType)
              recordExpressionType callInfo.nodeId resolvedExpectedType
              pure resolvedExpectedType
            _ => unreachable __FILE__ {function = "giveTurnsCallItsExpectedAngleType"} {reason = "the callee of a turns call has a function type"}
        _ => pure inferredType
    _ => pure inferredType

||| Checks the range of each recorded denominator of a `turns` call that has a constant
||| value, on a path that runs or not. It runs after the bodies are checked, once every
||| constant has its value and every `const fn` can be called, so an evaluation never waits
||| for an item: the denominator `g(0)` inside the body of `g` itself is no cycle. A
||| denominator that is not constant, such as a parameter or `return`, is only type checked,
||| and so is one whose evaluation fails or takes too many steps: pass K reports a division
||| by zero or an overflow written in it.
export
checkConstantTurnsDenominators : StateT TypeCheckerState (Either CheckFailure) ()
checkConstantTurnsDenominators = do
  checkerState <- get
  -- The list was built by prepending, so reversing it checks the calls in the order pass B checked them.
  traverse_ (checkDenominatorIfConstant checkerState) (reverse checkerState.turnsDenominators)
  where
    checkDenominatorIfConstant : TypeCheckerState -> (denominator : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) ()
    checkDenominatorIfConstant checkerState denominator =
      case evaluateConstantExpression checkerState denominator of
        Right (ConstInteger denominatorValue) =>
          case checkTurnsDenominatorRange denominatorValue denominator.astInfo.span of
            Left typeError => liftTypeError typeError
            Right () => pure ()
        Right _ => unreachable __FILE__ {function = "checkConstantTurnsDenominators"} {reason = "the denominator of turns has an integer type"}
        Left (Failed _) => pure ()
        Left (Blocked _) => unreachable __FILE__ {function = "checkConstantTurnsDenominators"} {reason = "every constant has its value and every const fn is checked once the bodies are"}
