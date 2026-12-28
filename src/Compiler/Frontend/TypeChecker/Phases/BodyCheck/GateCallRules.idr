module Compiler.Frontend.TypeChecker.Phases.BodyCheck.GateCallRules

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.BuiltinCallRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification

%default total

--------------------------------------------------------------------------------
-- Pass B: calls of gates
--------------------------------------------------------------------------------

||| The rule of an angle argument of a gate, which gives the type of its parameter. An
||| `angle32`, an `angle64` and a `param` keep their own type. Any other argument must fit
||| `angle64`, so a float literal, and a local whose type is still an open `{float}`, become
||| an `angle64` at the call. An `f32` or `f64` value is never converted implicitly: it is a
||| TypeMismatch, and the user writes `x as angle64`. An argument whose type is still open
||| may turn out to be any of these, as `v[i]` does when `v = [a; 0];` follows `let mut v =
||| []; RX(v[i], q);`, so the rule waits for its type.
export
typeGateAngle : (argumentSpan : SourceSpan) -> (argumentType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeGateAngle argumentSpan argumentType = do
  let defaultAngleType = TcPrimitiveType TypPrimAngle64
  resolvedArgumentType <- resolveTcTypeThroughFixedVariables argumentType
  case resolvedArgumentType of
    TcVariable AnyTypeDomain _ => pure WaitsForAType
    TcPrimitiveType TypPrimAngle32 => pure (GivesType resolvedArgumentType)
    TcPrimitiveType TypPrimAngle64 => pure (GivesType resolvedArgumentType)
    TcPrimitiveType TypPrimParam => pure (GivesType resolvedArgumentType)
    TcNeverType => pure (GivesType defaultAngleType)
    _ => do
      unify argumentSpan defaultAngleType resolvedArgumentType
      pure (GivesType defaultAngleType)

||| The type of a gate's qbit parameter in a call that takes its qbits owned (`ByValue`) or
||| borrowed (`Threaded`).
export
gateQbitParameterType : (qbitPassing : ArgumentPassing) -> StateT TypeCheckerState (Either CheckFailure) TcType
gateQbitParameterType ByValue = ownedQbitOfUnknownUsage
gateQbitParameterType Threaded = pure (TcReferenceType SharedBorrow (TcPrimitiveType TypPrimQbit))

||| Checks a qbit argument of a gate that was typed before the form of the call was known,
||| and gives its parameter's type.
export
checkTypedGateQbitArgument : (qbitPassing : ArgumentPassing) -> (typedArgument : (ResolvedExpr, TcType)) -> StateT TypeCheckerState (Either CheckFailure) TcType
checkTypedGateQbitArgument qbitPassing (argument, argumentType) = do
  parameterType <- gateQbitParameterType qbitPassing
  checkTypedQbitArgument parameterType argument argumentType
  pure parameterType

||| The type recorded for the callee of a gate call: the function type of this one call, such
||| as `unitary fn(&qbit) -> ()` for the `H` of `H(&q)`. A callee that is a reference to a
||| gate keeps its references around that type.
export
calleeTypeOfGateCall : (resolvedCalleeType : TcType) ->
                       (gateEffect : FunctionEffect) ->
                       (angleParameterTypes : List TcType) ->
                       (qbitParameterTypes : List TcType) ->
                       TcType
calleeTypeOfGateCall resolvedCalleeType gateEffect angleParameterTypes qbitParameterTypes =
  case resolvedCalleeType of
    TcReferenceType borrowKind referencedType =>
      TcReferenceType borrowKind (calleeTypeOfGateCall referencedType gateEffect angleParameterTypes qbitParameterTypes)
    _ => TcFunctionType gateEffect [] (angleParameterTypes ++ qbitParameterTypes) (gateResultType qbitParameterTypes)
