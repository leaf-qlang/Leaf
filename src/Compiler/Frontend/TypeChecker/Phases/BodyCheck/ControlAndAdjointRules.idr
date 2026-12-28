module Compiler.Frontend.TypeChecker.Phases.BodyCheck.ControlAndAdjointRules

import Data.List
import Data.List1

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.BuiltinCallRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.GateCallRules

%default total

--------------------------------------------------------------------------------
-- Pass B: callable `ctrl`
--------------------------------------------------------------------------------
-- `ctrl(c0, c1).apply(f)` takes the arguments of `f`. Owned controls are given back before
-- the results of `f`, and borrowed controls stay in their places.
--------------------------------------------------------------------------------

||| The form that a user function or a function-typed value gives its controls, before any of
||| them is typed. Controls and targets use one form, and the function's parameter types fix
||| that of its targets, so each control is checked against it. A function that takes some
||| qbits owned and others borrowed fits neither form. The controls themselves select the form
||| for a function that takes no qbit.
export
formOfControlsForFunctionParameters : (controlledFunctionSpan : SourceSpan) -> (resolvedParameterTypes : List TcType) -> StateT TypeCheckerState (Either CheckFailure) TypedQbitArguments
formOfControlsForFunctionParameters controlledFunctionSpan resolvedParameterTypes =
  case (any resolvedTypeHoldsOwnedQbit resolvedParameterTypes, any resolvedTypeHoldsBorrowedQbit resolvedParameterTypes) of
    (True, True) => liftTypeError (UnsupportedFeature "controlled callable with owned and borrowed qbits" controlledFunctionSpan)
    (True, False) => pure (FormSelected ByValue [])
    (False, True) => pure (FormSelected Threaded [])
    (False, False) => pure (NoFormSelected [])
  where
    resolvedTypeHoldsBorrowedQbit : (resolvedType : TcType) -> Bool
    resolvedTypeHoldsBorrowedQbit resolvedType =
      case resolvedType of
        TcReferenceType _ referencedType => resolvedTypeHoldsQbitEvenBehindReferences referencedType
        _ => any (\heldType => resolvedTypeHoldsBorrowedQbit (assert_smaller resolvedType heldType)) (partsHeldByValue resolvedType)

||| The result type of a call of a controlled user function or function-typed value. Owned
||| controls come first, in order, followed by the function's results: each component of a
||| tuple, nothing for `()`, and any other value itself. A single value is given back as it
||| is, not as a tuple. Borrowed controls add nothing.
export
resultTypeOfControlledFunction : (controlPassing : ArgumentPassing) -> (controlTypes : List TcType) -> (resolvedFunctionResultType : TcType) -> TcType
resultTypeOfControlledFunction Threaded _ resolvedFunctionResultType = resolvedFunctionResultType
resultTypeOfControlledFunction ByValue controlTypes resolvedFunctionResultType =
  case resolvedFunctionResultType of
    TcUnitType => typeOfReturnedValues controlTypes
    TcTupleType componentTypes => typeOfReturnedValues (controlTypes ++ forget componentTypes)
    _ => typeOfReturnedValues (controlTypes ++ [resolvedFunctionResultType])
