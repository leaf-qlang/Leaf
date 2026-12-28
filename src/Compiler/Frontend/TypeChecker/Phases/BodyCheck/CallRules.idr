module Compiler.Frontend.TypeChecker.Phases.BodyCheck.CallRules

import Compiler.Helper
import Data.SortedMap

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Pass B: calls of user functions and function-typed values
--------------------------------------------------------------------------------

||| The parameter and result types of a callee whose type is a function type. As in Rust,
||| a callee whose type is a reference to a function type, through any number of
||| references, calls the function it refers to: `let r = &g; r(1)`. The callee's type must
||| be known at the call, so one typed by an open general variable, or by references to one,
||| is CannotInferType at that variable's report span. Any other callee type is NotCallable
||| at the call.
export
calledFunctionParameterAndResultTypes : (callSpan : SourceSpan) -> (calleeType : TcType) -> StateT TypeCheckerState (Either CheckFailure) (List TcType, TcType)
calledFunctionParameterAndResultTypes callSpan calleeType = do
  resolvedCalleeType <- resolveTcTypeThroughFixedVariables calleeType
  case typeBehindAllReferences resolvedCalleeType of
    TcFunctionType _ _ parameterTypes resultType => pure (parameterTypes, resultType)
    TcGateType _ _ _ => unreachable __FILE__ {function = "calledFunctionParameterAndResultTypes"} {reason = "the traversal checks a call of a gate by the rules of gates"}
    TcVariable AnyTypeDomain variableId => reportCouldNotInferOperandType variableId
    _ => do
      shownCalleeType <- typeToShowInError resolvedCalleeType
      liftTypeError (NotCallable shownCalleeType callSpan)

||| A call supplies exactly one argument per parameter.
export
checkArgumentCount : (callSpan : SourceSpan) -> (parameterCount : Nat) -> (argumentCount : Nat) -> StateT TypeCheckerState (Either CheckFailure) ()
checkArgumentCount callSpan parameterCount argumentCount =
  when (parameterCount /= argumentCount) $
    liftTypeError (WrongArgumentCount parameterCount argumentCount callSpan)

||| How an argument is passed, as its parameter's type selects. A `&mut T` parameter and a
||| qbit reference, a `&T` whose referent holds a qubit, directly or behind other
||| references (`&qbit`, `&[qbit]`, `&[&qbit]`), thread the referenced place through the
||| call. An owned value, and a shared reference to classical data, which is read only,
||| are passed by value.
export
argumentPassingForParameterType : (resolvedParameterType : TcType) -> ArgumentPassing
argumentPassingForParameterType resolvedParameterType =
  case resolvedParameterType of
    TcReferenceType MutableBorrow _ => Threaded
    TcReferenceType SharedBorrow referencedType => if resolvedTypeHoldsQbitEvenBehindReferences referencedType then Threaded else ByValue
    _ => ByValue

||| The resolution of a call of a user function, a gate or a function-typed value. A callee
||| that names a declared function or a gate is a FunctionCall of it; any other callee is a
||| function-typed value or a gate held by a value, or a reference to one, called through
||| ValueCall. A callee that is a reference has a reference type recorded, and lowering
||| reaches the function through it. Each argument is passed as its parameter's type selects.
export
callResolutionOfUserFunctionOrValueCall : (callee : ResolvedExpr) -> (resolvedParameterTypes : List TcType) -> StateT TypeCheckerState (Either CheckFailure) CallResolution
callResolutionOfUserFunctionOrValueCall callee resolvedParameterTypes = do
  let argumentPassing = map argumentPassingForParameterType resolvedParameterTypes
  case callee of
    MkAstNode _ _ (ExprPlace (PlaceName (MkAstNode _ _ calleeName))) => do
      checkerState <- get
      case map (.symbolKind) (lookup calleeName.nameNodeSymbolId checkerState.typeTables.symbols) of
        Just SymbolFunction => pure (MkCallResolution (FunctionCall calleeName.nameNodeSymbolId) argumentPassing)
        Just _ => pure (MkCallResolution ValueCall argumentPassing)
        Nothing => unreachable __FILE__ {function = "callResolutionOfUserFunctionOrValueCall"} {reason = "the callee name's symbol is not in the symbol table"}
    _ => pure (MkCallResolution ValueCall argumentPassing)
