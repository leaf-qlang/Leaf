module Compiler.Frontend.TypeChecker.Phases.TurnsDenominatorsCheck

import Compiler.Helper

import Control.Monad.State
import Compiler.Frontend.TypeChecker.ConstEval
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Syntax.AST

%default total

--------------------------------------------------------------------------------
-- The range of the constant denominators of `turns`
--------------------------------------------------------------------------------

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
