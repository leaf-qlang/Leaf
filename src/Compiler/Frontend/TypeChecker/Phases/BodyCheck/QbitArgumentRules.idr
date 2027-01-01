module Compiler.Frontend.TypeChecker.Phases.BodyCheck.QbitArgumentRules

import Compiler.Helper
import Data.List1
import Data.SortedMap
import Data.SortedSet

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ReferenceRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Assignability

%default total

--------------------------------------------------------------------------------
-- Pass B: qbit arguments
--------------------------------------------------------------------------------
-- The rules that calls of builtins, gates and controlled callables share. Such a call takes
-- its qbits, the controls included, either all owned or all borrowed.
--------------------------------------------------------------------------------

||| Whether the arguments typed so far, the controls included, make a call take its qbits
||| owned (`ByValue`) or borrowed (`Threaded`), when the callee allows both. The types of the
||| arguments decide, never the way they are written: `measr(q)` with `q: &qbit` borrows. The
||| first argument whose type is known selects: a reference the borrowed form, and any other
||| type the owned one. An argument of type `!` fits either form, so it is passed over.
||| Nothing means that no argument has selected a form yet.
qbitPassingSelectedByArgumentsSoFar : (qbitArgumentTypes : List TcType) -> StateT TypeCheckerState (Either CheckFailure) (Maybe ArgumentPassing)
qbitPassingSelectedByArgumentsSoFar qbitArgumentTypes = do
  resolvedArgumentTypes <- traverse resolveTcTypeThroughFixedVariables qbitArgumentTypes
  pure (choiceMap passingSelectedByKnownType resolvedArgumentTypes)
  where
    passingSelectedByKnownType : (resolvedArgumentType : TcType) -> Maybe ArgumentPassing
    passingSelectedByKnownType resolvedArgumentType =
      case resolvedArgumentType of
        TcNeverType => Nothing
        TcVariable GeneralTypeDomain _ => Nothing
        TcReferenceType _ _ => Just Threaded
        _ => Just ByValue

||| Whether a call takes its qbits owned or borrowed, once all its arguments are typed, as
||| qbitPassingSelectedByArgumentsSoFar says. When no argument selects a form, the call is
||| CannotInferType at the variable of the first argument whose type is still open, and owned
||| when every argument has type `!`.
export
qbitPassingSelectedByArguments : (qbitArgumentTypes : List TcType) -> StateT TypeCheckerState (Either CheckFailure) ArgumentPassing
qbitPassingSelectedByArguments qbitArgumentTypes = do
  maybeSelectedPassing <- qbitPassingSelectedByArgumentsSoFar qbitArgumentTypes
  resolvedArgumentTypes <- traverse resolveTcTypeThroughFixedVariables qbitArgumentTypes
  case (maybeSelectedPassing, mapMaybe openGeneralVariableOf resolvedArgumentTypes) of
    (Just selectedPassing, _) => pure selectedPassing
    (Nothing, firstOpenVariableId :: _) => reportCouldNotInferOperandType firstOpenVariableId
    (Nothing, []) => pure ByValue
  where
    openGeneralVariableOf : (resolvedArgumentType : TcType) -> Maybe Nat
    openGeneralVariableOf resolvedArgumentType =
      case resolvedArgumentType of
        TcVariable GeneralTypeDomain variableId => Just variableId
        _ => Nothing

||| An owned qbit, which may be linear or affine, so its quantum usage is unknown.
export
ownedQbitOfUnknownUsage : StateT TypeCheckerState (Either CheckFailure) TcType
ownedQbitOfUnknownUsage = do
  unknownQuantumUsage <- freshQuantumUsageVariable
  pure (TcQuantumQualifiedType unknownQuantumUsage (TcPrimitiveType TypPrimQbit))

||| The type of a qbit parameter in a call that takes its qbits owned (`ByValue`) or borrowed
||| (`Threaded`): that of a gate, of a builtin called on several qbits, or of a control.
export
qbitParameterTypeForPassing : (qbitPassing : ArgumentPassing) -> StateT TypeCheckerState (Either CheckFailure) TcType
qbitParameterTypeForPassing ByValue = ownedQbitOfUnknownUsage
qbitParameterTypeForPassing Threaded = pure (TcReferenceType SharedBorrow (TcPrimitiveType TypPrimQbit))

||| The type of the values that a call returns for its arguments, in order: the value's own
||| type for one, and a tuple for several.
export
typeOfReturnedValues : (valueTypes : List TcType) -> TcType
typeOfReturnedValues [] = TcUnitType
typeOfReturnedValues [valueType] = valueType
typeOfReturnedValues (firstValueType :: remainingValueTypes) = TcTupleType (firstValueType ::: remainingValueTypes)

mutual
  ||| The values of the breaks that leave a `loop`, given the loop's body. A break inside the
  ||| value of another one leaves the same loop. A nested `loop`, and the body of a `while` or a
  ||| `for`, keep their own breaks, but a break in the iterable of a `for` leaves the loop around
  ||| it. Post-parse validation rejects a break in the condition of a `while`.
  breakValuesInBlock : Block ResolvedAstPhase -> List ResolvedExpr
  breakValuesInBlock block@(MkAstNode _ _ (MkBlockNode _ blockStatements finalExpression)) =
    concatMap (\statement => breakValuesInStatement (assert_smaller block statement)) blockStatements
      ++ concatMap (\tailExpression => breakValuesInExpression (assert_smaller block tailExpression)) finalExpression

  breakValuesInStatement : Statement ResolvedAstPhase -> List ResolvedExpr
  breakValuesInStatement statement@(MkAstNode _ _ statementNode) =
    case statementNode of
      StatementLet (MkLetBindingNode _ _ _ Nothing) => []
      StatementLet (MkLetBindingNode _ _ _ (Just (MkLetInitializerNode _ initializerValue))) =>
        breakValuesInExpression (assert_smaller statement initializerValue)
      StatementAssignment (MkAssignmentNode (MkAstNode _ _ targetNode) _ assignedValue) =>
        breakValuesInPlace (assert_smaller statement targetNode) ++ breakValuesInExpression (assert_smaller statement assignedValue)
      StatementSemiExpression statementExpression => breakValuesInExpression statementExpression
      StatementExpression statementExpression => breakValuesInExpression statementExpression

  breakValuesInPlace : PlaceNode ResolvedAstPhase -> List ResolvedExpr
  breakValuesInPlace placeNode =
    case placeNode of
      PlaceName _ => []
      PlaceIndex indexedObject index => breakValuesInExpression indexedObject ++ breakValuesInExpression index
      PlaceTupleIndex indexedTuple _ => breakValuesInExpression indexedTuple
      PlaceField fieldObject _ => breakValuesInExpression fieldObject
      PlaceDereference dereferencedReference => breakValuesInExpression dereferencedReference

  breakValuesInBranches : ClassicalIfNode ResolvedAstPhase -> List ResolvedExpr
  breakValuesInBranches (MkClassicalIfNode condition thenBlock elseBranch) =
    breakValuesInExpression condition
      ++ breakValuesInBlock thenBlock
      ++ (case elseBranch of
            ElseBlock elseBlock => breakValuesInBlock elseBlock
            ElseChainedIf (MkAstNode _ _ chainedIfNode) => breakValuesInBranches chainedIfNode)

  -- No break can leave a repeat count or an array length in a cast's type: each is a constant
  -- expression, which pass B checks outside every loop.
  breakValuesInExpression : ResolvedExpr -> List ResolvedExpr
  breakValuesInExpression expression@(MkAstNode _ _ expressionNode) =
    case expressionNode of
      ExprBreak Nothing => []
      ExprBreak (Just breakValue) => breakValue :: breakValuesInExpression breakValue
      ExprLiteral _ => []
      ExprPlace placeNode => breakValuesInPlace placeNode
      ExprPath _ => notImplemented __FILE__ {function = "breakValuesInExpression"} {feature = "expression paths"}
      ExprBuiltin _ => []
      ExprSelf _ => notImplemented __FILE__ {function = "breakValuesInExpression"} {feature = "self"}
      ExprTuple elements => concatMap (\element => breakValuesInExpression (assert_smaller expression element)) elements
      ExprArray elements => concatMap (\element => breakValuesInExpression (assert_smaller expression element)) elements
      ExprRepeatedArray repeatedElement _ => breakValuesInExpression repeatedElement
      ExprStructLiteral _ _ => notImplemented __FILE__ {function = "breakValuesInExpression"} {feature = "struct literals"}
      ExprCall callee callArguments =>
        breakValuesInExpression callee
          ++ concatMap (\argument => breakValuesInExpression (assert_smaller expression argument)) callArguments
      ExprMethodCall _ _ _ => notImplemented __FILE__ {function = "breakValuesInExpression"} {feature = "method calls"}
      ExprUnary _ operand => breakValuesInExpression operand
      ExprBinary _ leftOperand rightOperand => breakValuesInExpression leftOperand ++ breakValuesInExpression rightOperand
      ExprRange rangeStart _ rangeEnd =>
        concatMap (\endpoint => breakValuesInExpression (assert_smaller expression endpoint)) rangeStart
          ++ concatMap (\endpoint => breakValuesInExpression (assert_smaller expression endpoint)) rangeEnd
      ExprCast operand _ => breakValuesInExpression operand
      ExprBlock block => breakValuesInBlock block
      ExprIf ifNode => breakValuesInBranches ifNode
      ExprQIf _ => notImplemented __FILE__ {function = "breakValuesInExpression"} {feature = "qif"}
      ExprSIf _ => notImplemented __FILE__ {function = "breakValuesInExpression"} {feature = "sif"}
      ExprMatch _ => notImplemented __FILE__ {function = "breakValuesInExpression"} {feature = "match"}
      ExprQMatch _ => notImplemented __FILE__ {function = "breakValuesInExpression"} {feature = "qmatch"}
      ExprSMatch _ => notImplemented __FILE__ {function = "breakValuesInExpression"} {feature = "smatch"}
      ExprLoop _ => []
      ExprWhile _ _ => []
      ExprFor _ iterable _ => breakValuesInExpression iterable
      ExprContinue => []
      ExprReturn returnValue => concatMap (\value => breakValuesInExpression (assert_smaller expression value)) returnValue
      ExprCtrl (ControlledCallable controlQbits _ controlledCallable) =>
        concatMap (\controlQbit => breakValuesInExpression (assert_smaller expression controlQbit)) controlQbits
          ++ breakValuesInExpression (assert_smaller expression controlledCallable)
      ExprCtrl (ControlledBlock _ _ _) => notImplemented __FILE__ {function = "breakValuesInExpression"} {feature = "ctrl blocks"}
      ExprAdjoint _ => notImplemented __FILE__ {function = "breakValuesInExpression"} {feature = "adjoint"}

||| Records the node of a place when the place's whole type is still an open general variable
||| once it has been typed. As a qbit argument, such a place is moved and not reborrowed, even
||| when its type later turns out to be a reference: see recordReborrowsOfArgumentValues.
export
recordPlaceWhoseTypeIsStillOpen : (placeId : NodeId) -> (placeType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
recordPlaceWhoseTypeIsStillOpen placeId placeType = do
  resolvedPlaceType <- resolveTcTypeThroughFixedVariables placeType
  case resolvedPlaceType of
    TcVariable GeneralTypeDomain _ =>
      modify $ \currentState => { inferenceState.placesTypedWhileOpen $= insert placeId } currentState
    _ => pure ()

mutual
  ||| Records the reborrow of each qbit reference in a place that may give a borrowed argument
  ||| its value. checkExpression does so while it passes the parameter's type into a block's
  ||| tail, the branches of an `if` and the `break` values of a `loop`. The type that a builtin,
  ||| a gate or a `ctrl` gives a parameter may be known only once the argument is typed, so the
  ||| same values are visited here afterwards: `barrier(if c { q } else { r })` reborrows `q` and
  ||| `r`. A `break` value that was joined with an earlier one may be recorded as reborrowed
  ||| already. As by checkExpression, a place whose type was still open when it was typed is
  ||| moved, although a join, a later argument or the parameter's type has made it a reference
  ||| since.
  recordReborrowsOfArgumentValues : (typedArgument : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) ()
  recordReborrowsOfArgumentValues typedArgument@(MkAstNode argumentInfo _ argumentNode) =
    case argumentNode of
      ExprPlace _ => do
        placeType <- recordedResolvedExpressionType typedArgument
        checkerState <- get
        case (placeType, lookup argumentInfo.nodeId checkerState.typeTables.coercions) of
          (TcReferenceType _ _, Just (Reborrow :: _)) => pure ()
          (TcReferenceType _ _, _) =>
            unless (contains argumentInfo.nodeId checkerState.inferenceState.placesTypedWhileOpen) $
              recordReborrowOfExclusiveReference argumentInfo.nodeId
          _ => pure ()
      ExprBlock block => recordReborrowsOfBlockTail (assert_smaller typedArgument block)
      ExprIf ifNode => recordReborrowsOfBranches (assert_smaller typedArgument ifNode)
      ExprLoop loopBody =>
        traverse_ (\breakValue => recordReborrowsOfArgumentValues (assert_smaller typedArgument breakValue)) (breakValuesInBlock loopBody)
      ExprMatch _ => notImplemented __FILE__ {function = "recordReborrowsOfArgumentValues"} {feature = "match"}
      _ => pure ()

  recordReborrowsOfBlockTail : Block ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
  recordReborrowsOfBlockTail block@(MkAstNode _ _ (MkBlockNode _ _ finalExpression)) =
    case finalExpression of
      Just tailExpression => recordReborrowsOfArgumentValues (assert_smaller block tailExpression)
      Nothing => pure ()

  recordReborrowsOfBranches : ClassicalIfNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
  recordReborrowsOfBranches (MkClassicalIfNode _ thenBlock elseBranch) = do
    recordReborrowsOfBlockTail thenBlock
    case elseBranch of
      ElseBlock elseBlock => recordReborrowsOfBlockTail elseBlock
      ElseChainedIf (MkAstNode _ _ chainedIfNode) => recordReborrowsOfBranches chainedIfNode

||| Checks a qbit argument that is already typed against its parameter's type, which may
||| coerce it. As for an argument of a user function (see coerceExpressionToExpectedType), a
||| qbit reference in a place is reborrowed, not moved, so `measr(rs[0])` with `rs: &[&qbit]`
||| leaves `rs[0]` usable, unless the place's type was still open when it was typed.
export
checkTypedQbitArgument : (parameterType : TcType) -> (argument : ResolvedExpr) -> (argumentType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkTypedQbitArgument parameterType argument argumentType = do
  checkAssignabilityAndRecordCoercions argument.astInfo.span argument.astInfo.nodeId parameterType argumentType
  recordReborrowsOfArgumentValues argument

||| Checks a qbit argument that was typed before the form of the call was known, and gives its
||| parameter's type.
checkTypedQbitArgumentForPassing : (qbitPassing : ArgumentPassing) -> (typedArgument : (ResolvedExpr, TcType)) -> StateT TypeCheckerState (Either CheckFailure) TcType
checkTypedQbitArgumentForPassing qbitPassing (argument, argumentType) = do
  parameterType <- qbitParameterTypeForPassing qbitPassing
  checkTypedQbitArgument parameterType argument argumentType
  pure parameterType

||| The qbit arguments that are typed so far: those of a gate call, the controls of a controlled
||| gate included, those of a builtin called on several qbits, or the controls of a controlled
||| function. The first argument whose type is known selects the owned or the borrowed form,
||| unless the builtin takes only one of them, or the function's parameter types fix it.
public export
data TypedQbitArguments : Type where
  NoFormSelected : (typedArguments : List (ResolvedExpr, TcType)) -> TypedQbitArguments                    -- arguments to check once the form is known
  FormSelected : (qbitPassing : ArgumentPassing) -> (parameterTypes : List TcType) -> TypedQbitArguments   -- types of the parameters, which the arguments fit

||| Finds the form that the qbit arguments typed so far select, as
||| qbitPassingSelectedByArgumentsSoFar says, and checks each of them against it. When none
||| of them selects a form, they are left to be checked later.
export
findFormAndCheckTypedQbitArguments : (typedArguments : List (ResolvedExpr, TcType)) -> StateT TypeCheckerState (Either CheckFailure) TypedQbitArguments
findFormAndCheckTypedQbitArguments typedArguments = do
  maybeSelectedPassing <- qbitPassingSelectedByArgumentsSoFar (map snd typedArguments)
  case maybeSelectedPassing of
    Nothing => pure (NoFormSelected typedArguments)
    Just qbitPassing => do
      parameterTypes <- traverse (checkTypedQbitArgumentForPassing qbitPassing) typedArguments
      pure (FormSelected qbitPassing parameterTypes)

||| Decides the final form of a call and the types of its qbit parameters, once all its qbit
||| arguments are typed. When no argument has selected a form, qbitPassingSelectedByArguments
||| decides it, and the arguments are checked against it.
export
decideFinalFormAndQbitParameterTypes : (qbitArguments : TypedQbitArguments) -> StateT TypeCheckerState (Either CheckFailure) (ArgumentPassing, List TcType)
decideFinalFormAndQbitParameterTypes (FormSelected qbitPassing parameterTypes) = pure (qbitPassing, parameterTypes)
decideFinalFormAndQbitParameterTypes (NoFormSelected typedArguments) = do
  qbitPassing <- qbitPassingSelectedByArguments (map snd typedArguments)
  parameterTypes <- traverse (checkTypedQbitArgumentForPassing qbitPassing) typedArguments
  pure (qbitPassing, parameterTypes)
