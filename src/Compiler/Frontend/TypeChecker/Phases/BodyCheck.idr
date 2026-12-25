module Compiler.Frontend.TypeChecker.Phases.BodyCheck

import Compiler.Helper
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.SortedSet

import Control.Monad.State
import Compiler.Frontend.Resolver.Data
import Compiler.Frontend.TypeChecker.ConstEligibility
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.Phases.ConstEval
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Prelude
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.Attribute
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Contract
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Doc
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Syntax.Pattern
import Compiler.Frontend.Syntax.Type
import Compiler.Frontend.Token
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.LiteralAndNameRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.OperatorRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.CastRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.AggregateRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ReferenceRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.AssignmentRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.JoinRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.CallRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.BuiltinCallRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ControlFlowRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.BindingRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.PendingOperations
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Writeback
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.TypeChecker.WrittenTypes

%default total

isPreludeParamFunction : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) Bool
isPreludeParamFunction (MkAstNode calleeInfo calleeMetadata (ExprName (MkAstNode nameInfo nameMetadata calleeName))) = do
  checkerState <- get
  case lookup calleeName.nameNodeSymbolId checkerState.typeTables.symbols of
    Just symbolInfo =>
      case symbolInfo.origin of
        PreludeSymbol PreludeParam => pure True
        _ => pure False
    Nothing => pure False
isPreludeParamFunction _ = pure False

isPreludeFunction : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) Bool
isPreludeFunction (MkAstNode calleeInfo calleeMetadata (ExprName (MkAstNode nameInfo nameMetadata calleeName))) = do
  checkerState <- get
  case lookup calleeName.nameNodeSymbolId checkerState.typeTables.symbols of
    Just symbolInfo =>
      case symbolInfo.origin of
        PreludeSymbol _ => pure True
        _ => pure False
    Nothing => pure False
isPreludeFunction _ = pure False

--------------------------------------------------------------------------------
-- Pass B: isolated const contexts
--------------------------------------------------------------------------------

||| Checks a constant expression written in the middle of a body, such as the length in
||| `let c: [i32; N];`, apart from that body. The check starts from an empty inference state,
||| outside any loop and function, and ends with its own writeback, which commits its types
||| and defaults its open variables on the spot. This is sound because the resolver rejects a
||| constant expression that names a local declared outside it, so no variable is shared with
||| the body. The body's inference state is then put back.
export
checkInIsolatedConstContext : StateT TypeCheckerState (Either CheckFailure) a -> StateT TypeCheckerState (Either CheckFailure) a
checkInIsolatedConstContext checkConstantExpression = do
  checkerStateOfEnclosingBody <- get
  modify $ \currentState => { inferenceState := emptyInferenceState } currentState
  checkResult <- checkConstantExpression
  writeBackInferenceResults
  modify $ \currentState => { inferenceState := checkerStateOfEnclosingBody.inferenceState } currentState
  pure checkResult

--------------------------------------------------------------------------------
-- Pass B: expressions and statements
--------------------------------------------------------------------------------

mutual
  ||| Infers an expression's type and records it for the expression's node. An expression
  ||| of type `!` never finishes, so the path through it has diverged, as in Rust. A name does
  ||| not have that type after `let a = return;`: its open type only defaults to `!`. The
  ||| expression may have decided the operand types of earlier operations, which are then
  ||| completed, so that the rule that uses the expression sees their types.
  inferExpression : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferExpression (MkAstNode expressionInfo expressionMetadata expressionNode) = do
    expressionType <- inferExpressionNodeType expressionInfo expressionNode
    recordExpressionType expressionInfo.nodeId expressionType
    case expressionType of
      TcNeverType => setCurrentPathDiverges True
      _ => pure ()
    completePendingOperations
    pure expressionType

  ||| The type of one expression node; inferExpression records it.
  inferExpressionNodeType : AstInfo -> ExpressionNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferExpressionNodeType expressionInfo expressionNode =
    case expressionNode of
      ExprLiteral (MkAstNode literalInfo literalMetadata literalNode) =>
        case literalNode of
          LiteralIntegerRaw rawLiteralText => typeIntegerLiteral False expressionInfo rawLiteralText Nothing
          LiteralFloatRaw rawLiteralText => typeFloatLiteral expressionInfo.span rawLiteralText Nothing
          -- A direct Param("name") argument is typed in inferPreludeParamCall without
          -- reaching this point, so any string literal here is used in another context.
          LiteralStringRaw rawSpelling => liftTypeError (UnsupportedFeature "string literal" literalInfo.span)
          LiteralByteRaw rawSpelling => notImplemented __FILE__ {function = "inferExpression"} {feature = "byte literals"}
          LiteralByteStringRaw rawSpelling => notImplemented __FILE__ {function = "inferExpression"} {feature = "byte string literals"}
          LiteralBasisStringRaw rawSpelling => liftTypeError (UnsupportedFeature "basis-string value" literalInfo.span)
          LiteralBoolean value => pure (TcPrimitiveType TypPrimBool)
          LiteralUnit => pure TcUnitType
          LiteralQuantumState basisStateName => notImplemented __FILE__ {function = "inferExpression"} {feature = "quantum state literals"}
      -- The name node keeps its token's span, which a parenthesized name's expression does not.
      ExprName (MkAstNode nameInfo nameMetadata resolvedName) => inferNameType nameInfo.span resolvedName.nameNodeSymbolId
      ExprPath path => notImplemented __FILE__ {function = "inferExpression"} {feature = "expression paths"}
      -- A builtin callee is handled by the call, so this is a builtin in any other position.
      ExprBuiltin builtin => reportBuiltinOutsideCalleePosition expressionInfo.span builtin
      ExprSelf selfReceiver => notImplemented __FILE__ {function = "inferExpression"} {feature = "self"}
      ExprParenthesized inner => unreachable __FILE__ {function = "inferExpression"} {reason = "parenthesized expressions should have been removed during the desugaring phase"}
      ExprTuple elements => do
        elementTypes <- traverse inferSizedNestedExpression elements
        openedElementTypes <- liftInferenceOperationIntoTypeChecker $
          traverse (\(element, elementType) => openTypeIfNever element.astInfo.span elementType) (zip elements elementTypes)
        pure (TcTupleType openedElementTypes)
      -- An empty array gets a general element variable, which an expected type or a
      -- later use may solve. Otherwise the elements' types are joined, so a mismatch
      -- is reported at the first element that does not fit the ones before it, or, as
      -- inferLaterJoinedValue says, at a part of it that does not fit the first one.
      ExprArray elements =>
        case elements of
          [] => do
            elementType <- liftInferenceOperationIntoTypeChecker (freshTypeVariable expressionInfo.span AnyTypeDomain)
            pure (TcArrayType elementType 0)
          firstElement :: remainingElements => do
            firstElementType <- inferSizedNestedExpression firstElement
            referenceTypesToReachFirstElement <- referenceTypesToReachPlace firstElement
            let firstElementValue = MkJoinedValue firstElement.astInfo.nodeId firstElement.astInfo.span referenceTypesToReachFirstElement {isReborrowed = False}
            joinedElements <-
              foldlM
                (\elementsJoinedSoFar, laterElement => do
                  laterElementType <- inferLaterJoinedValue elementsJoinedSoFar.typeOfFirstValue (assert_smaller expressionNode laterElement)
                  checkUnaryOperationsWhereTypeIsExpected False laterElement
                  checkValueTypeHoldsNoSliceByValue laterElement.astInfo.span laterElementType
                  referenceTypesToReachLaterElement <- referenceTypesToReachPlace laterElement
                  let laterElementValue = MkJoinedValue laterElement.astInfo.nodeId laterElement.astInfo.span referenceTypesToReachLaterElement {isReborrowed = False}
                  joinValues laterElement.astInfo.span elementsJoinedSoFar (joinedValuesOfOneValue laterElementValue laterElementType))
                (joinedValuesOfOneValue firstElementValue firstElementType)
                remainingElements
            checkReborrowsOfCompletedJoin joinedElements
            recordReborrowsOfCompletedJoin joinedElements
            elementType <- liftInferenceOperationIntoTypeChecker (openTypeIfNever expressionInfo.span joinedElements.commonType)
            pure (TcArrayType elementType (length elements))
      ExprRepeatedArray element count => do
        inferredElementType <- inferSizedNestedExpression element
        elementType <- liftInferenceOperationIntoTypeChecker (openTypeIfNever element.astInfo.span inferredElementType)
        repeatCount <- evalConstExprNat count
        checkRepeatedElementTypeIsCopyable element.astInfo.span repeatCount elementType
        pure (TcArrayType elementType repeatCount)
      ExprStructLiteral path fields => notImplemented __FILE__ {function = "inferExpression"} {feature = "struct literals"}
      ExprCall callee arguments => do
        calleeIsPreludeParam <- isPreludeParamFunction callee
        if calleeIsPreludeParam
          then inferPreludeParamCall callee arguments
          else inferCallType expressionInfo callee arguments
      -- No supported type has named fields or methods, so a member is always unknown; the
      -- receiver and the arguments are checked first, so their own errors come before it.
      ExprMethodCall receiver methodName methodArguments => do
        _ <- inferNestedExpression receiver
        traverse_ (\argument => inferExpression (assert_smaller methodArguments argument)) methodArguments
        liftTypeError (UnknownMember methodName.nodeValue.nameNodeText methodName.astInfo.span)
      ExprField fieldObject fieldName => do
        _ <- inferNestedExpression fieldObject
        liftTypeError (UnknownMember fieldName.nodeValue.nameNodeText fieldName.astInfo.span)
      ExprTupleIndex tuple indexText => do
        componentIndex <- tupleComponentIndex tuple.astInfo.span indexText
        tupleType <- inferNestedExpression tuple
        typeTupleIndexing expressionInfo.span tupleType componentIndex
      ExprIndex indexedObject index => do
        indexedType <- inferNestedExpression indexedObject
        indexType <- inferNestedExpression index
        typeIndexing expressionInfo.span indexedType index indexType
      ExprUnary operatorNode operand =>
        case (operatorNode.nodeValue, operand) of
          (UnaryNegate, MkAstNode operandInfo _ (ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)))) => do
            negatedLiteralType <- typeIntegerLiteral True expressionInfo rawLiteralText Nothing
            recordExpressionType operandInfo.nodeId negatedLiteralType
            pure negatedLiteralType
          (UnaryNegate, MkAstNode operandInfo _ (ExprLiteral (MkAstNode _ _ (LiteralFloatRaw rawLiteralText)))) => do
            negatedLiteralType <- typeFloatLiteral operandInfo.span rawLiteralText Nothing
            recordExpressionType operandInfo.nodeId negatedLiteralType
            pure negatedLiteralType
          (UnaryNegate, _) => do
            operandType <- inferNestedExpression operand
            typeNegation expressionInfo.span operandType
          (UnaryLogicalNot, _) => do
            operandType <- inferNestedExpression operand
            typeLogicalNot expressionInfo.span operandType
          (UnaryBorrow borrowKind, _) => do
            borrowedType <- inferNestedExpression operand
            referenceType <- typeBorrow expressionInfo.span borrowKind borrowedType
            when (borrowKind == MutableBorrow) $ do
              referenceTypesBorrowedThrough <- referenceTypesToReachPlace operand
              checkMutableBorrowThroughReferences expressionInfo.span referenceTypesBorrowedThrough
            pure referenceType
          (UnaryDereference, _) => do
            operandType <- inferNestedExpression operand
            typeDereference expressionInfo.span operandType
      -- The right operand of `&&` and `||` may not run, so, as in Rust, the path after the
      -- operator has diverged only when it had diverged after the left operand.
      ExprBinary (MkAstNode _ _ binaryOperator) left right => do
        let operandsAreExpectedToBeBool = binaryOperator `elem` [BinaryLogicalAnd, BinaryLogicalOr]
        leftType : TcType <-
          if operandsAreExpectedToBeBool
            then inferExpressionGivingExpectedTypeToOpenType (TcPrimitiveType TypPrimBool) (assert_smaller expressionNode left)
            else inferNestedExpression left
        checkerStateAfterLeftOperand <- get
        let pathDivergedAfterLeftOperand = checkerStateAfterLeftOperand.inferenceState.currentPathDiverges
        let operandsAreCompared = binaryOperator `elem` [BinaryEqual, BinaryNotEqual, BinaryLess, BinaryLessEqual, BinaryGreater, BinaryGreaterEqual]
        resolvedLeftType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables leftType)
        let maybeTypeToCheckRightAgainst : Maybe TcType = if operandsAreCompared then typeRightOperandOfComparisonIsCheckedAgainst binaryOperator resolvedLeftType else Nothing
        rightType : TcType <-
          case maybeTypeToCheckRightAgainst of
            Just expectedRightType => do
              checkNestedExpression expectedRightType right
              pure expectedRightType
            Nothing =>
              if operandsAreExpectedToBeBool
                then inferExpressionGivingExpectedTypeToOpenType (TcPrimitiveType TypPrimBool) (assert_smaller expressionNode right)
                else do
                  inferredRightType <- inferNestedExpression right
                  checkUnaryOperationsWhereTypeIsExpected False right
                  -- A right operand of type `!` takes the type that the left one compares with,
                  -- as in `c == return`, and defaults to `!` where that decides none.
                  if operandsAreCompared
                    then liftInferenceOperationIntoTypeChecker (openTypeIfNever right.astInfo.span inferredRightType)
                    else pure inferredRightType
        when operandsAreExpectedToBeBool $
          setCurrentPathDiverges pathDivergedAfterLeftOperand
        typeBinaryOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
      -- As in Rust, both endpoints have one type, the range's element type: the end is
      -- checked against the start's type. Endpoints may have any type; `for` and
      -- indexing constrain it where the range is used. The parser rejects `a..=` and
      -- `..=` without an end, so an inclusive operator always has one. A range holds
      -- its endpoints by value, and when the start's type is still open, checking the
      -- end may show it to be or to hold a slice, which is then reported at the end.
      ExprRange maybeStart (MkAstNode _ _ rangeOperator) maybeEnd =>
        case (maybeStart, maybeEnd) of
          (Just start, Just end) => do
            startType <- inferSizedNestedExpression start
            -- A start of type `!` never produces a value, so, as in Rust, the end decides
            -- the element type: `(return 1)..5` has the type of `5`.
            elementType <- liftInferenceOperationIntoTypeChecker (openTypeIfNever end.astInfo.span startType)
            checkNestedExpression elementType end
            checkValueTypeHoldsNoSliceByValue end.astInfo.span elementType
            pure (TcRangeType (BoundedRange rangeOperator) elementType)
          (Just start, Nothing) => do
            startType <- inferSizedNestedExpression start
            elementType <- liftInferenceOperationIntoTypeChecker (openTypeIfNever start.astInfo.span startType)
            pure (TcRangeType FromRange elementType)
          (Nothing, Just end) => do
            endType <- inferSizedNestedExpression end
            elementType <- liftInferenceOperationIntoTypeChecker (openTypeIfNever end.astInfo.span endType)
            pure (TcRangeType (ToRange rangeOperator) elementType)
          -- `..` has no endpoint to give it an element type. Its only use is as a slice
          -- index, so its element type is the index type `usize`.
          (Nothing, Nothing) => pure (TcRangeType FullRange (TcPrimitiveType TypPrimUsize))
      ExprCast operand target => do
        sourceType <- inferNestedExpression operand
        checkWrittenTypeIsSizedAndSupported target
        targetLeafType <- writtenLeafTypeM (\lengthExpression => evalConstExprNat (assert_smaller target lengthExpression)) target
        giveUnsuffixedIntegerLiteralItsCastTargetType operand sourceType targetLeafType
        giveUnsuffixedFloatLiteralItsCastTargetType operand sourceType targetLeafType
        typeCast expressionInfo.span sourceType targetLeafType
      ExprBlock block => inferBlockType block
      ExprIf ifNode => do
        joinedBranches <- inferClassicalIfType ifNode
        liftInferenceOperationIntoTypeChecker (openTypeIfNever expressionInfo.span joinedBranches.commonType)
      ExprQIf ifNode => notImplemented __FILE__ {function = "inferExpression"} {feature = "qif"}
      ExprSIf ifNode => notImplemented __FILE__ {function = "inferExpression"} {feature = "sif"}
      ExprMatch matchNode => notImplemented __FILE__ {function = "inferExpression"} {feature = "match"}
      ExprQMatch matchNode => notImplemented __FILE__ {function = "inferExpression"} {feature = "qmatch"}
      ExprSMatch matchNode => notImplemented __FILE__ {function = "inferExpression"} {feature = "smatch"}
      -- As in Rust, a `loop` has the join of the values of all its breaks, unreachable ones
      -- included, with `()` for a bare `break`, and is `!` without a break. The path after a
      -- loop that no break lets finish has diverged. A break lets it finish unless the break's
      -- own value diverges, even when the path to the break has diverged, so
      -- `fn f() -> i32 { loop { return 1; break; }; }` is rejected. The body must be `()` or `!`.
      ExprLoop loopBody => do
        checkerStateBeforeLoop <- get
        let pathDivergedBeforeLoop = checkerStateBeforeLoop.inferenceState.currentPathDiverges
        let enclosingLoopHadBreakThatLetsItFinish = checkerStateBeforeLoop.inferenceState.innermostLoopHasBreakThatLetsItFinish
        setInnermostLoopHasBreakThatLetsItFinish False
        pushEnclosingLoop (ValueLoop Nothing)
        bodyType <- inferBlockType loopBody
        checkAssignabilityAndRecordCoercions (blockTailSpanOrBlockSpan loopBody) (blockTailNodeIdOrBlockNodeId loopBody) TcUnitType bodyType
        checkerStateAfterBody <- get
        popEnclosingLoop
        setInnermostLoopHasBreakThatLetsItFinish enclosingLoopHadBreakThatLetsItFinish
        case checkerStateAfterBody.inferenceState.enclosingLoops of
          ValueLoop (Just joinedBreakValueType) :: _ => do
            setCurrentPathDiverges (pathDivergedBeforeLoop || not checkerStateAfterBody.inferenceState.innermostLoopHasBreakThatLetsItFinish)
            liftInferenceOperationIntoTypeChecker (openTypeIfNever expressionInfo.span joinedBreakValueType)
          ValueLoop Nothing :: _ => do
            setCurrentPathDiverges True
            pure TcNeverType
          _ => unreachable __FILE__ {function = "inferExpression"} {reason = "the loop's own ValueLoop is not the innermost enclosing loop after its body"}
      -- As in Rust, a `while` never makes the path after it diverge, not even when its
      -- condition diverges: `fn f() -> i32 { while return 1 { }; }` is rejected. Its body must
      -- be `()` or `!`, and a `break` inside it takes no value.
      ExprWhile whileCondition whileBody => do
        checkerStateBeforeWhile <- get
        let pathDivergedBeforeWhile = checkerStateBeforeWhile.inferenceState.currentPathDiverges
        checkCondition "while" whileCondition
        pushEnclosingLoop UnitLoop
        bodyType <- inferBlockType whileBody
        checkAssignabilityAndRecordCoercions (blockTailSpanOrBlockSpan whileBody) (blockTailNodeIdOrBlockNodeId whileBody) TcUnitType bodyType
        popEnclosingLoop
        setCurrentPathDiverges pathDivergedBeforeWhile
        pure TcUnitType
      -- The iterated value is held by value. The body may run zero times, so the loop
      -- diverges only when its iterable does. Its body must be `()` or `!`, and a `break`
      -- inside it takes no value.
      ExprFor forPattern iterable forBody => do
        iterableType <- inferSizedNestedExpression iterable
        checkerStateAfterIterable <- get
        let pathDivergedAfterIterable = checkerStateAfterIterable.inferenceState.currentPathDiverges
        elementType <- forLoopElementType iterable.astInfo.span iterableType
        recordLetPatternType [] forPattern elementType
        pushEnclosingLoop UnitLoop
        bodyType <- inferBlockType forBody
        checkAssignabilityAndRecordCoercions (blockTailSpanOrBlockSpan forBody) (blockTailNodeIdOrBlockNodeId forBody) TcUnitType bodyType
        popEnclosingLoop
        setCurrentPathDiverges pathDivergedAfterIterable
        pure TcUnitType
      -- A `break` never finishes, so it is `!`. As in Rust, its value, `()` when it has none,
      -- joins the innermost loop's break values whether or not the break is reachable, and in
      -- a `loop` checked against an expected type it is checked against that type instead, a
      -- bare break's `()` at the `break`. In a `loop` with a suggested type, a later break may
      -- also coerce the values of the earlier ones. In a `loop` without a suggested type, a
      -- break value is inferred by itself, as the first one is, while every earlier break value
      -- has type `!`. In a `loop` with a suggested type, only the first break's value is, and
      -- only when that type is `!`. The break lets the loop finish unless its own value
      -- diverges, whatever comes before the break, so the path is taken as not diverged where
      -- the value starts. A `while` or `for` takes no break value.
      -- Post-parse validation lets a qalloc count jump to a loop or function around it. The
      -- count is a constant expression, checked outside both, so no jump may leave it.
      ExprBreak breakValue => do
        checkerStateBeforeBreak <- get
        let breakValueSpan = maybe expressionInfo.span (\value => value.astInfo.span) breakValue
        setCurrentPathDiverges False
        case checkerStateBeforeBreak.inferenceState.enclosingLoops of
          [] =>
            case checkerStateBeforeBreak.inferenceState.enclosingFunctionReturnType of
              Nothing => liftTypeError (InvalidConstantControlFlow "break" expressionInfo.span)
              Just _ => unreachable __FILE__ {function = "inferExpression"} {reason = "post-parse validation rejects a break outside a loop"}
          UnitLoop :: _ =>
            case breakValue of
              Nothing => pure TcNeverType
              Just _ => liftTypeError (BreakValueInUnitLoop expressionInfo.span)
          ValueLoopWithExpectedType expectedBreakValueType _ :: _ => do
            case breakValue of
              Just value => checkNestedExpression expectedBreakValueType value
              Nothing => checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedBreakValueType TcUnitType
            checkerStateAfterBreakValue <- get
            unless checkerStateAfterBreakValue.inferenceState.currentPathDiverges $
              setInnermostLoopHasBreakThatLetsItFinish True
            popEnclosingLoop
            pushEnclosingLoop (ValueLoopWithExpectedType expectedBreakValueType True)
            pure TcNeverType
          ValueLoopWithSuggestedType breakValuesBeforeThisBreak aBreakHasBeenSeenBeforeThisBreak :: _ => do
            breakValueType <-
              case (breakValue, breakValuesBeforeThisBreak.typeOfFirstValue, aBreakHasBeenSeenBeforeThisBreak) of
                (Nothing, _, _) => pure TcUnitType
                (Just value, TcNeverType, False) => inferNestedExpression value
                (Just value, typeOfFirstValue, _) => inferLaterJoinedValue typeOfFirstValue (assert_smaller expressionNode value)
            traverse_ (checkUnaryOperationsWhereTypeIsExpected False) breakValue
            checkValueTypeHoldsNoSliceByValue breakValueSpan breakValueType
            checkerStateAfterBreakValue <- get
            unless checkerStateAfterBreakValue.inferenceState.currentPathDiverges $
              setInnermostLoopHasBreakThatLetsItFinish True
            let breakValueNodeId = maybe expressionInfo.nodeId (\value => value.astInfo.nodeId) breakValue
            referenceTypesToReachBreakValue <- maybe (pure []) referenceTypesToReachPlace breakValue
            let joinedBreakValue = MkJoinedValue breakValueNodeId breakValueSpan referenceTypesToReachBreakValue {isReborrowed = False}
            -- A break inside this one's value belongs to the same loop and comes before it.
            case checkerStateAfterBreakValue.inferenceState.enclosingLoops of
              ValueLoopWithSuggestedType suggestedValues False :: _ => do
                breakValuesSoFar <- joinFirstBreakValueToSuggestedType breakValueSpan suggestedValues (joinedValuesOfOneValue joinedBreakValue breakValueType)
                popEnclosingLoop
                pushEnclosingLoop (ValueLoopWithSuggestedType breakValuesSoFar True)
              ValueLoopWithSuggestedType earlierBreakValues True :: _ => do
                breakValuesSoFar <- joinValues breakValueSpan earlierBreakValues (joinedValuesOfOneValue joinedBreakValue breakValueType)
                popEnclosingLoop
                pushEnclosingLoop (ValueLoopWithSuggestedType breakValuesSoFar True)
              _ => unreachable __FILE__ {function = "inferExpression"} {reason = "checking a break value changed the innermost enclosing loop"}
            pure TcNeverType
          ValueLoop maybeTypeOfEarlierBreaks :: _ => do
            breakValueType <-
              case (breakValue, maybeTypeOfEarlierBreaks) of
                (Nothing, _) => pure TcUnitType
                (Just value, Nothing) => inferNestedExpression value
                (Just value, Just TcNeverType) => inferNestedExpression value
                (Just value, Just typeOfEarlierBreaks) => inferLaterJoinedValue typeOfEarlierBreaks (assert_smaller expressionNode value)
            traverse_ (checkUnaryOperationsWhereTypeIsExpected False) breakValue
            checkValueTypeHoldsNoSliceByValue breakValueSpan breakValueType
            checkerStateAfterBreakValue <- get
            unless checkerStateAfterBreakValue.inferenceState.currentPathDiverges $
              setInnermostLoopHasBreakThatLetsItFinish True
            case checkerStateAfterBreakValue.inferenceState.enclosingLoops of
              ValueLoop Nothing :: _ => do
                popEnclosingLoop
                pushEnclosingLoop (ValueLoop (Just breakValueType))
              ValueLoop (Just typeOfEarlierBreaks) :: _ => do
                let breakValueNodeId = maybe expressionInfo.nodeId (\value => value.astInfo.nodeId) breakValue
                referenceTypesToReachBreakValue <- maybe (pure []) referenceTypesToReachPlace breakValue
                let laterBreakValue = MkJoinedValue breakValueNodeId breakValueSpan referenceTypesToReachBreakValue {isReborrowed = False}
                typeOfBreaksSoFar <- joinBreakValueType laterBreakValue typeOfEarlierBreaks breakValueType
                popEnclosingLoop
                pushEnclosingLoop (ValueLoop (Just typeOfBreaksSoFar))
              _ => unreachable __FILE__ {function = "inferExpression"} {reason = "checking a break value changed the innermost enclosing loop"}
            pure TcNeverType
      ExprContinue => do
        checkerState <- get
        case (checkerState.inferenceState.enclosingLoops, checkerState.inferenceState.enclosingFunctionReturnType) of
          ([], Nothing) => liftTypeError (InvalidConstantControlFlow "continue" expressionInfo.span)
          ([], Just _) => unreachable __FILE__ {function = "inferExpression"} {reason = "post-parse validation rejects a continue outside a loop"}
          _ => pure TcNeverType
      ExprReturn returnValue => do
        checkerState <- get
        case checkerState.inferenceState.enclosingFunctionReturnType of
          Nothing => liftTypeError (InvalidConstantControlFlow "return" expressionInfo.span)
          -- Desugaring appends `return ();` to a body without a final expression, unless its
          -- last statement is a written `return`, so also to a body that has already returned
          -- on every path, such as `{ loop { return 1; }; }`. When it is unreachable, its `()`
          -- is recorded but not compared with the function's result type. A written `return;`
          -- is always compared, as in Rust.
          Just returnLeafType => do
            let returnType = leafTypeToTcType returnLeafType
            case returnValue of
              Just value =>
                if isUnitValueOfDesugaredReturn value && checkerState.inferenceState.currentPathDiverges
                  then ignore (inferNestedExpression value)
                  else checkNestedExpression returnType value
              Nothing => checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId returnType TcUnitType
            pure TcNeverType
      ExprCtrl control =>
        case control of
          ControlledBlock controlQbits onBasisRaw controlledBlock => liftTypeError (UnsupportedFeature "ctrl block" expressionInfo.span)
          ControlledCallable controlQbits onBasisRaw controlledCallable => ?inferExpressionControlledCallableHole
      ExprAdjoint adjoint => liftTypeError (UnsupportedFeature "adjoint" expressionInfo.span)
    where
      inferNestedExpression : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) TcType
      inferNestedExpression nestedExpression = inferExpression (assert_smaller expressionNode nestedExpression)

      checkNestedExpression : TcType -> ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) ()
      checkNestedExpression expectedType nestedExpression = checkExpression expectedType (assert_smaller expressionNode nestedExpression)

      -- A tuple or array element, a repeated element, a range endpoint and the value that a
      -- `for` iterates are held by value.
      inferSizedNestedExpression : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) TcType
      inferSizedNestedExpression nestedExpression = do
        nestedExpressionType <- inferNestedExpression nestedExpression
        checkUnaryOperationsWhereTypeIsExpected False nestedExpression
        checkValueTypeHoldsNoSliceByValue nestedExpression.astInfo.span nestedExpressionType
        pure nestedExpressionType

      -- Param("name") has the type param. The Param symbol has no value type, so its
      -- callee node is given the function type directly. A param is a compile-time
      -- symbolic parameter, so its name must be static: any argument other than a direct
      -- string literal is ParamNameNotStringLiteral at the argument, even one whose type
      -- would fit, such as an element of an empty array or `loop {}`. The argument is
      -- inferred first, so the errors inside it come first, a nested string literal
      -- among them, and no open type is fixed to the internal string literal type.
      inferPreludeParamCall : (callee : ResolvedExpr) -> (callArguments : List ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
      inferPreludeParamCall callee callArguments =
        case (callee, callArguments) of
          (MkAstNode calleeInfo _ (ExprName (MkAstNode _ _ paramName)), [argument]) => do
            case argument of
              MkAstNode argumentInfo _ (ExprLiteral (MkAstNode _ _ (LiteralStringRaw _))) =>
                recordExpressionType argumentInfo.nodeId TcStringLiteralType
              _ => do
                ignore (inferNestedExpression argument)
                liftTypeError (ParamNameNotStringLiteral argument.astInfo.span)
            recordExpressionType calleeInfo.nodeId (TcFunctionType EffectClassical [] [TcStringLiteralType] (TcPrimitiveType TypPrimParam))
            recordCallResolution expressionInfo.nodeId (MkCallResolution (FunctionCall paramName.nameNodeSymbolId) [ByValue])
            pure (TcPrimitiveType TypPrimParam)
          (MkAstNode _ _ (ExprName _), _) => liftTypeError (WrongArgumentCount 1 (length callArguments) expressionInfo.span)
          _ => unreachable __FILE__ {function = "inferExpression"} {reason = "isPreludeParamFunction recognizes only a name as the Param callee"}

  ||| Infers an expression where `expectedType` is expected. When its type is open, it becomes
  ||| the expected type. As in Rust, the type expected of `-e` or `!e` is also expected of a
  ||| block, an `if`, a `loop` or another `-` or `!` in `e`, whose type must then fit too, but
  ||| does not decide the type of a name or of a part of one: after `let v = [];`, `let b: bool
  ||| = !{ v[i] };` makes the elements of `v` `bool`s, and `let b: bool = !v[i];` is
  ||| CannotInferType.
  inferExpressionGivingExpectedTypeToOpenType : (expectedType : TcType) -> ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferExpressionGivingExpectedTypeToOpenType expectedType expression@(MkAstNode expressionInfo _ expressionNode) = do
    expectedTypeIsKnown <- typeHoldsNoOpenGeneralVariable expectedType
    expressionType : TcType <-
      case expressionNode of
        ExprUnary (MkAstNode _ _ UnaryNegate) operand =>
          if typeExpectedOfUnaryOperationReachesOperand expectedTypeIsKnown operand
            then do
              operandType <- inferExpressionGivingExpectedTypeToOpenType expectedType (assert_smaller expression operand)
              negationType <- typeNegation expressionInfo.span operandType
              recordExpressionType expressionInfo.nodeId negationType
              pure negationType
            else inferExpression expression
        ExprUnary (MkAstNode _ _ UnaryLogicalNot) operand =>
          if typeExpectedOfUnaryOperationReachesOperand expectedTypeIsKnown operand
            then do
              operandType <- inferExpressionGivingExpectedTypeToOpenType expectedType (assert_smaller expression operand)
              logicalNotType <- typeLogicalNot expressionInfo.span operandType
              recordExpressionType expressionInfo.nodeId logicalNotType
              pure logicalNotType
            else inferExpression expression
        _ => do
          inferredType <- inferExpression expression
          giveExpectedTypeToOpenType expressionInfo.span expectedType inferredType
          pure inferredType
    checkUnaryOperationsWhereTypeIsExpected expectedTypeIsKnown expression
    pure expressionType

  ||| A call of a declared function or of a function-typed value. The callee is typed first,
  ||| so a callee that cannot be called is reported before the argument count, and the
  ||| argument count before the arguments. Each argument is then checked against its
  ||| parameter's type, which may coerce it. A user function follows its declared owned and
  ||| reference parameters: it has no implicit borrowed form. The call has the function's
  ||| result type, and its CallResolution records the callee and how each argument is passed.
  ||| The call rules of a builtin callee and of a prelude function other than Param are not
  ||| implemented yet.
  inferCallType : (callInfo : AstInfo) -> (callee : ResolvedExpr) -> (callArguments : List ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferCallType callInfo callee callArguments =
    case callee of
      MkAstNode builtinInfo _ (ExprBuiltin builtin) => do
        checkBuiltinCanBeCalledDirectly builtinInfo.span builtin
        ?inferCallTypeBuiltinCalleeHole
      _ => do
        calleeType <- inferExpression callee
        calleeIsPreludeFunction <- isPreludeFunction callee
        if calleeIsPreludeFunction
          then ?inferCallTypePreludeFunctionCalleeHole
          else do
            (parameterTypes, resultType) <- calledFunctionParameterAndResultTypes callInfo.span calleeType
            checkArgumentCount callInfo.span (length parameterTypes) (length callArguments)
            traverse_
              (\(parameterType, argument) => checkExpression parameterType (assert_smaller callArguments argument))
              (zip parameterTypes callArguments)
            callResolution <- callResolutionOfUserFunctionOrValueCall callee parameterTypes
            recordCallResolution callInfo.nodeId callResolution
            pure resultType

  ||| As in Rust, a block with a tail has the tail's type, even when the tail is unreachable,
  ||| but the type of a tail that never finishes is left open, as openTypeIfNever says.
  ||| A block without a tail is `!` when its path has diverged, and `()` otherwise. A block
  ||| starts on a path that has not diverged, so an unreachable block still has its own type.
  ||| The block produces its tail's value, so the tail may not be an unsized slice.
  inferBlockType : Block ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferBlockType block@(MkAstNode _ _ (MkBlockNode _ blockStatements finalExpression)) = do
    checkerStateBeforeBlock <- get
    let pathDivergedBeforeBlock = checkerStateBeforeBlock.inferenceState.currentPathDiverges
    setCurrentPathDiverges False
    traverse_ (\statement => checkStatement (assert_smaller block statement)) blockStatements
    blockType <-
      case finalExpression of
        Just tailExpression => do
          tailType <- inferExpression (assert_smaller block tailExpression)
          checkValueTypeHoldsNoSliceByValue tailExpression.astInfo.span tailType
          liftInferenceOperationIntoTypeChecker (openTypeIfNever tailExpression.astInfo.span tailType)
        Nothing => do
          checkerStateAfterStatements <- get
          pure (if checkerStateAfterStatements.inferenceState.currentPathDiverges then TcNeverType else TcUnitType)
    checkerStateAfterBlock <- get
    let blockDiverged = checkerStateAfterBlock.inferenceState.currentPathDiverges
    setCurrentPathDiverges (pathDivergedBeforeBlock || blockDiverged)
    pure blockType

  checkCondition : (constructName : String) -> (condition : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) ()
  checkCondition constructName condition@(MkAstNode conditionInfo _ _) = do
    conditionType <- inferExpressionGivingExpectedTypeToOpenType (TcPrimitiveType TypPrimBool) condition
    checkConditionType constructName conditionInfo.span conditionInfo.nodeId conditionType

  ||| An `if` with an `else` joins the types of its branches, reporting a mismatch at the
  ||| else branch's value. Desugaring gives an `if` without `else` an `else { () }` block
  ||| marked DesugaredElseBlock. Such an `if` has type `()`, so its block must be `()` or
  ||| `!`, as in Rust. The path after the `if` has diverged when the condition diverged or
  ||| every branch did; an `if` without `else` may skip its block. Returns the joined
  ||| branches: their common type is the `if`'s type, which the caller leaves open when it
  ||| is `!`, and the branches of a chained `if` are among them, so a coercion to that type
  ||| is recorded at each branch's own value.
  inferClassicalIfType : ClassicalIfNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ValuesJoinedSoFar
  inferClassicalIfType (MkClassicalIfNode ifCondition ifThenBlock ifElseBranch) = do
    checkCondition "if" ifCondition
    checkerStateAfterCondition <- get
    let pathDivergedAfterCondition = checkerStateAfterCondition.inferenceState.currentPathDiverges
    thenType <- inferBlockType ifThenBlock
    checkerStateAfterThenBlock <- get
    let pathDivergedAfterThenBlock = checkerStateAfterThenBlock.inferenceState.currentPathDiverges
    case ifElseBranch of
      Nothing => unreachable __FILE__ {function = "inferClassicalIfType"} {reason = "desugaring gives every if without else an else { () } block"}
      Just (ElseBlock desugaredElseBlock@(MkAstNode _ (MkProvenanceMetadata DesugaredElseBlock) _)) => do
        ignore (inferBlockType desugaredElseBlock)
        checkAssignabilityAndRecordCoercions (blockTailSpanOrBlockSpan ifThenBlock) (blockTailNodeIdOrBlockNodeId ifThenBlock) TcUnitType thenType
        setCurrentPathDiverges pathDivergedAfterCondition
        pure (joinedValuesOfOneValue (blockValue desugaredElseBlock) TcUnitType)
      Just elseBranch => do
        setCurrentPathDiverges pathDivergedAfterCondition
        elseValues <-
          case elseBranch of
            ElseBlock elseBlock => joinedValuesOfOneValue (blockValue elseBlock) <$> inferBlockType elseBlock
            ElseChainedIf (MkAstNode _ _ chainedIfNode) => inferClassicalIfType chainedIfNode
        checkerStateAfterElseBranch <- get
        let pathDivergedAfterElseBranch = checkerStateAfterElseBranch.inferenceState.currentPathDiverges
        setCurrentPathDiverges (pathDivergedAfterCondition || (pathDivergedAfterThenBlock && pathDivergedAfterElseBranch))
        joinedBranches <- joinValues (elseBranchValueSpan elseBranch) (joinedValuesOfOneValue (blockValue ifThenBlock) thenType) elseValues
        checkReborrowsOfCompletedJoin joinedBranches
        pure joinedBranches
    where
      -- The block moves its value out, so no reference is on the way to it.
      blockValue : Block ResolvedAstPhase -> JoinedValue
      blockValue block = MkJoinedValue (blockTailNodeIdOrBlockNodeId block) (blockTailSpanOrBlockSpan block) [] {isReborrowed = False}

  ||| Checks a block against an expected type, as in Rust: the tail is checked against it, so
  ||| its value may be coerced and a mismatch is reported at the tail. A block without a tail
  ||| is `!` when its path has diverged and `()` otherwise, and that type is checked against
  ||| the expected one at the block. Returns the block's type: the expected type when the
  ||| block has a tail. The path is tracked as in inferBlockType.
  checkBlockAgainstExpectedType : (expected : TcType) -> Block ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  checkBlockAgainstExpectedType expectedType block@(MkAstNode blockInfo _ (MkBlockNode _ blockStatements finalExpression)) = do
    checkerStateBeforeBlock <- get
    let pathDivergedBeforeBlock = checkerStateBeforeBlock.inferenceState.currentPathDiverges
    setCurrentPathDiverges False
    traverse_ (\statement => checkStatement (assert_smaller block statement)) blockStatements
    blockType <-
      case finalExpression of
        Just tailExpression => do
          checkExpression expectedType (assert_smaller block tailExpression)
          pure expectedType
        Nothing => do
          checkerStateAfterStatements <- get
          let blockTypeWithoutTail = if checkerStateAfterStatements.inferenceState.currentPathDiverges then TcNeverType else TcUnitType
          checkAssignabilityAndRecordCoercions blockInfo.span blockInfo.nodeId expectedType blockTypeWithoutTail
          pure blockTypeWithoutTail
    checkerStateAfterBlock <- get
    let blockDiverged = checkerStateAfterBlock.inferenceState.currentPathDiverges
    setCurrentPathDiverges (pathDivergedBeforeBlock || blockDiverged)
    pure blockType

  ||| Checks an `if` against an expected type, which reaches each branch's block and each
  ||| chained `if`, as in Rust, instead of joining the branch types. An `if` without `else`
  ||| has type `()` whatever is expected, so it is typed as by inferClassicalIfType and its
  ||| `()` is then checked against the expected type at the `if`. The path is tracked as in
  ||| inferClassicalIfType. Returns the `if`'s type: the expected type when it has an `else`.
  checkClassicalIfAgainstExpectedType : (expected : TcType) -> (ifInfo : AstInfo) -> ClassicalIfNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  checkClassicalIfAgainstExpectedType expectedType ifInfo ifNode@(MkClassicalIfNode ifCondition ifThenBlock ifElseBranch) =
    case ifElseBranch of
      Nothing => unreachable __FILE__ {function = "checkClassicalIfAgainstExpectedType"} {reason = "desugaring gives every if without else an else { () } block"}
      Just (ElseBlock (MkAstNode _ (MkProvenanceMetadata DesugaredElseBlock) _)) => do
        ifType <- (.commonType) <$> inferClassicalIfType ifNode
        checkAssignabilityAndRecordCoercions ifInfo.span ifInfo.nodeId expectedType ifType
        pure ifType
      Just elseBranch => do
        checkCondition "if" ifCondition
        checkerStateAfterCondition <- get
        let pathDivergedAfterCondition = checkerStateAfterCondition.inferenceState.currentPathDiverges
        ignore (checkBlockAgainstExpectedType expectedType ifThenBlock)
        checkerStateAfterThenBlock <- get
        let pathDivergedAfterThenBlock = checkerStateAfterThenBlock.inferenceState.currentPathDiverges
        setCurrentPathDiverges pathDivergedAfterCondition
        case elseBranch of
          ElseBlock elseBlock => ignore (checkBlockAgainstExpectedType expectedType elseBlock)
          ElseChainedIf (MkAstNode chainedIfInfo _ chainedIfNode) => ignore (checkClassicalIfAgainstExpectedType expectedType chainedIfInfo chainedIfNode)
        checkerStateAfterElseBranch <- get
        let pathDivergedAfterElseBranch = checkerStateAfterElseBranch.inferenceState.currentPathDiverges
        setCurrentPathDiverges (pathDivergedAfterCondition || (pathDivergedAfterThenBlock && pathDivergedAfterElseBranch))
        pure expectedType

  ||| Infers a value that is joined with the ones before it: a later element of an array,
  ||| a later `break` value of a `loop`, or the first `break` value of a `loop` with a
  ||| suggested type, which stands for the type of the value before it. As in Rust, the
  ||| parts of a block, an `if`, a tuple or an array must each fit the type of the first
  ||| value, so such a value is checked against it: with `s: &[i32]`,
  ||| `[s, if c { &[1] } else { &[2, 3] }]` is accepted, and with `a: &[i32; 2]`,
  ||| `[a, { s }]` is a TypeMismatch at the inner `s`, though `[a, s]` joins to slice
  ||| references. The first value's type counts even when a later value has changed the
  ||| common type, but a value of type `!` does not count as one. For a `loop`, that type
  ||| is only suggested, as inferLoopWithSuggestedType says. A borrow of a new value
  ||| checks that value against the type that expectedTypeOfBorrowedOperand takes from the
  ||| first value's, or suggests it to a borrowed `loop`, but keeps its own type, so it
  ||| still joins in either direction. Any other value is inferred by itself. So is every
  ||| value but a `loop` when the first one holds no reference, since nothing then
  ||| coerces, or holds a function, since a join finds the least effect that allows all
  ||| the functions.
  inferLaterJoinedValue : (firstValueType : TcType) -> (laterValue : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferLaterJoinedValue firstValueType laterValue@(MkAstNode valueInfo _ valueNode) = do
    resolvedFirstValueType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables firstValueType)
    case valueNode of
      ExprLoop loopBody => do
        loopType <- inferLoopWithSuggestedType resolvedFirstValueType valueInfo.span loopBody
        recordExpressionType valueInfo.nodeId loopType
        pure loopType
      _ =>
        if resolvedTypeHoldsReference resolvedFirstValueType && not (resolvedTypeHoldsFunctionValue resolvedFirstValueType)
          then
            case valueNode of
              ExprBlock _ => checkAgainstFirstValueType resolvedFirstValueType
              ExprIf _ => checkAgainstFirstValueType resolvedFirstValueType
              ExprMatch _ => notImplemented __FILE__ {function = "inferLaterJoinedValue"} {feature = "match"}
              ExprTuple _ => checkAgainstFirstValueType resolvedFirstValueType
              ExprArray _ => checkAgainstFirstValueType resolvedFirstValueType
              ExprRepeatedArray _ _ => checkAgainstFirstValueType resolvedFirstValueType
              ExprUnary (MkAstNode _ _ (UnaryBorrow borrowKind)) operand => do
                maybeExpectedOperandType <- expectedTypeOfBorrowedOperand resolvedFirstValueType operand
                case maybeExpectedOperandType of
                  Just expectedOperandType => do
                    operandType <- inferBorrowedOperand expectedOperandType (assert_smaller laterValue operand)
                    referenceType <- typeBorrow valueInfo.span borrowKind operandType
                    recordExpressionType valueInfo.nodeId referenceType
                    pure referenceType
                  Nothing => inferExpression laterValue
              _ => inferExpression laterValue
          else inferExpression laterValue
    where
      -- A block without a tail whose path has diverged is recorded as `!`, not as the first
      -- value's type.
      checkAgainstFirstValueType : (resolvedFirstValueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
      checkAgainstFirstValueType resolvedFirstValueType = do
        checkExpression resolvedFirstValueType laterValue
        recordedResolvedExpressionType laterValue

      -- A `loop`, also behind further borrows, may have another type than the one suggested.
      inferBorrowedOperand : (expectedOperandType : TcType) -> (operand : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
      inferBorrowedOperand expectedOperandType operand@(MkAstNode _ _ operandNode) =
        case operandNode of
          ExprLoop _ => inferLaterJoinedValue expectedOperandType operand
          ExprUnary (MkAstNode _ _ (UnaryBorrow _)) _ => inferLaterJoinedValue expectedOperandType operand
          _ => do
            checkExpression expectedOperandType operand
            pure expectedOperandType

  ||| Infers a `loop` that is joined with the values before it, whose first one has
  ||| `suggestedType`, or `!` when there is none. As in Rust, the value of its first break
  ||| must fit that type, but a later break may still change the type that the breaks share,
  ||| and the earlier values are then coerced to it: with `m`, `n: &mut i32` and `s: &i32`,
  ||| the loop in `[m, loop { if c { break n; } break s; }]` is a `&i32`. The path is tracked
  ||| as for a `loop` without a suggested type.
  inferLoopWithSuggestedType : (suggestedType : TcType) -> (loopSpan : SourceSpan) -> (loopBody : Block ResolvedAstPhase) -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferLoopWithSuggestedType suggestedType loopSpan loopBody = do
    checkerStateBeforeLoop <- get
    let pathDivergedBeforeLoop = checkerStateBeforeLoop.inferenceState.currentPathDiverges
    let enclosingLoopHadBreakThatLetsItFinish = checkerStateBeforeLoop.inferenceState.innermostLoopHasBreakThatLetsItFinish
    setInnermostLoopHasBreakThatLetsItFinish False
    let suggestedValues = MkValuesJoinedSoFar {commonType = suggestedType} {typeOfFirstValue = suggestedType} {values = []}
    pushEnclosingLoop (ValueLoopWithSuggestedType suggestedValues False)
    bodyType <- inferBlockType loopBody
    checkAssignabilityAndRecordCoercions (blockTailSpanOrBlockSpan loopBody) (blockTailNodeIdOrBlockNodeId loopBody) TcUnitType bodyType
    checkerStateAfterBody <- get
    popEnclosingLoop
    setInnermostLoopHasBreakThatLetsItFinish enclosingLoopHadBreakThatLetsItFinish
    case checkerStateAfterBody.inferenceState.enclosingLoops of
      ValueLoopWithSuggestedType breakValues aBreakHasBeenSeen :: _ => do
        setCurrentPathDiverges (pathDivergedBeforeLoop || not checkerStateAfterBody.inferenceState.innermostLoopHasBreakThatLetsItFinish)
        checkReborrowsOfCompletedJoin breakValues
        recordReborrowsOfCompletedJoin breakValues
        if aBreakHasBeenSeen
          then liftInferenceOperationIntoTypeChecker (openTypeIfNever loopSpan breakValues.commonType)
          else pure TcNeverType
      _ => unreachable __FILE__ {function = "inferLoopWithSuggestedType"} {reason = "the loop's own ValueLoopWithSuggestedType is not the innermost enclosing loop after its body"}

  ||| Checks an expression against an expected type and records the expression's own type.
  ||| A literal, possibly under a unary minus, takes the expected primitive when it can. A
  ||| tuple checked against a tuple type of the same arity checks each element against its
  ||| component type, and has the expected type; an array checked against an array type of
  ||| the same length does the same with the element type. A repetition checked against an
  ||| array type checks its element against the element type. A block, an `if` and a
  ||| `loop` pass the expected type into each block's tail, each branch and each `break`
  ||| value, as in Rust, so that each of them may be coerced; their types are not joined.
  ||| An `if` and a `loop` do so only when the expected type holds no open general
  ||| variable. A borrow of a new value checks that value against the type that
  ||| expectedTypeOfBorrowedOperand takes from the expected reference. A `!`, and a `-` on
  ||| anything but a literal, may pass the expected type on to their operand, as
  ||| inferExpressionGivingExpectedTypeToOpenType says, and are then checked, as every
  ||| other construct is once inferred, with checkAssignabilityAndRecordCoercions. Every
  ||| caller passes the expected type of a coercion site (such as an argument, an
  ||| annotated `let`, an assigned value, a constant's initializer, a returned value, a
  ||| `break` value or the right operand of a comparison) or of a part of one, so, as in
  ||| Rust, a reference in a place is implicitly reborrowed where a reference is expected,
  ||| and an exclusive one is recorded as such: `inc(rs[0])` borrows `&mut *rs[0]`. The
  ||| explicit borrow's rule applies to a `&mut`: with `rs: &[&mut i32]` it is
  ||| MutableBorrowThroughSharedReference at the place, as `inc(&mut *rs[0])` is. The
  ||| place's own reference is the `&mut` that the expected type requires, and
  ||| checkAssignabilityAndRecordCoercions checks any reference inside it, so only the
  ||| references the place is reached through are checked here. When the expected type or
  ||| the place's own type is still open, the place is moved instead, as in Rust; a move
  ||| out of a place behind a reference is pass C's check.
  checkExpression : (expected : TcType) -> ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) ()
  checkExpression expectedType resolvedExpression@(MkAstNode expressionInfo expressionMetadata expressionNode) =
    case expressionNode of
      ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)) => do
        expectedPrimitive <- resolvedExpectedPrimitive expectedType
        literalType <- typeIntegerLiteral False expressionInfo rawLiteralText expectedPrimitive
        recordExpressionType expressionInfo.nodeId literalType
        checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType literalType
      ExprLiteral (MkAstNode _ _ (LiteralFloatRaw rawLiteralText)) => do
        expectedPrimitive <- resolvedExpectedPrimitive expectedType
        literalType <- typeFloatLiteral expressionInfo.span rawLiteralText expectedPrimitive
        recordExpressionType expressionInfo.nodeId literalType
        checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType literalType
      ExprUnary (MkAstNode _ _ UnaryNegate) (MkAstNode operandInfo _ (ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)))) => do
        expectedPrimitive <- resolvedExpectedPrimitive expectedType
        negatedLiteralType <- typeIntegerLiteral True expressionInfo rawLiteralText expectedPrimitive
        recordExpressionType expressionInfo.nodeId negatedLiteralType
        recordExpressionType operandInfo.nodeId negatedLiteralType
        checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType negatedLiteralType
      ExprUnary (MkAstNode _ _ UnaryNegate) (MkAstNode operandInfo _ (ExprLiteral (MkAstNode _ _ (LiteralFloatRaw rawLiteralText)))) => do
        expectedPrimitive <- resolvedExpectedPrimitive expectedType
        negatedLiteralType <- typeFloatLiteral operandInfo.span rawLiteralText expectedPrimitive
        recordExpressionType expressionInfo.nodeId negatedLiteralType
        recordExpressionType operandInfo.nodeId negatedLiteralType
        checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType negatedLiteralType
      ExprTuple elements => do
        resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables expectedType)
        case resolvedExpectedType of
          TcTupleType expectedComponentTypes =>
            if length expectedComponentTypes == length elements
              then do
                traverse_
                  (\(expectedComponentType, element) => checkExpression expectedComponentType (assert_smaller resolvedExpression element))
                  (zip expectedComponentTypes elements)
                recordExpressionType expressionInfo.nodeId resolvedExpectedType
              else do
                inferredType <- inferExpression resolvedExpression
                checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType inferredType
          _ => do
            inferredType <- inferExpression resolvedExpression
            checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType inferredType
      ExprArray elements => do
        resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables expectedType)
        case resolvedExpectedType of
          TcArrayType expectedElementType expectedLength =>
            if expectedLength == length elements
              then do
                traverse_ (\element => checkExpression expectedElementType (assert_smaller resolvedExpression element)) elements
                recordExpressionType expressionInfo.nodeId resolvedExpectedType
              else do
                inferredType <- inferExpression resolvedExpression
                checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType inferredType
          _ => do
            inferredType <- inferExpression resolvedExpression
            checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType inferredType
      ExprRepeatedArray element count => do
        resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables expectedType)
        case resolvedExpectedType of
          TcArrayType expectedElementType _ => do
            checkExpression expectedElementType (assert_smaller resolvedExpression element)
            repeatCount <- evalConstExprNat count
            checkRepeatedElementTypeIsCopyable element.astInfo.span repeatCount expectedElementType
            let repeatedArrayType = TcArrayType expectedElementType repeatCount
            recordExpressionType expressionInfo.nodeId repeatedArrayType
            checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType repeatedArrayType
          _ => do
            inferredType <- inferExpression resolvedExpression
            checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType inferredType
      ExprBlock block => do
        blockType <- checkBlockAgainstExpectedType expectedType block
        recordExpressionType expressionInfo.nodeId blockType
      -- An expected type that still holds an open general variable is not passed into the
      -- branches: checking them in turn would fix that variable to the first branch's type,
      -- where a join finds the type they share (for functions, with the least effect that
      -- allows them all).
      ExprIf ifNode => do
        expectedTypeIsKnown <- typeHoldsNoOpenGeneralVariable expectedType
        if expectedTypeIsKnown
          then do
            ifType <- checkClassicalIfAgainstExpectedType expectedType expressionInfo ifNode
            recordExpressionType expressionInfo.nodeId ifType
          else do
            inferredType <- inferExpression resolvedExpression
            checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType inferredType
      -- As without an expected type, the body must be `()` or `!`, a loop without a break is
      -- `!`, and the path after a loop that no break lets finish has diverged. As for an `if`,
      -- an expected type that still holds an open general variable is not passed into the
      -- break values, which are then joined.
      ExprLoop loopBody => do
        expectedTypeIsKnown <- typeHoldsNoOpenGeneralVariable expectedType
        if expectedTypeIsKnown
          then do
            checkerStateBeforeLoop <- get
            let pathDivergedBeforeLoop = checkerStateBeforeLoop.inferenceState.currentPathDiverges
            let enclosingLoopHadBreakThatLetsItFinish = checkerStateBeforeLoop.inferenceState.innermostLoopHasBreakThatLetsItFinish
            setInnermostLoopHasBreakThatLetsItFinish False
            pushEnclosingLoop (ValueLoopWithExpectedType expectedType False)
            bodyType <- inferBlockType loopBody
            checkAssignabilityAndRecordCoercions (blockTailSpanOrBlockSpan loopBody) (blockTailNodeIdOrBlockNodeId loopBody) TcUnitType bodyType
            checkerStateAfterBody <- get
            popEnclosingLoop
            setInnermostLoopHasBreakThatLetsItFinish enclosingLoopHadBreakThatLetsItFinish
            case checkerStateAfterBody.inferenceState.enclosingLoops of
              ValueLoopWithExpectedType _ aBreakHasBeenSeen :: _ => do
                setCurrentPathDiverges (pathDivergedBeforeLoop || not checkerStateAfterBody.inferenceState.innermostLoopHasBreakThatLetsItFinish)
                recordExpressionType expressionInfo.nodeId (if aBreakHasBeenSeen then expectedType else TcNeverType)
              _ => unreachable __FILE__ {function = "checkExpression"} {reason = "the loop's own ValueLoopWithExpectedType is not the innermost enclosing loop after its body"}
          else do
            inferredType <- inferExpression resolvedExpression
            checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType inferredType
      ExprUnary (MkAstNode _ _ (UnaryBorrow borrowKind)) operand => do
        maybeExpectedOperandType <- expectedTypeOfBorrowedOperand expectedType operand
        case maybeExpectedOperandType of
          Just expectedOperandType => do
            checkExpression expectedOperandType (assert_smaller resolvedExpression operand)
            referenceType <- typeBorrow expressionInfo.span borrowKind expectedOperandType
            recordExpressionType expressionInfo.nodeId referenceType
            checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType referenceType
          Nothing => do
            inferredType <- inferExpression resolvedExpression
            checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType inferredType
      ExprUnary (MkAstNode _ _ UnaryNegate) _ => do
        negationType <- inferExpressionGivingExpectedTypeToOpenType expectedType resolvedExpression
        checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType negationType
      ExprUnary (MkAstNode _ _ UnaryLogicalNot) _ => do
        logicalNotType <- inferExpressionGivingExpectedTypeToOpenType expectedType resolvedExpression
        checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType logicalNotType
      ExprMatch _ => notImplemented __FILE__ {function = "checkExpression"} {feature = "match"}
      -- Only this arm types a place, so it alone can reborrow one. A local's name or a call
      -- is reached through no reference, so the reborrow check accepts it. Both types are
      -- resolved before the assignability check, which may fix an open one.
      _ => do
        inferredType <- inferExpression resolvedExpression
        resolvedInferredType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables inferredType)
        resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughFixedVariables expectedType)
        checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType inferredType
        case (resolvedInferredType, resolvedExpectedType) of
          (TcReferenceType _ _, TcReferenceType expectedBorrowKind _) => do
            recordReborrowOfExclusiveReference expressionInfo.nodeId
            when (expectedBorrowKind == MutableBorrow) $ do
              referenceTypesReborrowedThrough <- referenceTypesToReachPlace resolvedExpression
              checkMutableBorrowThroughReferences expressionInfo.span referenceTypesReborrowedThrough
          _ => pure ()

  ||| Checks an array length, a repeat count or a qubit count against `usize`. A length of
  ||| another type is IncorrectArrayLengthType instead of TypeMismatch. A block, an `if` and a
  ||| `loop` pass `usize` on to each value they may produce, as in Rust, so a value of another
  ||| type is a TypeMismatch where it is written: at `N` in `[0; { N }]`.
  export
  checkArrayLengthExpression : (lengthExpression : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) ()
  checkArrayLengthExpression lengthExpression@(MkAstNode lengthInfo _ lengthNode) =
    case lengthNode of
      ExprBlock _ => checkExpression (TcPrimitiveType TypPrimUsize) lengthExpression
      ExprIf _ => checkExpression (TcPrimitiveType TypPrimUsize) lengthExpression
      ExprLoop _ => checkExpression (TcPrimitiveType TypPrimUsize) lengthExpression
      ExprMatch _ => notImplemented __FILE__ {function = "checkArrayLengthExpression"} {feature = "match"}
      _ => do
        lengthType <- inferExpression lengthExpression
        checkArrayLengthType lengthInfo.span lengthType

  ||| The value of an array length or a repeat count, checked, evaluated and memoized in
  ||| `constExprs` the first time it is asked for. The check runs in an isolated const context,
  ||| since the length may stand in the middle of a body, and commits the types that the const
  ||| rules and the evaluation then read. Evaluation blocks on a constant whose value is not
  ||| known yet and on a `const fn` whose body is not checked yet. A blocked attempt is
  ||| rolled back whole, with its committed types and memoized lengths.
  export
  evalConstExprNat : Expr ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) Nat
  evalConstExprNat lengthExpression@(MkAstNode lengthInfo _ _) = do
    checkerStateBeforeCheck <- get
    case lookup lengthInfo.nodeId checkerStateBeforeCheck.constExprs of
      Just memoizedLength => pure memoizedLength
      Nothing => do
        checkInIsolatedConstContext (checkArrayLengthExpression lengthExpression)
        checkerState <- get
        lengthValue <- lift (evaluateConstantExpression checkerState lengthExpression)
        case lengthValue of
          ConstInteger integerValue => do
            let arrayLength = integerToNat integerValue
            modify $ \currentState => { constExprs := insert lengthInfo.nodeId arrayLength currentState.constExprs } currentState
            pure arrayLength
          _ => unreachable __FILE__ {function = "evalConstExprNat"} {reason = "an expression checked against usize evaluates to an integer"}

  ||| Checks a written type, such as that of a parameter, a result, a constant, a `let`
  ||| annotation or a cast's target, with every type inside it. A slice type `[T]` has no
  ||| length known at compile time, so it is UnsizedValue anywhere but behind a reference:
  ||| `&[T]` carries both a pointer to its first element and its length. `affine` is
  ||| UnsupportedFeature, and a function type whose result holds a reference is
  ||| AmbiguousReturnedReference when its parameter types hold two or more references.
  export
  checkWrittenTypeIsSizedAndSupported : ResolvedTy -> StateT TypeCheckerState (Either CheckFailure) ()
  checkWrittenTypeIsSizedAndSupported writtenType = walk False writtenType
    where
      walk : (unsizedAllowed : Bool) -> ResolvedTy -> StateT TypeCheckerState (Either CheckFailure) ()
      walk unsizedAllowed typeAstNode@(MkAstNode astInfo metadata typeNode) =
        case typeNode of
          TyPrimitive primitiveName => pure ()
          TyPath typePath => notImplemented __FILE__ {function = "checkWrittenTypeIsSizedAndSupported"} {feature = "structs, enums or qenums"}
          TyUnit => pure ()
          TyParenthesized innerType => unreachable __FILE__ {function = "checkWrittenTypeIsSizedAndSupported"} {reason = "parenthesized types should have been removed during the desugaring phase."}
          TyTuple elementTypes => traverse_ (\element => walk False (assert_smaller typeNode element)) elementTypes
          TyArray elementType sizeExpression => walk False (assert_smaller typeNode elementType)
          TySlice elementType =>
            if unsizedAllowed
              then walk False (assert_smaller typeNode elementType)
              else do
                leafType <- writtenLeafTypeM (\lengthExpression => evalConstExprNat (assert_smaller typeNode lengthExpression)) typeAstNode
                liftTypeError (UnsizedValue leafType astInfo.span)
          TyReference borrowKind referencedType => walk True (assert_smaller typeNode referencedType)
          TyQualified (MkAstNode qualifierInfo _ quantumUsageQualifier) qualifiedType =>
            case quantumUsageQualifier of
              QuantumUsageAffine => liftTypeError (UnsupportedFeature "affine" qualifierInfo.span)
              QuantumUsageLinear => walk unsizedAllowed (assert_smaller typeNode qualifiedType)
          -- A result holding a reference borrows from a parameter, chosen by elision as in
          -- Rust; with two or more references in the parameter types, none can be chosen.
          -- With none in them, where Rust rejects the result, it must reach something that
          -- outlives the call, such as a constant: that is pass C's check.
          TyFunction functionEffect functionParameters returnType => do
            traverse_ (\parameter => walk False (assert_smaller typeNode parameter.nodeValue.parameterType)) functionParameters
            traverse_ (\result => walk False (assert_smaller typeNode result)) returnType
            case returnType of
              Nothing => pure ()
              Just writtenResultType =>
                when (countReferencesInWrittenType writtenResultType > 0 &&
                      sum (map (\parameter => countReferencesInWrittenType parameter.nodeValue.parameterType) functionParameters) >= 2) $
                  liftTypeError (AmbiguousReturnedReference writtenResultType.astInfo.span)

  ||| The qualifiers and the initializer marker are checked before the initializer. With an
  ||| annotation, the initializer is checked against it; without one, the initializer's type
  ||| is inferred, and left open by openTypeIfNever when the initializer never finishes. A
  ||| binding without an initializer takes its annotation, or else a fresh general variable
  ||| that later uses may constrain.
  checkLetStatement : LetBindingNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
  checkLetStatement (MkLetBindingNode letQualifiers letPattern letTypeAnnotation letInitializer) = do
    traverse_ (checkStageOneLetQualifier letPattern.astInfo.nodeId) letQualifiers
    traverse_ checkStageOneInitializerMarker letInitializer
    annotatedType <- for letTypeAnnotation $ \typeAnnotation => do
      checkWrittenTypeIsSizedAndSupported (assert_smaller letTypeAnnotation typeAnnotation)
      leafTypeToTcType <$> writtenLeafTypeM (\lengthExpression => evalConstExprNat (assert_smaller letTypeAnnotation lengthExpression)) typeAnnotation
    bindingType <-
      case (annotatedType, letInitializer) of
        (Just expectedType, Just initializer) => do
          checkExpression expectedType (assert_smaller letInitializer initializer.initializerValue)
          pure expectedType
        -- A range index yields an unsized slice, which a local cannot hold: it must be
        -- used through a reference.
        (Nothing, Just initializer) => do
          initializerType <- inferExpression (assert_smaller letInitializer initializer.initializerValue)
          checkUnaryOperationsWhereTypeIsExpected False initializer.initializerValue
          checkValueTypeHoldsNoSliceByValue initializer.initializerValue.astInfo.span initializerType
          liftInferenceOperationIntoTypeChecker (openTypeIfNever letPattern.astInfo.span initializerType)
        (Just expectedType, Nothing) => pure expectedType
        (Nothing, Nothing) => liftInferenceOperationIntoTypeChecker (freshTypeVariable letPattern.astInfo.span AnyTypeDomain)
    referenceTypesToReachInitializer <-
      case letInitializer of
        Just initializer => referenceTypesToReachPlace initializer.initializerValue
        Nothing => pure []
    recordLetPatternType referenceTypesToReachInitializer letPattern bindingType
    liftInferenceOperationIntoTypeChecker (moveOpenAnyTypeDomainVariableSpansToLetPattern letPattern.astInfo.span bindingType)

  ||| The type of the place an assignment target names. Each of the target's components is
  ||| typed once, so an indexed target is never duplicated. A dereference target `*e` names
  ||| the place the dereference rule gives `*e`, so a qbit reference is
  ||| DereferenceOfQbitReference there too.
  typeAssignmentTargetPlace : (targetSpan : SourceSpan) -> AssignmentTargetNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  typeAssignmentTargetPlace targetSpan targetNode =
    case targetNode of
      AssignTargetName (MkAstNode _ _ resolvedName) => inferNameType targetSpan resolvedName.nameNodeSymbolId
      AssignTargetIndex indexedObject index => do
        indexedType <- inferExpression indexedObject
        indexType <- inferExpression index
        typeIndexing targetSpan indexedType index indexType
      AssignTargetTupleIndex tupleObject indexText => do
        componentIndex <- tupleComponentIndex tupleObject.astInfo.span indexText
        tupleType <- inferExpression tupleObject
        typeTupleIndexing targetSpan tupleType componentIndex
      AssignTargetField targetObject fieldName => do
        _ <- inferExpression targetObject
        liftTypeError (UnknownMember fieldName.nodeValue.nameNodeText fieldName.astInfo.span)
      AssignTargetDereference targetReference => do
        referenceType <- inferExpression targetReference
        typeDereference targetSpan referenceType

  ||| `target = value` checks the value against the place's type, so the value may be
  ||| coerced; as in Rust, the place may not be an unsized slice, since the value is stored
  ||| in it. `target op= value` reads and writes one place: the operator's rule applies to
  ||| the place's type and the value, which may be a shared reference to a primitive. The
  ||| rule's result is never a reference, so a place that is a shared reference to a
  ||| primitive cannot take it: `r += 1` with `r: &i32` is InvalidBinaryOperands on `&i32`.
  ||| As in Rust, the value runs before the target, unless it is the value of a compound
  ||| assignment and is a reference: the target then runs first. The target is always typed
  ||| first, so that the value can be checked against the place's type. Once the target is typed,
  ||| checkAssignmentTargetIsPartOfLocalOrParameter reports a target that is, or is part of,
  ||| a constant or a function, and checkWriteThroughReferencesBeforeValue reports a write
  ||| through a known qbit reference, one whose referent holds a qubit, directly or behind
  ||| other references, as AssignmentThroughQbitReference, and records the write check for
  ||| writeback while a referent's type is still open. Otherwise checkWriteThroughReferences
  ||| runs after the value, and also reports a write through any other shared reference as
  ||| AssignmentThroughSharedReference. Whether the place is initialized, mutable or holds an
  ||| unconsumed qubit is pass C's check.
  checkAssignmentStatement : (statementSpan : SourceSpan) -> AssignmentNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
  checkAssignmentStatement statementSpan (MkAssignmentNode (MkAstNode targetInfo _ targetNode) (MkAstNode _ _ assignmentOperator) assignmentValue) = do
    placeType <- typeAssignmentTargetPlace targetInfo.span targetNode
    referenceTypesWrittenThrough <- referenceTypesWrittenThroughToReachAssignmentTarget targetNode
    checkAssignmentTargetIsPartOfLocalOrParameter targetInfo.span targetNode referenceTypesWrittenThrough
    writeCheckRecordedForWriteback <- checkWriteThroughReferencesBeforeValue targetInfo.span referenceTypesWrittenThrough
    case assignmentOperator of
      AssignValue => do
        checkValueTypeHoldsNoSliceByValue targetInfo.span placeType
        checkExpression placeType assignmentValue
      AssignAdd => checkCompoundAssignment BinaryAdd placeType
      AssignSubtract => checkCompoundAssignment BinarySubtract placeType
      AssignMultiply => checkCompoundAssignment BinaryMultiply placeType
      AssignDivide => checkCompoundAssignment BinaryDivide placeType
      AssignRemainder => checkCompoundAssignment BinaryRemainder placeType
      AssignBitAnd => checkCompoundAssignment BinaryBitAnd placeType
      AssignBitOr => checkCompoundAssignment BinaryBitOr placeType
      AssignBitXor => checkCompoundAssignment BinaryBitXor placeType
      AssignShiftLeft => checkCompoundAssignment BinaryShiftLeft placeType
      AssignShiftRight => checkCompoundAssignment BinaryShiftRight placeType
    unless writeCheckRecordedForWriteback $
      checkWriteThroughReferences targetInfo.span referenceTypesWrittenThrough
    where
      checkCompoundAssignment : BinaryOperator -> (placeType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
      checkCompoundAssignment binaryOperator placeType = do
        valueType <- inferExpression assignmentValue
        checkUnaryOperationsWhereTypeIsExpected False assignmentValue
        checkCompoundAssignmentOperands (show assignmentOperator) binaryOperator statementSpan placeType valueType

  ||| A statement may decide the operand types of operations before it, as `let d: [i32; 0] =
  ||| v;` does for an earlier `v[i] + 1`, so they are completed after it.
  checkStatement : Statement ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
  checkStatement (MkAstNode statementAstInfo (MkProvenanceMetadata provenance) statementNode) = do
    case statementNode of
      StatementLet letBinding => checkLetStatement letBinding
      StatementAssignment assignment => checkAssignmentStatement statementAstInfo.span assignment
      -- A value discarded by `;` is still held by value until it is dropped, so it may not be
      -- an unsized slice: `a[1..3];` is rejected.
      StatementSemiExpression statementExpression => do
        statementType <- inferExpression statementExpression
        checkValueTypeHoldsNoSliceByValue statementExpression.astInfo.span statementType
      -- A block-like expression without `;` before the end of its block must be `()` or `!`, as in Rust.
      StatementExpression statementExpression => checkExpression TcUnitType statementExpression
    completePendingOperations

checkBlock : Block ResolvedAstPhase ->  StateT TypeCheckerState (Either CheckFailure) ()
checkBlock (MkAstNode blockAstInfo (MkProvenanceMetadata provenance) (MkBlockNode blockInnerDocs blockStatements finalExpression)) = do
  traverse_ checkStatement blockStatements
  traverse_ (\finalExpressionNode => ignore (inferExpression finalExpressionNode)) finalExpression

--------------------------------------------------------------------------------
-- Pass B: function bodies and const initializers
--------------------------------------------------------------------------------

||| Checks a function's body from an empty inference state, with `return` checked against
||| the return type pass A recorded, then runs writeback. The body of a `const fn` must also
||| be const-eligible, whether or not it is ever called. The function is then added to
||| checkedBodies, so constant evaluation may run every `const fn` in that set.
checkFunctionBody : FunctionDeclarationNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
checkFunctionBody
    (MkFunctionDeclarationNode
      functionDocs
      functionAttributes
      functionVisibility
      functionConstness
      functionEffect
      functionName
      functionParameters
      returnType
      supportClause
      contractClauses
      functionBody
    ) = do
  let functionSymbolId = functionName.nodeValue.nameNodeSymbolId
  checkerState <- get
  case map (.symbolType) (lookup functionSymbolId checkerState.typeTables.symbols) of
    Just (ResolvedType (LeafFunctionType _ _ parameterTypes functionResultType)) => do
      modify $ \currentState => { inferenceState := { enclosingFunctionReturnType := Just functionResultType } emptyInferenceState } currentState
      traverse_ checkConstantNamedParameter (zip functionParameters parameterTypes)
      checkBlock functionBody
      writeBackInferenceResults
      checkerStateAfterWriteback <- get
      when (isJust functionConstness) $
        case checkConstEligibilityOfBlock checkerStateAfterWriteback.typeTables checkerStateAfterWriteback.topLevelItems functionBody of
          Left typeError => liftTypeError typeError
          Right () => pure ()
      modify $ \currentState => { checkedBodies := insert functionSymbolId currentState.checkedBodies } currentState
    Just TypeNotYetResolved => blocked functionSymbolId
    _ => unreachable __FILE__ {function = "checkFunctionBody"} {reason = "pass A records a function type for every function"}
  where
    -- Pass A records types only for real parameters. A parameter whose name resolved to
    -- a constant is a constant pattern, checked against the parameter's written type.
    checkConstantNamedParameter : (AstNode ResolvedAstPhase (FunctionParameterNode ResolvedAstPhase), LeafType) -> StateT TypeCheckerState (Either CheckFailure) ()
    checkConstantNamedParameter (MkAstNode _ _ parameterNode, parameterType) =
      case parameterNode of
        NormalParameter _ _ (MkAstNode parameterNameInfo _ parameterName) _ => do
          checkerState <- get
          case map (.symbolKind) (lookup parameterName.nameNodeSymbolId checkerState.typeTables.symbols) of
            Just SymbolConstant => checkConstantPattern parameterNameInfo.span parameterName.nameNodeSymbolId (leafTypeToTcType parameterType)
            Just _ => pure ()
            Nothing => unreachable __FILE__ {function = "checkFunctionBody"} {reason = "a parameter name's symbol is not in the symbol table"}
        ReceiverParameter _ _ => notImplemented __FILE__ {function = "checkFunctionBody"} {feature = "receiver parameters"}

||| Checks a const item's initializer against its declared type from an empty inference
||| state, outside any function, then runs writeback. The initializer must be const-eligible
||| and is then evaluated, and its value recorded, whether or not the constant is ever used.
||| Evaluation blocks on a constant without a recorded value and on a `const fn` that is not
||| in checkedBodies, but only when it reaches them.
checkConstInitializer : ConstDeclarationNode ResolvedAstPhase ->  StateT TypeCheckerState (Either CheckFailure) ()
checkConstInitializer (MkConstDeclarationNode constDocs constVisibility constName constType constValue) = do
  let constSymbolId = constName.nodeValue.nameNodeSymbolId
  checkerState <- get
  case map (.symbolType) (lookup constSymbolId checkerState.typeTables.symbols) of
    Just (ResolvedType constLeafType) => do
      modify $ \currentState => { inferenceState := emptyInferenceState } currentState
      checkExpression (leafTypeToTcType constLeafType) constValue
      writeBackInferenceResults
      checkerStateAfterWriteback <- get
      evaluatedConstValue <- lift (evaluateConstantExpression checkerStateAfterWriteback constValue)
      recordConstValue constSymbolId constLeafType evaluatedConstValue
    Just TypeNotYetResolved => blocked constSymbolId
    _ => unreachable __FILE__ {function = "checkConstInitializer"} {reason = "pass A records a type for every constant"}

export
checkBody : ResolvedItem -> StateT TypeCheckerState (Either CheckFailure) ()
checkBody (MkAstNode itemInfo metadata item) = do
  case item of
      ItemModule declaration => notImplemented __FILE__ {function = "checkBody"} {feature = "ItemModule"}
      ItemUse declaration => notImplemented __FILE__ {function = "checkBody"} {feature = "ItemUse"}
      ItemConst declaration => checkConstInitializer declaration
      ItemEnum declaration => notImplemented __FILE__ {function = "checkBody"} {feature = "ItemEnum"}
      ItemQEnum declaration => notImplemented __FILE__ {function = "checkBody"} {feature = "ItemQEnum"}
      ItemStruct declaration => notImplemented __FILE__ {function = "checkBody"} {feature = "ItemStruct"}
      ItemImpl declaration => notImplemented __FILE__ {function = "checkBody"} {feature = "ItemImpl"}
      ItemFunction declaration => checkFunctionBody declaration

