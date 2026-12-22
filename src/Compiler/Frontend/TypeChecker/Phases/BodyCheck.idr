module Compiler.Frontend.TypeChecker.Phases.BodyCheck

import Compiler.Helper
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.SortedSet

import Control.Monad.State
import Compiler.Frontend.Resolver.Data
import Compiler.Frontend.TypeChecker.ConstRules
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Helper
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.Phases.ConstEval
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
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
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.CallRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.BuiltinCallRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ControlFlowRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.BindingRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Writeback

%default total

isPreludeParamFunction : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) Bool
isPreludeParamFunction (MkAstNode calleeInfo calleeMetadata (ExprName (MkAstNode nameInfo nameMetadata calleeName))) = do
  checkerState <- get
  case lookup calleeName.nameNodeSymbolId checkerState.typeTables.symbols of
    Just symbolInfo =>
      case symbolInfo.origin of
        PreludeSymbol => pure (symbolInfo.declaredName == "Param")
        _ => pure False
    Nothing => pure False
isPreludeParamFunction _ = pure False

isPreludeFunction : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) Bool
isPreludeFunction (MkAstNode calleeInfo calleeMetadata (ExprName (MkAstNode nameInfo nameMetadata calleeName))) = do
  checkerState <- get
  case lookup calleeName.nameNodeSymbolId checkerState.typeTables.symbols of
    Just symbolInfo =>
      case symbolInfo.origin of
        PreludeSymbol => pure True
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
||| the body. The body's inference state and return type are then put back.
export
checkInIsolatedConstContext : StateT TypeCheckerState (Either CheckFailure) a -> StateT TypeCheckerState (Either CheckFailure) a
checkInIsolatedConstContext checkConstantExpression = do
  checkerStateOfEnclosingBody <- get
  modify $ \currentState => { enclosingFunctionReturnType := Nothing, inferenceState := emptyInferenceState } currentState
  checkResult <- checkConstantExpression
  writeBackInferenceResults
  modify $ \currentState =>
    { enclosingFunctionReturnType := checkerStateOfEnclosingBody.enclosingFunctionReturnType
    , inferenceState := checkerStateOfEnclosingBody.inferenceState
    } currentState
  pure checkResult

--------------------------------------------------------------------------------
-- Pass B: expressions and statements
--------------------------------------------------------------------------------

mutual
  ||| Infers an expression's type and records it for the expression's node. An expression
  ||| of type `!` never finishes, so the path through it has diverged, as in Rust.
  inferExpression : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferExpression (MkAstNode expressionInfo expressionMetadata expressionNode) = do
    expressionType <- inferExpressionNodeType expressionInfo expressionNode
    recordExpressionType expressionInfo.nodeId expressionType
    case expressionType of
      TcNeverType => setCurrentPathDiverges True
      _ => pure ()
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
      ExprTuple elements => TcTupleType <$> traverse inferSizedNestedExpression elements
      -- An empty array gets a general element variable, which an expected type or a
      -- later use may solve. Otherwise the elements' types are joined, so a mismatch
      -- is reported at the first element that does not fit the ones before it.
      ExprArray elements =>
        case elements of
          [] => do
            elementType <- liftInferenceOperationIntoTypeChecker (freshTypeVariable expressionInfo.span AnyTypeDomain)
            pure (TcArrayType elementType 0)
          firstElement :: remainingElements => do
            firstElementType <- inferSizedNestedExpression firstElement
            joinedElementType <-
              foldlM
                (\joinedElementType, element => do
                  elementType <- inferSizedNestedExpression element
                  joinTypes element.astInfo.span joinedElementType elementType)
                firstElementType
                remainingElements
            pure (TcArrayType joinedElementType (length elements))
      ExprRepeatedArray element count => do
        elementType <- inferSizedNestedExpression element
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
              referenceTypesBorrowedThrough <- referenceTypesWrittenThroughToReachPlace operand
              checkMutableBorrowThroughReferences expressionInfo.span referenceTypesBorrowedThrough
            pure referenceType
          (UnaryDereference, _) => do
            operandType <- inferNestedExpression operand
            typeDereference expressionInfo.span operandType
      -- The right operand of `&&` and `||` may not run, so, as in Rust, the path after the
      -- operator has diverged only when it had diverged after the left operand.
      ExprBinary (MkAstNode _ _ binaryOperator) left right => do
        leftType <- inferNestedExpression left
        checkerStateAfterLeftOperand <- get
        let pathDivergedAfterLeftOperand = checkerStateAfterLeftOperand.inferenceState.currentPathDiverges
        rightType <- inferNestedExpression right
        when (binaryOperator `elem` [BinaryLogicalAnd, BinaryLogicalOr]) $
          setCurrentPathDiverges pathDivergedAfterLeftOperand
        case binaryOperator of
          BinaryAdd => typeArithmeticOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinarySubtract => typeArithmeticOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinaryMultiply => typeArithmeticOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinaryDivide => typeArithmeticOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinaryRemainder => typeArithmeticOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinaryBitAnd => typeBitwiseOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinaryBitOr => typeBitwiseOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinaryBitXor => typeBitwiseOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinaryLogicalAnd => typeLogicalOperation binaryOperator expressionInfo.span leftType rightType
          BinaryLogicalOr => typeLogicalOperation binaryOperator expressionInfo.span leftType rightType
          BinaryEqual => typeComparisonOperation binaryOperator expressionInfo.span leftType rightType
          BinaryNotEqual => typeComparisonOperation binaryOperator expressionInfo.span leftType rightType
          BinaryGreater => typeComparisonOperation binaryOperator expressionInfo.span leftType rightType
          BinaryGreaterEqual => typeComparisonOperation binaryOperator expressionInfo.span leftType rightType
          BinaryLess => typeComparisonOperation binaryOperator expressionInfo.span leftType rightType
          BinaryLessEqual => typeComparisonOperation binaryOperator expressionInfo.span leftType rightType
          BinaryShiftLeft => typeShiftOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
          BinaryShiftRight => typeShiftOperation (show binaryOperator) binaryOperator expressionInfo.span leftType rightType
      -- As in Rust, both endpoints have one type, the range's element type: the end is
      -- checked against the start's type. Endpoints may have any type; `for` and
      -- indexing constrain it where the range is used. The parser rejects `a..=` and
      -- `..=` without an end, so an inclusive operator always has one. A range holds its
      -- endpoints by value, and checking the end may still make an open start's type a slice.
      ExprRange maybeStart (MkAstNode _ _ rangeOperator) maybeEnd =>
        case (maybeStart, maybeEnd) of
          (Just start, Just end) => do
            startType <- inferSizedNestedExpression start
            resolvedStartType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences startType)
            case resolvedStartType of
              -- A start of type `!` never produces a value, so, as in Rust, the end alone
              -- gives the element type: `(return 1)..5` has the type of `5`.
              TcNeverType => do
                endType <- inferSizedNestedExpression end
                pure (TcRangeType (BoundedRange rangeOperator) endType)
              _ => do
                checkNestedExpression startType end
                checkValueTypeHoldsNoSliceByValue end.astInfo.span startType
                pure (TcRangeType (BoundedRange rangeOperator) startType)
          (Just start, Nothing) => do
            startType <- inferSizedNestedExpression start
            pure (TcRangeType FromRange startType)
          (Nothing, Just end) => do
            endType <- inferSizedNestedExpression end
            pure (TcRangeType (ToRange rangeOperator) endType)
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
      ExprIf ifNode => inferClassicalIfType ifNode
      ExprQIf ifNode => notImplemented __FILE__ {function = "inferExpression"} {feature = "qif"}
      ExprSIf ifNode => notImplemented __FILE__ {function = "inferExpression"} {feature = "sif"}
      ExprMatch matchNode => notImplemented __FILE__ {function = "inferExpression"} {feature = "match"}
      ExprQMatch matchNode => notImplemented __FILE__ {function = "inferExpression"} {feature = "qmatch"}
      ExprSMatch matchNode => notImplemented __FILE__ {function = "inferExpression"} {feature = "smatch"}
      -- A `loop` has the join of the values of its reachable breaks, `()` for a bare `break`.
      -- With no reachable break it never finishes: it is `!` and the path after it has
      -- diverged. Its body must be `()` or `!`, as in Rust. Reachability is measured from the
      -- loop's start, so an unreachable loop still has its own type, as an unreachable block does.
      ExprLoop loopBody => do
        checkerStateBeforeLoop <- get
        let pathDivergedBeforeLoop = checkerStateBeforeLoop.inferenceState.currentPathDiverges
        let enclosingBlockStartedOnDivergedPathBeforeLoop = checkerStateBeforeLoop.inferenceState.enclosingBlockStartedOnDivergedPath
        setEnclosingBlockStartedOnDivergedPath False
        setCurrentPathDiverges False
        pushEnclosingLoop (ValueLoop Nothing)
        bodyType <- inferBlockType loopBody
        isAssignableTo (blockTailSpanOrBlockSpan loopBody) (blockTailNodeIdOrBlockNodeId loopBody) bodyType TcUnitType
        checkerStateAfterBody <- get
        popEnclosingLoop
        setEnclosingBlockStartedOnDivergedPath enclosingBlockStartedOnDivergedPathBeforeLoop
        case checkerStateAfterBody.inferenceState.enclosingLoops of
          ValueLoop (Just joinedBreakValueType) :: _ => do
            setCurrentPathDiverges pathDivergedBeforeLoop
            pure joinedBreakValueType
          ValueLoop Nothing :: _ => do
            setCurrentPathDiverges True
            pure TcNeverType
          _ => unreachable __FILE__ {function = "inferExpression"} {reason = "the loop's own ValueLoop is not the innermost enclosing loop after its body"}
      -- A `while` body may run zero times, so the loop diverges only when its condition does,
      -- as in Rust. Its body must be `()` or `!`, and a `break` inside it takes no value.
      ExprWhile whileCondition whileBody => do
        checkCondition "while" whileCondition
        checkerStateAfterCondition <- get
        let pathDivergedAfterCondition = checkerStateAfterCondition.inferenceState.currentPathDiverges
        pushEnclosingLoop UnitLoop
        bodyType <- inferBlockType whileBody
        isAssignableTo (blockTailSpanOrBlockSpan whileBody) (blockTailNodeIdOrBlockNodeId whileBody) bodyType TcUnitType
        popEnclosingLoop
        setCurrentPathDiverges pathDivergedAfterCondition
        pure TcUnitType
      -- The iterated value is held by value. As with `while`, the body may run zero times,
      -- so the loop diverges only when its iterable does. Its body must be `()` or `!`,
      -- and a `break` inside it takes no value.
      ExprFor forPattern iterable forBody => do
        iterableType <- inferSizedNestedExpression iterable
        checkerStateAfterIterable <- get
        let pathDivergedAfterIterable = checkerStateAfterIterable.inferenceState.currentPathDiverges
        elementType <- forLoopElementType iterable.astInfo.span iterableType
        recordLetPatternType forPattern elementType
        pushEnclosingLoop UnitLoop
        bodyType <- inferBlockType forBody
        isAssignableTo (blockTailSpanOrBlockSpan forBody) (blockTailNodeIdOrBlockNodeId forBody) bodyType TcUnitType
        popEnclosingLoop
        setCurrentPathDiverges pathDivergedAfterIterable
        pure TcUnitType
      -- A `break` never finishes, so it is `!`. It is reached when the path to it has not
      -- diverged, a block around it inside the loop included, and its value finishes. Only
      -- a reached break's value, `()` when it has none, joins the innermost loop's break
      -- values; an unreachable break is still checked. A `while` or `for` takes no break
      -- value. In a `loop` checked against an expected type, a break whose path has not
      -- diverged has its value checked against that type instead, and a bare one has `()`
      -- checked against it at the `break`, as in Rust; an unreachable one is only typed.
      -- Post-parse validation lets a qalloc count jump to a loop or function around it. The
      -- count is a constant expression, checked outside both, so no jump may leave it.
      ExprBreak breakValue => do
        checkerStateBeforeBreak <- get
        let breakValueSpan = maybe expressionInfo.span (\value => value.astInfo.span) breakValue
        let pathDivergedBeforeBreak =
              checkerStateBeforeBreak.inferenceState.currentPathDiverges
                || checkerStateBeforeBreak.inferenceState.enclosingBlockStartedOnDivergedPath
        case checkerStateBeforeBreak.inferenceState.enclosingLoops of
          [] =>
            case checkerStateBeforeBreak.enclosingFunctionReturnType of
              Nothing => liftTypeError (InvalidConstantControlFlow "break" expressionInfo.span)
              Just _ => unreachable __FILE__ {function = "inferExpression"} {reason = "post-parse validation rejects a break outside a loop"}
          UnitLoop :: _ =>
            case breakValue of
              Nothing => pure TcNeverType
              Just _ => liftTypeError (BreakValueInUnitLoop expressionInfo.span)
          ValueLoopWithExpectedType expectedBreakValueType _ :: _ => do
            if pathDivergedBeforeBreak
              then do
                breakValueType <- maybe (pure TcUnitType) inferNestedExpression breakValue
                checkValueTypeHoldsNoSliceByValue breakValueSpan breakValueType
              else do
                case breakValue of
                  Just value => checkBreakValueAgainstLoopTypeUnlessItNeverFinishes expectedBreakValueType value
                  Nothing => isAssignableTo expressionInfo.span expressionInfo.nodeId TcUnitType expectedBreakValueType
                checkerStateAfterBreakValue <- get
                unless checkerStateAfterBreakValue.inferenceState.currentPathDiverges $ do
                  popEnclosingLoop
                  pushEnclosingLoop (ValueLoopWithExpectedType expectedBreakValueType True)
            pure TcNeverType
          ValueLoop _ :: _ => do
            breakValueType <- maybe (pure TcUnitType) inferNestedExpression breakValue
            checkValueTypeHoldsNoSliceByValue breakValueSpan breakValueType
            checkerStateAfterBreakValue <- get
            unless (pathDivergedBeforeBreak || checkerStateAfterBreakValue.inferenceState.currentPathDiverges) $
              case checkerStateAfterBreakValue.inferenceState.enclosingLoops of
                ValueLoop Nothing :: _ => do
                  popEnclosingLoop
                  pushEnclosingLoop (ValueLoop (Just breakValueType))
                ValueLoop (Just joinedBreakValueType) :: _ => do
                  newJoinedBreakValueType <- joinTypes breakValueSpan joinedBreakValueType breakValueType
                  popEnclosingLoop
                  pushEnclosingLoop (ValueLoop (Just newJoinedBreakValueType))
                _ => unreachable __FILE__ {function = "inferExpression"} {reason = "checking a break value changed the innermost enclosing loop"}
            pure TcNeverType
      ExprContinue => do
        checkerState <- get
        case (checkerState.inferenceState.enclosingLoops, checkerState.enclosingFunctionReturnType) of
          ([], Nothing) => liftTypeError (InvalidConstantControlFlow "continue" expressionInfo.span)
          ([], Just _) => unreachable __FILE__ {function = "inferExpression"} {reason = "post-parse validation rejects a continue outside a loop"}
          _ => pure TcNeverType
      ExprReturn returnValue => do
        checkerState <- get
        case checkerState.enclosingFunctionReturnType of
          Nothing => liftTypeError (InvalidConstantControlFlow "return" expressionInfo.span)
          -- Desugaring appends `return ();` to a body without a final expression, even when
          -- the body has already returned on every path. When it is unreachable, its `()` is
          -- recorded but not compared with the function's result type.
          Just returnLeafType => do
            let returnType = leafTypeToTcType returnLeafType
            case returnValue of
              Just value =>
                if isUnitValueOfDesugaredReturn value && checkerState.inferenceState.currentPathDiverges
                  then ignore (inferNestedExpression value)
                  else checkNestedExpression returnType value
              Nothing => isAssignableTo expressionInfo.span expressionInfo.nodeId TcUnitType returnType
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

      -- A break is reached only when its value finishes. The value is checked against the
      -- loop's expected type, so that it may be coerced. When that check fails, the value is
      -- typed again from the state before it, without the expected type: if it then never
      -- finishes, the break is not reached and constrains nothing, as a join leaves out such
      -- a value, so the failure is dropped. Otherwise the failure is reported. When typing it
      -- again blocks, it is not known yet whether the value finishes, so the whole check waits.
      checkBreakValueAgainstLoopTypeUnlessItNeverFinishes : TcType -> ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) ()
      checkBreakValueAgainstLoopTypeUnlessItNeverFinishes expectedBreakValueType breakValue = do
        checkerStateBeforeValue <- get
        case runStateT checkerStateBeforeValue (checkNestedExpression expectedBreakValueType breakValue) of
          Right (checkerStateAfterCheckedValue, ()) => put checkerStateAfterCheckedValue
          Left checkFailure =>
            case runStateT checkerStateBeforeValue (inferNestedExpression breakValue) of
              Right (checkerStateAfterInferredValue, inferredBreakValueType) =>
                if checkerStateAfterInferredValue.inferenceState.currentPathDiverges
                  then do
                    put checkerStateAfterInferredValue
                    checkValueTypeHoldsNoSliceByValue breakValue.astInfo.span inferredBreakValueType
                  else lift (Left checkFailure)
              Left (Blocked awaitedSymbol) => blocked awaitedSymbol
              Left (Failed _) => lift (Left checkFailure)

      -- A tuple or array element, a repeated element and a range endpoint are held by value.
      inferSizedNestedExpression : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) TcType
      inferSizedNestedExpression nestedExpression = do
        nestedExpressionType <- inferNestedExpression nestedExpression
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

  ||| A call of a declared function or of a function-typed value. The callee is typed first,
  ||| so a callee that cannot be called is reported before the argument count, and the
  ||| argument count before the arguments. Each argument is then checked against its
  ||| parameter's type, which may coerce it. A user function follows its declared owned and
  ||| reference parameters: it has no implicit borrowed form. The call has the function's
  ||| result type, and its CallResolution records the callee and how each argument is passed.
  ||| A builtin callee and a prelude function other than Param have their own call rules.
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

  ||| As in Rust, a block with a tail has the tail's type, even when the tail is unreachable.
  ||| A block without a tail is `!` when its path has diverged, and `()` otherwise. A block
  ||| starts on a path that has not diverged, so an unreachable block still has its own type;
  ||| a block that starts on a diverged path sets enclosingBlockStartedOnDivergedPath until it
  ||| ends, so the breaks inside it stay unreachable. The block produces its tail's value, so
  ||| the tail may not be an unsized slice.
  inferBlockType : Block ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferBlockType block@(MkAstNode _ _ (MkBlockNode _ blockStatements finalExpression)) = do
    checkerStateBeforeBlock <- get
    let pathDivergedBeforeBlock = checkerStateBeforeBlock.inferenceState.currentPathDiverges
    let enclosingBlockStartedOnDivergedPathBeforeBlock = checkerStateBeforeBlock.inferenceState.enclosingBlockStartedOnDivergedPath
    setEnclosingBlockStartedOnDivergedPath (enclosingBlockStartedOnDivergedPathBeforeBlock || pathDivergedBeforeBlock)
    setCurrentPathDiverges False
    traverse_ (\statement => checkStatement (assert_smaller block statement)) blockStatements
    blockType <-
      case finalExpression of
        Just tailExpression => do
          tailType <- inferExpression (assert_smaller block tailExpression)
          checkValueTypeHoldsNoSliceByValue tailExpression.astInfo.span tailType
          pure tailType
        Nothing => do
          checkerStateAfterStatements <- get
          pure (if checkerStateAfterStatements.inferenceState.currentPathDiverges then TcNeverType else TcUnitType)
    checkerStateAfterBlock <- get
    let blockDiverged = checkerStateAfterBlock.inferenceState.currentPathDiverges
    setEnclosingBlockStartedOnDivergedPath enclosingBlockStartedOnDivergedPathBeforeBlock
    setCurrentPathDiverges (pathDivergedBeforeBlock || blockDiverged)
    pure blockType

  checkCondition : (constructName : String) -> (condition : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) ()
  checkCondition constructName condition@(MkAstNode conditionInfo _ _) = do
    conditionType <- inferExpression condition
    checkConditionType constructName conditionInfo.span conditionInfo.nodeId conditionType

  ||| An `if` with an `else` joins the types of its branches, reporting a mismatch at the
  ||| else branch's value. Desugaring gives an `if` without `else` an `else { () }` block
  ||| marked DesugaredElseBlock. Such an `if` has type `()`, so its block must be `()` or
  ||| `!`, as in Rust. The path after the `if` has diverged when the condition diverged or
  ||| every branch did; an `if` without `else` may skip its block.
  inferClassicalIfType : ClassicalIfNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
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
        isAssignableTo (blockTailSpanOrBlockSpan ifThenBlock) (blockTailNodeIdOrBlockNodeId ifThenBlock) thenType TcUnitType
        setCurrentPathDiverges pathDivergedAfterCondition
        pure TcUnitType
      Just elseBranch => do
        setCurrentPathDiverges pathDivergedAfterCondition
        elseType <-
          case elseBranch of
            ElseBlock elseBlock => inferBlockType elseBlock
            ElseChainedIf (MkAstNode _ _ chainedIfNode) => inferClassicalIfType chainedIfNode
        checkerStateAfterElseBranch <- get
        let pathDivergedAfterElseBranch = checkerStateAfterElseBranch.inferenceState.currentPathDiverges
        setCurrentPathDiverges (pathDivergedAfterCondition || (pathDivergedAfterThenBlock && pathDivergedAfterElseBranch))
        joinTypes (elseBranchValueSpan elseBranch) thenType elseType

  ||| Checks a block against an expected type, as in Rust: the tail is checked against it, so
  ||| its value may be coerced and a mismatch is reported at the tail. A block without a tail
  ||| is `!` when its path has diverged and `()` otherwise, and that type is checked against
  ||| the expected one at the block. Returns the block's type: the expected type when the
  ||| block has a tail. The path is tracked as in inferBlockType.
  checkBlockAgainstExpectedType : (expected : TcType) -> Block ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  checkBlockAgainstExpectedType expectedType block@(MkAstNode blockInfo _ (MkBlockNode _ blockStatements finalExpression)) = do
    checkerStateBeforeBlock <- get
    let pathDivergedBeforeBlock = checkerStateBeforeBlock.inferenceState.currentPathDiverges
    let enclosingBlockStartedOnDivergedPathBeforeBlock = checkerStateBeforeBlock.inferenceState.enclosingBlockStartedOnDivergedPath
    setEnclosingBlockStartedOnDivergedPath (enclosingBlockStartedOnDivergedPathBeforeBlock || pathDivergedBeforeBlock)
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
          isAssignableTo blockInfo.span blockInfo.nodeId blockTypeWithoutTail expectedType
          pure blockTypeWithoutTail
    checkerStateAfterBlock <- get
    let blockDiverged = checkerStateAfterBlock.inferenceState.currentPathDiverges
    setEnclosingBlockStartedOnDivergedPath enclosingBlockStartedOnDivergedPathBeforeBlock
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
        ifType <- inferClassicalIfType ifNode
        isAssignableTo ifInfo.span ifInfo.nodeId ifType expectedType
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

  ||| Checks an expression against an expected type and records the expression's own
  ||| type. A literal, possibly under a unary minus, takes the expected primitive when
  ||| it can. A tuple checked against a tuple type of the same arity checks each element
  ||| against its component type, and has the expected type; an array checked against an
  ||| array type of the same length does the same with the element type. A repetition
  ||| checked against an array type checks its element against the element type. A block,
  ||| an `if` and a `loop` pass the expected type into each block's tail, each branch and
  ||| each reachable `break` value, as in Rust, so that each of them may be coerced; their
  ||| types are not joined. An `if` and a `loop` do so only when the expected type holds no
  ||| open general variable. A borrow of a new value checks that value against the type that
  ||| expectedTypeOfBorrowedOperand takes from the expected reference. Every other construct
  ||| is inferred and then checked with isAssignableTo. Every caller passes the expected type
  ||| of a coercion site (an argument, an annotated `let`, an assigned value, a returned
  ||| value, a `break` value) or of a part of one, so, as in Rust, a place checked against
  ||| an expected `&mut T` is implicitly reborrowed: `inc(rs[0])` borrows `&mut *rs[0]`. The
  ||| explicit borrow's rule applies to it: with `rs: &[&mut i32]` it is
  ||| MutableBorrowThroughSharedReference at the place, as `inc(&mut *rs[0])` is. The
  ||| place's own reference is the `&mut` that the expected type requires, so only the
  ||| references the place is reached through are checked. An expected type that is still
  ||| open when the place is checked does not reborrow it, as in Rust, where the place is
  ||| then moved; a move out of a place behind a reference is pass C's check.
  checkExpression : (expected : TcType) -> ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) ()
  checkExpression expectedType resolvedExpression@(MkAstNode expressionInfo expressionMetadata expressionNode) =
    case expressionNode of
      ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)) => do
        expectedPrimitive <- resolvedExpectedPrimitive expectedType
        literalType <- typeIntegerLiteral False expressionInfo rawLiteralText expectedPrimitive
        recordExpressionType expressionInfo.nodeId literalType
        isAssignableTo expressionInfo.span expressionInfo.nodeId literalType expectedType
      ExprLiteral (MkAstNode _ _ (LiteralFloatRaw rawLiteralText)) => do
        expectedPrimitive <- resolvedExpectedPrimitive expectedType
        literalType <- typeFloatLiteral expressionInfo.span rawLiteralText expectedPrimitive
        recordExpressionType expressionInfo.nodeId literalType
        isAssignableTo expressionInfo.span expressionInfo.nodeId literalType expectedType
      ExprUnary (MkAstNode _ _ UnaryNegate) (MkAstNode operandInfo _ (ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)))) => do
        expectedPrimitive <- resolvedExpectedPrimitive expectedType
        negatedLiteralType <- typeIntegerLiteral True expressionInfo rawLiteralText expectedPrimitive
        recordExpressionType expressionInfo.nodeId negatedLiteralType
        recordExpressionType operandInfo.nodeId negatedLiteralType
        isAssignableTo expressionInfo.span expressionInfo.nodeId negatedLiteralType expectedType
      ExprUnary (MkAstNode _ _ UnaryNegate) (MkAstNode operandInfo _ (ExprLiteral (MkAstNode _ _ (LiteralFloatRaw rawLiteralText)))) => do
        expectedPrimitive <- resolvedExpectedPrimitive expectedType
        negatedLiteralType <- typeFloatLiteral operandInfo.span rawLiteralText expectedPrimitive
        recordExpressionType expressionInfo.nodeId negatedLiteralType
        recordExpressionType operandInfo.nodeId negatedLiteralType
        isAssignableTo expressionInfo.span expressionInfo.nodeId negatedLiteralType expectedType
      ExprTuple elements => do
        resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences expectedType)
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
                isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType
          _ => do
            inferredType <- inferExpression resolvedExpression
            isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType
      ExprArray elements => do
        resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences expectedType)
        case resolvedExpectedType of
          TcArrayType expectedElementType expectedLength =>
            if expectedLength == length elements
              then do
                traverse_ (\element => checkExpression expectedElementType (assert_smaller resolvedExpression element)) elements
                recordExpressionType expressionInfo.nodeId resolvedExpectedType
              else do
                inferredType <- inferExpression resolvedExpression
                isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType
          _ => do
            inferredType <- inferExpression resolvedExpression
            isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType
      ExprRepeatedArray element count => do
        resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences expectedType)
        case resolvedExpectedType of
          TcArrayType expectedElementType _ => do
            checkExpression expectedElementType (assert_smaller resolvedExpression element)
            repeatCount <- evalConstExprNat count
            checkRepeatedElementTypeIsCopyable element.astInfo.span repeatCount expectedElementType
            let repeatedArrayType = TcArrayType expectedElementType repeatCount
            recordExpressionType expressionInfo.nodeId repeatedArrayType
            isAssignableTo expressionInfo.span expressionInfo.nodeId repeatedArrayType expectedType
          _ => do
            inferredType <- inferExpression resolvedExpression
            isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType
      ExprBlock block => do
        blockType <- checkBlockAgainstExpectedType expectedType block
        recordExpressionType expressionInfo.nodeId blockType
      -- An expected type that still holds an open general variable is not passed into the
      -- branches: checking them in turn would fix that variable to the first branch's type,
      -- where a join finds the type they share (with a function type, the weaker effect).
      ExprIf ifNode => do
        expectedTypeIsKnown <- typeHoldsNoOpenGeneralVariable expectedType
        if expectedTypeIsKnown
          then do
            ifType <- checkClassicalIfAgainstExpectedType expectedType expressionInfo ifNode
            recordExpressionType expressionInfo.nodeId ifType
          else do
            inferredType <- inferExpression resolvedExpression
            isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType
      -- As without an expected type, the body must be `()` or `!`, a loop without a reachable
      -- break never finishes, so it is `!` and the path after it has diverged, and reachability
      -- is measured from the loop's start. As for an `if`, an expected type that still holds
      -- an open general variable is not passed into the break values, which are then joined.
      ExprLoop loopBody => do
        expectedTypeIsKnown <- typeHoldsNoOpenGeneralVariable expectedType
        if expectedTypeIsKnown
          then do
            checkerStateBeforeLoop <- get
            let pathDivergedBeforeLoop = checkerStateBeforeLoop.inferenceState.currentPathDiverges
            let enclosingBlockStartedOnDivergedPathBeforeLoop = checkerStateBeforeLoop.inferenceState.enclosingBlockStartedOnDivergedPath
            setEnclosingBlockStartedOnDivergedPath False
            setCurrentPathDiverges False
            pushEnclosingLoop (ValueLoopWithExpectedType expectedType False)
            bodyType <- inferBlockType loopBody
            isAssignableTo (blockTailSpanOrBlockSpan loopBody) (blockTailNodeIdOrBlockNodeId loopBody) bodyType TcUnitType
            checkerStateAfterBody <- get
            popEnclosingLoop
            setEnclosingBlockStartedOnDivergedPath enclosingBlockStartedOnDivergedPathBeforeLoop
            case checkerStateAfterBody.inferenceState.enclosingLoops of
              ValueLoopWithExpectedType _ True :: _ => do
                setCurrentPathDiverges pathDivergedBeforeLoop
                recordExpressionType expressionInfo.nodeId expectedType
              ValueLoopWithExpectedType _ False :: _ => do
                setCurrentPathDiverges True
                recordExpressionType expressionInfo.nodeId TcNeverType
              _ => unreachable __FILE__ {function = "checkExpression"} {reason = "the loop's own ValueLoopWithExpectedType is not the innermost enclosing loop after its body"}
          else do
            inferredType <- inferExpression resolvedExpression
            isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType
      ExprUnary (MkAstNode _ _ (UnaryBorrow borrowKind)) operand => do
        maybeExpectedOperandType <- expectedTypeOfBorrowedOperand expectedType operand
        case maybeExpectedOperandType of
          Just expectedOperandType => do
            checkExpression expectedOperandType (assert_smaller resolvedExpression operand)
            referenceType <- typeBorrow expressionInfo.span borrowKind expectedOperandType
            recordExpressionType expressionInfo.nodeId referenceType
            isAssignableTo expressionInfo.span expressionInfo.nodeId referenceType expectedType
          Nothing => do
            inferredType <- inferExpression resolvedExpression
            isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType
      -- Only this arm types a place, so it alone can reborrow one. A local's name or a call
      -- is reached through no reference, so the reborrow check accepts it.
      _ => do
        inferredType <- inferExpression resolvedExpression
        isAssignableTo expressionInfo.span expressionInfo.nodeId inferredType expectedType
        resolvedExpectedType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences expectedType)
        case resolvedExpectedType of
          TcReferenceType MutableBorrow _ => do
            referenceTypesReborrowedThrough <- referenceTypesWrittenThroughToReachPlace resolvedExpression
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
        case checkConstEligibilityOfExpression checkerState.typeTables checkerState.topLevelItems lengthExpression of
          Left typeError => liftTypeError typeError
          Right () => pure ()
        lengthValue <- lift (evaluateConstantExpression checkerState lengthExpression)
        case lengthValue of
          ConstInteger integerValue =>
            case checkArrayLength (LeafPrimitiveType TypPrimUsize) integerValue lengthInfo.span of
              Left typeError => liftTypeError typeError
              Right arrayLength => do
                modify $ \currentState => { constExprs := insert lengthInfo.nodeId arrayLength currentState.constExprs } currentState
                pure arrayLength
          _ => unreachable __FILE__ {function = "evalConstExprNat"} {reason = "an expression checked against usize evaluates to an integer"}

  ||| A slice type [T] has no length known at compile time, so it can't be a parameter, result or constant type on its own.
  ||| A reference to a slice, &[T], is fine, a slice reference carries both a pointer to its first element and its length.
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
  ||| is inferred. A binding without an initializer takes its annotation, or else a fresh
  ||| general variable that later uses may constrain.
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
          checkValueTypeHoldsNoSliceByValue initializer.initializerValue.astInfo.span initializerType
          pure initializerType
        (Just expectedType, Nothing) => pure expectedType
        (Nothing, Nothing) => liftInferenceOperationIntoTypeChecker (freshTypeVariable letPattern.astInfo.span AnyTypeDomain)
    recordLetPatternType letPattern bindingType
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
  ||| The value runs before the target, as in Rust, so it is reached from the path before
  ||| the assignment. The target is typed first so that the value can be checked against
  ||| the place's type, and a break in it still counts as reached when the value diverges:
  ||| both break values join, as every break value does in Rust. When the value of a
  ||| compound assignment is a reference, Rust runs the target first, so a value after a
  ||| target that diverges is not reached. Once the target is typed,
  ||| checkAssignmentTargetIsPartOfLocalOrParameter reports a target that is, or is part of,
  ||| a constant or a function, and checkWriteThroughReferencesBeforeValue reports a write
  ||| through a known qbit reference, one whose referent holds a qubit, directly or behind
  ||| other references, as
  ||| AssignmentThroughQbitReference, and records the write check for writeback while a
  ||| referent's type is still open.
  ||| Otherwise checkWriteThroughReferences runs after the value, and also reports a write
  ||| through any other shared reference as AssignmentThroughSharedReference. Whether the
  ||| place is initialized, mutable or holds an unconsumed qubit is pass C's check.
  checkAssignmentStatement : (statementSpan : SourceSpan) -> AssignmentNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
  checkAssignmentStatement statementSpan (MkAssignmentNode (MkAstNode targetInfo _ targetNode) (MkAstNode _ _ assignmentOperator) assignmentValue) = do
    checkerStateBeforeAssignment <- get
    let pathDivergedBeforeAssignment = checkerStateBeforeAssignment.inferenceState.currentPathDiverges
    placeType <- typeAssignmentTargetPlace targetInfo.span targetNode
    referenceTypesWrittenThrough <- referenceTypesWrittenThroughToReachAssignmentTarget targetNode
    checkAssignmentTargetIsPartOfLocalOrParameter targetInfo.span targetNode referenceTypesWrittenThrough
    writeCheckRecordedForWriteback <- checkWriteThroughReferencesBeforeValue targetInfo.span referenceTypesWrittenThrough
    checkerStateAfterTarget <- get
    let pathDivergedAfterTarget = checkerStateAfterTarget.inferenceState.currentPathDiverges
    setCurrentPathDiverges pathDivergedBeforeAssignment
    case assignmentOperator of
      AssignValue => do
        checkValueTypeHoldsNoSliceByValue targetInfo.span placeType
        checkExpression placeType assignmentValue
      AssignAdd => checkCompoundAssignment typeArithmeticOperation BinaryAdd pathDivergedAfterTarget placeType
      AssignSubtract => checkCompoundAssignment typeArithmeticOperation BinarySubtract pathDivergedAfterTarget placeType
      AssignMultiply => checkCompoundAssignment typeArithmeticOperation BinaryMultiply pathDivergedAfterTarget placeType
      AssignDivide => checkCompoundAssignment typeArithmeticOperation BinaryDivide pathDivergedAfterTarget placeType
      AssignRemainder => checkCompoundAssignment typeArithmeticOperation BinaryRemainder pathDivergedAfterTarget placeType
      AssignBitAnd => checkCompoundAssignment typeBitwiseOperation BinaryBitAnd pathDivergedAfterTarget placeType
      AssignBitOr => checkCompoundAssignment typeBitwiseOperation BinaryBitOr pathDivergedAfterTarget placeType
      AssignBitXor => checkCompoundAssignment typeBitwiseOperation BinaryBitXor pathDivergedAfterTarget placeType
      AssignShiftLeft => checkCompoundAssignment typeShiftOperation BinaryShiftLeft pathDivergedAfterTarget placeType
      AssignShiftRight => checkCompoundAssignment typeShiftOperation BinaryShiftRight pathDivergedAfterTarget placeType
    checkerStateAfterValue <- get
    setCurrentPathDiverges (pathDivergedAfterTarget || checkerStateAfterValue.inferenceState.currentPathDiverges)
    unless writeCheckRecordedForWriteback $
      checkWriteThroughReferences targetInfo.span referenceTypesWrittenThrough
    where
      -- Only typing the value shows whether it is a reference, which runs after the target.
      -- The order matters only when the target diverges: the value is then typed on the path
      -- after the target, and if it is not a reference, or that fails, it is typed again
      -- from the state before it, on the path before the assignment. When typing it blocks,
      -- it is not known yet whether it is a reference, so the whole check waits.
      inferCompoundAssignmentValue : (pathDivergedAfterTarget : Bool) -> StateT TypeCheckerState (Either CheckFailure) TcType
      inferCompoundAssignmentValue False = inferExpression assignmentValue
      inferCompoundAssignmentValue True = do
        checkerStateBeforeValue <- get
        let inferValueOnPathAfterTarget : StateT TypeCheckerState (Either CheckFailure) TcType
            inferValueOnPathAfterTarget = do
              setCurrentPathDiverges True
              valueType <- inferExpression assignmentValue
              liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences valueType)
        case runStateT checkerStateBeforeValue inferValueOnPathAfterTarget of
          Right (checkerStateAfterReference, referenceType@(TcReferenceType _ _)) => do
            put checkerStateAfterReference
            pure referenceType
          Right _ => inferExpression assignmentValue
          Left (Blocked awaitedSymbol) => blocked awaitedSymbol
          Left (Failed _) => inferExpression assignmentValue

      -- The operand checks come first, so an open variable is reported at its binding, as
      -- the rule would report it. The rule's result is the place's own type unless the
      -- rule reads through the place, so rejecting such a place is enough for it to fit.
      checkCompoundAssignment :
           (operatorRule : String -> BinaryOperator -> SourceSpan -> TcType -> TcType -> StateT TypeCheckerState (Either CheckFailure) TcType)
        -> BinaryOperator
        -> (pathDivergedAfterTarget : Bool)
        -> (placeType : TcType)
        -> StateT TypeCheckerState (Either CheckFailure) ()
      checkCompoundAssignment operatorRule binaryOperator pathDivergedAfterTarget placeType = do
        valueType <- inferCompoundAssignmentValue pathDivergedAfterTarget
        checkOperandTypeCanBeInferred placeType
        checkOperandTypeCanBeInferred valueType
        resolvedPlaceType <- liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences placeType)
        case resolvedPlaceType of
          TcReferenceType SharedBorrow referencedType =>
            when (isJust (primitiveReadThroughReference referencedType)) $
              reportInvalidBinaryOperands (show assignmentOperator) statementSpan placeType valueType
          _ => pure ()
        ignore (operatorRule (show assignmentOperator) binaryOperator statementSpan placeType valueType)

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
      modify $ \currentState => { enclosingFunctionReturnType := Just functionResultType, inferenceState := emptyInferenceState } currentState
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
      modify $ \currentState => { enclosingFunctionReturnType := Nothing, inferenceState := emptyInferenceState } currentState
      checkExpression (leafTypeToTcType constLeafType) constValue
      writeBackInferenceResults
      checkerStateAfterWriteback <- get
      case checkConstEligibilityOfExpression checkerStateAfterWriteback.typeTables checkerStateAfterWriteback.topLevelItems constValue of
        Left typeError => liftTypeError typeError
        Right () => pure ()
      evaluatedConstValue <- lift (evaluateConstantExpression checkerStateAfterWriteback constValue)
      recordConstValue constSymbolId evaluatedConstValue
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

