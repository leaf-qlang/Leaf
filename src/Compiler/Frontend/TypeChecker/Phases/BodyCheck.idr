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
import Compiler.Frontend.TypeChecker.ConstEval
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.PreludeSignatures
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
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.QbitArgumentRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.BuiltinCallRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.GateCallRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.MathCallRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ControlAndAdjointRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ControlFlowRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.BindingRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.PendingOperations
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Writeback
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.TypeChecker.WrittenTypes

%default total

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
  ||| completed, so that the rule that uses the expression sees their types. A place whose type
  ||| is still open after that is noted for recordReborrowsOfArgumentValues.
  inferExpression : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferExpression (MkAstNode expressionInfo expressionMetadata expressionNode) = do
    expressionType <- inferExpressionNodeType expressionInfo expressionNode
    recordExpressionType expressionInfo.nodeId expressionType
    case expressionType of
      TcNeverType => setCurrentPathDiverges True
      _ => pure ()
    completePendingOperations
    case expressionNode of
      ExprPlace _ => do
        resolvedPlaceType <- resolveTcTypeThroughFixedVariables expressionType
        case resolvedPlaceType of
          TcVariable AnyTypeDomain _ =>
            modify $ \currentState => { inferenceState.placesTypedWhileOpen $= insert expressionInfo.nodeId } currentState
          _ => pure ()
      _ => pure ()
    pure expressionType

  ||| The type of a place, whether an expression names it or an assignment writes to it. Each
  ||| of the place's components is typed once, so an indexed target is never duplicated. A
  ||| dereference `*e` is DereferenceOfQbitReference for a qbit reference, as a target too. No
  ||| supported type has named fields, so a field is always unknown; its object is checked
  ||| first, so that the object's own errors come before it.
  inferPlaceType : (placeSpan : SourceSpan) -> PlaceNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferPlaceType placeSpan placeNode =
    case placeNode of
      -- The name node keeps its token's span, which a parenthesized name's expression does not.
      PlaceName (MkAstNode nameInfo _ resolvedName) => inferNameType nameInfo.span resolvedName.nameNodeSymbolId
      PlaceIndex indexedObject index => do
        indexedType <- inferExpression indexedObject
        indexType <- inferExpression index
        applyTypingRule (IndexingRule placeSpan indexedType index indexType)
      PlaceTupleIndex indexedTuple indexText => do
        componentIndex <- tupleComponentIndex indexedTuple.astInfo.span indexText
        tupleType <- inferExpression indexedTuple
        typeTupleIndexing placeSpan tupleType componentIndex
      PlaceField fieldObject fieldName => do
        _ <- inferExpression fieldObject
        liftTypeError (UnknownMember fieldName.nodeValue.nameNodeText fieldName.astInfo.span)
      PlaceDereference dereferencedReference => do
        referenceType <- inferExpression dereferencedReference
        applyTypingRule (DereferenceRule placeSpan referenceType)

  ||| The type of one expression node; inferExpression records it.
  inferExpressionNodeType : AstInfo -> ExpressionNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferExpressionNodeType expressionInfo expressionNode =
    case expressionNode of
      ExprLiteral (MkAstNode literalInfo literalMetadata literalNode) =>
        case literalNode of
          LiteralIntegerRaw rawLiteralText => typeIntegerLiteral False expressionInfo rawLiteralText Nothing
          LiteralFloatRaw rawLiteralText => typeFloatLiteral expressionInfo.span rawLiteralText Nothing
          -- A direct Param("name") argument is typed by the ExprCall arm without
          -- reaching this point, so any string literal here is used in another context.
          LiteralStringRaw rawSpelling => liftTypeError (UnsupportedFeature "string literal" literalInfo.span)
          LiteralByteRaw rawSpelling => notImplemented __FILE__ {function = "inferExpressionNodeType"} {feature = "byte literals"}
          LiteralByteStringRaw rawSpelling => notImplemented __FILE__ {function = "inferExpressionNodeType"} {feature = "byte string literals"}
          LiteralBasisStringRaw rawSpelling => liftTypeError (UnsupportedFeature "basis-string value" literalInfo.span)
          LiteralBoolean value => pure (TcPrimitiveType TypPrimBool)
          LiteralUnit => pure TcUnitType
          LiteralQuantumState basisStateName => notImplemented __FILE__ {function = "inferExpressionNodeType"} {feature = "quantum state literals"}
      ExprPlace placeNode => inferPlaceType expressionInfo.span placeNode
      ExprPath path => notImplemented __FILE__ {function = "inferExpressionNodeType"} {feature = "expression paths"}
      -- A builtin callee is handled by the call, so this is a builtin in any other position.
      ExprBuiltin builtin => reportBuiltinOutsideCalleePosition expressionInfo.span builtin
      ExprSelf selfReceiver => notImplemented __FILE__ {function = "inferExpressionNodeType"} {feature = "self"}
      ExprTuple elements => do
        elementTypes <- traverse (\element => inferSizedExpression (assert_smaller elements element)) elements
        openedElementTypes <- traverse (\(element, elementType) => openTypeIfNever element.astInfo.span elementType) (zip elements elementTypes)
        pure (TcTupleType openedElementTypes)
      ExprArray elements => inferArrayType expressionInfo elements
      ExprRepeatedArray element count => do
        inferredElementType <- inferSizedExpression element
        elementType <- openTypeIfNever element.astInfo.span inferredElementType
        repeatCount <- evalConstExprNat count
        recordDeferredTypeRuleCheck (DeferredRepeatedElementCheck element.astInfo.span repeatCount elementType)
        pure (TcArrayType elementType repeatCount)
      ExprStructLiteral path fields => notImplemented __FILE__ {function = "inferExpressionNodeType"} {feature = "struct literals"}
      -- A direct call of a prelude function has rules of its own, decided by the function that
      -- the callee's symbol stands for, so a local or an item that shadows a prelude name is
      -- called as any other. A gate's type tells its rule, so a gate is called as any other
      -- callee too. `phase` has no signature, and typing its name reports it as unsupported.
      ExprCall callee arguments =>
        case callee of
          MkAstNode calleeInfo _ (ExprPlace (PlaceName (MkAstNode _ _ calleeName))) => do
            checkerState <- get
            case map (.origin) (lookup calleeName.nameNodeSymbolId checkerState.typeTables.symbols) of
              Just (PreludeSymbol preludeFunction) =>
                case preludeSignature preludeFunction of
                  Just (GateSignature _ _ _) => inferCallType expressionInfo callee arguments
                  -- As in Rust, where such a function is generic, the type of the first argument of
                  -- a math function is that of every parameter and of the result, and so selects the
                  -- overload. Each later argument is checked against it: `min(x, y)` with `x: i32`
                  -- and `y: i64` is a TypeMismatch at `y`. A first argument that is an unsuffixed
                  -- literal or has type `!` leaves the type open, for the second one to decide, as in
                  -- `min(return, 1u8)`, or the type expected of the call, as in `let x: f32 =
                  -- sin(0.5);`. typeMathArgument checks that the overload exists. When that waits for
                  -- writeback, the argument whose rule was applied first gets the error, so the rule
                  -- of a first argument of type `!`, which has no value, is applied last: when `x` in
                  -- `min(return, x)` turns out to be a `bit`, the error is at `x`.
                  Just (MathSignature parameterCount overloadTypes) => do
                    checkArgumentCount expressionInfo.span parameterCount (length arguments)
                    case arguments of
                      [] => unreachable __FILE__ {function = "inferExpressionNodeType"} {reason = "every math function takes at least one argument"}
                      firstArgument :: laterArguments => do
                        firstArgumentType <- inferSizedExpression firstArgument
                        selectedType <- openTypeIfNever firstArgument.astInfo.span firstArgumentType
                        resolvedFirstArgumentType <- resolveTcTypeThroughFixedVariables firstArgumentType
                        let firstArgumentNeverFinishes =
                              case resolvedFirstArgumentType of
                                TcNeverType => True
                                _ => False
                        unless firstArgumentNeverFinishes $
                          ignore (applyTypingRule (MathArgumentRule firstArgument.astInfo.span calleeName.nameNodeText overloadTypes selectedType))
                        traverse_
                          (\laterArgument => do
                            checkExpression selectedType (assert_smaller arguments laterArgument)
                            ignore (applyTypingRule (MathArgumentRule laterArgument.astInfo.span calleeName.nameNodeText overloadTypes selectedType)))
                          laterArguments
                        when firstArgumentNeverFinishes $
                          ignore (applyTypingRule (MathArgumentRule firstArgument.astInfo.span calleeName.nameNodeText overloadTypes selectedType))
                        let parameterTypes = map (\_ => selectedType) arguments
                        recordExpressionType calleeInfo.nodeId (TcFunctionType EffectClassical [] parameterTypes selectedType)
                        recordCallResolution expressionInfo.nodeId (MkCallResolution (FunctionCall calleeName.nameNodeSymbolId) (map (\_ => ByValue) arguments))
                        pure selectedType
                  -- Each argument of `turns(n, d)` selects the type of its own parameter, as
                  -- typeTurnsArgument says. The result is an `angle32` unless an `angle64` is expected
                  -- of the call, which giveTurnsCallItsExpectedAngleType then makes it. The range of the
                  -- denominator is checked once every body is: see checkConstantTurnsDenominators.
                  Just (TurnsSignature integerTypes) =>
                    case arguments of
                      [numerator, denominator] => do
                        numeratorType <- inferExpression numerator
                        checkUnaryOperationsWhereTypeIsExpected False numerator
                        numeratorParameterType <- applyTypingRule (TurnsArgumentRule numerator.astInfo.span integerTypes numeratorType)
                        denominatorType <- inferExpression denominator
                        checkUnaryOperationsWhereTypeIsExpected False denominator
                        denominatorParameterType <- applyTypingRule (TurnsArgumentRule denominator.astInfo.span integerTypes denominatorType)
                        recordTurnsDenominator denominator
                        let resultType = TcPrimitiveType TypPrimAngle32
                        recordExpressionType calleeInfo.nodeId (TcFunctionType EffectClassical [] [numeratorParameterType, denominatorParameterType] resultType)
                        recordCallResolution expressionInfo.nodeId (MkCallResolution (FunctionCall calleeName.nameNodeSymbolId) [ByValue, ByValue])
                        pure resultType
                      _ => liftTypeError (WrongArgumentCount 2 (length arguments) expressionInfo.span)
                  -- Param("name") has the type param. The Param symbol has no value type, so its
                  -- callee node is given the function type directly. A param is a compile-time
                  -- symbolic parameter, so its name must be static: any argument other than a direct
                  -- string literal is ParamNameNotStringLiteral at the argument, even one whose type
                  -- would fit, such as an element of an empty array or `loop {}`. The argument is
                  -- inferred first, so the errors inside it come first, a nested string literal
                  -- among them, and no open type is fixed to the internal string literal type.
                  Just ParamSignature =>
                    case arguments of
                      [MkAstNode argumentInfo _ (ExprLiteral (MkAstNode _ _ (LiteralStringRaw _)))] => do
                        recordExpressionType argumentInfo.nodeId TcStringLiteralType
                        recordExpressionType calleeInfo.nodeId (TcFunctionType EffectClassical [] [TcStringLiteralType] (TcPrimitiveType TypPrimParam))
                        recordCallResolution expressionInfo.nodeId (MkCallResolution (FunctionCall calleeName.nameNodeSymbolId) [ByValue])
                        pure (TcPrimitiveType TypPrimParam)
                      [argument] => do
                        ignore (inferExpression argument)
                        liftTypeError (ParamNameNotStringLiteral argument.astInfo.span)
                      _ => liftTypeError (WrongArgumentCount 1 (length arguments) expressionInfo.span)
                  Nothing => inferExpression callee
              Just _ => inferCallType expressionInfo callee arguments
              Nothing => unreachable __FILE__ {function = "inferExpressionNodeType"} {reason = "the callee name's symbol is not in the symbol table"}
          _ => inferCallType expressionInfo callee arguments
      -- No supported type has methods, so a method is always unknown; the receiver and the
      -- arguments are checked first, so their own errors come before it.
      ExprMethodCall receiver methodName methodArguments => do
        _ <- inferExpression receiver
        traverse_ (\argument => inferExpression (assert_smaller methodArguments argument)) methodArguments
        liftTypeError (UnknownMember methodName.nodeValue.nameNodeText methodName.astInfo.span)
      ExprUnary operatorNode operand =>
        case (operatorNode.nodeValue, operand) of
          (UnaryNegate, MkAstNode operandInfo _ (ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)))) => do
            literalType <- typeIntegerLiteral True expressionInfo rawLiteralText Nothing
            negatedLiteralType <- applyTypingRule (NegationRule expressionInfo.span literalType)
            recordExpressionType operandInfo.nodeId negatedLiteralType
            pure negatedLiteralType
          (UnaryNegate, MkAstNode operandInfo _ (ExprLiteral (MkAstNode _ _ (LiteralFloatRaw rawLiteralText)))) => do
            negatedLiteralType <- typeFloatLiteral operandInfo.span rawLiteralText Nothing
            recordExpressionType operandInfo.nodeId negatedLiteralType
            pure negatedLiteralType
          (UnaryNegate, _) => do
            operandType <- inferExpression operand
            applyTypingRule (NegationRule expressionInfo.span operandType)
          (UnaryLogicalNot, _) => do
            operandType <- inferExpression operand
            applyTypingRule (LogicalNotRule expressionInfo.span operandType)
          (UnaryBorrow borrowKind, _) => do
            borrowedType <- inferExpression operand
            referenceType <- applyTypingRule (BorrowRule expressionInfo.span borrowKind borrowedType)
            when (borrowKind == MutableBorrow) $ do
              referenceTypesBorrowedThrough <- referenceTypesToReachPlace operand
              recordAccessThroughReferencesCheck (MutableBorrowThroughReferencesCheck expressionInfo.span referenceTypesBorrowedThrough)
            pure referenceType
      ExprBinary (MkAstNode _ _ binaryOperator) left right => inferBinaryOperationType expressionInfo binaryOperator left right
      ExprRange maybeStart (MkAstNode _ _ rangeOperator) maybeEnd => inferRangeType maybeStart rangeOperator maybeEnd
      ExprCast operand target => do
        sourceType <- inferExpression operand
        checkWrittenTypeIsSizedAndSupported target
        targetLeafType <- writtenLeafTypeM (\lengthExpression => evalConstExprNat (assert_smaller target lengthExpression)) target
        giveUnsuffixedIntegerLiteralItsCastTargetType operand sourceType targetLeafType
        giveUnsuffixedFloatLiteralItsCastTargetType operand sourceType targetLeafType
        recordDeferredTypeRuleCheck (DeferredCastCheck expressionInfo.span sourceType targetLeafType)
        pure (leafTypeToTcType targetLeafType)
      ExprBlock block => inferBlockType block
      ExprIf ifNode => do
        joinedBranches <- inferClassicalIfType ifNode
        openTypeIfNever expressionInfo.span joinedBranches.commonType
      ExprQIf ifNode => notImplemented __FILE__ {function = "inferExpressionNodeType"} {feature = "qif"}
      ExprSIf ifNode => notImplemented __FILE__ {function = "inferExpressionNodeType"} {feature = "sif"}
      ExprMatch matchNode => notImplemented __FILE__ {function = "inferExpressionNodeType"} {feature = "match"}
      ExprQMatch matchNode => notImplemented __FILE__ {function = "inferExpressionNodeType"} {feature = "qmatch"}
      ExprSMatch matchNode => notImplemented __FILE__ {function = "inferExpressionNodeType"} {feature = "smatch"}
      ExprLoop loopBody => inferLoopType expressionInfo.span loopBody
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
        iterableType <- inferSizedExpression iterable
        checkerStateAfterIterable <- get
        let pathDivergedAfterIterable = checkerStateAfterIterable.inferenceState.currentPathDiverges
        elementType <- applyTypingRule (ForIterationRule iterable.astInfo.span iterableType)
        recordLetPatternType [] forPattern elementType
        pushEnclosingLoop UnitLoop
        bodyType <- inferBlockType forBody
        checkAssignabilityAndRecordCoercions (blockTailSpanOrBlockSpan forBody) (blockTailNodeIdOrBlockNodeId forBody) TcUnitType bodyType
        popEnclosingLoop
        setCurrentPathDiverges pathDivergedAfterIterable
        pure TcUnitType
      ExprBreak breakValue => inferBreakType expressionInfo breakValue
      ExprContinue => do
        checkerState <- get
        case (checkerState.inferenceState.enclosingLoops, checkerState.inferenceState.enclosingFunctionReturnType) of
          ([], Nothing) => liftTypeError (InvalidConstantControlFlow "continue" expressionInfo.span)
          ([], Just _) => unreachable __FILE__ {function = "inferExpressionNodeType"} {reason = "post-parse validation rejects a continue outside a loop"}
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
                  then ignore (inferExpression value)
                  else checkExpression returnType value
              Nothing => checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId returnType TcUnitType
            pure TcNeverType
      ExprCtrl control =>
        case control of
          ControlledBlock controlQbits onBasisRaw controlledBlock => liftTypeError (UnsupportedFeature "ctrl block" expressionInfo.span)
          -- A call handles the controlled callable that it calls, so this one is stored or passed on.
          ControlledCallable controlQbits onBasisRaw controlledCallable => liftTypeError (UnsupportedFeature "stored controlled callable" expressionInfo.span)
      ExprAdjoint adjoint => liftTypeError (UnsupportedFeature "adjoint" expressionInfo.span)

  ||| Infers an expression whose value is held by value: a tuple or array element, a repeated
  ||| element, a range endpoint and the value that a `for` iterates.
  inferSizedExpression : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferSizedExpression expression = do
    expressionType <- inferExpression expression
    checkUnaryOperationsWhereTypeIsExpected False expression
    ignore (applyTypingRule (ValueHeldByValueRule expression.astInfo.span expressionType))
    pure expressionType

  ||| An empty array gets a general element variable, which an expected type or a
  ||| later use may solve. Otherwise the elements' types are joined, so a mismatch
  ||| is reported at the first element that does not fit the ones before it, or, as
  ||| inferLaterJoinedValue says, at a part of it that does not fit the first one.
  inferArrayType : (arrayInfo : AstInfo) -> (elements : List ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferArrayType arrayInfo elements =
    case elements of
      [] => do
        elementType <- freshTypeVariable arrayInfo.span AnyTypeDomain
        pure (TcArrayType elementType 0)
      firstElement :: remainingElements => do
        firstElementType <- inferSizedExpression firstElement
        referenceTypesToReachFirstElement <- referenceTypesToReachPlace firstElement
        let firstElementValue = MkJoinedValue firstElement.astInfo.nodeId firstElement.astInfo.span referenceTypesToReachFirstElement {isReborrowed = False}
        joinedElements <-
          foldlM
            (\elementsJoinedSoFar, laterElement => do
              laterElementType <- inferLaterJoinedValue elementsJoinedSoFar.typeOfFirstValue (assert_smaller elements laterElement)
              checkUnaryOperationsWhereTypeIsExpected False laterElement
              ignore (applyTypingRule (ValueHeldByValueRule laterElement.astInfo.span laterElementType))
              referenceTypesToReachLaterElement <- referenceTypesToReachPlace laterElement
              let laterElementValue = MkJoinedValue laterElement.astInfo.nodeId laterElement.astInfo.span referenceTypesToReachLaterElement {isReborrowed = False}
              joinValues laterElement.astInfo.span elementsJoinedSoFar (joinedValuesOfOneValue laterElementValue laterElementType))
            (joinedValuesOfOneValue firstElementValue firstElementType)
            remainingElements
        checkReborrowsOfCompletedJoin joinedElements
        recordReborrowsOfCompletedJoin joinedElements
        elementType <- openTypeIfNever arrayInfo.span joinedElements.commonType
        pure (TcArrayType elementType (length elements))

  ||| The right operand of `&&` and `||` may not run, so, as in Rust, the path after the
  ||| operator has diverged only when it had diverged after the left operand.
  inferBinaryOperationType : (operationInfo : AstInfo) -> BinaryOperator -> (left : ResolvedExpr) -> (right : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferBinaryOperationType operationInfo binaryOperator left right = do
    let operandsAreExpectedToBeBool = binaryOperator `elem` [BinaryLogicalAnd, BinaryLogicalOr]
    leftType : TcType <-
      if operandsAreExpectedToBeBool
        then inferExpressionGivingExpectedTypeToOpenType (TcPrimitiveType TypPrimBool) left
        else inferExpression left
    checkerStateAfterLeftOperand <- get
    let pathDivergedAfterLeftOperand = checkerStateAfterLeftOperand.inferenceState.currentPathDiverges
    let operandsAreCompared = binaryOperator `elem` [BinaryEqual, BinaryNotEqual, BinaryLess, BinaryLessEqual, BinaryGreater, BinaryGreaterEqual]
    resolvedLeftType <- resolveTcTypeThroughFixedVariables leftType
    maybeTypeToCheckRightAgainst : Maybe TcType <- if operandsAreCompared then typeRightOperandOfComparisonIsCheckedAgainst binaryOperator right.astInfo.span resolvedLeftType else pure Nothing
    rightType : TcType <-
      case maybeTypeToCheckRightAgainst of
        Just expectedRightType => do
          checkExpression expectedRightType right
          pure expectedRightType
        Nothing =>
          if operandsAreExpectedToBeBool
            then inferExpressionGivingExpectedTypeToOpenType (TcPrimitiveType TypPrimBool) right
            else do
              inferredRightType <- inferExpression right
              checkUnaryOperationsWhereTypeIsExpected False right
              -- A right operand of type `!` takes the type that the left one compares with,
              -- as in `c == return`, and defaults to `!` where that decides none.
              if operandsAreCompared
                then openTypeIfNever right.astInfo.span inferredRightType
                else pure inferredRightType
    when operandsAreExpectedToBeBool $
      setCurrentPathDiverges pathDivergedAfterLeftOperand
    applyTypingRule (BinaryOperationRule operationInfo.span (show binaryOperator) binaryOperator leftType rightType)

  ||| As in Rust, both endpoints have one type, the range's element type: the end is
  ||| checked against the start's type. Endpoints may have any type; `for` and
  ||| indexing constrain it where the range is used. The parser rejects `a..=` and
  ||| `..=` without an end, so an inclusive operator always has one. A range holds
  ||| its endpoints by value, and when the start's type is still open, checking the
  ||| end may show it to be or to hold a slice, which is then reported at the end.
  inferRangeType : (maybeStart : Maybe ResolvedExpr) -> RangeOperator -> (maybeEnd : Maybe ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferRangeType maybeStart rangeOperator maybeEnd =
    case (maybeStart, maybeEnd) of
      (Just start, Just end) => do
        startType <- inferSizedExpression (assert_smaller maybeStart start)
        -- A start of type `!` never produces a value, so, as in Rust, the end decides
        -- the element type: `(return 1)..5` has the type of `5`.
        elementType <- openTypeIfNever end.astInfo.span startType
        checkExpression elementType (assert_smaller maybeEnd end)
        ignore (applyTypingRule (ValueHeldByValueRule end.astInfo.span elementType))
        pure (TcRangeType (BoundedRange rangeOperator) elementType)
      (Just start, Nothing) => do
        startType <- inferSizedExpression (assert_smaller maybeStart start)
        elementType <- openTypeIfNever start.astInfo.span startType
        pure (TcRangeType FromRange elementType)
      (Nothing, Just end) => do
        endType <- inferSizedExpression (assert_smaller maybeEnd end)
        elementType <- openTypeIfNever end.astInfo.span endType
        pure (TcRangeType (ToRange rangeOperator) elementType)
      -- `..` has no endpoint to give it an element type. Its only use is as a slice
      -- index, so its element type is the index type `usize`.
      (Nothing, Nothing) => pure (TcRangeType FullRange (TcPrimitiveType TypPrimUsize))

  ||| As in Rust, a `loop` has the join of the values of all its breaks, unreachable ones
  ||| included, with `()` for a bare `break`, and is `!` without a break. The path after a
  ||| loop that no break lets finish has diverged. A break lets it finish unless the break's
  ||| own value diverges, even when the path to the break has diverged, so
  ||| `fn f() -> i32 { loop { return 1; break; }; }` is rejected. The body must be `()` or `!`.
  inferLoopType : (loopSpan : SourceSpan) -> (loopBody : Block ResolvedAstPhase) -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferLoopType loopSpan loopBody = do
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
        openTypeIfNever loopSpan joinedBreakValueType
      ValueLoop Nothing :: _ => do
        setCurrentPathDiverges True
        pure TcNeverType
      _ => unreachable __FILE__ {function = "inferLoopType"} {reason = "the loop's own ValueLoop is not the innermost enclosing loop after its body"}

  ||| A `break` never finishes, so it is `!`. As in Rust, its value, `()` when it has none,
  ||| joins the innermost loop's break values whether or not the break is reachable, and in
  ||| a `loop` checked against an expected type it is checked against that type instead, a
  ||| bare break's `()` at the `break`. In a `loop` with a suggested type, a later break may
  ||| also coerce the values of the earlier ones. In a `loop` without a suggested type, a
  ||| break value is inferred by itself, as the first one is, while every earlier break value
  ||| has type `!`. In a `loop` with a suggested type, only the first break's value is, and
  ||| only when that type is `!`. The break lets the loop finish unless its own value
  ||| diverges, whatever comes before the break, so the path is taken as not diverged where
  ||| the value starts. A `while` or `for` takes no break value.
  ||| Post-parse validation lets a qalloc count jump to a loop or function around it. The
  ||| count is a constant expression, checked outside both, so no jump may leave it.
  inferBreakType : (breakInfo : AstInfo) -> (breakValue : Maybe ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferBreakType breakInfo breakValue = do
    checkerStateBeforeBreak <- get
    let breakValueSpan = maybe breakInfo.span (\value => value.astInfo.span) breakValue
    setCurrentPathDiverges False
    case checkerStateBeforeBreak.inferenceState.enclosingLoops of
      [] =>
        case checkerStateBeforeBreak.inferenceState.enclosingFunctionReturnType of
          Nothing => liftTypeError (InvalidConstantControlFlow "break" breakInfo.span)
          Just _ => unreachable __FILE__ {function = "inferBreakType"} {reason = "post-parse validation rejects a break outside a loop"}
      UnitLoop :: _ =>
        case breakValue of
          Nothing => pure TcNeverType
          Just _ => liftTypeError (BreakValueInUnitLoop breakInfo.span)
      ValueLoopWithExpectedType expectedBreakValueType _ :: _ => do
        case breakValue of
          Just value => checkExpression expectedBreakValueType value
          Nothing => checkAssignabilityAndRecordCoercions breakInfo.span breakInfo.nodeId expectedBreakValueType TcUnitType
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
            (Just value, TcNeverType, False) => inferExpression (assert_smaller breakValue value)
            (Just value, typeOfFirstValue, _) => inferLaterJoinedValue typeOfFirstValue (assert_smaller breakValue value)
        traverse_ (checkUnaryOperationsWhereTypeIsExpected False) breakValue
        ignore (applyTypingRule (ValueHeldByValueRule breakValueSpan breakValueType))
        checkerStateAfterBreakValue <- get
        unless checkerStateAfterBreakValue.inferenceState.currentPathDiverges $
          setInnermostLoopHasBreakThatLetsItFinish True
        let breakValueNodeId = maybe breakInfo.nodeId (\value => value.astInfo.nodeId) breakValue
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
          _ => unreachable __FILE__ {function = "inferBreakType"} {reason = "checking a break value changed the innermost enclosing loop"}
        pure TcNeverType
      ValueLoop maybeTypeOfEarlierBreaks :: _ => do
        breakValueType <-
          case (breakValue, maybeTypeOfEarlierBreaks) of
            (Nothing, _) => pure TcUnitType
            (Just value, Nothing) => inferExpression (assert_smaller breakValue value)
            (Just value, Just TcNeverType) => inferExpression (assert_smaller breakValue value)
            (Just value, Just typeOfEarlierBreaks) => inferLaterJoinedValue typeOfEarlierBreaks (assert_smaller breakValue value)
        traverse_ (checkUnaryOperationsWhereTypeIsExpected False) breakValue
        ignore (applyTypingRule (ValueHeldByValueRule breakValueSpan breakValueType))
        checkerStateAfterBreakValue <- get
        unless checkerStateAfterBreakValue.inferenceState.currentPathDiverges $
          setInnermostLoopHasBreakThatLetsItFinish True
        case checkerStateAfterBreakValue.inferenceState.enclosingLoops of
          ValueLoop Nothing :: _ => do
            popEnclosingLoop
            pushEnclosingLoop (ValueLoop (Just breakValueType))
          ValueLoop (Just typeOfEarlierBreaks) :: _ => do
            let breakValueNodeId = maybe breakInfo.nodeId (\value => value.astInfo.nodeId) breakValue
            referenceTypesToReachBreakValue <- maybe (pure []) referenceTypesToReachPlace breakValue
            let laterBreakValue = MkJoinedValue breakValueNodeId breakValueSpan referenceTypesToReachBreakValue {isReborrowed = False}
            typeOfBreaksSoFar <- joinBreakValueType laterBreakValue typeOfEarlierBreaks breakValueType
            popEnclosingLoop
            pushEnclosingLoop (ValueLoop (Just typeOfBreaksSoFar))
          _ => unreachable __FILE__ {function = "inferBreakType"} {reason = "checking a break value changed the innermost enclosing loop"}
        pure TcNeverType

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
              negationType <- applyTypingRule (NegationRule expressionInfo.span operandType)
              recordExpressionType expressionInfo.nodeId negationType
              pure negationType
            else inferExpression expression
        ExprUnary (MkAstNode _ _ UnaryLogicalNot) operand =>
          if typeExpectedOfUnaryOperationReachesOperand expectedTypeIsKnown operand
            then do
              operandType <- inferExpressionGivingExpectedTypeToOpenType expectedType (assert_smaller expression operand)
              logicalNotType <- applyTypingRule (LogicalNotRule expressionInfo.span operandType)
              recordExpressionType expressionInfo.nodeId logicalNotType
              pure logicalNotType
            else inferExpression expression
        _ => do
          inferredType <- inferExpression expression
          giveExpectedTypeToOpenType expressionInfo.span expectedType inferredType
          pure inferredType
    checkUnaryOperationsWhereTypeIsExpected expectedTypeIsKnown expression
    pure expressionType

  ||| A call of a declared function, a gate or a function-typed value. The callee is typed
  ||| first, so a callee that cannot be called is reported before the argument count, and the
  ||| argument count before the arguments. Each argument is then checked against its
  ||| parameter's type, which may coerce it. A user function follows its declared owned and
  ||| reference parameters: it has no implicit borrowed form. A gate, called by its name or
  ||| held by a value, takes the form that its arguments select, and its callee is recorded
  ||| with the function type of this one call. The call has the function's result type, and its
  ||| CallResolution records the callee and how each argument is passed.
  |||
  ||| The callee `ctrl(c0, c1).apply(f)` takes the arguments of `f`, which is typed first, as
  ||| any callee is. The controls are qbit arguments of the same call, before those of `f`, so
  ||| the controls and the targets are either all owned or all borrowed. The callee is recorded
  ||| with the function type of this one call, whose effect is that of `f`: the effect that the
  ||| control's selector adds is left to pass E. `f` keeps its own type, which tells pass E
  ||| whether `f` supports `ctrl`.
  |||
  ||| No function type describes a builtin, so its call follows the builtin's signature, and
  ||| the callee is recorded with the function type of this one call. The count of `qalloc(n)`
  ||| is a constant expression. The argument of an operation on one argument may be a qbit, an
  ||| array or a slice, so its type is inferred. Several arguments are one qbit each, all owned
  ||| or all borrowed, as those of a gate are. `barrier` takes only borrowed qbits and `discard`
  ||| only owned ones, so the types of their parameters are known from the start.
  |||
  ||| A direct call of any other prelude function does not reach this function:
  ||| inferExpressionNodeType applies its rules.
  inferCallType : (callInfo : AstInfo) -> (callee : ResolvedExpr) -> (callArguments : List ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferCallType callInfo callee callArguments =
    case callee of
      MkAstNode builtinInfo _ (ExprBuiltin builtin) => do
        checkBuiltinCanBeCalledDirectly builtinInfo.span builtin
        checkBuiltinArgumentCount callInfo.span builtin (length callArguments)
        builtinCallArguments : BuiltinCallArguments <-
          case (builtinSignature builtin, callArguments) of
            (_, []) => pure NoArgument
            (Just (QbitAllocationSignature _), [qbitCount]) => do
              evaluatedQbitCount <- evalConstExprNat (assert_smaller callArguments qbitCount)
              pure (EvaluatedQbitCount evaluatedQbitCount)
            (_, [argument]) => do
              argumentType <- inferExpression (assert_smaller callArguments argument)
              checkUnaryOperationsWhereTypeIsExpected False argument
              pure (OneTypedArgument argument argumentType)
            (Just (QbitOperationSignature _ resultByQbitOwnership _), _) => do
              let formBeforeFirstArgument =
                    case resultByQbitOwnership of
                      OwnedOnly _ => FormSelected ByValue []
                      BorrowedOnly _ => FormSelected Threaded []
                      OwnedOrBorrowed _ _ => NoFormSelected []
              typedQbitArguments <-
                foldlM
                  (\argumentsTypedSoFar, qbitArgument => typeNextQbitArgument argumentsTypedSoFar (assert_smaller callArguments qbitArgument))
                  formBeforeFirstArgument
                  callArguments
              (qbitPassing, parameterTypes) <- decideFinalFormAndQbitParameterTypes typedQbitArguments
              pure (CheckedQbitArguments qbitPassing parameterTypes)
            _ => unreachable __FILE__ {function = "inferCallType"} {reason = "only an operation on qbits takes several arguments"}
        (builtinForm, argumentPassing, calleeType) <- checkBuiltinCall callInfo.span builtin builtinCallArguments
        recordExpressionType builtinInfo.nodeId calleeType
        recordCallResolution callInfo.nodeId (MkCallResolution (BuiltinCall builtin builtinForm) argumentPassing)
        case calleeType of
          TcFunctionType _ _ _ resultType => pure resultType
          _ => unreachable __FILE__ {function = "inferCallType"} {reason = "the call of a builtin gives its callee a function type"}
      MkAstNode controlInfo _ (ExprCtrl (ControlledCallable controlQbits _ controlledCallable)) => do
        controlledCallableType <- inferExpression controlledCallable
        resolvedCallableType <- resolveTcTypeThroughFixedVariables controlledCallableType
        (callableEffect, parameterTypes, resultType) <-
          case typeBehindAllReferences resolvedCallableType of
            TcGateType angleCount qbitCount gateEffect => do
              checkArgumentCount callInfo.span (angleCount + qbitCount) (length callArguments)
              typedControls <-
                foldlM
                  (\controlsTypedSoFar, controlQbit => typeNextQbitArgument controlsTypedSoFar (assert_smaller controlQbits controlQbit))
                  (NoFormSelected [])
                  controlQbits
              (angleParameterTypes, controlAndTargetTypes) <- checkGateArguments typedControls angleCount callArguments
              let targetParameterTypes = drop (length controlQbits) controlAndTargetTypes
              pure (gateEffect, angleParameterTypes ++ targetParameterTypes, gateResultType controlAndTargetTypes)
            TcFunctionType functionEffect _ functionParameterTypes functionResultType => do
              checkArgumentCount callInfo.span (length functionParameterTypes) (length callArguments)
              formOfControls <- formOfControlsForFunctionParameters controlledCallable.astInfo.span functionParameterTypes
              typedControls <-
                foldlM
                  (\controlsTypedSoFar, controlQbit => typeNextQbitArgument controlsTypedSoFar (assert_smaller controlQbits controlQbit))
                  formOfControls
                  controlQbits
              (controlPassing, controlTypes) <- decideFinalFormAndQbitParameterTypes typedControls
              traverse_
                (\(parameterType, argument) => checkExpression parameterType (assert_smaller callArguments argument))
                (zip functionParameterTypes callArguments)
              pure (functionEffect, functionParameterTypes, resultTypeOfControlledFunction controlPassing controlTypes functionResultType)
            -- Any other type is reported as calledFunctionParameterAndResultTypes reports it, at the callable.
            TcVariable AnyTypeDomain variableId => reportCouldNotInferOperandType variableId
            _ => do
              shownCallableType <- typeToShowInError resolvedCallableType
              liftTypeError (NotCallable shownCallableType controlledCallable.astInfo.span)
        recordExpressionType controlInfo.nodeId (TcFunctionType callableEffect [] parameterTypes resultType)
        callResolution <- callResolutionOfFunctionOrValueCall callee parameterTypes
        recordCallResolution callInfo.nodeId callResolution
        pure resultType
      _ => do
        calleeType <- inferExpression callee
        resolvedCalleeType <- resolveTcTypeThroughFixedVariables calleeType
        case typeBehindAllReferences resolvedCalleeType of
          TcGateType angleCount qbitCount gateEffect => do
            checkArgumentCount callInfo.span (angleCount + qbitCount) (length callArguments)
            (angleParameterTypes, qbitParameterTypes) <- checkGateArguments (NoFormSelected []) angleCount callArguments
            recordExpressionType callee.astInfo.nodeId (calleeTypeOfGateCall resolvedCalleeType gateEffect angleParameterTypes qbitParameterTypes)
            callResolution <- callResolutionOfFunctionOrValueCall callee (angleParameterTypes ++ qbitParameterTypes)
            recordCallResolution callInfo.nodeId callResolution
            pure (gateResultType qbitParameterTypes)
          _ => do
            (parameterTypes, resultType) <- calledFunctionParameterAndResultTypes callInfo.span calleeType
            checkArgumentCount callInfo.span (length parameterTypes) (length callArguments)
            traverse_
              (\(parameterType, argument) => checkExpression parameterType (assert_smaller callArguments argument))
              (zip parameterTypes callArguments)
            callResolution <- callResolutionOfFunctionOrValueCall callee parameterTypes
            recordCallResolution callInfo.nodeId callResolution
            pure resultType

  ||| Types the arguments of a gate call, whose number inferCallType has checked, and gives
  ||| the types of their parameters: those of the angles, which come first, and those of the
  ||| qbits. The type of an angle argument decides that of its parameter, which stays open
  ||| while the argument's type is. The controls of a controlled gate, typed before its
  ||| arguments, count as qbit arguments before the others.
  checkGateArguments : (typedControls : TypedQbitArguments) -> (angleCount : Nat) -> (gateArguments : List ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) (List TcType, List TcType)
  checkGateArguments typedControls (S laterAngleCount) (angleArgument :: laterArguments) = do
    angleArgumentType <- inferExpression angleArgument
    checkUnaryOperationsWhereTypeIsExpected False angleArgument
    angleParameterType <- applyTypingRule (GateAngleRule angleArgument.astInfo.span angleArgumentType)
    (laterAngleParameterTypes, qbitParameterTypes) <- checkGateArguments typedControls laterAngleCount laterArguments
    pure (angleParameterType :: laterAngleParameterTypes, qbitParameterTypes)
  checkGateArguments typedControls _ qbitArguments = do
    typedQbitArguments <-
      foldlM
        (\argumentsTypedSoFar, qbitArgument => typeNextQbitArgument argumentsTypedSoFar (assert_smaller qbitArguments qbitArgument))
        typedControls
        qbitArguments
    (_, qbitParameterTypes) <- decideFinalFormAndQbitParameterTypes typedQbitArguments
    pure ([], qbitParameterTypes)

  ||| Types the next qbit argument of a gate call or of a builtin called on several qbits, or
  ||| the next control of a controlled gate or function. The arguments are inferred in order
  ||| until one selects the owned or the borrowed form, and those typed so far are then checked
  ||| against the form's parameter type. Each later one goes through checkExpression, as an
  ||| argument of a user function does. An owned qbit beside a borrowed one is thus a
  ||| TypeMismatch at the argument that differs from the one that selected the form.
  typeNextQbitArgument : (argumentsTypedSoFar : TypedQbitArguments) -> (qbitArgument : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TypedQbitArguments
  typeNextQbitArgument (FormSelected qbitPassing parameterTypes) qbitArgument = do
    parameterType <- qbitParameterTypeForPassing qbitPassing
    checkExpression parameterType qbitArgument
    pure (FormSelected qbitPassing (parameterTypes ++ [parameterType]))
  typeNextQbitArgument (NoFormSelected typedArguments) qbitArgument = do
    argumentType <- inferExpression qbitArgument
    checkUnaryOperationsWhereTypeIsExpected False qbitArgument
    findFormAndCheckTypedQbitArguments (typedArguments ++ [(qbitArgument, argumentType)])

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
          ignore (applyTypingRule (ValueHeldByValueRule tailExpression.astInfo.span tailType))
          openTypeIfNever tailExpression.astInfo.span tailType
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
    ignore (applyTypingRule (ConditionRule constructName conditionInfo.span conditionInfo.nodeId conditionType))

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
      ElseBlock desugaredElseBlock@(MkAstNode _ (MkProvenanceMetadata DesugaredElseBlock) _) => do
        ignore (inferBlockType desugaredElseBlock)
        checkAssignabilityAndRecordCoercions (blockTailSpanOrBlockSpan ifThenBlock) (blockTailNodeIdOrBlockNodeId ifThenBlock) TcUnitType thenType
        setCurrentPathDiverges pathDivergedAfterCondition
        pure (joinedValuesOfOneValue (blockValue desugaredElseBlock) TcUnitType)
      _ => do
        setCurrentPathDiverges pathDivergedAfterCondition
        elseValues <-
          case ifElseBranch of
            ElseBlock elseBlock => joinedValuesOfOneValue (blockValue elseBlock) <$> inferBlockType elseBlock
            ElseChainedIf (MkAstNode _ _ chainedIfNode) => inferClassicalIfType chainedIfNode
        checkerStateAfterElseBranch <- get
        let pathDivergedAfterElseBranch = checkerStateAfterElseBranch.inferenceState.currentPathDiverges
        setCurrentPathDiverges (pathDivergedAfterCondition || (pathDivergedAfterThenBlock && pathDivergedAfterElseBranch))
        joinedBranches <- joinValues (elseBranchValueSpan ifElseBranch) (joinedValuesOfOneValue (blockValue ifThenBlock) thenType) elseValues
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
      ElseBlock (MkAstNode _ (MkProvenanceMetadata DesugaredElseBlock) _) => do
        ifType <- (.commonType) <$> inferClassicalIfType ifNode
        checkAssignabilityAndRecordCoercions ifInfo.span ifInfo.nodeId expectedType ifType
        pure ifType
      _ => do
        checkCondition "if" ifCondition
        checkerStateAfterCondition <- get
        let pathDivergedAfterCondition = checkerStateAfterCondition.inferenceState.currentPathDiverges
        ignore (checkBlockAgainstExpectedType expectedType ifThenBlock)
        checkerStateAfterThenBlock <- get
        let pathDivergedAfterThenBlock = checkerStateAfterThenBlock.inferenceState.currentPathDiverges
        setCurrentPathDiverges pathDivergedAfterCondition
        case ifElseBranch of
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
  ||| value but a `loop` when the first one holds neither a reference nor an open part,
  ||| since nothing then coerces, or holds a function, since a join finds the least effect
  ||| that allows all the functions. An open part may be a reference by the time a later
  ||| value's own part is checked: with `a: [&[i32]; 1]` and a `k` whose type is open, the
  ||| `u` in `[(k, a[k]), (u, &[1])]` decides the type of `a[k]`. The join of the value
  ||| before may have decided the operand types of earlier operations, so, as in
  ||| checkExpression, these are completed before the first value's type is read.
  inferLaterJoinedValue : (firstValueType : TcType) -> (laterValue : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferLaterJoinedValue firstValueType laterValue@(MkAstNode valueInfo _ valueNode) = do
    completePendingOperations
    resolvedFirstValueType <- resolveTcTypeThroughFixedVariables firstValueType
    case valueNode of
      ExprLoop loopBody => do
        loopType <- inferLoopWithSuggestedType resolvedFirstValueType valueInfo.span loopBody
        recordExpressionType valueInfo.nodeId loopType
        pure loopType
      _ =>
        if (resolvedTypeHoldsReference resolvedFirstValueType || resolvedTypeHoldsOpenGeneralVariable resolvedFirstValueType)
             && not (resolvedTypeHoldsFunctionValue resolvedFirstValueType)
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
                    referenceType <- applyTypingRule (BorrowRule valueInfo.span borrowKind operandType)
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
          then openTypeIfNever loopSpan breakValues.commonType
          else pure TcNeverType
      _ => unreachable __FILE__ {function = "inferLoopWithSuggestedType"} {reason = "the loop's own ValueLoopWithSuggestedType is not the innermost enclosing loop after its body"}

  ||| Checks an expression against an expected type and records the expression's own type.
  ||| A literal, possibly under a unary minus, takes the expected primitive when it can. A
  ||| tuple checked against a tuple type of the same arity checks each element against its
  ||| component type, and has the expected type; an array checked against an array type of
  ||| the same length does the same with the element type, unless that type is itself an open
  ||| general variable, when its elements are joined instead. A repetition checked against an
  ||| array type checks its element against the element type. A block, an `if` and a
  ||| `loop` pass the expected type into each block's tail, each branch and each `break`
  ||| value, as in Rust, so that each of them may be coerced; their types are not joined.
  ||| An `if` and a `loop` do so only when the expected type holds no open general
  ||| variable. A borrow of a new value checks that value against the type that
  ||| expectedTypeOfBorrowedOperand takes from the expected reference. A `!`, and a `-` on
  ||| anything but a literal, may pass the expected type on to their operand, as
  ||| inferExpressionGivingExpectedTypeToOpenType says, and are then checked, as every
  ||| other construct is once inferred, with checkAssignabilityAndRecordCoercions. A direct
  ||| call of `turns` returns the angle type that is expected of it. Every caller passes the
  ||| expected type of a coercion site (such as an argument, an annotated `let`, an assigned
  ||| value, a constant's initializer, a returned value, a `break` value or the right operand
  ||| of a comparison) or of a part of one, so, as in Rust, a reference in a place is
  ||| implicitly reborrowed where a reference is expected, and an exclusive one is recorded
  ||| as such: `inc(rs[0])` borrows `&mut *rs[0]`. The explicit borrow's rule applies to a
  ||| `&mut`: with `rs: &[&mut i32]` it is MutableBorrowThroughSharedReference at the place,
  ||| as `inc(&mut *rs[0])` is. The place's own reference is the `&mut` that the expected
  ||| type requires, and checkAssignabilityAndRecordCoercions checks any reference inside it,
  ||| so only the references the place is reached through are checked here. When the expected
  ||| type or the place's own type is still open, the place is moved instead, as in Rust; a
  ||| move out of a place behind a reference is pass C's check. A coercion or a join just
  ||| before may have decided the operand types of earlier operations, so these are completed
  ||| before the expected type is read: with `a: [&[i32]; 1]`, a `k` whose type is open and
  ||| `let mut t = (k, a[k]);`, the `u` in `t = (u, if c { &[1] } else { &[1, 2] });` decides
  ||| the type of `k`, and so the one expected of the `if`.
  checkExpression : (expected : TcType) -> ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) ()
  checkExpression expectedType resolvedExpression@(MkAstNode expressionInfo expressionMetadata expressionNode) = do
    completePendingOperations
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
        literalType <- typeIntegerLiteral True expressionInfo rawLiteralText expectedPrimitive
        negatedLiteralType <- applyTypingRule (NegationRule expressionInfo.span literalType)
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
        resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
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
        resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
        case resolvedExpectedType of
          -- As in Rust, an expected element type that is still open expects nothing of the
          -- elements: checking them in turn would fix it to the first one's type, where a join
          -- finds the type they share. With a `k` whose type is open, `a: &[i32; 1]` and
          -- `s: &[i32]`, `[[k; 2], [a, s]]` makes `k` a `&[i32]`. An element type with only an
          -- open part is still passed on: `a` is coerced in `[[(s, k)], [(a, k)]]`.
          TcArrayType (TcVariable AnyTypeDomain _) _ => do
            inferredType <- inferExpression resolvedExpression
            checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType inferredType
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
        resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
        case resolvedExpectedType of
          TcArrayType expectedElementType _ => do
            checkExpression expectedElementType (assert_smaller resolvedExpression element)
            repeatCount <- evalConstExprNat count
            recordDeferredTypeRuleCheck (DeferredRepeatedElementCheck element.astInfo.span repeatCount expectedElementType)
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
            referenceType <- applyTypingRule (BorrowRule expressionInfo.span borrowKind expectedOperandType)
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
        typeWhereNoneIsExpected <- inferExpression resolvedExpression
        inferredType <- giveTurnsCallItsExpectedAngleType expectedType resolvedExpression typeWhereNoneIsExpected
        resolvedInferredType <- resolveTcTypeThroughFixedVariables inferredType
        resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
        checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType inferredType
        case (resolvedInferredType, resolvedExpectedType) of
          (TcReferenceType _ _, TcReferenceType expectedBorrowKind _) => do
            recordReborrowOfExclusiveReference expressionInfo.nodeId
            when (expectedBorrowKind == MutableBorrow) $ do
              referenceTypesReborrowedThrough <- referenceTypesToReachPlace resolvedExpression
              recordAccessThroughReferencesCheck (MutableBorrowThroughReferencesCheck expressionInfo.span referenceTypesReborrowedThrough)
          _ => pure ()

  ||| Checks an array length, a repeat count or a qubit count against `usize`. A length of
  ||| another type is IncorrectArrayLengthType instead of TypeMismatch. A block, an `if` and a
  ||| `loop` pass `usize` on to each value they may produce, as in Rust, so a value of another
  ||| type is a TypeMismatch where it is written: at `N` in `[0; { N }]`. A `-` or `!` expects
  ||| `usize` of its operand, as wherever a type is expected, so with `N: usize` the block in
  ||| `[0; !{ &N }]` is a TypeMismatch.
  export
  checkArrayLengthExpression : (lengthExpression : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) ()
  checkArrayLengthExpression lengthExpression@(MkAstNode lengthInfo _ lengthNode) =
    case lengthNode of
      ExprBlock _ => checkExpression (TcPrimitiveType TypPrimUsize) lengthExpression
      ExprIf _ => checkExpression (TcPrimitiveType TypPrimUsize) lengthExpression
      ExprLoop _ => checkExpression (TcPrimitiveType TypPrimUsize) lengthExpression
      ExprMatch _ => notImplemented __FILE__ {function = "checkArrayLengthExpression"} {feature = "match"}
      _ => do
        lengthType <- inferExpressionGivingExpectedTypeToOpenType (TcPrimitiveType TypPrimUsize) lengthExpression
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
  ||| `&[T]` carries both a pointer to its first element and its length. Only the annotation
  ||| of a `let _` may be one, which checkLetStatement allows. `affine` is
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
          TyTuple elementTypes => traverse_ (\element => walk False (assert_smaller typeNode element)) elementTypes
          TyArray elementType sizeExpression => walk False (assert_smaller typeNode elementType)
          TySlice elementType =>
            if unsizedAllowed
              then walk False (assert_smaller typeNode elementType)
              else do
                leafType <- writtenLeafTypeM (\lengthExpression => evalConstExprNat (assert_smaller typeNode lengthExpression)) typeAstNode
                liftTypeError (UnsizedValue (leafTypeToTcType leafType) astInfo.span)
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
  ||| that later uses may constrain. As in Rust, `_` holds no value, so its annotation may be
  ||| a slice type, and its initializer a slice: `let _: [i32] = a[1..3];` is accepted.
  checkLetStatement : LetBindingNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
  checkLetStatement (MkLetBindingNode letQualifiers letPattern letTypeAnnotation letInitializer) = do
    traverse_ (checkStageOneLetQualifier letPattern.astInfo.nodeId) letQualifiers
    traverse_ checkStageOneInitializerMarker letInitializer
    annotatedType <- for letTypeAnnotation $ \typeAnnotation => do
      case (letPattern.nodeValue, typeAnnotation.nodeValue) of
        (PatternWildcard, TySlice elementType) => checkWrittenTypeIsSizedAndSupported (assert_smaller letTypeAnnotation elementType)
        _ => checkWrittenTypeIsSizedAndSupported (assert_smaller letTypeAnnotation typeAnnotation)
      leafTypeToTcType <$> writtenLeafTypeM (\lengthExpression => evalConstExprNat (assert_smaller letTypeAnnotation lengthExpression)) typeAnnotation
    bindingType <-
      case (annotatedType, letInitializer) of
        -- The annotation of a `let _`. No other construct expects a slice type of a value, so
        -- it is not passed into the initializer: a block, an `if` or a `loop` would let its
        -- value be a slice, which it holds by value. Inferred by themselves, they reject one,
        -- as in Rust, and so does a value that never finishes, whose type openTypeIfNever has
        -- opened: `let _: [i32] = return;` is UnsizedValue at the `return`.
        (Just sliceType@(TcSliceType _), Just initializer) => do
          initializerType <- inferExpression (assert_smaller letInitializer initializer.initializerValue)
          openedInitializerType <- openTypeIfNever initializer.initializerValue.astInfo.span initializerType
          unify initializer.initializerValue.astInfo.span sliceType openedInitializerType
          pure sliceType
        (Just expectedType, Just initializer) => do
          checkExpression expectedType (assert_smaller letInitializer initializer.initializerValue)
          pure expectedType
        -- A range index yields an unsized slice, which a local cannot hold: it must be
        -- used through a reference. `_` holds no value, so `let _ = a[1..3];` is accepted.
        (Nothing, Just initializer) => do
          initializerType <- inferExpression (assert_smaller letInitializer initializer.initializerValue)
          checkUnaryOperationsWhereTypeIsExpected False initializer.initializerValue
          case letPattern.nodeValue of
            PatternWildcard => pure ()
            _ => ignore (applyTypingRule (ValueHeldByValueRule initializer.initializerValue.astInfo.span initializerType))
          openTypeIfNever letPattern.astInfo.span initializerType
        (Just expectedType, Nothing) => pure expectedType
        (Nothing, Nothing) => freshTypeVariable letPattern.astInfo.span AnyTypeDomain
    referenceTypesToReachInitializer <-
      case letInitializer of
        Just initializer => referenceTypesToReachPlace initializer.initializerValue
        Nothing => pure []
    recordLetPatternType referenceTypesToReachInitializer letPattern bindingType
    recordLetBindingType letPattern.astInfo.span bindingType

  ||| `target = value` checks the value against the place's type, so the value may be
  ||| coerced; as in Rust, the place may not be an unsized slice, since the value is stored
  ||| in it. `target op= value` reads and writes one place: the operator's rule applies to
  ||| the place's type and the value, which may be a shared reference to a primitive. The
  ||| rule's result is never a reference, so a place that is a shared reference to a
  ||| primitive cannot take it: `r += 1` with `r: &i32` is InvalidBinaryOperands on `&i32`.
  ||| As in Rust, the value runs before the target, unless it is the value of a compound
  ||| assignment and is a reference: the target then runs first. The target is always typed
  ||| first, so that the value can be checked against the place's type, which is recorded for
  ||| the target's node, as an expression's type is for its own. Once the target is typed,
  ||| checkAssignmentTargetIsPartOfLocalOrParameter reports a target that is, or is part of,
  ||| a constant or a function, and checkWriteThroughReferencesBeforeValue reports a write
  ||| through a known qbit reference, one whose referent holds a qubit, directly or behind
  ||| other references, as AssignmentThroughQbitReference, and records any other write for
  ||| checkWriteThroughReferences to check at writeback. Whether the place is initialized,
  ||| mutable or holds an unconsumed qubit is pass C's check.
  checkAssignmentStatement : (statementSpan : SourceSpan) -> AssignmentNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
  checkAssignmentStatement statementSpan (MkAssignmentNode (MkAstNode targetInfo _ targetNode) (MkAstNode _ _ assignmentOperator) assignmentValue) = do
    placeType <- inferPlaceType targetInfo.span targetNode
    recordExpressionType targetInfo.nodeId placeType
    referenceTypesWrittenThrough <- referenceTypesToReachPlaceNode targetNode
    checkAssignmentTargetIsPartOfLocalOrParameter targetInfo.span targetNode referenceTypesWrittenThrough
    checkWriteThroughReferencesBeforeValue targetInfo.span referenceTypesWrittenThrough
    case assignmentOperator of
      AssignValue => do
        ignore (applyTypingRule (ValueHeldByValueRule targetInfo.span placeType))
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
    where
      checkCompoundAssignment : BinaryOperator -> (placeType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
      checkCompoundAssignment binaryOperator placeType = do
        valueType <- inferExpression assignmentValue
        checkUnaryOperationsWhereTypeIsExpected False assignmentValue
        ignore (applyTypingRule (CompoundAssignmentRule statementSpan (show assignmentOperator) binaryOperator placeType valueType))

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
        ignore (applyTypingRule (ValueHeldByValueRule statementExpression.astInfo.span statementType))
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

