module Compiler.Frontend.TypeChecker.Phases.BodyCheck.ExpressionsAndStatements

import Compiler.Helper
import Data.List
import Data.List1
import Data.SortedMap

import Control.Monad.State
import Compiler.Frontend.TypeChecker.ConstEval
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.PreludeSignatures
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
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
-- Pass B: coercing an expression to the type expected of it
--------------------------------------------------------------------------------

||| Checks that a typed expression fits the type expected of it, and records its coercions at
||| its node. Every caller passes the expected type of a coercion site (such as an argument, an
||| annotated `let`, an assigned value, a constant's initializer, a returned value, a `break`
||| value or the right operand of a comparison) or of a part of one, so, as in Rust, a
||| reference in a place is implicitly reborrowed where a reference is expected, and an
||| exclusive one is recorded as such: `inc(rs[0])` borrows `&mut *rs[0]`. The explicit
||| borrow's rule applies to a `&mut`: with `rs: &[&mut i32]` it is
||| MutableBorrowThroughSharedReference at the place, as `inc(&mut *rs[0])` is. The place's own
||| reference is the `&mut` that the expected type requires, and
||| checkAssignabilityAndRecordCoercions checks any reference inside it, so only the references
||| the place is reached through are checked here. When the expected type or the place's own
||| type is still open, the place is moved instead, as in Rust; a move out of a place behind a
||| reference is pass C's check. A direct call of `turns` returns the angle type that is
||| expected of it.
coerceExpressionToExpectedType : (expectedType : TcType) -> (typedExpression : ResolvedExpr) -> (expressionType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
coerceExpressionToExpectedType expectedType typedExpression@(MkAstNode expressionInfo _ expressionNode) expressionType =
  case expressionNode of
    ExprBlock _ => checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType expressionType
    ExprIf _ => checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType expressionType
    ExprLoop _ => checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType expressionType
    ExprUnary _ _ => checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType expressionType
    ExprMatch _ => notImplemented __FILE__ {function = "coerceExpressionToExpectedType"} {feature = "match"}
    -- Only this arm coerces a place, so it alone can reborrow one. A local's name or a call
    -- is reached through no reference, so the reborrow check accepts it. A literal, a tuple,
    -- an array or a repetition is no reference, so it has nothing to reborrow. Both types are
    -- resolved before the assignability check, which may fix an open one.
    _ => do
      inferredType <- giveTurnsCallItsExpectedAngleType expectedType typedExpression expressionType
      resolvedInferredType <- resolveTcTypeThroughFixedVariables inferredType
      resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
      checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId expectedType inferredType
      case (resolvedInferredType, resolvedExpectedType) of
        (TcReferenceType _ _, TcReferenceType expectedBorrowKind _) => do
          recordReborrowOfExclusiveReference expressionInfo.nodeId
          when (expectedBorrowKind == MutableBorrow) $ do
            referenceTypesReborrowedThrough <- referenceTypesToReachPlace typedExpression
            recordAccessThroughReferencesCheck (MutableBorrowThroughReferencesCheck expressionInfo.span referenceTypesReborrowedThrough)
        _ => pure ()

||| Lets a typed part of a value that is joined with others decide `openExpectedType`, the type
||| expected of the part, which is still open as a whole. The part is coerced to that type, as in
||| Rust, and the result is the type that the part then has. A function, a gate or an owned qubit
||| decides nothing and keeps its own type, as partLeavesExpectedTypeOpen says. So, unlike in Rust,
||| with `k: classical fn()`, `h: fn()` and a `y` whose type is open, after `let mut e = (y, 1);`,
||| `e = if c { (k, 1) } else { (h, 1) };` is accepted.
decideOpenTypeExpectedOfPart : (openExpectedType : TcType) -> (typedPart : ResolvedExpr) -> (partType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
decideOpenTypeExpectedOfPart openExpectedType typedPart partType = do
  expectedTypeIsLeftOpen <- partLeavesExpectedTypeOpen partType
  if expectedTypeIsLeftOpen
    then do
      ignore (applyTypingRule (ValueHeldByValueRule typedPart.astInfo.span partType))
      pure partType
    else do
      coerceExpressionToExpectedType openExpectedType typedPart partType
      pure openExpectedType

||| What is expected of the next `break` value of a `loop`, where `expectedOfBreakValues` is expected
||| of all of them only in part, as typeExpectationOfNextJoinedValue says. It is NoTypeExpected where
||| a type is expected of them as a whole or not at all. While no earlier value counts as the first
||| one, what is known of the type of the `loop` decides the open parts first: a value of open type
||| has that type, which other code may have decided since. An array type that the first value gives
||| to a hole is hidden from a repetition, as hideArrayTypesInFilledHolesFromRepetitions says.
partialTypeExpectationOfNextBreakValue : (breakValueSpan : SourceSpan) -> (expectedOfBreakValues : TypeExpectation) -> (earlierBreakValues : ValuesJoinedSoFar) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
partialTypeExpectationOfNextBreakValue breakValueSpan expectedOfBreakValues earlierBreakValues =
  case expectedOfBreakValues of
    NoTypeExpected => pure NoTypeExpected
    ConditionExpected => pure NoTypeExpected
    TypeExpected _ => pure NoTypeExpected
    _ => do
      case earlierBreakValues.typeOfFirstValue of
        TcNeverType => decideOpenPartsOfExpectedType breakValueSpan expectedOfBreakValues earlierBreakValues.commonType
        _ => pure ()
      expectedWithFilledHoles <- typeExpectationOfNextJoinedValue expectedOfBreakValues earlierBreakValues.typeOfFirstValue
      hideArrayTypesInFilledHolesFromRepetitions breakValueSpan expectedOfBreakValues expectedWithFilledHoles

--------------------------------------------------------------------------------
-- Pass B: expressions and statements
--------------------------------------------------------------------------------

-- KEEPING THIS MODULE FAST TO COMPILE
--
-- The problem: after a small edit of the `mutual` block below, even after only renaming one of
-- its functions, compiling this module may suddenly take minutes and gigabytes of memory.
-- Nearly all of that goes into one step, in which Idris proves that the functions of the block
-- terminate.
--
-- The cause: the functions of the block call each other, so Idris has to follow the chains of
-- calls through all of them. For each chain it notes how the arguments get smaller, and it also
-- keeps the list of the calls in the chain, only to show it in an error message. When it joins
-- two chains, it joins their lists as well. The lists can double in length again and again, up
-- to millions of calls, and building them takes the time and the memory. How long they get
-- depends on the order in which Idris joins the chains, which follows the alphabetical order of
-- the function names. That is why the effect of an edit is hard to predict. The algorithm is in
-- Core/Termination/SizeChange.idr of the Idris 2 compiler.
--
-- The solution: keep the number of functions in the block small, since every function adds
-- chains of calls.
--   - Write code that calls functions of the block, and that only one function needs, directly
--     in that function. This is why some functions below are long. Splitting a long function
--     into several usually makes compiling slower.
--   - Put code that calls no function of the block in another module, such as OperatorRules.
--   - Code that calls one function of the block can also be in another module when it receives
--     that function as an argument, as checkWrittenTypeIsSizedAndSupported receives
--     evalConstExprNat.
--   - Do not skip the proof with `assert_total`: Idris would then accept a function that may
--     never finish.
--
-- A similar problem: where a recursive call takes a part of a node, match on the node by itself,
-- and not on a pair that holds it, as `case (expressionNode, expectedType) of` does. Idris does
-- not see that a part taken out of a pair is smaller than the whole node. After a long time, it
-- then reports that nearly every function of the block is not total. Match on the second value
-- in a nested `case` instead.
--
-- To find out whether this step is the slow one, edit this module and run
--   pack --extra-args="--log totality.termination:6" typecheck leaf
-- It prints a line for each function whose termination is checked. If the output stops for long
-- after a line that names a function of the block, this step is the slow one.

mutual
  ||| Infers an expression's type and records it for the expression's node. An expression
  ||| of type `!` never finishes, so the path through it has diverged, as in Rust. A name does
  ||| not have that type after `let a = return;`: its open type only defaults to `!`. The
  ||| expression may have decided the operand types of earlier operations, which are then
  ||| completed, so that the rule that uses the expression sees their types, unless the
  ||| expression leaves them, as completePendingOperationsAfterExpression says. A place whose
  ||| type is still open after that is noted for recordReborrowsOfArgumentValues.
  |||
  ||| As in Rust, what is expected of the expression reaches its parts: a literal, possibly
  ||| under a unary minus, takes an expected primitive when it can, and a tuple, an array, a
  ||| repetition, a block, an `if` and a `loop` pass on what is expected of their components,
  ||| elements, final expression, branches and `break` values, so that each of them may be
  ||| coerced. A `-` and a `!` pass it on to their operand, as checkOperandOfNegationOrLogicalNot
  ||| says. A borrow of a new value passes on what typeExpectationOfBorrowedOperand takes from the
  ||| expected reference, but the value keeps its own type: in
  ||| `[x, &loop { if c { break y; } break s; }]` with `x: & & &i32`, `y: & &i32` and
  ||| `s: &i32`, the loop is a `&i32`. Whether the type of the expression itself must fit is for
  ||| the caller to decide, as checkExpression does: `&{ return; }` is a `&!`, and an error
  ||| where a `&i32` is expected. No other expression takes anything from an expected type.
  inferExpression : (expected : TypeExpectation) -> ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferExpression expected (MkAstNode expressionInfo _ expressionNode) = do
    expressionType <- inferExpressionNodeType expected expressionInfo expressionNode
    recordExpressionType expressionInfo.nodeId expressionType
    case expressionType of
      TcNeverType => setCurrentPathDiverges True
      _ => pure ()
    completePendingOperationsAfterExpression expected expressionNode
    case expressionNode of
      ExprPlace _ => recordPlaceWhoseTypeIsStillOpen expressionInfo.nodeId expressionType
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
        indexedType <- inferExpression NoTypeExpected indexedObject
        indexType <- inferExpression NoTypeExpected index
        applyTypingRule (IndexingRule placeSpan indexedType index indexType)
      PlaceTupleIndex indexedTuple indexText => do
        componentIndex <- tupleComponentIndex indexedTuple.astInfo.span indexText
        tupleType <- inferExpression NoTypeExpected indexedTuple
        typeTupleIndexing placeSpan tupleType componentIndex
      PlaceField fieldObject fieldName => do
        _ <- inferExpression NoTypeExpected fieldObject
        liftTypeError (UnknownMember fieldName.nodeValue.nameNodeText fieldName.astInfo.span)
      PlaceDereference dereferencedReference => do
        referenceType <- inferExpression NoTypeExpected dereferencedReference
        applyTypingRule (DereferenceRule placeSpan referenceType)

  ||| The type of one expression node; inferExpression records it. Each construct has an arm of
  ||| its own and there is no wildcard arm, so a new construct must say what it does with an
  ||| expected type.
  inferExpressionNodeType : (expected : TypeExpectation) -> AstInfo -> ExpressionNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferExpressionNodeType expected expressionInfo expressionNode =
    case expressionNode of
      ExprLiteral (MkAstNode literalInfo literalMetadata literalNode) =>
        case literalNode of
          LiteralIntegerRaw rawLiteralText => do
            expectedPrimitive <- expectedPrimitiveOfLiteral expected
            typeIntegerLiteral False expressionInfo rawLiteralText expectedPrimitive
          LiteralFloatRaw rawLiteralText => do
            expectedPrimitive <- expectedPrimitiveOfLiteral expected
            typeFloatLiteral expressionInfo.span rawLiteralText expectedPrimitive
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
      ExprTuple components => do
        expectedOfComponents <- typeExpectationsOfTupleComponents expected components
        -- As in Rust, the type of a component of type `!` is opened as soon as the component is
        -- typed. A component whose type only a later one makes `!` keeps that type: after
        -- `let x = return;`, `(x, { let r = [&x, &return]; 1 })` is a `(!, i32)`.
        componentTypes <-
          traverse
            (\(expectedOfComponent, component) => do
              componentType <- inferSizedExpression expectedOfComponent (assert_smaller components component)
              openTypeIfNever component.astInfo.span componentType)
            (zip expectedOfComponents components)
        pure (TcTupleType componentTypes)
      ExprArray elements => inferArrayType expected expressionInfo elements
      ExprRepeatedArray element count => do
        typeOfRepeatedElement <- inferSizedExpression (typeExpectationOfRepeatedElement expected) element
        elementType <- openTypeIfNever element.astInfo.span typeOfRepeatedElement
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
                        firstArgumentType <- inferSizedExpression NoTypeExpected firstArgument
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
                        numeratorType <- inferExpressionWhereOpenTypeIsExpected numerator
                        numeratorParameterType <- applyTypingRule (TurnsArgumentRule numerator.astInfo.span integerTypes numeratorType)
                        denominatorType <- inferExpressionWhereOpenTypeIsExpected denominator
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
                        ignore (inferExpression NoTypeExpected argument)
                        liftTypeError (ParamNameNotStringLiteral argument.astInfo.span)
                      _ => liftTypeError (WrongArgumentCount 1 (length arguments) expressionInfo.span)
                  Nothing => inferExpression NoTypeExpected callee
              Just _ => inferCallType expressionInfo callee arguments
              Nothing => unreachable __FILE__ {function = "inferExpressionNodeType"} {reason = "the callee name's symbol is not in the symbol table"}
          _ => inferCallType expressionInfo callee arguments
      -- No supported type has methods, so a method is always unknown; the receiver and the
      -- arguments are checked first, so their own errors come before it.
      ExprMethodCall receiver methodName methodArguments => do
        _ <- inferExpression NoTypeExpected receiver
        traverse_ (\argument => inferExpression NoTypeExpected (assert_smaller methodArguments argument)) methodArguments
        liftTypeError (UnknownMember methodName.nodeValue.nameNodeText methodName.astInfo.span)
      ExprUnary operatorNode operand =>
        case (operatorNode.nodeValue, operand) of
          (UnaryNegate, MkAstNode operandInfo _ (ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)))) => do
            expectedPrimitive <- expectedPrimitiveOfLiteral expected
            literalType <- typeIntegerLiteral True expressionInfo rawLiteralText expectedPrimitive
            negatedLiteralType <- applyTypingRule (NegationRule expressionInfo.span literalType)
            recordExpressionType operandInfo.nodeId negatedLiteralType
            pure negatedLiteralType
          (UnaryNegate, MkAstNode operandInfo _ (ExprLiteral (MkAstNode _ _ (LiteralFloatRaw rawLiteralText)))) => do
            expectedPrimitive <- expectedPrimitiveOfLiteral expected
            negatedLiteralType <- typeFloatLiteral operandInfo.span rawLiteralText expectedPrimitive
            recordExpressionType operandInfo.nodeId negatedLiteralType
            pure negatedLiteralType
          (UnaryNegate, _) => do
            operandType <- inferExpression expected operand
            checkOperandOfNegationOrLogicalNot expected operand operandType
            applyTypingRule (NegationRule expressionInfo.span operandType)
          (UnaryLogicalNot, _) => do
            operandType <- inferExpression expected operand
            checkOperandOfNegationOrLogicalNot expected operand operandType
            applyTypingRule (LogicalNotRule expressionInfo.span operandType)
          (UnaryBorrow borrowKind, _) => do
            expectedOfOperand <- typeExpectationOfBorrowedOperand expected operand
            borrowedType <- inferExpression expectedOfOperand operand
            referenceType <- applyTypingRule (BorrowRule expressionInfo.span borrowKind borrowedType)
            when (borrowKind == MutableBorrow) $ do
              referenceTypesBorrowedThrough <- referenceTypesToReachPlace operand
              recordAccessThroughReferencesCheck (MutableBorrowThroughReferencesCheck expressionInfo.span referenceTypesBorrowedThrough)
            pure referenceType
      -- `a && b` and `a || b` need two `bool` operands and are `bool`; `bit` is not accepted. As
      -- in Rust, the left operand must be a `bool` before the right one is typed: with `x: i32`,
      -- `x && { x }` is an error at the first `x`. An operand of type `!` never produces a value,
      -- so it fits `bool`, as in `c || return false`. The right operand may not run, so the path
      -- after the operator has diverged only when it had diverged after the left operand.
      ExprBinary (MkAstNode _ _ binaryOperator) left right =>
        if binaryOperator `elem` [BinaryLogicalAnd, BinaryLogicalOr]
          then do
            checkExpression (TcPrimitiveType TypPrimBool) left
            checkerStateAfterLeftOperand <- get
            checkExpression (TcPrimitiveType TypPrimBool) right
            setCurrentPathDiverges checkerStateAfterLeftOperand.inferenceState.currentPathDiverges
            pure (TcPrimitiveType TypPrimBool)
          else inferBinaryOperationType expressionInfo binaryOperator left right
      -- As in Rust, both endpoints have one type, the range's element type: the end is
      -- checked against the start's type. Endpoints may have any type; `for` and
      -- indexing constrain it where the range is used. The parser rejects `a..=` and
      -- `..=` without an end, so an inclusive operator always has one. A range holds
      -- its endpoints by value, and when the start's type is still open, checking the
      -- end may show it to be or to hold a slice, which is then reported at the end.
      ExprRange (Just start) (MkAstNode _ _ rangeOperator) (Just end) => do
        startType <- inferSizedExpression NoTypeExpected start
        -- A start of type `!` never produces a value, so, as in Rust, the end decides
        -- the element type: `(return 1)..5` has the type of `5`.
        elementType <- openTypeIfNever end.astInfo.span startType
        checkExpression elementType end
        ignore (applyTypingRule (ValueHeldByValueRule end.astInfo.span elementType))
        pure (TcRangeType (BoundedRange rangeOperator) elementType)
      ExprRange (Just start) _ Nothing => do
        startType <- inferSizedExpression NoTypeExpected start
        elementType <- openTypeIfNever start.astInfo.span startType
        pure (TcRangeType FromRange elementType)
      ExprRange Nothing (MkAstNode _ _ rangeOperator) (Just end) => do
        endType <- inferSizedExpression NoTypeExpected end
        elementType <- openTypeIfNever end.astInfo.span endType
        pure (TcRangeType (ToRange rangeOperator) elementType)
      -- `..` has no endpoint to give it an element type. Its only use is as a slice
      -- index, so its element type is the index type `usize`.
      ExprRange Nothing _ Nothing => pure (TcRangeType FullRange (TcPrimitiveType TypPrimUsize))
      ExprCast operand target => do
        sourceType <- inferExpression NoTypeExpected operand
        checkWrittenTypeIsSizedAndSupported (\lengthExpression => evalConstExprNat (assert_smaller target lengthExpression)) target
        targetLeafType <- writtenLeafTypeM (\lengthExpression => evalConstExprNat (assert_smaller target lengthExpression)) target
        giveUnsuffixedIntegerLiteralItsCastTargetType operand sourceType targetLeafType
        giveUnsuffixedFloatLiteralItsCastTargetType operand sourceType targetLeafType
        recordDeferredTypeRuleCheck (DeferredCastCheck expressionInfo.span sourceType targetLeafType)
        pure (leafTypeToTcType targetLeafType)
      ExprBlock block => inferBlockType expected block
      ExprIf ifNode => do
        expectedOfBranches <- typeExpectationOfBranches expected
        joinedBranches <- inferClassicalIfType expectedOfBranches TcNeverType expressionInfo ifNode
        case (expected, expectedOfBranches) of
          -- inferExpression completes the operations after this `if`.
          (NoTypeExpected, _) => pure ()
          (ConditionExpected, _) => pure ()
          -- Each branch was checked against the expected type, so the branches were not joined.
          (_, TypeExpected _) => pure ()
          -- The branches were joined, and inferExpression completes no operations after an `if` of
          -- which a type is expected, as a whole or only in part.
          _ => completePendingOperations
        openTypeIfNever expressionInfo.span joinedBranches.commonType
      ExprQIf ifNode => notImplemented __FILE__ {function = "inferExpressionNodeType"} {feature = "qif"}
      ExprSIf ifNode => notImplemented __FILE__ {function = "inferExpressionNodeType"} {feature = "sif"}
      ExprMatch matchNode => notImplemented __FILE__ {function = "inferExpressionNodeType"} {feature = "match"}
      ExprQMatch matchNode => notImplemented __FILE__ {function = "inferExpressionNodeType"} {feature = "qmatch"}
      ExprSMatch matchNode => notImplemented __FILE__ {function = "inferExpressionNodeType"} {feature = "smatch"}
      ExprLoop loopBody => do
        maybeSuggestedType <- suggestedTypeOfLoop expected
        case maybeSuggestedType of
          Just suggestedType => do
            let noBreakValues = MkValuesJoinedSoFar {commonType = suggestedType} {typeOfFirstValue = suggestedType} {values = []}
            let loopContext = ValueLoop noBreakValues (TypeExpected suggestedType) {aBreakHasBeenSeen = False} {aBreakLetsItFinish = False}
            inferLoopType loopContext expressionInfo.span loopBody
          Nothing => do
            expectedOfBreakValues <- typeExpectationOfBreakValues expected
            case expected of
              -- This type is open, as a whole or in a part. As in Rust, the first `break` value
              -- decides the expected type itself, so the code after the `break` finds it decided.
              TypeExpected openExpectedType => do
                let noBreakValues = MkValuesJoinedSoFar {commonType = openExpectedType} {typeOfFirstValue = TcNeverType} {values = []}
                let loopContext = ValueLoop noBreakValues expectedOfBreakValues {aBreakHasBeenSeen = False} {aBreakLetsItFinish = False}
                inferLoopType loopContext expressionInfo.span loopBody
              -- Nothing is expected of the `loop`, or a condition, or a type only in part.
              _ => do
                typeOfFirstBreakValue <- freshTypeVariableThatMayBecomeSlice expressionInfo.span
                let noBreakValues = MkValuesJoinedSoFar {commonType = typeOfFirstBreakValue} {typeOfFirstValue = TcNeverType} {values = []}
                let loopContext = ValueLoop noBreakValues expectedOfBreakValues {aBreakHasBeenSeen = False} {aBreakLetsItFinish = False}
                loopType <- inferLoopType loopContext expressionInfo.span loopBody
                -- A `loop` without a `break` leaves the new type open, and so does one whose first
                -- `break` value holds a function or a gate, but every type must be known in the end.
                giveExpectedTypeToOpenType expressionInfo.span loopType typeOfFirstBreakValue
                pure loopType
      -- As in Rust, a `while` never makes the path after it diverge, not even when its
      -- condition diverges: `fn f() -> i32 { while return 1 { }; }` is rejected. Its body must
      -- be `()` or `!`, and a `break` inside it takes no value.
      ExprWhile whileCondition whileBody => do
        checkerStateBeforeWhile <- get
        let pathDivergedBeforeWhile = checkerStateBeforeWhile.inferenceState.currentPathDiverges
        checkCondition "while" whileCondition
        pushEnclosingLoop UnitLoop
        bodyType <- inferBlockType NoTypeExpected whileBody
        checkAssignabilityAndRecordCoercions (blockTailSpanOrBlockSpan whileBody) (blockTailNodeIdOrBlockNodeId whileBody) TcUnitType bodyType
        popEnclosingLoop
        setCurrentPathDiverges pathDivergedBeforeWhile
        pure TcUnitType
      -- The iterated value is held by value. The body may run zero times, so the loop
      -- diverges only when its iterable does. Its body must be `()` or `!`, and a `break`
      -- inside it takes no value.
      ExprFor forPattern iterable forBody => do
        iterableType <- inferSizedExpression NoTypeExpected iterable
        checkerStateAfterIterable <- get
        let pathDivergedAfterIterable = checkerStateAfterIterable.inferenceState.currentPathDiverges
        elementType <- applyTypingRule (ForIterationRule iterable.astInfo.span iterableType)
        recordLetPatternType [] forPattern elementType
        pushEnclosingLoop UnitLoop
        bodyType <- inferBlockType NoTypeExpected forBody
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
                  then ignore (inferExpression NoTypeExpected value)
                  else checkExpression returnType value
              Nothing => checkAssignabilityAndRecordCoercions expressionInfo.span expressionInfo.nodeId returnType TcUnitType
            pure TcNeverType
      ExprCtrl control =>
        case control of
          ControlledBlock controlQbits onBasisRaw controlledBlock => liftTypeError (UnsupportedFeature "ctrl block" expressionInfo.span)
          -- A call handles the controlled callable that it calls, so this one is stored or passed on.
          ControlledCallable controlQbits onBasisRaw controlledCallable => liftTypeError (UnsupportedFeature "stored controlled callable" expressionInfo.span)
      ExprAdjoint adjoint => liftTypeError (UnsupportedFeature "adjoint" expressionInfo.span)

  ||| Infers an expression of which a type is expected that is not known yet, such as the
  ||| initializer of a `let` without an annotation, an array element or a right operand. As in
  ||| Rust, the value of a block or of a `loop` in the expression decides that type, and the
  ||| expression must then fit it: with `r: &i32`, the block in `let a = -{ r };` decides on
  ||| `&i32`, which the `i32` of the negation does not fit, while `-r` and `-{ *r }` are
  ||| accepted. The value may be a slice, as in `let _ = a[1..3];`, and the expression keeps its
  ||| own type. No operations are completed here: none waits for the expected type, which is
  ||| new, and an expression whose parts are joined completes the ones that the join decides.
  |||
  ||| No other code can decide the expected type, so it is fixed to `!` when the expression has
  ||| that type.
  inferExpressionWhereOpenTypeIsExpected : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferExpressionWhereOpenTypeIsExpected expression@(MkAstNode expressionInfo _ _) = do
    openExpectedType <- freshTypeVariableThatMayBecomeSlice expressionInfo.span
    expressionType <- inferExpression (TypeExpected openExpectedType) expression
    resolvedExpectedType <- resolveTcTypeThroughFixedVariables openExpectedType
    resolvedExpressionType <- resolveTcTypeThroughFixedVariables expressionType
    case (resolvedExpectedType, resolvedExpressionType) of
      (TcVariable GeneralTypeDomain expectedVariableId, TcNeverType) => recordInferenceVariableState expectedVariableId (FixedTypeVariable TcNeverType)
      _ => checkValueFitsOrDecidesExpectedType expressionInfo.span expressionInfo.nodeId openExpectedType expressionType
    pure expressionType

  ||| Infers an expression whose value is held by value: a tuple component, the first element of
  ||| an array, a repeated element, the first or only endpoint of a range, the first argument of
  ||| a math function and the value that a `for` iterates. Where a type is expected of the
  ||| expression, it has that type, to which it may be coerced. Where a type is expected only in
  ||| part, the expression keeps its own type, whose parts fit the expected ones, and decides the
  ||| parts that are still open, as decideOpenPartsOfExpectedType says.
  |||
  ||| A part that is expected as an OpenTypeExpected is decided by the expression too, as
  ||| decideOpenTypeExpectedOfPart says. The part before may have decided the operand types of earlier
  ||| operations, and one of these a type that is still open here, so they are completed first.
  inferSizedExpression : (expected : TypeExpectation) -> ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferSizedExpression expected expression =
    case expected of
      TypeExpected expectedType => do
        checkExpression expectedType expression
        pure expectedType
      OpenTypeExpected expectedType => do
        completePendingOperations
        expectedTypeIsStillOpen <- expectedTypeIsOpenAsAWhole expected
        if expectedTypeIsStillOpen
          then do
            expressionType <- inferExpression (TypeExpected expectedType) expression
            decideOpenTypeExpectedOfPart expectedType expression expressionType
          else do
            checkExpression expectedType expression
            pure expectedType
      NoTypeExpected => do
        expressionType <- inferExpressionWhereOpenTypeIsExpected expression
        ignore (applyTypingRule (ValueHeldByValueRule expression.astInfo.span expressionType))
        pure expressionType
      -- A type is expected of the expression only in part.
      _ => do
        completePendingOperations
        expressionType <- inferExpression expected expression
        ignore (applyTypingRule (ValueHeldByValueRule expression.astInfo.span expressionType))
        decideOpenPartsOfExpectedType expression.astInfo.span expected expressionType
        pure expressionType

  ||| When a type is expected of the elements, each of them is checked against it. Otherwise
  ||| their types are joined, so a mismatch is reported at the first element that does not fit
  ||| the ones before it, or, as inferLaterJoinedValue says, at a part of it that does not fit
  ||| the first one, and an empty array gets a general element variable, which a type expected
  ||| of the array or a later use may solve. The type of an element is resolved as soon as the
  ||| element is typed, as joinedValuesOfOneValue requires.
  |||
  ||| The elements are also joined when a type is expected of them only in part. It is then
  ||| expected of each element, and, as typeExpectationOfNextJoinedValue says, a later one takes the
  ||| type of the first one where nothing else is expected.
  inferArrayType : (expected : TypeExpectation) -> (arrayInfo : AstInfo) -> (elements : List ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferArrayType expected arrayInfo elements = do
    expectedOfElements <- typeExpectationOfArrayElements expected
    case expectedOfElements of
      TypeExpected expectedElementType => do
        traverse_ (\element => checkExpression expectedElementType (assert_smaller elements element)) elements
        pure (TcArrayType expectedElementType (length elements))
      _ =>
        case elements of
          [] => do
            elementType <- freshTypeVariable arrayInfo.span GeneralTypeDomain
            pure (TcArrayType elementType 0)
          firstElement :: remainingElements => do
            firstElementType <- inferSizedExpression expectedOfElements firstElement
            resolvedFirstElementType <- resolveTcTypeThroughFixedVariables firstElementType
            referenceTypesToReachFirstElement <- referenceTypesToReachPlace firstElement
            let firstElementValue = MkJoinedValue firstElement.astInfo.nodeId firstElement.astInfo.span referenceTypesToReachFirstElement {isReborrowed = False}
            joinedElements <-
              foldlM
                (\elementsJoinedSoFar, laterElement => do
                  laterElementType <-
                    case expectedOfElements of
                      NoTypeExpected => inferLaterJoinedValue elementsJoinedSoFar.typeOfFirstValue (assert_smaller elements laterElement) {aRepetitionIsTypedByItself = True}
                      _ => do
                        -- As in inferLaterJoinedValue, a value before may have decided the type of
                        -- an operation in the first one.
                        completePendingOperations
                        expectedWithFilledHoles <- typeExpectationOfNextJoinedValue expectedOfElements elementsJoinedSoFar.typeOfFirstValue
                        expectedOfLaterElement <- hideArrayTypesInFilledHolesFromRepetitions laterElement.astInfo.span expectedOfElements expectedWithFilledHoles
                        inferExpression expectedOfLaterElement (assert_smaller elements laterElement)
                  ignore (applyTypingRule (ValueHeldByValueRule laterElement.astInfo.span laterElementType))
                  resolvedLaterElementType <- resolveTcTypeThroughFixedVariables laterElementType
                  referenceTypesToReachLaterElement <- referenceTypesToReachPlace laterElement
                  let laterElementValue = MkJoinedValue laterElement.astInfo.nodeId laterElement.astInfo.span referenceTypesToReachLaterElement {isReborrowed = False}
                  joinValues laterElement.astInfo.span elementsJoinedSoFar (joinedValuesOfOneValue laterElementValue resolvedLaterElementType))
                (joinedValuesOfOneValue firstElementValue resolvedFirstElementType)
                remainingElements
            checkReborrowsOfCompletedJoin joinedElements
            recordReborrowsOfCompletedJoin joinedElements
            case expected of
              -- inferExpression completes the operations after this array.
              NoTypeExpected => pure ()
              ConditionExpected => pure ()
              -- It completes none after an array of which a type is expected, as a whole or only in part.
              _ => completePendingOperations
            elementType <- openTypeIfNever arrayInfo.span joinedElements.commonType
            pure (TcArrayType elementType (length elements))

  ||| The type of `a op b` for an operator other than `&&` and `||`. As in Rust, an operand of
  ||| type `!` of a comparison has an open type, which defaults to `!`. A right one takes the
  ||| type that the left one compares with, as in `c == return`. A left one decides nothing
  ||| before that default, so `(return) == x` leaves the type of `x` to other code, and is an
  ||| error when that gives it another type than `!`.
  inferBinaryOperationType : (operationInfo : AstInfo) -> BinaryOperator -> (left : ResolvedExpr) -> (right : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferBinaryOperationType operationInfo binaryOperator left right = do
    let operandsAreCompared = binaryOperator `elem` [BinaryEqual, BinaryNotEqual, BinaryLess, BinaryLessEqual, BinaryGreater, BinaryGreaterEqual]
    inferredLeftType <- inferExpression NoTypeExpected left
    if operandsAreCompared
      then do
        leftType <- openTypeIfNever left.astInfo.span inferredLeftType
        resolvedLeftType <- resolveTcTypeThroughFixedVariables leftType
        maybeTypeToCheckRightAgainst <- typeRightOperandOfComparisonIsCheckedAgainst binaryOperator right.astInfo.span resolvedLeftType
        rightType <-
          case maybeTypeToCheckRightAgainst of
            Just expectedRightType => do
              checkExpression expectedRightType right
              pure expectedRightType
            Nothing => do
              inferredRightType <- inferExpressionWhereOpenTypeIsExpected right
              openTypeIfNever right.astInfo.span inferredRightType
        applyTypingRule (BinaryOperationRule operationInfo.span (show binaryOperator) binaryOperator leftType rightType)
      else do
        inferredRightType <- inferExpressionWhereOpenTypeIsExpected right
        applyTypingRule (BinaryOperationRule operationInfo.span (show binaryOperator) binaryOperator inferredLeftType inferredRightType)

  ||| As in Rust, a `loop` has the join of the values of all its breaks, unreachable ones
  ||| included, with `()` for a bare `break`, and is `!` without a break. The path after a
  ||| loop that no break lets finish has diverged. A break lets it finish unless the break's
  ||| own value diverges, even when the path to the break has diverged, so
  ||| `fn f() -> i32 { loop { return 1; break; }; }` is rejected. The body must be `()` or `!`.
  |||
  ||| `loopContext` is the entry of the loop before its first break. When it has a suggested
  ||| type, the value of the first break must fit that type, as in Rust. In every loop, a later
  ||| break may still change the type that the breaks share, and the earlier values are then
  ||| coerced to it: with `m`, `n: &mut i32` and `s: &i32`, the loop in `[m, loop { if c { break
  ||| n; } break s; }]` is a `&i32`, and so is the one in `&loop { if c { break n; } break s; }`.
  ||| So `let r: &mut i32 = loop { if c { break n; } break s; };` is a TypeMismatch at the loop.
  ||| It is one without the annotation too, since the first break decides the type that the `let`
  ||| expects, as joinFirstBreakValueToOpenType says.
  inferLoopType : (loopContext : LoopContext) -> (loopSpan : SourceSpan) -> (loopBody : Block ResolvedAstPhase) -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferLoopType loopContext loopSpan loopBody = do
    checkerStateBeforeLoop <- get
    let pathDivergedBeforeLoop = checkerStateBeforeLoop.inferenceState.currentPathDiverges
    pushEnclosingLoop loopContext
    bodyType <- inferBlockType NoTypeExpected loopBody
    checkAssignabilityAndRecordCoercions (blockTailSpanOrBlockSpan loopBody) (blockTailNodeIdOrBlockNodeId loopBody) TcUnitType bodyType
    checkerStateAfterBody <- get
    popEnclosingLoop
    case checkerStateAfterBody.inferenceState.enclosingLoops of
      ValueLoop breakValues _ aBreakHasBeenSeen aBreakLetsItFinish :: _ => do
        setCurrentPathDiverges (pathDivergedBeforeLoop || not aBreakLetsItFinish)
        if aBreakHasBeenSeen
          then do
            checkReborrowsOfCompletedJoin breakValues
            recordReborrowsOfCompletedJoin breakValues
            openTypeIfNever loopSpan breakValues.commonType
          else pure TcNeverType
      _ => unreachable __FILE__ {function = "inferLoopType"} {reason = "the loop's own entry is not the innermost enclosing loop after its body"}

  ||| A `break` never finishes, so it is `!`. As in Rust, its value, `()` when it has none,
  ||| joins the innermost loop's break values whether or not the break is reachable. The break
  ||| lets the loop finish unless its own value diverges, whatever comes before the break, so
  ||| the path is taken as not diverged where the value starts. A `while` or `for` takes no
  ||| break value.
  |||
  ||| How the value is typed depends on what the loop expects of its break values:
  |||   - Where that is a type, it is the loop's suggested type. A value that cannot change the type
  |||     of the loop, as breakValueMustFitExpectedType says, is checked against it. Any other value
  |||     is inferred by inferLaterJoinedValue, as one after a value of that type.
  |||   - Where that is nothing, the values are joined as the elements of an array are, and
  |||     inferLaterJoinedValue infers them. When the loop has no suggested type, however, its open
  |||     type is expected of the first value, and of a later one while that type is open and every
  |||     earlier value has type `!`: with `k: classical fn()` and `h: fn()`, `let g = loop { if c
  |||     { break return; } break loop { if c { break k; } break h; }; };` is accepted.
  |||   - Where that is a type only in part, the values are joined as well. It is expected of each
  |||     value. The first one decides its open parts, unless other code did, and a later one takes
  |||     the type of the first one where nothing else is expected, as
  |||     typeExpectationOfNextJoinedValue says. While every earlier value has type `!` or an open
  |||     type, what is known by now of the type of the loop decides the open parts first: with `y`
  |||     and `z` of open type, after `let mut e = &[y];`, `e = &loop { if c { break z; } let _:
  |||     [&[i32]; 1] = z; break [&[1]]; };` is accepted.
  |||   - In a condition, checkValueWhereConditionIsExpected checks each value, and the values are
  |||     then joined. Once the earlier ones are `bool`, a later one can only be a `bool` too, so it
  |||     is checked against that type, as in Rust: `if loop { if c { break true; } break loop {
  |||     break 1; }; } { }` is a TypeMismatch at the `1`, not at the inner loop.
  |||
  ||| As in Rust, a break inside a value of which the loop's open type is expected comes first and
  ||| decides that type, which the rest of the value must then fit: with `m: &mut i32` and `s:
  ||| &i32`, `loop { break { if c { break m; } s }; }` is a TypeMismatch at the last `s`. A loop
  ||| that is a later value decides it too: `let r = loop { if c { break return; } break loop { if
  ||| c { break m; } break s; }; };` is a TypeMismatch at the outer loop. Without the `let`, nothing
  ||| is expected of the outer loop, and it is accepted.
  |||
  ||| Post-parse validation lets a qalloc count jump to a loop or function around it. The
  ||| count is a constant expression, checked outside both, so no jump may leave it.
  inferBreakType : (breakInfo : AstInfo) -> (breakValue : Maybe ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferBreakType breakInfo breakValue = do
    checkerStateBeforeBreak <- get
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
      ValueLoop earlierBreakValues expectedOfBreakValues aBreakHasBeenSeen _ :: _ => do
        let breakValueSpan = maybe breakInfo.span (\value => value.astInfo.span) breakValue
        partialExpectationOfThisBreakValue <- partialTypeExpectationOfNextBreakValue breakValueSpan expectedOfBreakValues earlierBreakValues
        breakValueType : TcType <-
          case breakValue of
            Nothing => pure TcUnitType
            Just value =>
              case expectedOfBreakValues of
                TypeExpected expectedType =>
                  if breakValueMustFitExpectedType expectedType
                    then do
                      checkExpression expectedType (assert_smaller breakValue value)
                      pure expectedType
                    else inferLaterJoinedValue expectedType (assert_smaller breakValue value) {aRepetitionIsTypedByItself = False}
                ConditionExpected => do
                  resolvedCommonType <- resolveTcTypeThroughFixedVariables earlierBreakValues.commonType
                  case resolvedCommonType of
                    TcPrimitiveType TypPrimBool => do
                      checkExpression resolvedCommonType (assert_smaller breakValue value)
                      pure resolvedCommonType
                    _ => inferExpression ConditionExpected (assert_smaller breakValue value)
                NoTypeExpected => do
                  resolvedCommonType <- resolveTcTypeThroughFixedVariables earlierBreakValues.commonType
                  case (earlierBreakValues.typeOfFirstValue, aBreakHasBeenSeen, resolvedCommonType) of
                    -- The first break value of a loop without a suggested type.
                    (TcNeverType, False, _) => inferExpression (TypeExpected earlierBreakValues.commonType) (assert_smaller breakValue value)
                    -- Every earlier break value has type `!`, and nothing has decided the loop's type.
                    (TcNeverType, True, TcVariable GeneralTypeDomain _) => inferExpression (TypeExpected earlierBreakValues.commonType) (assert_smaller breakValue value)
                    -- Every earlier break value has type `!`, but the loop's body has decided its type.
                    (TcNeverType, True, _) => inferLaterJoinedValue earlierBreakValues.commonType (assert_smaller breakValue value) {aRepetitionIsTypedByItself = True}
                    -- The type of the first break value, or the suggested type before it.
                    (typeOfFirstValue, _, _) => inferLaterJoinedValue typeOfFirstValue (assert_smaller breakValue value) {aRepetitionIsTypedByItself = True}
                -- A type is expected of the break values only in part.
                _ => inferExpression partialExpectationOfThisBreakValue (assert_smaller breakValue value)
        let breakValueNodeId = maybe breakInfo.nodeId (\value => value.astInfo.nodeId) breakValue
        -- A slice is a TypeMismatch where a known type is expected, as in Rust, and in a condition.
        case expectedOfBreakValues of
          TypeExpected expectedType =>
            when (resolvedTypeHoldsOpenGeneralVariable expectedType) $
              ignore (applyTypingRule (ValueHeldByValueRule breakValueSpan breakValueType))
          ConditionExpected => checkValueWhereConditionIsExpected breakValueSpan breakValueType
          _ => ignore (applyTypingRule (ValueHeldByValueRule breakValueSpan breakValueType))
        referenceTypesToReachBreakValue <- maybe (pure []) referenceTypesToReachPlace breakValue
        joinBreakValueToInnermostLoop (MkJoinedValue breakValueNodeId breakValueSpan referenceTypesToReachBreakValue {isReborrowed = False}) breakValueType
        -- Typing an array literal or a variable decides no open part of the type expected of it. The
        -- value decides them only once the join has found that it fits, as in Rust.
        decideOpenPartsOfExpectedType breakValueSpan partialExpectationOfThisBreakValue breakValueType
        pure TcNeverType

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
  ||| is a constant expression. A single argument of any other builtin may be a qbit, an array,
  ||| a slice or a range, so its type is inferred. Several arguments are one qbit each, all owned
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
              argumentType <- inferExpressionWhereOpenTypeIsExpected (assert_smaller callArguments argument)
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
        controlledCallableType <- inferExpression NoTypeExpected controlledCallable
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
            TcVariable GeneralTypeDomain variableId => reportCouldNotInferOperandType variableId
            _ => do
              shownCallableType <- typeToShowInError resolvedCallableType
              liftTypeError (NotCallable shownCallableType controlledCallable.astInfo.span)
        recordExpressionType controlInfo.nodeId (TcFunctionType callableEffect [] parameterTypes resultType)
        callResolution <- callResolutionOfFunctionOrValueCall callee parameterTypes
        recordCallResolution callInfo.nodeId callResolution
        pure resultType
      _ => do
        calleeType <- inferExpression NoTypeExpected callee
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
    angleArgumentType <- inferExpressionWhereOpenTypeIsExpected angleArgument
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
    argumentType <- inferExpressionWhereOpenTypeIsExpected qbitArgument
    findFormAndCheckTypedQbitArguments (typedArguments ++ [(qbitArgument, argumentType)])

  ||| As in Rust, a block with a tail has the tail's type, even when the tail is unreachable,
  ||| but the type of a tail that never finishes is left open, as openTypeIfNever says.
  ||| A block without a tail is `!` when its path has diverged, and `()` otherwise. A block
  ||| starts on a path that has not diverged, so an unreachable block still has its own type.
  ||| The block produces its tail's value, so the tail may not be an unsized slice.
  |||
  ||| A type expected of the block is expected of its tail, whose value may be coerced to it,
  ||| so a mismatch is reported at the tail, and the block has the expected type. The type of a
  ||| block without a tail is checked against the expected one at the block. In a condition,
  ||| both are checked by checkValueWhereConditionIsExpected instead. A type that is expected only
  ||| in part guides the tail, which decides its open parts, and the code around the block checks the
  ||| block's type. The statements of the block may decide an expected type that was open, as
  ||| typeExpectationOfBlockTail says.
  inferBlockType : (expected : TypeExpectation) -> Block ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferBlockType expected block@(MkAstNode blockInfo _ (MkBlockNode _ blockStatements finalExpression)) = do
    checkerStateBeforeBlock <- get
    let pathDivergedBeforeBlock = checkerStateBeforeBlock.inferenceState.currentPathDiverges
    expectedTypeWasOpenBeforeBlock <- expectedTypeIsOpenAsAWhole expected
    setCurrentPathDiverges False
    traverse_ (\statement => checkStatement (assert_smaller block statement)) blockStatements
    blockType <-
      case finalExpression of
        Just tailExpression => do
          expectedOfTail <- typeExpectationOfBlockTail expected expectedTypeWasOpenBeforeBlock
          case expectedOfTail of
            TypeExpected expectedType => do
              expectedTypeIsStillOpen <- expectedTypeIsOpenAsAWhole expectedOfTail
              if expectedTypeIsStillOpen
                then inferBlockTailWhereOpenTypeIsExpected expectedType (assert_smaller block tailExpression)
                else do
                  checkExpression expectedType (assert_smaller block tailExpression)
                  pure expectedType
            ConditionExpected => do
              tailType <- inferExpression ConditionExpected (assert_smaller block tailExpression)
              checkValueWhereConditionIsExpected tailExpression.astInfo.span tailType
              openTypeIfNever tailExpression.astInfo.span tailType
            -- Nothing is expected of the tail, or a type only in part.
            _ => do
              tailType <- inferExpression expectedOfTail (assert_smaller block tailExpression)
              ignore (applyTypingRule (ValueHeldByValueRule tailExpression.astInfo.span tailType))
              decideOpenPartsOfExpectedType tailExpression.astInfo.span expectedOfTail tailType
              openTypeIfNever tailExpression.astInfo.span tailType
        Nothing => do
          checkerStateAfterStatements <- get
          let blockTypeWithoutTail = if checkerStateAfterStatements.inferenceState.currentPathDiverges then TcNeverType else TcUnitType
          case expected of
            TypeExpected expectedType => checkAssignabilityAndRecordCoercions blockInfo.span blockInfo.nodeId expectedType blockTypeWithoutTail
            ConditionExpected => checkValueWhereConditionIsExpected blockInfo.span blockTypeWithoutTail
            _ => pure ()
          pure blockTypeWithoutTail
    checkerStateAfterBlock <- get
    let blockDiverged = checkerStateAfterBlock.inferenceState.currentPathDiverges
    setCurrentPathDiverges (pathDivergedBeforeBlock || blockDiverged)
    pure blockType

  ||| The type of a block's tail where the type expected of the block is still open. The tail's
  ||| value decides that type, unless code inside the tail does: in `x = { rs[{ x = s; 0 }] };`,
  ||| the elements of `rs` are coerced to the type of `s`. A tail that says nothing about the
  ||| type gives the block a type of its own, which the code around the block may compare with
  ||| the expected one.
  inferBlockTailWhereOpenTypeIsExpected : (openExpectedType : TcType) -> (tailExpression : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferBlockTailWhereOpenTypeIsExpected openExpectedType tailExpression@(MkAstNode tailInfo _ _) = do
    tailType <- inferExpression (TypeExpected openExpectedType) tailExpression
    expectedTypeIsLeftOpen <- valueLeavesExpectedTypeOpen openExpectedType tailType
    unless expectedTypeIsLeftOpen $
      coerceExpressionToExpectedType openExpectedType tailExpression tailType
    ignore (applyTypingRule (ValueHeldByValueRule tailInfo.span tailType))
    if expectedTypeIsLeftOpen
      then openTypeIfNever tailInfo.span tailType
      else pure openExpectedType

  ||| The condition of an `if` or a `while`. checkValueWhereConditionIsExpected checks the value
  ||| of a block, an `if` or a `loop` in it, and the rule of conditions the type of the whole
  ||| condition.
  checkCondition : (constructName : String) -> (condition : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) ()
  checkCondition constructName condition@(MkAstNode conditionInfo _ _) = do
    conditionType <- inferExpression ConditionExpected condition
    ignore (applyTypingRule (ConditionRule constructName conditionInfo.span conditionInfo.nodeId conditionType))

  ||| An `if` with an `else` joins the types of its branches, reporting a mismatch at the
  ||| else branch's value. Desugaring gives an `if` without `else` an `else { () }` block
  ||| marked DesugaredElseBlock. Such an `if` has type `()`, so its block must be `()` or
  ||| `!`, as in Rust. The path after the `if` has diverged when the condition diverged or
  ||| every branch did; an `if` without `else` may skip its block. Returns the joined
  ||| branches: their common type is the `if`'s type, which the caller leaves open when it
  ||| is `!`, and the branches of a chained `if` are among them, so a coercion to that type
  ||| is recorded at each branch's own value.
  |||
  ||| A type expected of the branches reaches each branch's block and each chained `if`, as in
  ||| Rust. Each value is then coerced to it, so the branches are not joined: the `if` has the
  ||| expected type, and no values are returned with it. An `if` without `else` is `()`
  ||| whatever is expected, so that type is checked against the expected one at the `if`, and
  ||| nothing is expected of its block. In a condition, checkValueWhereConditionIsExpected
  ||| accepts both a `bool` and a `bit`, so the branches are still joined: one of each is a
  ||| TypeMismatch. They are also joined where a type is expected of them only in part, and, as
  ||| typeExpectationOfNextBranch says, a later branch then takes the type of the first one where
  ||| nothing else is expected. `typeOfFirstBranch` is that type in a chained `if`, and `!` in the
  ||| first `if`. A branch that never finishes does not count as the first one.
  inferClassicalIfType : (expectedOfBranches : TypeExpectation) -> (typeOfFirstBranch : TcType) -> (ifInfo : AstInfo) -> ClassicalIfNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ValuesJoinedSoFar
  inferClassicalIfType expectedOfBranches typeOfFirstBranch ifInfo (MkClassicalIfNode ifCondition ifThenBlock ifElseBranch) = do
    checkCondition "if" ifCondition
    checkerStateAfterCondition <- get
    let pathDivergedAfterCondition = checkerStateAfterCondition.inferenceState.currentPathDiverges
    case ifElseBranch of
      ElseBlock desugaredElseBlock@(MkAstNode _ (MkProvenanceMetadata DesugaredElseBlock) _) => do
        thenType <- inferBlockType NoTypeExpected ifThenBlock
        ignore (inferBlockType NoTypeExpected desugaredElseBlock)
        checkAssignabilityAndRecordCoercions (blockTailSpanOrBlockSpan ifThenBlock) (blockTailNodeIdOrBlockNodeId ifThenBlock) TcUnitType thenType
        setCurrentPathDiverges pathDivergedAfterCondition
        case expectedOfBranches of
          TypeExpected expectedType => checkAssignabilityAndRecordCoercions ifInfo.span ifInfo.nodeId expectedType TcUnitType
          ConditionExpected => checkValueWhereConditionIsExpected ifInfo.span TcUnitType
          _ => pure ()
        pure (joinedValuesOfOneValue (blockValue desugaredElseBlock) TcUnitType)
      _ => do
        expectedOfThenBlock <- typeExpectationOfNextBranch expectedOfBranches typeOfFirstBranch
        thenType <- inferBlockType expectedOfThenBlock ifThenBlock
        checkerStateAfterThenBlock <- get
        let pathDivergedAfterThenBlock = checkerStateAfterThenBlock.inferenceState.currentPathDiverges
        setCurrentPathDiverges pathDivergedAfterCondition
        typeOfFirstBranchForElse <- typeOfFirstBranchAfterThenBlock typeOfFirstBranch thenType
        elseValues <-
          case ifElseBranch of
            ElseBlock elseBlock => do
              expectedWithFilledHoles <- typeExpectationOfNextBranch expectedOfBranches typeOfFirstBranchForElse
              -- As in Rust, each `if` of a chain looks up the expected type anew, so only the type of
              -- this `if`'s own first block is hidden from a repetition.
              expectedOfElseBlock <- hideArrayTypesInFilledHolesFromRepetitions elseBlock.astInfo.span expectedOfThenBlock expectedWithFilledHoles
              joinedValuesOfOneValue (blockValue elseBlock) <$> inferBlockType expectedOfElseBlock elseBlock
            ElseChainedIf (MkAstNode chainedIfInfo _ chainedIfNode) => inferClassicalIfType expectedOfBranches typeOfFirstBranchForElse chainedIfInfo chainedIfNode
        checkerStateAfterElseBranch <- get
        let pathDivergedAfterElseBranch = checkerStateAfterElseBranch.inferenceState.currentPathDiverges
        setCurrentPathDiverges (pathDivergedAfterCondition || (pathDivergedAfterThenBlock && pathDivergedAfterElseBranch))
        case expectedOfBranches of
          TypeExpected expectedType => pure (MkValuesJoinedSoFar {commonType = expectedType} {typeOfFirstValue = expectedType} {values = []})
          _ => joinValues (elseBranchValueSpan ifElseBranch) (joinedValuesOfOneValue (blockValue ifThenBlock) thenType) elseValues
    where
      -- The block moves its value out, so no reference is on the way to it.
      blockValue : Block ResolvedAstPhase -> JoinedValue
      blockValue block = MkJoinedValue (blockTailNodeIdOrBlockNodeId block) (blockTailSpanOrBlockSpan block) [] {isReborrowed = False}

  ||| Infers a value that is joined with the ones before it: a later element of an array,
  ||| a later `break` value of a `loop`, or the first `break` value of a `loop` with a
  ||| suggested type, which stands for the type of the value before it. This function chooses
  ||| the type that is expected of the value. The value keeps its own type, which the caller
  ||| joins with the type of the values before it.
  |||
  ||| As in Rust, the type of the first value is expected of a later one, so the parts of a
  ||| block, an `if`, a tuple or an array must each fit it: with `s: &[i32]`,
  ||| `[s, if c { &[1] } else { &[2, 3] }]` is accepted, and with `a: &[i32; 2]`,
  ||| `[a, { s }]` is a TypeMismatch at the inner `s`, though `[a, s]` joins to slice
  ||| references. With `r: &i32` and `x: i32`, `[r, -{ x }]` is a TypeMismatch at `x`, and
  ||| `[r, -x]` at the negation. The first value's type counts even when a later value has
  ||| changed the common type, but a value of type `!` does not count as one.
  |||
  ||| The first value's type is expected of a later one also when nothing in it can coerce, since
  ||| it may still decide the operand of a `-` or a `!` and the angle type of a call of `turns`,
  ||| also one that is itself the later value: with `let w = [];` and `x: angle64`, `[1i32, { -{
  ||| w[i] } }]` and `[x, turns(1, 4)]` are accepted. A function in that type is a hole, since a
  ||| join finds the least effect that allows all the functions: with `h: fn()`, `[(h, s), (h,
  ||| &[1])]` is accepted, and so is `[(k, s), (h, &[1])]` with `k: classical fn()`, which makes the
  ||| array one of general functions.
  |||
  ||| An open part may be a reference by the time a later value's own part is checked: with `a:
  ||| [&[i32]; 1]` and a `k` whose type is open, the `u` in `[(k, a[k]), (u, &[1])]` decides the
  ||| type of `a[k]`. The join of the value before may have decided the operand types of earlier
  ||| operations, so these are completed before the first value's type is read, as checkExpression
  ||| does before it reads an expected type with an open part.
  |||
  ||| To a `loop`, the first value's type is suggested as well, as inferLoopType says, also
  ||| where it is not expected of the `break` values. A `!` suggests nothing, so the `loop` is
  ||| then typed as one of which nothing is expected.
  |||
  ||| As in Rust, a repetition that is itself a later element of an array, or a later `break`
  ||| value of a `loop` without a suggested type, takes nothing from the first value, and
  ||| neither does one that is the final expression of a block there: with `s: &[i32]` and
  ||| `a: &[i32; 2]`, `[[s; 2], [a; 2]]` is a TypeMismatch at `[a; 2]`, though
  ||| `[[s, s], [a, a]]` is accepted. The same holds in a `loop` whose suggested type tells
  ||| nothing, since it is still open as a whole: in `[x, loop { if c { break [s; 2]; } break
  ||| [a; 2]; }]` with an `x` of open type, `[a; 2]` is a TypeMismatch too. These callers set
  ||| `aRepetitionIsTypedByItself`. A repetition in any other part of a later value, such as
  ||| a branch of an `if`, or in a `break` value of a `loop` with any other suggested type, is
  ||| checked against the type that the first value has there.
  inferLaterJoinedValue : (firstValueType : TcType) -> (laterValue : ResolvedExpr) -> (aRepetitionIsTypedByItself : Bool) -> StateT TypeCheckerState (Either CheckFailure) TcType
  inferLaterJoinedValue firstValueType laterValue@(MkAstNode valueInfo _ valueNode) aRepetitionIsTypedByItself = do
    completePendingOperations
    resolvedFirstValueType <- resolveTcTypeThroughFixedVariables firstValueType
    let expectedOfLaterValue : TypeExpectation
        expectedOfLaterValue =
          case resolvedFirstValueType of
            TcNeverType => NoTypeExpected
            _ => typeExpectationWithHoles resolvedTypeHoldsFunctionValue resolvedFirstValueType
    case valueNode of
      ExprLoop loopBody =>
        case resolvedFirstValueType of
          TcNeverType => inferExpression NoTypeExpected laterValue
          _ => do
            let suggestedValues = MkValuesJoinedSoFar {commonType = resolvedFirstValueType} {typeOfFirstValue = resolvedFirstValueType} {values = []}
            expectedOfBreakValues <-
              case (resolvedFirstValueType, expectedOfLaterValue) of
                (TcVariable GeneralTypeDomain _, _) => pure NoTypeExpected
                -- The suggested type, which each value is checked against or joined with.
                (_, TypeExpected _) => pure expectedOfLaterValue
                -- The `break` values are joined, and a function in one of them does not decide a part
                -- that the first value leaves open, so these parts become holes.
                _ => typeExpectationWithHolesForOpenParts expectedOfLaterValue
            let loopContext = ValueLoop suggestedValues expectedOfBreakValues {aBreakHasBeenSeen = False} {aBreakLetsItFinish = False}
            loopType <- inferLoopType loopContext valueInfo.span loopBody
            -- This `loop` does not go through inferExpression, which records the type of any other
            -- value.
            recordExpressionType valueInfo.nodeId loopType
            pure loopType
      ExprMatch _ => notImplemented __FILE__ {function = "inferLaterJoinedValue"} {feature = "match"}
      _ => do
        let repetitionTypedByItself : Maybe ResolvedExpr
            repetitionTypedByItself = if aRepetitionIsTypedByItself then repetitionThatIsTheValueOf laterValue else Nothing
        case (expectedOfLaterValue, repetitionTypedByItself) of
          (NoTypeExpected, _) => inferExpressionWhereOpenTypeIsExpected laterValue
          (TypeExpected _, Just repetition) => do
            laterValueType <- inferExpressionWhereOpenTypeIsExpected laterValue
            -- A type that was open as a whole when the repetition began may have become `!` in it,
            -- and a value of type `!` before the repetition decides nothing: after `let x =
            -- return;`, `[x, [{ let _ = [&x, &return]; 1 }; 1]]` is accepted. In a block, the
            -- repetition must fit that type, unless the repetition holds functions, which are joined.
            case (valueNode, resolvedFirstValueType) of
              (ExprRepeatedArray _ _, TcVariable _ _) => pure ()
              _ => do
                resolvedLaterValueType <- resolveTcTypeThroughFixedVariables laterValueType
                unless (resolvedTypeHoldsFunctionValue resolvedLaterValueType) $
                  checkAssignabilityAndRecordCoercions repetition.astInfo.span repetition.astInfo.nodeId resolvedFirstValueType resolvedLaterValueType
            pure laterValueType
          -- The first value's type is expected only in part, since it holds a function.
          (_, Just _) => inferExpressionWhereOpenTypeIsExpected laterValue
          (TypeExpected expectedType, Nothing) => do
            laterValueType <- inferExpression expectedOfLaterValue laterValue
            giveTurnsCallItsExpectedAngleType expectedType laterValue laterValueType
          (_, Nothing) => inferExpression expectedOfLaterValue laterValue

  ||| Checks an expression against an expected type and records the expression's own type.
  ||| inferExpression passes the expected type into the expression's parts, and the expression's
  ||| own type must then fit it, as coerceExpressionToExpectedType says. A coercion or a join
  ||| just before may have decided the operand types of earlier operations. Where a part of the
  ||| expected type is open, these are completed before it is read: with `a: [&[i32]; 1]`, a `k`
  ||| whose type is open and `let mut t = (k, a[k]);`, the `u` in
  ||| `t = (u, if c { &[1] } else { &[1, 2] });` decides the type of `k`, and so the one
  ||| expected of the `if`. Otherwise they tell nothing about the expected type, so, as in Rust,
  ||| they wait for the first part of the expression that completes them, and with `a: [i32; 1]`
  ||| and `let x = a[k];`, `k && {}` is an error at `{}`.
  export
  checkExpression : (expected : TcType) -> ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) ()
  checkExpression expectedType resolvedExpression = do
    expectedTypeIsKnown <- typeHoldsNoOpenGeneralVariable expectedType
    unless expectedTypeIsKnown completePendingOperations
    expressionType <- inferExpression (TypeExpected expectedType) resolvedExpression
    coerceExpressionToExpectedType expectedType resolvedExpression expressionType

  ||| Checks an array length, a repeat count or a qubit count against `usize`. A length of
  ||| another type is IncorrectArrayLengthType instead of TypeMismatch. As wherever a type is
  ||| expected, `usize` is expected of each value that a block, an `if` or a `loop` may produce
  ||| and of the operand of a `-` or a `!`, so a value of another type in one of them is a
  ||| TypeMismatch where it is written: at `N` in `[0; { N }]` with `N: i64`, and at `&N` in
  ||| `[0; !{ &N }]` with `N: usize`.
  export
  checkArrayLengthExpression : (lengthExpression : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) ()
  checkArrayLengthExpression lengthExpression@(MkAstNode lengthInfo _ _) = do
    lengthType <- inferExpression (TypeExpected (TcPrimitiveType TypPrimUsize)) lengthExpression
    checkArrayLengthType lengthInfo.span lengthType

  ||| The value of an array length, a repeat count or a qubit count, checked, evaluated and
  ||| memoized in `constExprs` the first time it is asked for. The check runs in an isolated
  ||| const context, since the length may stand in the middle of a body, and commits the types
  ||| that the const rules and the evaluation then read. Evaluation blocks on a constant whose
  ||| value is not known yet and on a `const fn` whose body is not checked yet. A blocked
  ||| attempt is rolled back whole, with its committed types and memoized lengths.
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
        (PatternWildcard, TySlice elementType) => checkWrittenTypeIsSizedAndSupported (\lengthExpression => evalConstExprNat (assert_smaller letTypeAnnotation lengthExpression)) elementType
        _ => checkWrittenTypeIsSizedAndSupported (\lengthExpression => evalConstExprNat (assert_smaller letTypeAnnotation lengthExpression)) typeAnnotation
      leafTypeToTcType <$> writtenLeafTypeM (\lengthExpression => evalConstExprNat (assert_smaller letTypeAnnotation lengthExpression)) typeAnnotation
    bindingType <-
      case (annotatedType, letInitializer) of
        -- The annotation of a `let _`. No other construct expects a slice type of a value, so
        -- it is not passed into the initializer: a block, an `if` or a `loop` would let its
        -- value be a slice, which it holds by value. Inferred by themselves, they reject one,
        -- as in Rust, and so does a value that never finishes, whose type openTypeIfNever has
        -- opened: `let _: [i32] = return;` is UnsizedValue at the `return`.
        (Just sliceType@(TcSliceType _), Just initializer) => do
          initializerType <- inferExpression NoTypeExpected (assert_smaller letInitializer initializer.initializerValue)
          openedInitializerType <- openTypeIfNever initializer.initializerValue.astInfo.span initializerType
          unify initializer.initializerValue.astInfo.span sliceType openedInitializerType
          pure sliceType
        (Just expectedType, Just initializer) => do
          checkExpression expectedType (assert_smaller letInitializer initializer.initializerValue)
          pure expectedType
        -- A range index yields an unsized slice, which a local cannot hold: it must be
        -- used through a reference. `_` holds no value, so `let _ = a[1..3];` is accepted.
        (Nothing, Just initializer) => do
          initializerType <- inferExpressionWhereOpenTypeIsExpected (assert_smaller letInitializer initializer.initializerValue)
          case letPattern.nodeValue of
            PatternWildcard => pure ()
            _ => ignore (applyTypingRule (ValueHeldByValueRule initializer.initializerValue.astInfo.span initializerType))
          openTypeIfNever letPattern.astInfo.span initializerType
        (Just expectedType, Nothing) => pure expectedType
        (Nothing, Nothing) => freshTypeVariable letPattern.astInfo.span GeneralTypeDomain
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
        -- As typeExpectationOfRepeatedElement says, a repetition takes what is known of the
        -- expected type here, where the assignment begins.
        resolvedPlaceType <- resolveTcTypeThroughFixedVariables placeType
        checkExpression resolvedPlaceType assignmentValue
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
        valueType <- inferExpressionWhereOpenTypeIsExpected assignmentValue
        ignore (applyTypingRule (CompoundAssignmentRule statementSpan (show assignmentOperator) binaryOperator placeType valueType))

  ||| A statement may decide the operand types of operations before it, as `let d: [i32; 0] =
  ||| v;` does for an earlier `v[i] + 1`, so they are completed after it.
  checkStatement : Statement ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
  checkStatement (MkAstNode statementInfo _ statementNode) = do
    case statementNode of
      StatementLet letBinding => checkLetStatement letBinding
      StatementAssignment assignment => checkAssignmentStatement statementInfo.span assignment
      -- A value discarded by `;` is still held by value until it is dropped, so it may not be
      -- an unsized slice: `a[1..3];` is rejected.
      StatementSemiExpression statementExpression => do
        statementType <- inferExpression NoTypeExpected statementExpression
        ignore (applyTypingRule (ValueHeldByValueRule statementExpression.astInfo.span statementType))
      -- A block-like expression without `;` before the end of its block must be `()` or `!`, as in Rust.
      StatementExpression statementExpression => checkExpression TcUnitType statementExpression
    completePendingOperations

||| Checks the body of a function. Its value needs no check of its own: desugaring turns a final
||| expression into a `return`, which is checked against the function's result type.
export
checkBlock : Block ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) ()
checkBlock (MkAstNode _ _ (MkBlockNode _ blockStatements finalExpression)) = do
  traverse_ checkStatement blockStatements
  traverse_ (\finalExpressionNode => ignore (inferExpression NoTypeExpected finalExpressionNode)) finalExpression
