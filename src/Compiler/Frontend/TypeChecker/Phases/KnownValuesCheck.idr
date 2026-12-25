module Compiler.Frontend.TypeChecker.Phases.KnownValuesCheck

import Compiler.Helper
import Control.Monad.State
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap

import Compiler.Frontend.Resolver.Data
import Compiler.Frontend.TypeChecker.ArrayValue
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Syntax.Pattern
import Compiler.Frontend.Token
import Compiler.Frontend.TypeChecker.Phases.ConstEval.Values
import Compiler.Frontend.TypeChecker.Phases.ConstEval.Operations

%default total

--------------------------------------------------------------------------------
-- Pass K: operations that known values make fail
--------------------------------------------------------------------------------
-- An operation in a function's body that fails whenever it runs is an error, as
-- in Rust, whose lints `unconditional_panic` and `arithmetic_overflow` deny it:
-- an index past an array's end, an integer division by zero, an overflow and a
-- shift by the operand's width or more. The pass follows every body in the
-- order it runs, with what is known about its values before the program runs:
--
--   * a literal and a constant are known, and so is a local declared without
--     `mut` once it is given a known value;
--   * the result of an operator, a cast, a block, a projection or an `if` is
--     known when the values that decide it are, except that of a comparison of
--     tuples, arrays or units, which in Rust is a call;
--   * a tuple, an array and a repetition are known element by element;
--   * anything else is unknown: a parameter, a `mut` local, the result of a call
--     or a loop, a range, a reference with whatever is read through it, and,
--     after a loop or after code that may not run, a local that was given its
--     value inside it.
--
-- Code that known values keep from running is not checked: the branch that a
-- known condition does not select, the body of a `while` whose condition is
-- known to be false, the right operand of `&&` or `||` when the left one is
-- known to decide the result, and whatever follows a jump or an endless loop.
-- An index of an array written as a literal, such as `a[7]`, is an error
-- there too, because pass B has already checked it (see typeIndexing). Constant
-- initializers, repeat counts and qubit counts are not visited, since constant
-- evaluation runs them.
--
-- The pass runs last, as Rust's lints run after borrow checking: ownership
-- checking, once implemented, will have made sure by then that a local without
-- `mut` is given one value.
--------------------------------------------------------------------------------

--------------------------------------------------------------------------------
-- Known values
--------------------------------------------------------------------------------

||| What is known about a value before the program runs. A tuple or an array may
||| hold known values beside unknown ones.
data KnownValue
  = UnknownValue
  | KnownPrimitive MachineValue                                                    -- a number, an angle, a bool or unit
  | KnownTuple (List1 KnownValue)
  | KnownArray (ArrayValue KnownValue)

||| A constant's value, given its type. A reference is left unknown, as every
||| reference in a body is, and so is a function, which no operator takes.
knownValueOfConstant : (constantType : LeafType) -> ConstValue -> KnownValue
knownValueOfConstant constantType constantValue =
  case (constantType, constantValue) of
    (LeafTupleType elementTypes, ConstTuple elementValues) =>
      KnownTuple (zipWith (\elementType, elementValue => knownValueOfConstant elementType (assert_smaller constantValue elementValue)) elementTypes elementValues)
    (LeafArrayType elementType _, ConstArray elementValues) =>
      KnownArray (map (\elementValue => knownValueOfConstant elementType (assert_smaller constantValue elementValue)) elementValues)
    (_, ConstReference _) => UnknownValue
    (_, ConstFunction _) => UnknownValue
    _ => KnownPrimitive (machineValueOfConstant constantType constantValue)

||| The value of every constant, by its symbol.
knownValuesOfConstants : TypeTables -> SortedMap SymbolId KnownValue
knownValuesOfConstants typeTables = fromList (map knownConstant (SortedMap.toList typeTables.constValues))
  where
    knownConstant : (SymbolId, ConstValue) -> (SymbolId, KnownValue)
    knownConstant (constantSymbolId, constantValue) =
      case map (.symbolType) (lookup constantSymbolId typeTables.symbols) of
        Just (ResolvedType constantType) => (constantSymbolId, knownValueOfConstant constantType constantValue)
        _ => unreachable __FILE__ {function = "knownValuesOfConstants"} {reason = "pass A records a type for every constant"}

--------------------------------------------------------------------------------
-- The path
--------------------------------------------------------------------------------

||| How far the check has followed a function's body.
record CheckedPath where
  constructor MkCheckedPath
  valuesOfNames         : SortedMap SymbolId KnownValue                            -- of constants and of locals declared without `mut`; a name without an entry is unknown
  pathHasEnded          : Bool                                                     -- a jump or an endless loop was reached, so the code that follows does not run
  innermostLoopCanBreak : Bool                                                     -- a `break` of the innermost enclosing loop can run

||| The path after one of two alternatives has run, when which one is known only
||| as the program runs. A value that a local was given in one of them is not
||| known afterwards.
pathAfterEitherAlternative : (pathBefore : CheckedPath) -> (pathAfterFirst : CheckedPath) -> (pathAfterSecond : CheckedPath) -> CheckedPath
pathAfterEitherAlternative pathBefore pathAfterFirst pathAfterSecond =
  MkCheckedPath
    pathBefore.valuesOfNames
    (pathAfterFirst.pathHasEnded && pathAfterSecond.pathHasEnded)
    (pathAfterFirst.innermostLoopCanBreak || pathAfterSecond.innermostLoopCanBreak)

||| Gives a local its value. A local declared with `mut` is left unknown, since a
||| later assignment or a mutable reference may change it.
giveLocalItsValue : TypeTables -> (localSymbolId : SymbolId) -> KnownValue -> StateT CheckedPath (Either TypeError) ()
giveLocalItsValue typeTables localSymbolId givenValue =
  case map (.mutability) (lookup localSymbolId typeTables.localVarsMeta) of
    Just ImmutableVariable => modify { valuesOfNames $= insert localSymbolId givenValue }
    Just MutableVariable => pure ()
    Nothing => unreachable __FILE__ {function = "giveLocalItsValue"} {reason = "name resolution records the mutability of every local"}

||| Gives the names that a `let` pattern binds their parts of the value. The parts
||| of a value that the pattern matches through a reference are unknown.
givePatternItsValue : TypeTables -> Pattern TypedAstPhase -> KnownValue -> StateT CheckedPath (Either TypeError) ()
givePatternItsValue typeTables (MkAstNode _ _ patternNode) matchedValue =
  case (patternNode, matchedValue) of
    (PatternName _ (MkAstNode _ _ name), _) => giveLocalItsValue typeTables name.nameNodeSymbolId matchedValue
    (PatternTuple elementPatterns, KnownTuple elementValues) =>
      traverse_
        (\(elementPattern, elementValue) => givePatternItsValue typeTables (assert_smaller patternNode elementPattern) elementValue)
        (zip (forget elementPatterns) (forget elementValues))
    (PatternArray elementPatterns, KnownArray elementValues) =>
      traverse_
        (\(elementPattern, elementValue) => givePatternItsValue typeTables (assert_smaller patternNode elementPattern) elementValue)
        (zip elementPatterns (arrayValueElementsInOrder elementValues))
    _ => pure ()

--------------------------------------------------------------------------------
-- What pass B recorded
--------------------------------------------------------------------------------

||| The type pass B recorded for an expression, before any coercion.
recordedExpressionType : TypeTables -> NodeId -> LeafType
recordedExpressionType typeTables expressionNodeId =
  case lookup expressionNodeId typeTables.expressionTypes of
    Just expressionType => expressionType
    Nothing => unreachable __FILE__ {function = "recordedExpressionType"} {reason = "pass B records the type of every expression it checks"}

typeBehindAllReferences : LeafType -> LeafType
typeBehindAllReferences (LeafReferenceType _ referencedType) = typeBehindAllReferences referencedType
typeBehindAllReferences leafType = leafType

||| The type of the place that an assignment writes.
assignmentTargetType : TypeTables -> AssignmentTargetNode TypedAstPhase -> LeafType
assignmentTargetType typeTables targetNode =
  case targetNode of
    AssignTargetName (MkAstNode _ _ name) =>
      case map (.symbolType) (lookup name.nameNodeSymbolId typeTables.symbols) of
        Just (ResolvedType localType) => localType
        _ => unreachable __FILE__ {function = "assignmentTargetType"} {reason = "pass B records the type of every local"}
    AssignTargetIndex indexedObject _ =>
      case typeBehindAllReferences (recordedExpressionType typeTables indexedObject.astInfo.nodeId) of
        LeafArrayType elementType _ => elementType
        LeafSliceType elementType => elementType
        _ => unreachable __FILE__ {function = "assignmentTargetType"} {reason = "pass B indexes only arrays and slices"}
    AssignTargetTupleIndex tupleObject tupleIndexRawText =>
      case typeBehindAllReferences (recordedExpressionType typeTables tupleObject.astInfo.nodeId) of
        LeafTupleType componentTypes =>
          case getAt (cast tupleIndexRawText) (forget componentTypes) of
            Just componentType => componentType
            Nothing => unreachable __FILE__ {function = "assignmentTargetType"} {reason = "pass B rejects an index past a tuple's last component"}
        _ => unreachable __FILE__ {function = "assignmentTargetType"} {reason = "pass B applies a tuple index only to a tuple"}
    AssignTargetField _ _ => notImplemented __FILE__ {function = "assignmentTargetType"} {feature = "assignment to struct fields"}
    AssignTargetDereference targetReference =>
      case recordedExpressionType typeTables targetReference.astInfo.nodeId of
        LeafReferenceType _ referencedType => referencedType
        _ => unreachable __FILE__ {function = "assignmentTargetType"} {reason = "pass B dereferences only references"}

||| `BitToBool` turns a `bit` condition into the `bool` `b == 1`. Every other
||| coercion converts a reference, which is never known.
applyCoercion : KnownValue -> Coercion -> KnownValue
applyCoercion (KnownPrimitive bitValue) BitToBool = KnownPrimitive (MachineBool (integerOfMachineValue bitValue == 1))
applyCoercion coercedValue _ = coercedValue

--------------------------------------------------------------------------------
-- Operations
--------------------------------------------------------------------------------

||| An integer division or remainder whose divisor is known fails when it is zero,
||| whatever the dividend is.
checkDivisor : (operationSpan : SourceSpan) -> (divisor : Integer) -> Either TypeError ()
checkDivisor operationSpan divisor =
  when (divisor == 0) $
    Left (DivisionByZeroInConstant operationSpan)

||| A shift whose count is known fails when the count is negative or not less than
||| the width of the shifted type, whatever the shifted value is.
checkShiftCount : (operationSpan : SourceSpan) -> (shiftedType : LeafType) -> (shiftCount : Integer) -> Either TypeError ()
checkShiftCount operationSpan shiftedType shiftCount =
  case shiftedType of
    LeafPrimitiveType integerType =>
      case integerBitWidth integerType of
        Just bitWidth =>
          when (shiftCount < 0 || shiftCount >= natToInteger bitWidth) $
            Left (ArithmeticOverflow shiftedType operationSpan)
        Nothing => unreachable __FILE__ {function = "checkShiftCount"} {reason = "pass B shifts only integers"}
    _ => unreachable __FILE__ {function = "checkShiftCount"} {reason = "pass B shifts only integers"}

||| The result of a binary operator other than `&&` and `||`, or the error it
||| always fails with. It is known when both operands are known primitives. A
||| comparison of tuples, arrays or units is left unknown, since in Rust it is a
||| call. A division and a shift can fail on their right operand alone.
applyOperatorToKnownValues : (operationSpan : SourceSpan) -> BinaryOperator -> (leftType : LeafType) -> (leftValue : KnownValue) -> (rightValue : KnownValue) -> Either TypeError KnownValue
applyOperatorToKnownValues operationSpan binaryOperator leftType leftValue rightValue =
  case (leftValue, rightValue) of
    (KnownPrimitive MachineUnit, _) => Right UnknownValue
    (KnownPrimitive leftPrimitive, KnownPrimitive rightPrimitive) =>
      KnownPrimitive <$> applyBinaryOperator operationSpan binaryOperator leftPrimitive rightPrimitive
    (_, KnownPrimitive (MachineInteger _ rightInteger)) => do
      case binaryOperator of
        BinaryDivide => checkDivisor operationSpan rightInteger
        BinaryRemainder => checkDivisor operationSpan rightInteger
        BinaryShiftLeft => checkShiftCount operationSpan (typeBehindAllReferences leftType) rightInteger
        BinaryShiftRight => checkShiftCount operationSpan (typeBehindAllReferences leftType) rightInteger
        _ => Right ()
      Right UnknownValue
    _ => Right UnknownValue

||| A compound assignment writes a `mut` local or through a mutable reference, so
||| the value it changes is unknown, and it fails only on its assigned value.
checkCompoundAssignment : (statementSpan : SourceSpan) -> AssignmentOperator -> (targetType : LeafType) -> (assignedValue : KnownValue) -> Either TypeError ()
checkCompoundAssignment statementSpan assignmentOperator targetType assignedValue =
  case (assignmentOperator, assignedValue) of
    (AssignDivide, KnownPrimitive (MachineInteger _ divisor)) => checkDivisor statementSpan divisor
    (AssignRemainder, KnownPrimitive (MachineInteger _ divisor)) => checkDivisor statementSpan divisor
    (AssignShiftLeft, KnownPrimitive (MachineInteger _ shiftCount)) => checkShiftCount statementSpan targetType shiftCount
    (AssignShiftRight, KnownPrimitive (MachineInteger _ shiftCount)) => checkShiftCount statementSpan targetType shiftCount
    _ => Right ()

||| The element that `a[i]` reads. A known index is checked against an array's
||| length, which its type gives, also behind references. A slice's length is
||| known only as the program runs, and a range index is not checked here:
||| typeIndexing has checked the endpoints written as literals.
elementAtKnownIndex : (indexingSpan : SourceSpan) -> (indexedType : LeafType) -> (indexedValue : KnownValue) -> (indexValue : KnownValue) -> Either TypeError KnownValue
elementAtKnownIndex indexingSpan indexedType indexedValue indexValue =
  case indexValue of
    KnownPrimitive (MachineInteger _ elementIndex) => do
      case typeBehindAllReferences indexedType of
        LeafArrayType _ arrayLength =>
          when (elementIndex >= natToInteger arrayLength) $
            Left (IndexOutOfBounds elementIndex arrayLength indexingSpan)
        _ => Right ()
      case indexedValue of
        KnownArray elementValues => Right (fromMaybe UnknownValue (arrayValueElementAt (integerToNat elementIndex) elementValues))
        _ => Right UnknownValue
    _ => Right UnknownValue

--------------------------------------------------------------------------------
-- Expressions, statements and blocks
--------------------------------------------------------------------------------

mutual
  ||| Checks an expression in the order it runs and returns what is known about its
  ||| value, after the coercions pass B recorded for it. Nothing is checked once the
  ||| path has ended, and an expression in which it ends has no value.
  checkExpression : TypeTables -> TypedExpr -> StateT CheckedPath (Either TypeError) KnownValue
  checkExpression typeTables (MkAstNode expressionInfo _ expressionNode) = do
    pathBeforeExpression <- get
    if pathBeforeExpression.pathHasEnded
      then pure UnknownValue
      else do
        valueBeforeCoercions <- checkExpressionNode typeTables expressionInfo expressionNode
        pathAfterExpression <- get
        let recordedCoercions = fromMaybe [] (lookup expressionInfo.nodeId typeTables.coercions)
        pure (if pathAfterExpression.pathHasEnded then UnknownValue else foldl applyCoercion valueBeforeCoercions recordedCoercions)

  ||| What is known about an expression's value before its coercions.
  checkExpressionNode : TypeTables -> AstInfo -> ExpressionNode TypedAstPhase -> StateT CheckedPath (Either TypeError) KnownValue
  checkExpressionNode typeTables expressionInfo expressionNode =
    case expressionNode of
      ExprLiteral (MkAstNode _ _ literalNode) =>
        case literalNode of
          LiteralIntegerRaw rawLiteralText => pure (KnownPrimitive (machineValueOfIntegerLiteral expressionType rawLiteralText))
          -- An angle literal of 10^309 or more is an error only in a constant.
          LiteralFloatRaw rawLiteralText => pure (either (const UnknownValue) KnownPrimitive (machineValueOfFloatLiteral expressionInfo.span expressionType rawLiteralText))
          LiteralStringRaw _ => pure UnknownValue
          LiteralByteRaw _ => pure UnknownValue
          LiteralByteStringRaw _ => pure UnknownValue
          LiteralBasisStringRaw _ => pure UnknownValue
          LiteralBoolean booleanValue => pure (KnownPrimitive (MachineBool booleanValue))
          LiteralUnit => pure (KnownPrimitive MachineUnit)
          LiteralQuantumState _ => pure UnknownValue
      ExprName (MkAstNode _ _ name) => do
        path <- get
        pure (fromMaybe UnknownValue (lookup name.nameNodeSymbolId path.valuesOfNames))
      ExprPath _ => notImplemented __FILE__ {function = "checkExpressionNode"} {feature = "paths"}
      ExprBuiltin _ => pure UnknownValue
      ExprSelf _ => pure UnknownValue
      ExprParenthesized _ => unreachable __FILE__ {function = "checkExpressionNode"} {reason = "parenthesized expressions should have been removed during desugaring"}
      ExprTuple (firstElement ::: laterElements) => do
        firstValue <- checkExpression typeTables firstElement
        laterValues <- checkExpressionsInOrder typeTables laterElements
        pure (KnownTuple (firstValue ::: laterValues))
      ExprArray elements => do
        elementValues <- checkExpressionsInOrder typeTables elements
        pure (KnownArray (arrayValueOfElements elementValues))
      -- The repeat count is a constant that pass B evaluated into the recorded
      -- array type.
      ExprRepeatedArray repeatedElement _ => do
        elementValue <- checkExpression typeTables repeatedElement
        case expressionType of
          LeafArrayType _ arrayLength => pure (KnownArray (repeatedArrayValue arrayLength elementValue))
          _ => unreachable __FILE__ {function = "checkExpressionNode"} {reason = "pass B gives a repeat expression an array type"}
      ExprStructLiteral _ _ => notImplemented __FILE__ {function = "checkExpressionNode"} {feature = "struct literals"}
      -- A qubit count is a constant that pass B evaluated.
      ExprCall (MkAstNode _ _ (ExprBuiltin BuiltinQAlloc)) _ => pure UnknownValue
      ExprCall callee arguments => do
        _ <- checkExpression typeTables callee
        _ <- checkExpressionsInOrder typeTables arguments
        pure UnknownValue
      ExprMethodCall _ _ _ => notImplemented __FILE__ {function = "checkExpressionNode"} {feature = "method calls"}
      ExprField _ _ => notImplemented __FILE__ {function = "checkExpressionNode"} {feature = "struct fields"}
      ExprTupleIndex tupleObject tupleIndexRawText => do
        tupleValue <- checkExpression typeTables tupleObject
        case tupleValue of
          KnownTuple componentValues => pure (fromMaybe UnknownValue (getAt (cast tupleIndexRawText) (forget componentValues)))
          _ => pure UnknownValue
      ExprIndex indexedObject index => checkIndexing typeTables expressionInfo.span indexedObject index
      ExprUnary (MkAstNode _ _ unaryOperator) operand => do
        operandValue <- checkExpression typeTables operand
        case (unaryOperator, operandValue) of
          (UnaryBorrow _, _) => pure UnknownValue
          (UnaryDereference, _) => pure UnknownValue
          (_, KnownPrimitive operandPrimitive) => lift (KnownPrimitive <$> applyUnaryOperator expressionInfo.span unaryOperator operandPrimitive)
          _ => pure UnknownValue
      ExprBinary (MkAstNode _ _ BinaryLogicalAnd) leftOperand rightOperand => do
        leftValue <- checkExpression typeTables leftOperand
        case leftValue of
          KnownPrimitive (MachineBool False) => pure leftValue
          KnownPrimitive (MachineBool True) => checkExpression typeTables rightOperand
          _ => do
            rightValue <- checkRightOperandThatMayNotRun typeTables rightOperand
            case rightValue of
              KnownPrimitive (MachineBool False) => pure rightValue
              _ => pure UnknownValue
      ExprBinary (MkAstNode _ _ BinaryLogicalOr) leftOperand rightOperand => do
        leftValue <- checkExpression typeTables leftOperand
        case leftValue of
          KnownPrimitive (MachineBool True) => pure leftValue
          KnownPrimitive (MachineBool False) => checkExpression typeTables rightOperand
          _ => do
            rightValue <- checkRightOperandThatMayNotRun typeTables rightOperand
            case rightValue of
              KnownPrimitive (MachineBool True) => pure rightValue
              _ => pure UnknownValue
      ExprBinary (MkAstNode _ _ binaryOperator) leftOperand rightOperand => do
        leftValue <- checkExpression typeTables leftOperand
        rightValue <- checkExpression typeTables rightOperand
        let leftType = recordedExpressionType typeTables leftOperand.astInfo.nodeId
        lift (applyOperatorToKnownValues expressionInfo.span binaryOperator leftType leftValue rightValue)
      ExprRange maybeStart _ maybeEnd => do
        checkOptionalExpression typeTables maybeStart
        checkOptionalExpression typeTables maybeEnd
        pure UnknownValue
      -- The cast's own recorded type is its target type. A float without an angle,
      -- NaN or an infinity, is an error only in a constant.
      ExprCast operand _ => do
        operandValue <- checkExpression typeTables operand
        case operandValue of
          KnownPrimitive operandPrimitive => pure (either (const UnknownValue) KnownPrimitive (applyCast expressionInfo.span expressionType operandPrimitive))
          _ => pure operandValue
      ExprBlock block => checkBlock typeTables block
      ExprIf ifNode => checkIf typeTables ifNode
      ExprQIf _ => notImplemented __FILE__ {function = "checkExpressionNode"} {feature = "qif"}
      ExprSIf _ => notImplemented __FILE__ {function = "checkExpressionNode"} {feature = "sif"}
      ExprMatch _ => notImplemented __FILE__ {function = "checkExpressionNode"} {feature = "match"}
      ExprQMatch _ => notImplemented __FILE__ {function = "checkExpressionNode"} {feature = "qmatch"}
      ExprSMatch _ => notImplemented __FILE__ {function = "checkExpressionNode"} {feature = "smatch"}
      ExprLoop loopBody => checkLoopUntilBreak typeTables loopBody
      ExprWhile whileCondition whileBody => do
        conditionValue <- checkExpression typeTables whileCondition
        case conditionValue of
          KnownPrimitive (MachineBool False) => pure UnknownValue
          KnownPrimitive (MachineBool True) => checkLoopUntilBreak typeTables whileBody
          _ => checkLoopBodyThatMayNotRun typeTables whileBody
      ExprFor _ iterable forBody => do
        _ <- checkExpression typeTables iterable
        checkLoopBodyThatMayNotRun typeTables forBody
      ExprBreak maybeBreakValue => do
        checkOptionalExpression typeTables maybeBreakValue
        pathAfterValue <- get
        unless pathAfterValue.pathHasEnded $
          put ({ pathHasEnded := True, innermostLoopCanBreak := True } pathAfterValue)
        pure UnknownValue
      ExprContinue => do
        modify { pathHasEnded := True }
        pure UnknownValue
      ExprReturn maybeReturnValue => do
        checkOptionalExpression typeTables maybeReturnValue
        modify { pathHasEnded := True }
        pure UnknownValue
      ExprCtrl (ControlledCallable (firstControl ::: laterControls) _ controlledCallable) => do
        _ <- checkExpression typeTables firstControl
        _ <- checkExpressionsInOrder typeTables laterControls
        _ <- checkExpression typeTables controlledCallable
        pure UnknownValue
      ExprCtrl (ControlledBlock (firstControl ::: laterControls) _ controlledBlock) => do
        _ <- checkExpression typeTables firstControl
        _ <- checkExpressionsInOrder typeTables laterControls
        _ <- checkBlock typeTables controlledBlock
        pure UnknownValue
      ExprAdjoint (AdjointOfCallable adjointedCallable) => do
        _ <- checkExpression typeTables adjointedCallable
        pure UnknownValue
      ExprAdjoint (AdjointBlock adjointedBlock) => do
        _ <- checkBlock typeTables adjointedBlock
        pure UnknownValue
    where
      expressionType : LeafType
      expressionType = recordedExpressionType typeTables expressionInfo.nodeId

  checkExpressionsInOrder : TypeTables -> List TypedExpr -> StateT CheckedPath (Either TypeError) (List KnownValue)
  checkExpressionsInOrder typeTables [] = pure []
  checkExpressionsInOrder typeTables (expression :: laterExpressions) = do
    value <- checkExpression typeTables expression
    laterValues <- checkExpressionsInOrder typeTables laterExpressions
    pure (value :: laterValues)

  checkOptionalExpression : TypeTables -> Maybe TypedExpr -> StateT CheckedPath (Either TypeError) ()
  checkOptionalExpression typeTables Nothing = pure ()
  checkOptionalExpression typeTables (Just expression) = ignore (checkExpression typeTables expression)

  ||| Checks `a[i]`, read or written, and returns the element it reads.
  checkIndexing : TypeTables -> (indexingSpan : SourceSpan) -> (indexedObject : TypedExpr) -> (index : TypedExpr) -> StateT CheckedPath (Either TypeError) KnownValue
  checkIndexing typeTables indexingSpan indexedObject index = do
    indexedValue <- checkExpression typeTables indexedObject
    indexValue <- checkExpression typeTables index
    let indexedType = recordedExpressionType typeTables indexedObject.astInfo.nodeId
    lift (elementAtKnownIndex indexingSpan indexedType indexedValue indexValue)

  ||| Checks the right operand of `&&` or `||` when the left one is unknown, so the
  ||| code that follows may run without it.
  checkRightOperandThatMayNotRun : TypeTables -> (rightOperand : TypedExpr) -> StateT CheckedPath (Either TypeError) KnownValue
  checkRightOperandThatMayNotRun typeTables rightOperand = do
    pathBeforeOperand <- get
    rightValue <- checkExpression typeTables rightOperand
    pathAfterOperand <- get
    put (pathAfterEitherAlternative pathBeforeOperand pathBeforeOperand pathAfterOperand)
    pure rightValue

  ||| Checks an `if`: only the branch that a known condition selects, whose value the
  ||| `if` has, or else both branches. The desugarer gives every `if` an else branch.
  checkIf : TypeTables -> ClassicalIfNode TypedAstPhase -> StateT CheckedPath (Either TypeError) KnownValue
  checkIf typeTables (MkClassicalIfNode ifCondition ifThenBlock ifElseBranch) = do
    conditionValue <- checkExpression typeTables ifCondition
    case conditionValue of
      KnownPrimitive (MachineBool True) => checkBlock typeTables ifThenBlock
      KnownPrimitive (MachineBool False) => checkElseBranch typeTables ifElseBranch
      _ => do
        pathBeforeBranches <- get
        _ <- checkBlock typeTables ifThenBlock
        pathAfterThenBlock <- get
        put pathBeforeBranches
        _ <- checkElseBranch typeTables ifElseBranch
        pathAfterElseBranch <- get
        put (pathAfterEitherAlternative pathBeforeBranches pathAfterThenBlock pathAfterElseBranch)
        pure UnknownValue

  checkElseBranch : TypeTables -> Maybe (ClassicalElseNode TypedAstPhase) -> StateT CheckedPath (Either TypeError) KnownValue
  checkElseBranch typeTables (Just (ElseBlock elseBlock)) = checkBlock typeTables elseBlock
  checkElseBranch typeTables (Just (ElseChainedIf (MkAstNode _ _ chainedIf))) = checkIf typeTables chainedIf
  checkElseBranch typeTables Nothing = unreachable __FILE__ {function = "checkElseBranch"} {reason = "the desugarer gives every if an else block"}

  ||| Checks the body of a loop that only a `break` or a `return` ends: a `loop`, or a
  ||| `while` whose condition is known to hold. The code after it runs only when one
  ||| of its breaks can.
  checkLoopUntilBreak : TypeTables -> (loopBody : TypedBlock) -> StateT CheckedPath (Either TypeError) KnownValue
  checkLoopUntilBreak typeTables loopBody = do
    pathBeforeLoop <- get
    put ({ innermostLoopCanBreak := False } pathBeforeLoop)
    _ <- checkBlock typeTables loopBody
    pathAfterBody <- get
    put ({ pathHasEnded := not pathAfterBody.innermostLoopCanBreak } pathBeforeLoop)
    pure UnknownValue

  ||| Checks the body of a `while` or a `for`, which may run zero times, so the code
  ||| after the loop runs even when the body's path ends.
  checkLoopBodyThatMayNotRun : TypeTables -> (loopBody : TypedBlock) -> StateT CheckedPath (Either TypeError) KnownValue
  checkLoopBodyThatMayNotRun typeTables loopBody = do
    pathBeforeBody <- get
    _ <- checkBlock typeTables loopBody
    put pathBeforeBody
    pure UnknownValue

  ||| Checks a block and returns what is known about its final expression's value, or
  ||| unit when it has none.
  checkBlock : TypeTables -> TypedBlock -> StateT CheckedPath (Either TypeError) KnownValue
  checkBlock typeTables (MkAstNode _ _ (MkBlockNode _ blockStatements finalExpression)) = do
    checkStatements typeTables blockStatements
    case finalExpression of
      Just finalExpressionNode => checkExpression typeTables finalExpressionNode
      Nothing => pure (KnownPrimitive MachineUnit)

  checkStatements : TypeTables -> List TypedStatement -> StateT CheckedPath (Either TypeError) ()
  checkStatements typeTables [] = pure ()
  checkStatements typeTables (statement :: laterStatements) = do
    checkStatement typeTables statement
    checkStatements typeTables laterStatements

  ||| Checks a statement. An assignment's value runs before its target, as in Rust,
  ||| except in a compound assignment whose value is a reference.
  checkStatement : TypeTables -> TypedStatement -> StateT CheckedPath (Either TypeError) ()
  checkStatement typeTables (MkAstNode statementInfo _ statementNode) =
    case statementNode of
      StatementLet (MkLetBindingNode _ letPattern _ (Just (MkLetInitializerNode _ initializerValue))) => do
        boundValue <- checkExpression typeTables initializerValue
        givePatternItsValue typeTables letPattern boundValue
      StatementLet (MkLetBindingNode _ _ _ Nothing) => pure ()
      StatementAssignment (MkAssignmentNode (MkAstNode targetInfo _ targetNode) (MkAstNode _ _ AssignValue) assignmentValue) => do
        assignedValue <- checkExpression typeTables assignmentValue
        checkAssignmentTarget typeTables targetInfo targetNode
        case targetNode of
          AssignTargetName (MkAstNode _ _ name) => giveLocalItsValue typeTables name.nameNodeSymbolId assignedValue
          _ => pure ()
      StatementAssignment (MkAssignmentNode (MkAstNode targetInfo _ targetNode) (MkAstNode _ _ compoundOperator) assignmentValue) =>
        case recordedExpressionType typeTables assignmentValue.astInfo.nodeId of
          LeafReferenceType _ _ => do
            checkAssignmentTarget typeTables targetInfo targetNode
            ignore (checkExpression typeTables assignmentValue)
          _ => do
            assignedValue <- checkExpression typeTables assignmentValue
            checkAssignmentTarget typeTables targetInfo targetNode
            pathAfterTarget <- get
            unless pathAfterTarget.pathHasEnded $
              lift (checkCompoundAssignment statementInfo.span compoundOperator (assignmentTargetType typeTables targetNode) assignedValue)
      StatementSemiExpression statementExpression => ignore (checkExpression typeTables statementExpression)
      StatementExpression statementExpression => ignore (checkExpression typeTables statementExpression)

  checkAssignmentTarget : TypeTables -> (targetInfo : AstInfo) -> AssignmentTargetNode TypedAstPhase -> StateT CheckedPath (Either TypeError) ()
  checkAssignmentTarget typeTables targetInfo targetNode =
    case targetNode of
      AssignTargetName _ => pure ()
      AssignTargetIndex indexedObject index => ignore (checkIndexing typeTables targetInfo.span indexedObject index)
      AssignTargetTupleIndex tupleObject _ => ignore (checkExpression typeTables tupleObject)
      AssignTargetField _ _ => notImplemented __FILE__ {function = "checkAssignmentTarget"} {feature = "assignment to struct fields"}
      AssignTargetDereference targetReference => ignore (checkExpression typeTables targetReference)

--------------------------------------------------------------------------------
-- Items
--------------------------------------------------------------------------------

checkItem : TypeTables -> SortedMap SymbolId KnownValue -> TypedItem -> Either TypeError ()
checkItem typeTables valuesOfConstants (MkAstNode _ _ item) =
  case item of
    ItemFunction functionDeclaration =>
      let pathAtFunctionStart = MkCheckedPath valuesOfConstants {pathHasEnded = False} {innermostLoopCanBreak = False}
      in ignore (evalStateT pathAtFunctionStart (checkBlock typeTables functionDeclaration.functionBody))
    ItemConst _ => Right ()
    ItemEnum _ => Right ()
    ItemQEnum _ => Right ()
    ItemStruct _ => Right ()
    ItemUse _ => Right ()
    ItemModule _ => notImplemented __FILE__ {function = "checkItem"} {feature = "ItemModule"}
    ItemImpl _ => notImplemented __FILE__ {function = "checkItem"} {feature = "ItemImpl"}

||| Reports the first operation that known values make fail whenever it runs. The
||| functions are checked in source order, and each body in the order it runs.
export
checkKnownValues : TypeTables -> TypedSourceFile -> Either TypeError ()
checkKnownValues typeTables (MkAstNode _ _ (MkSourceFileNode _ items)) =
  traverse_ (checkItem typeTables (knownValuesOfConstants typeTables)) items
