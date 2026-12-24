module Compiler.Frontend.TypeChecker.Phases.ConstEval.Interpreter

import Compiler.Helper
import Control.Monad.State
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.SortedSet

import Compiler.Frontend.TypeChecker.ArrayValue
import Compiler.Frontend.TypeChecker.ConstEligibility
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Helper
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.PreludeSignatures
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Syntax.Pattern
import Compiler.Frontend.Token
import Compiler.Frontend.TypeChecker.Phases.ConstEval.Values
import Compiler.Frontend.TypeChecker.Phases.ConstEval.Memory
import Compiler.Frontend.TypeChecker.Phases.ConstEval.Operations
import Compiler.Frontend.TypeChecker.Phases.ConstEval.Evaluation
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Constant evaluation: the interpreter
--------------------------------------------------------------------------------
-- What each construct of a constant expression does, as an evaluation. The lines
-- of a `do` block run in the order Rust evaluates the construct's parts, so
-- where a place is resolved among them says when the references on its path are
-- read.
--------------------------------------------------------------------------------

--------------------------------------------------------------------------------
-- What pass B recorded
--------------------------------------------------------------------------------

||| The type pass B recorded for an expression, before any coercion.
recordedExpressionType : TypeTables -> NodeId -> LeafType
recordedExpressionType typeTables expressionNodeId =
  case lookup expressionNodeId typeTables.expressionTypes of
    Just expressionType => expressionType
    Nothing => unreachable __FILE__ {function = "recordedExpressionType"} {reason = "pass B records the type of every expression it checks"}

||| How many references are around a type: two for `&&[i32]`.
referenceCountAround : LeafType -> Nat
referenceCountAround (LeafReferenceType _ referencedType) = S (referenceCountAround referencedType)
referenceCountAround _ = Z

--------------------------------------------------------------------------------
-- Places
--------------------------------------------------------------------------------

||| The place of the array, slice or tuple that an index or a tuple index
||| projects, or whose length `len` gives: the object's own place, or, for an
||| object behind references, the place they lead to, since all three read
||| through any number of references, as in Rust. The object is evaluated once, as
||| a place, and its references are read only when the place is used.
placeBehindReferences : TypeTables -> (projectedObject : ResolvedExpr) -> Evaluation MachinePlace
placeBehindReferences typeTables projectedObject = do
  let referenceCount = referenceCountAround (recordedExpressionType typeTables projectedObject.astInfo.nodeId)
  objectPlace <- placeOf projectedObject
  pure ({ placeSteps $= (++ replicate referenceCount DereferenceStep) } objectPlace)

||| The place `a[i]` names. Rust's two kinds of indexing read the references on
||| the object's path at different times. A range index is Rust's overloaded
||| `Index`, which borrows the object first, so its place is resolved before the
||| range is evaluated. An element index is built in: its place is read through
||| those references only after the index is evaluated, so `r[{ r = &b; 0 }]` reads
||| `b[0]`. An index past the end is IndexOutOfBounds at the whole `a[i]`, as
||| rustc reports it.
arrayElementPlace : TypeTables -> (indexingSpan : SourceSpan) -> (indexedObject : ResolvedExpr) -> (index : ResolvedExpr) -> Evaluation MachinePlace
arrayElementPlace typeTables indexingSpan indexedObject index = do
  indexedPlace <- placeBehindReferences typeTables indexedObject
  case recordedExpressionType typeTables index.astInfo.nodeId of
    LeafRangeType _ _ => do
      memoryBeforeRange <- get
      resolvedIndexedPlace <- orStop (resolvePlace indexedPlace memoryBeforeRange)
      indexedLength <- orStop (lengthOfPlace resolvedIndexedPlace memoryBeforeRange)
      rangeValue <- valueOf index
      case rangeValue of
        MachineRange maybeStartValue rangeOperator maybeEndValue => do
          let rangeStart = map (integerToNat . integerOfMachineValue) maybeStartValue
              rangeEnd = map (integerToNat . integerOfMachineValue) maybeEndValue
          exclusiveEnd <- orStop (checkSliceRangeBounds indexingSpan index.astInfo.span indexedLength rangeStart rangeOperator rangeEnd)
          let sliceStart = fromMaybe 0 rangeStart
              sliceEnd = fromMaybe indexedLength exclusiveEnd
              selectedExtent = MkMachineSliceExtent sliceStart (minus sliceEnd sliceStart)
          pure (MkMachinePlace (slicePlaceOfIndexedPlace selectedExtent resolvedIndexedPlace) [])
        _ => unreachable __FILE__ {function = "arrayElementPlace"} {reason = "a value of a range type is a MachineRange"}
    -- An element index selects an element when it is less than the length; its
    -- type is usize, so it is never negative. An array's place stays unresolved,
    -- since its references are read again when the element is used, and the array
    -- they lead to then has the same length. A slice's length may differ by then,
    -- so its place is the one that the index was checked against.
    _ => do
      elementIndex <- integerOfMachineValue <$> valueOf index
      memoryAfterIndex <- get
      resolvedIndexedPlace <- orStop (resolvePlace indexedPlace memoryAfterIndex)
      indexedLength <- orStop (lengthOfPlace resolvedIndexedPlace memoryAfterIndex)
      if elementIndex >= natToInteger indexedLength
        then Stop (Failed (IndexOutOfBounds elementIndex indexedLength indexingSpan))
        else case resolvedIndexedPlace.placeSliceExtent of
               Nothing => pure ({ placeSteps $= (++ [ProjectionStep (ArrayElementProjection (integerToNat elementIndex))]) } indexedPlace)
               Just _ => pure (MkMachinePlace (elementPlaceOfIndexedPlace (integerToNat elementIndex) resolvedIndexedPlace) [])

||| The place of a tuple element `t.k`; pass B checked its decimal index.
tupleElementPlace : TypeTables -> (tupleObject : ResolvedExpr) -> (tupleIndexRawText : String) -> Evaluation MachinePlace
tupleElementPlace typeTables tupleObject tupleIndexRawText = do
  tuplePlace <- placeBehindReferences typeTables tupleObject
  pure ({ placeSteps $= (++ [ProjectionStep (TupleElementProjection (cast tupleIndexRawText))]) } tuplePlace)

||| The place `*r` names. The reference `r` is read only when the place is used.
dereferencedPlace : (dereferencedReference : ResolvedExpr) -> Evaluation MachinePlace
dereferencedPlace dereferencedReference = do
  referencePlace <- placeOf dereferencedReference
  pure ({ placeSteps $= (++ [DereferenceStep]) } referencePlace)

||| The place an assignment target names.
assignmentTargetPlace : TypeTables -> ResolvedAssignmentTarget -> Evaluation MachinePlace
assignmentTargetPlace typeTables (MkAstNode targetInfo _ targetNode) =
  case targetNode of
    AssignTargetName (MkAstNode targetNameInfo _ targetName) => do
      memory <- get
      pure (MkMachinePlace (localPlace targetNameInfo.span targetName memory) [])
    AssignTargetIndex indexedObject index => arrayElementPlace typeTables targetInfo.span indexedObject index
    AssignTargetTupleIndex tupleObject tupleIndexRawText => tupleElementPlace typeTables tupleObject tupleIndexRawText
    AssignTargetField _ _ => notImplemented __FILE__ {function = "assignmentTargetPlace"} {feature = "assignment to struct fields in constant evaluation"}
    AssignTargetDereference targetReference => dereferencedPlace targetReference

||| The place an expression names. A constant, a function and any expression that
||| is not a place have their value held in a temporary, which is the place.
export
evaluatePlace : TypeTables -> ResolvedExpr -> Evaluation MachinePlace
evaluatePlace typeTables placeExpression@(MkAstNode expressionInfo _ expressionNode) =
  case expressionNode of
    ExprName (MkAstNode _ _ name) =>
      case map (.symbolKind) (lookup name.nameNodeSymbolId typeTables.symbols) of
        Just SymbolConstant => temporaryPlace
        Just SymbolFunction => temporaryPlace
        _ => do
          memory <- get
          pure (MkMachinePlace (localPlace expressionInfo.span name memory) [])
    ExprIndex indexedObject index => arrayElementPlace typeTables expressionInfo.span indexedObject index
    ExprTupleIndex tupleObject tupleIndexRawText => tupleElementPlace typeTables tupleObject tupleIndexRawText
    ExprField _ _ => notImplemented __FILE__ {function = "evaluatePlace"} {feature = "struct fields in constant evaluation"}
    ExprUnary (MkAstNode _ _ UnaryDereference) dereferencedReference => dereferencedPlace dereferencedReference
    _ => temporaryPlace
  where
    temporaryPlace : Evaluation MachinePlace
    temporaryPlace = do
      temporaryValue <- valueOf placeExpression
      pure (MkMachinePlace (MkMachineResolvedPlace (ValueOutsideStorage temporaryValue) [] Nothing) [])

--------------------------------------------------------------------------------
-- Statements and blocks
--------------------------------------------------------------------------------

||| The binary operator a compound assignment applies, or Nothing for `=`.
compoundAssignmentBinaryOperator : AssignmentOperator -> Maybe BinaryOperator
compoundAssignmentBinaryOperator assignmentOperator =
  case assignmentOperator of
    AssignValue => Nothing
    AssignAdd => Just BinaryAdd
    AssignSubtract => Just BinarySubtract
    AssignMultiply => Just BinaryMultiply
    AssignDivide => Just BinaryDivide
    AssignRemainder => Just BinaryRemainder
    AssignBitAnd => Just BinaryBitAnd
    AssignBitOr => Just BinaryBitOr
    AssignBitXor => Just BinaryBitXor
    AssignShiftLeft => Just BinaryShiftLeft
    AssignShiftRight => Just BinaryShiftRight

||| Writes an assignment's value, already evaluated, to its target's place. A
||| compound assignment reads the place only then, so it sees an assignment the
||| value made, as Rust does for primitive types, and applies its operator to the
||| two values, with any error at the statement. A compound assignment to a local
||| that holds no value yet is UninitializedPlace at the target's name.
||| Its value may be a reference to a primitive, which it reads through, as an
||| operator does; pass B rejects a place of that type.
assignToPlace : (statementSpan : SourceSpan) -> AssignmentOperator -> MachineValue -> MachineResolvedPlace -> Evaluation ()
assignToPlace statementSpan assignmentOperator assignedValue targetPlace = do
  memory <- get
  newValue <-
    case compoundAssignmentBinaryOperator assignmentOperator of
      Nothing => pure assignedValue
      Just binaryOperator => do
        currentValue <- orStop (readPlace targetPlace memory)
        operandValue <- orStop (operandReadThroughReference assignedValue memory)
        orStop (applyBinaryOperator statementSpan binaryOperator currentValue operandValue)
  memoryAfterWrite <- orStop (writePlace targetPlace newValue memory)
  put memoryAfterWrite

||| Runs a statement. An assignment evaluates its value before its target, as in
||| Rust, except a compound assignment whose value is a reference: Rust's built-in
||| compound assignments take primitive values, and `a += &b` is a call that
||| borrows its target first.
runStatement : TypeTables -> ResolvedStatement -> Evaluation ()
runStatement typeTables (MkAstNode statementInfo _ statementNode) =
  case statementNode of
    StatementLet (MkLetBindingNode _ letPattern _ letInitializer) =>
      case letInitializer of
        Just (MkLetInitializerNode (MkAstNode _ _ InitializerEquals) initializerValue) => do
          boundValue <- valueOf initializerValue
          memory <- get
          memoryWithBoundNames <- orStop (bindPatternNames letPattern (Just boundValue) memory)
          put memoryWithBoundNames
        Just (MkLetInitializerNode (MkAstNode _ _ InitializerAutoUncompute) _) =>
          unreachable __FILE__ {function = "runStatement"} {reason = "ConstEligibility rejects a := initializer"}
        Nothing => do
          memory <- get
          memoryWithBoundNames <- orStop (bindPatternNames letPattern Nothing memory)
          put memoryWithBoundNames
    StatementAssignment (MkAssignmentNode assignmentTarget (MkAstNode _ _ assignmentOperator) assignmentValue) =>
      case (compoundAssignmentBinaryOperator assignmentOperator, recordedExpressionType typeTables assignmentValue.astInfo.nodeId) of
        -- The target's place is resolved before the reference is evaluated:
        -- `r[0] += &{ r = &mut b; 7 }` updates the array that `r` reached before.
        -- The place is read so that a local that holds no value yet is reported
        -- here, before the reference is evaluated: it cannot be borrowed.
        (Just _, LeafReferenceType _ _) => do
          targetPlace <- assignmentTargetPlace typeTables assignmentTarget
          memoryBeforeValue <- get
          resolvedTargetPlace <- orStop (resolvePlace targetPlace memoryBeforeValue)
          _ <- orStop (readPlace resolvedTargetPlace memoryBeforeValue)
          assignedReference <- valueOf assignmentValue
          assignToPlace statementInfo.span assignmentOperator assignedReference resolvedTargetPlace
        _ => do
          assignedValue <- valueOf assignmentValue
          targetPlace <- assignmentTargetPlace typeTables assignmentTarget
          memoryAfterTarget <- get
          resolvedTargetPlace <- orStop (resolvePlace targetPlace memoryAfterTarget)
          assignToPlace statementInfo.span assignmentOperator assignedValue resolvedTargetPlace
    StatementSemiExpression statementExpression => ignore (valueOf statementExpression)
    StatementExpression statementExpression => ignore (valueOf statementExpression)

||| Runs a block's statements in order, then evaluates its final expression, whose
||| value is the block's. A block without a final expression has the value unit.
runStatements : TypeTables -> List ResolvedStatement -> Maybe ResolvedExpr -> Evaluation MachineValue
runStatements typeTables (statement :: laterStatements) finalExpression = do
  runStatement typeTables statement
  runStatements typeTables laterStatements finalExpression
runStatements typeTables [] (Just finalExpression) = valueOf finalExpression
runStatements typeTables [] Nothing = pure MachineUnit

||| Evaluates a block expression, a branch of an `if` or a loop's body.
evaluateBlock : TypeTables -> ResolvedBlock -> Evaluation MachineValue
evaluateBlock typeTables (MkAstNode _ _ (MkBlockNode _ blockStatements finalExpression)) =
  inBlockScope (runStatements typeTables blockStatements finalExpression)

||| Evaluates an `if`. The desugarer gives every `if` an else branch,
||| `else { () }` when none is written.
evaluateIf : TypeTables -> ClassicalIfNode ResolvedAstPhase -> Evaluation MachineValue
evaluateIf typeTables ifNode@(MkClassicalIfNode ifCondition ifThenBlock ifElseBranch) = do
  conditionValue <- valueOf ifCondition
  if booleanOfMachineValue conditionValue
    then evaluateBlock typeTables ifThenBlock
    else case ifElseBranch of
           Just (ElseBlock elseBlock) => evaluateBlock typeTables elseBlock
           Just (ElseChainedIf (MkAstNode _ _ chainedIf)) => evaluateIf typeTables (assert_smaller ifNode chainedIf)
           Nothing => unreachable __FILE__ {function = "evaluateIf"} {reason = "the desugarer gives every if an else block"}

--------------------------------------------------------------------------------
-- Calls
--------------------------------------------------------------------------------

||| The values of a call's arguments, or of a tuple's or an array's elements,
||| evaluated left to right after the values already evaluated. `traverse` would
||| wrap each request once for every element before it, so a long literal would
||| take quadratic time.
valuesInOrder : (earlierValuesLastFirst : List MachineValue) -> List ResolvedExpr -> Evaluation (List MachineValue)
valuesInOrder earlierValuesLastFirst [] = pure (reverse earlierValuesLastFirst)
valuesInOrder earlierValuesLastFirst (expression :: laterExpressions) = do
  value <- valueOf expression
  valuesInOrder (value :: earlierValuesLastFirst) laterExpressions

||| Evaluates a call of a prelude function or a builtin, whose operation is
||| applied to its arguments' values, evaluated left to right. `len` measures its
||| argument's place, or the place its references lead to, so an array is not
||| read and a slice, which has no value of its own, can be measured.
evaluateConstOperation : TypeTables -> (callInfo : AstInfo) -> ConstOperation -> List ResolvedExpr -> Evaluation MachineValue
evaluateConstOperation typeTables callInfo constOperation arguments =
  case (constOperation, arguments) of
    (ConstOperationLen, [measuredObject]) => do
      measuredPlace <- placeBehindReferences typeTables measuredObject
      memory <- get
      resolvedMeasuredPlace <- orStop (resolvePlace measuredPlace memory)
      placeLength <- orStop (lengthOfPlace resolvedMeasuredPlace memory)
      pure (MachineInteger TypPrimUsize (natToInteger placeLength))
    (_, [argument]) => do
      argumentValue <- valueOf argument
      orStop (applyOneArgumentOperation callInfo.span constOperation argumentValue)
    (_, [firstArgument, secondArgument]) => do
      firstValue <- valueOf firstArgument
      secondValue <- valueOf secondArgument
      orStop (applyTwoArgumentOperation secondArgument.astInfo.span constOperation (recordedExpressionType typeTables callInfo.nodeId) firstValue secondValue)
    _ => unreachable __FILE__ {function = "evaluateConstOperation"} {reason = "every const operation takes one or two arguments"}

||| Evaluates a call of a `const fn`: its arguments, left to right, in the
||| caller, so a jump from an argument still belongs to the caller, and then its
||| body. The function's parameters and outermost block share a scope, released
||| together when the body returns. A callee whose body is not checked yet blocks
||| the evaluation.
evaluateFunctionCall : TypeCheckerState -> FunctionDeclarationNode ResolvedAstPhase -> List ResolvedExpr -> Evaluation MachineValue
evaluateFunctionCall checkerState declaration arguments = do
  argumentValues <- valuesInOrder [] arguments
  let functionSymbolId = declaration.functionName.nodeValue.nameNodeSymbolId
  if contains functionSymbolId checkerState.checkedBodies
    then inCallScope $ do
      modify (\calleeMemory => foldl bindParameter calleeMemory (zip declaration.functionParameters argumentValues))
      let MkAstNode _ _ (MkBlockNode _ statements finalExpression) = declaration.functionBody
      runStatements checkerState.typeTables statements finalExpression
    else Stop (Blocked functionSymbolId)
  where
    bindParameter : MachineMemory -> (ResolvedFunctionParameter, MachineValue) -> MachineMemory
    bindParameter memory (MkAstNode _ _ parameter, argument) =
      case parameter of
        NormalParameter _ _ (MkAstNode _ _ name) _ =>
          case map (.symbolKind) (lookup name.nameNodeSymbolId checkerState.typeTables.symbols) of
            Just SymbolFunctionParameter => bindLocal name.nameNodeSymbolId (Just argument) memory
            Just SymbolConstant => memory  -- an irrefutable unit pattern
            _ => unreachable __FILE__ {function = "evaluateFunctionCall"} {reason = "a parameter binds a name or matches a unit constant"}
        ReceiverParameter _ _ => notImplemented __FILE__ {function = "evaluateFunctionCall"} {feature = "method receivers"}

--------------------------------------------------------------------------------
-- Expressions
--------------------------------------------------------------------------------

||| The value of an expression, before any coercion pass B recorded for it. A
||| `while` is a loop whose iteration breaks when the condition is false.
evaluateBeforeCoercions : TypeCheckerState -> ResolvedExpr -> Evaluation MachineValue
evaluateBeforeCoercions checkerState expression@(MkAstNode expressionInfo _ expressionNode) =
  case expressionNode of
    ExprLiteral (MkAstNode _ _ literalNode) =>
      case literalNode of
        LiteralIntegerRaw rawLiteralText =>
          case (expressionType, integerLiteralValue rawLiteralText) of
            (LeafPrimitiveType integerOrBitType, Just literalValue) => pure (MachineInteger integerOrBitType (cast literalValue))
            (_, Just _) => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "pass B gives an integer literal an integer type or bit"}
            (_, Nothing) => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "the lexer accepted a malformed integer literal: " ++ rawLiteralText}
        -- An `f64` literal is the nearest `f64`; an `f32` literal is rounded once
        -- from its exact decimal value, since rounding through `f64` first is
        -- wrong in rare cases. An angle literal is a number of radians, rounded
        -- once from its exact decimal value too; one too large for any `f64` is
        -- no constant, as casting an infinity to an angle is none.
        LiteralFloatRaw rawLiteralText =>
          case expressionType of
            LeafPrimitiveType TypPrimF64 =>
              case floatLiteralValue rawLiteralText of
                Just literalValue => pure (MachineFloat TypPrimF64 literalValue)
                Nothing => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "the lexer accepted a malformed float literal: " ++ rawLiteralText}
            LeafPrimitiveType TypPrimF32 =>
              case floatLiteralExactValue rawLiteralText of
                Just (significand, decimalExponent) => pure (MachineFloat TypPrimF32 (roundDecimalToFloat32 significand decimalExponent))
                Nothing => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "the lexer accepted a malformed float literal: " ++ rawLiteralText}
            LeafPrimitiveType TypPrimAngle32 => angleLiteral TypPrimAngle32 rawLiteralText
            LeafPrimitiveType TypPrimAngle64 => angleLiteral TypPrimAngle64 rawLiteralText
            _ => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "pass B gives a float literal the type f32, f64, angle32 or angle64"}
        LiteralStringRaw _ => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "pass B accepts a string literal only as the argument of Param, which ConstEligibility rejects"}
        LiteralByteRaw _ => notImplemented __FILE__ {function = "evaluateBeforeCoercions"} {feature = "byte literals"}
        LiteralByteStringRaw _ => notImplemented __FILE__ {function = "evaluateBeforeCoercions"} {feature = "byte string literals"}
        LiteralBasisStringRaw _ => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "ConstEligibility rejects basis-string literals"}
        LiteralBoolean booleanValue => pure (MachineBool booleanValue)
        LiteralUnit => pure MachineUnit
        LiteralQuantumState _ => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "ConstEligibility rejects quantum state literals"}
    ExprName (MkAstNode _ _ name) =>
      case map (.symbolKind) (lookup name.nameNodeSymbolId checkerState.typeTables.symbols) of
        Just SymbolConstant =>
          case lookup name.nameNodeSymbolId checkerState.evaluatedConstants of
            Just constantValue => pure constantValue
            Nothing => Stop (Blocked name.nameNodeSymbolId)
        Just SymbolFunction => pure (MachineFunction name.nameNodeSymbolId)
        _ => do
          memory <- get
          orStop (readPlace (localPlace expressionInfo.span name memory) memory)
    ExprPath _ => notImplemented __FILE__ {function = "evaluateBeforeCoercions"} {feature = "paths in constant evaluation"}
    ExprBuiltin _ => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "pass B accepts a builtin only as a callee"}
    ExprSelf _ => notImplemented __FILE__ {function = "evaluateBeforeCoercions"} {feature = "self in constant evaluation"}
    ExprParenthesized _ => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "parenthesized expressions should have been removed during the desugaring phase"}
    ExprTuple (firstElement ::: laterElements) => do
      firstValue <- valueOf firstElement
      laterValues <- valuesInOrder [] laterElements
      pure (MachineTuple (firstValue ::: laterValues))
    ExprArray elements => do
      elementValues <- valuesInOrder [] elements
      pure (MachineArray (arrayValueOfElements elementValues))
    -- The repeat count is a constant that pass B evaluated into the recorded
    -- array type. The element is evaluated even when the count is 0, as in Rust.
    ExprRepeatedArray repeatedElement _ =>
      case expressionType of
        LeafArrayType _ arrayLength => do
          elementValue <- valueOf repeatedElement
          pure (MachineArray (repeatedArrayValue arrayLength elementValue))
        _ => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "pass B gives a repeat expression an array type"}
    ExprStructLiteral _ _ => notImplemented __FILE__ {function = "evaluateBeforeCoercions"} {feature = "struct literals in constant evaluation"}
    ExprCall _ arguments =>
      case classifyConstCall checkerState.typeTables checkerState.topLevelItems expressionInfo arguments of
        Just (ConstFunctionCall declaration) => evaluateFunctionCall checkerState declaration arguments
        Just (ConstOperationCall operation) => evaluateConstOperation checkerState.typeTables expressionInfo operation arguments
        Nothing => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "ConstEligibility rejects calls that cannot run at compile time"}
    ExprMethodCall _ _ _ => notImplemented __FILE__ {function = "evaluateBeforeCoercions"} {feature = "method calls in constant evaluation"}
    ExprField _ _ => notImplemented __FILE__ {function = "evaluateBeforeCoercions"} {feature = "field access in constant evaluation"}
    ExprTupleIndex _ _ => valueAtOwnPlace
    ExprIndex _ _ => valueAtOwnPlace
    ExprUnary (MkAstNode _ _ unaryOperator) operand =>
      case unaryOperator of
        UnaryBorrow borrowKind => do
          operandPlace <- placeOf operand
          memory <- get
          borrowedPlace <- orStop (resolvePlace operandPlace memory)
          (reference, memoryAfterBorrow) <- orStop (borrowPlace borrowKind expressionInfo.span borrowedPlace memory)
          put memoryAfterBorrow
          pure reference
        UnaryDereference => valueAtOwnPlace
        _ => do
          operandValue <- valueOf operand
          memory <- get
          valueRead <- orStop (operandReadThroughReference operandValue memory)
          orStop (applyUnaryOperator expressionInfo.span unaryOperator valueRead)
    ExprBinary (MkAstNode _ _ binaryOperator) leftOperand rightOperand => do
      leftOperandValue <- valueOf leftOperand
      -- `&&` and `||` evaluate the right operand only when the left one does not
      -- decide the result.
      case binaryOperator of
        BinaryLogicalAnd => if booleanOfMachineValue leftOperandValue then valueOf rightOperand else pure (MachineBool False)
        BinaryLogicalOr => if booleanOfMachineValue leftOperandValue then pure (MachineBool True) else valueOf rightOperand
        _ => do
          rightOperandValue <- valueOf rightOperand
          memory <- get
          leftValue <- orStop (operandReadThroughReference leftOperandValue memory)
          rightValue <- orStop (operandReadThroughReference rightOperandValue memory)
          orStop (applyBinaryOperator expressionInfo.span binaryOperator leftValue rightValue)
    ExprRange maybeStart (MkAstNode _ _ rangeOperator) maybeEnd => do
      maybeStartValue <- traverse valueOf maybeStart
      maybeEndValue <- traverse valueOf maybeEnd
      pure (MachineRange maybeStartValue rangeOperator maybeEndValue)
    -- The cast's own recorded type is its target type.
    ExprCast operand _ => do
      operandValue <- valueOf operand
      orStop (applyCast expressionInfo.span expressionType operandValue)
    ExprBlock block => evaluateBlock checkerState.typeTables block
    ExprIf ifNode => evaluateIf checkerState.typeTables ifNode
    ExprQIf _ => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "ConstEligibility rejects qif"}
    ExprSIf _ => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "ConstEligibility rejects sif"}
    ExprMatch _ => notImplemented __FILE__ {function = "evaluateBeforeCoercions"} {feature = "match in constant evaluation"}
    ExprQMatch _ => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "ConstEligibility rejects qmatch"}
    ExprSMatch _ => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "ConstEligibility rejects smatch"}
    ExprLoop loopBody => repeatUntilBreak (evaluateBlock checkerState.typeTables loopBody)
    ExprWhile whileCondition whileBody => repeatUntilBreak $ do
      conditionValue <- valueOf whileCondition
      if booleanOfMachineValue conditionValue
        then evaluateBlock checkerState.typeTables whileBody
        else JumpOut (BreakJump MachineUnit)
    ExprFor _ _ _ => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "ConstEligibility rejects for loops"}
    -- A `break` without a value breaks with unit.
    ExprBreak Nothing => JumpOut (BreakJump MachineUnit)
    ExprBreak (Just breakExpression) => do
      breakValue <- valueOf breakExpression
      JumpOut (BreakJump breakValue)
    ExprContinue => JumpOut ContinueJump
    ExprReturn Nothing => JumpOut (ReturnJump MachineUnit)
    ExprReturn (Just returnExpression) => do
      returnValue <- valueOf returnExpression
      JumpOut (ReturnJump returnValue)
    ExprCtrl _ => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "ConstEligibility rejects ctrl"}
    ExprAdjoint _ => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "ConstEligibility rejects adjoint"}
  where
    expressionType : LeafType
    expressionType = recordedExpressionType checkerState.typeTables expressionInfo.nodeId

    angleLiteral : (angleType : TypPrimName) -> (rawLiteralText : String) -> Evaluation MachineValue
    angleLiteral angleType rawLiteralText =
      case floatLiteralExactValue rawLiteralText of
        Nothing => unreachable __FILE__ {function = "evaluateBeforeCoercions"} {reason = "the lexer accepted a malformed float literal: " ++ rawLiteralText}
        Just (significand, decimalExponent) =>
          case roundDecimalToAngle angleType significand decimalExponent of
            Just angle => pure (MachineAngle angleType angle)
            Nothing => Stop (Failed (NotAConstantExpression expressionInfo.span))

    -- An index, a tuple index or a dereference is read from the place it names.
    valueAtOwnPlace : Evaluation MachineValue
    valueAtOwnPlace = do
      ownPlace <- evaluatePlace checkerState.typeTables expression
      memory <- get
      resolvedPlace <- orStop (resolvePlace ownPlace memory)
      orStop (readPlace resolvedPlace memory)

||| `BitToBool` turns a `bit` condition into the `bool` `b == 1`. `ArrayToSlice n`
||| turns a reference to an array of length n into a slice reference covering
||| all of it, and `MutableToSharedReference` makes a mutable reference shared.
||| Both keep the reference's storage, so the coerced reference reaches the same
||| place. `ReferenceToInnerReference` reads the reference that an outer one
||| reaches; reading it from released storage is EscapingReference. `Reborrow` only
||| records that the reference is not moved: the new one reaches the same place.
applyCoercion : MachineValue -> Coercion -> MachineMemory -> Either TypeError MachineValue
applyCoercion coercedValue coercion memory =
  case coercion of
    BitToBool => Right (MachineBool (integerOfMachineValue coercedValue == 1))
    Reborrow => Right coercedValue
    ArrayToSlice arrayLength =>
      case coercedValue of
        MachineReference referenceKind referencedPlace => Right (MachineReference referenceKind ({ placeSliceExtent := Just (MkMachineSliceExtent 0 arrayLength) } referencedPlace))
        _ => unreachable __FILE__ {function = "applyCoercion"} {reason = "pass B records ArrayToSlice only on a reference to an array"}
    MutableToSharedReference =>
      case coercedValue of
        MachineReference _ referencedPlace => Right (MachineReference SharedReference referencedPlace)
        _ => unreachable __FILE__ {function = "applyCoercion"} {reason = "pass B records MutableToSharedReference only on a mutable reference"}
    ReferenceToInnerReference =>
      case coercedValue of
        MachineReference _ placeOfInnerReference => readPlace placeOfInnerReference memory
        _ => unreachable __FILE__ {function = "applyCoercion"} {reason = "pass B records ReferenceToInnerReference only on a reference to a reference"}

||| The value of an expression, after the coercions pass B recorded for it, in the
||| order they apply.
export
evaluateExpression : TypeCheckerState -> ResolvedExpr -> Evaluation MachineValue
evaluateExpression checkerState expression =
  case lookup expression.astInfo.nodeId checkerState.typeTables.coercions of
    Just recordedCoercions => do
      value <- evaluateBeforeCoercions checkerState expression
      memory <- get
      orStop (foldlM (\coercedValue, coercion => applyCoercion coercedValue coercion memory) value recordedCoercions)
    Nothing => evaluateBeforeCoercions checkerState expression
