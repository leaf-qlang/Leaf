module Compiler.Frontend.TypeChecker.ConstEligibility

import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap

import Compiler.Helper
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.PreludeSignatures
import Compiler.Frontend.TypeChecker.Type

%default total

--------------------------------------------------------------------------------
-- Static const eligibility
--------------------------------------------------------------------------------
-- Whether a checked expression may be evaluated at compile time, decided
-- without evaluating it, as in Rust's const rules. The walk visits every
-- branch, so a non-const call cannot hide behind `if false` or behind
-- short-circuiting, and reports NotAConstantExpression at the first offending
-- call, loop or quantum operation in source order.
--
-- Eligible: classical literals and names, primitive operators and casts,
-- blocks, `let` and `let mut`, assignment and compound assignment, `if`,
-- `loop`, `while`, `break`, `continue` and `return`, tuples, arrays and
-- repetition, ranges, indexing and slicing, borrows and dereferences. A call
-- is eligible only when it resolves directly to a `const fn`, or to a prelude
-- or builtin overload with const metadata; a call through a function value is
-- never eligible, even when its target is known. Borrows are not restricted
-- here: a mutable reference that would end up in a constant's value is
-- rejected when the interpreter publishes the value. Array lengths inside
-- written types are constant contexts of their own and are not visited.
--------------------------------------------------------------------------------

||| The compile-time operation of a checked call to a prelude function, selected
||| by its name and the numeric class of each argument, in order, or Nothing when
||| the call is not const. The eligibility walk and the interpreter both take the
||| operation from here, so they agree on every call.
export
constOperationOfCheckedPreludeCall : TypeTables -> (preludeName : String) -> List ResolvedExpr -> Maybe ConstOperation
constOperationOfCheckedPreludeCall typeTables preludeName callArguments = do
  argumentClasses <- traverse argumentNumericClass callArguments
  constOperationOfPreludeFunCall preludeName argumentClasses
  where
    argumentNumericClass : ResolvedExpr -> Maybe NumericClass
    argumentNumericClass argument = do
      argumentType <- lookup argument.astInfo.nodeId typeTables.expressionTypes
      find (\numericClass => LeafPrimitiveType (numericClassPrimitive numericClass) == argumentType) everyNumericClass

-- A FunctionCall names a prelude function or a top-level function: the first
-- is const through the prelude's const metadata, the second when it is
-- declared `const fn`.
isConstFunctionCall : TypeTables -> (topLevelItems : SortedMap SymbolId ResolvedItem) -> SymbolId -> List ResolvedExpr -> Bool
isConstFunctionCall typeTables topLevelItems functionSymbolId callArguments =
  case lookup functionSymbolId typeTables.symbols of
    Nothing => unreachable __FILE__ {function = "isConstFunctionCall"} {reason = "every called symbol has symbol information"}
    Just symbolInfo =>
      case symbolInfo.origin of
        PreludeSymbol => isJust (constOperationOfCheckedPreludeCall typeTables symbolInfo.declaredName callArguments)
        _ =>
          case lookup functionSymbolId topLevelItems of
            Just (MkAstNode _ _ (ItemFunction functionDeclaration)) => isJust functionDeclaration.functionConstness
            _ => unreachable __FILE__ {function = "isConstFunctionCall"} {reason = "a FunctionCall names a prelude function or a top-level function"}

-- Whether a checked call resolves directly to a const-callable function.
isConstCall : TypeTables -> (topLevelItems : SortedMap SymbolId ResolvedItem) -> (callInfo : AstInfo) -> List ResolvedExpr -> Bool
isConstCall typeTables topLevelItems callInfo callArguments =
  case lookup callInfo.nodeId typeTables.calls of
    Nothing => unreachable __FILE__ {function = "isConstCall"} {reason = "pass B records a resolution for every checked call"}
    Just (MkCallResolution callee _) =>
      case callee of
        FunctionCall functionSymbolId   => isConstFunctionCall typeTables topLevelItems functionSymbolId callArguments
        MethodCall methodSymbolId       => notImplemented __FILE__ {function = "isConstCall"} {feature = "method calls in constant expressions"}
        ValueCall                       => False
        BuiltinCall builtin builtinForm => isJust (constOperationOfBuiltinCall builtin builtinForm)

mutual
  ||| `Right ()` when a checked constant initializer, array length or repeat
  ||| count may be evaluated at compile time, otherwise NotAConstantExpression at
  ||| its first offending call, loop or quantum operation in source order. It
  ||| reads the types and call resolutions pass B recorded and, for a called
  ||| top-level function, its declaration in `topLevelItems`.
  export
  checkConstEligibilityOfExpression : TypeTables -> (topLevelItems : SortedMap SymbolId ResolvedItem) -> ResolvedExpr -> Either TypeError ()
  checkConstEligibilityOfExpression typeTables topLevelItems (MkAstNode expressionInfo _ expressionNode) =
    case expressionNode of
      ExprLiteral (MkAstNode _ _ literalNode) =>
        case literalNode of
          LiteralQuantumState _   => Left (NotAConstantExpression expressionInfo.span)
          LiteralBasisStringRaw _ => Left (NotAConstantExpression expressionInfo.span)
          _                       => Right ()
      ExprName _ => Right ()
      ExprPath _ => Right ()
      ExprBuiltin _ => unreachable __FILE__ {function = "checkConstEligibilityOfExpression"} {reason = "pass B accepts a builtin only as a callee"}
      ExprSelf _ => notImplemented __FILE__ {function = "checkConstEligibilityOfExpression"} {feature = "self in constant expressions"}
      ExprParenthesized _ => unreachable __FILE__ {function = "checkConstEligibilityOfExpression"} {reason = "parenthesized expressions should have been removed during desugaring"}
      ExprTuple elementExpressions => traverse_ checkNestedExpression (forget elementExpressions)
      ExprArray elementExpressions => traverse_ checkNestedExpression elementExpressions
      ExprRepeatedArray repeatedElement repeatCount => do
        checkNestedExpression repeatedElement
        checkNestedExpression repeatCount
      ExprStructLiteral _ _ => notImplemented __FILE__ {function = "checkConstEligibilityOfExpression"} {feature = "struct literals in constant expressions"}
      ExprCall callee callArguments => do
        unless (isConstCall typeTables topLevelItems expressionInfo callArguments) $
          Left (NotAConstantExpression expressionInfo.span)
        case callee of
          MkAstNode _ _ (ExprBuiltin _) => Right ()
          _ => checkNestedExpression callee
        traverse_ checkNestedExpression callArguments
      ExprMethodCall _ _ _ => notImplemented __FILE__ {function = "checkConstEligibilityOfExpression"} {feature = "method calls in constant expressions"}
      ExprField _ _ => notImplemented __FILE__ {function = "checkConstEligibilityOfExpression"} {feature = "field access in constant expressions"}
      ExprTupleIndex tupleExpression _ => checkNestedExpression tupleExpression
      ExprIndex indexedExpression indexExpression => do
        checkNestedExpression indexedExpression
        checkNestedExpression indexExpression
      ExprUnary _ operand => checkNestedExpression operand
      ExprBinary _ leftOperand rightOperand => do
        checkNestedExpression leftOperand
        checkNestedExpression rightOperand
      ExprRange rangeStart _ rangeEnd => do
        traverse_ checkNestedExpression rangeStart
        traverse_ checkNestedExpression rangeEnd
      ExprCast operand _ => checkNestedExpression operand
      ExprBlock block => checkNestedBlock block
      ExprIf ifNode => checkIfConstEligibility ifNode
      ExprQIf _ => Left (NotAConstantExpression expressionInfo.span)
      ExprSIf _ => Left (NotAConstantExpression expressionInfo.span)
      ExprMatch _ => notImplemented __FILE__ {function = "checkConstEligibilityOfExpression"} {feature = "match in constant expressions"}
      ExprQMatch _ => Left (NotAConstantExpression expressionInfo.span)
      ExprSMatch _ => Left (NotAConstantExpression expressionInfo.span)
      ExprLoop loopBody => checkNestedBlock loopBody
      ExprWhile loopCondition loopBody => do
        checkNestedExpression loopCondition
        checkNestedBlock loopBody
      ExprFor _ _ _ => Left (NotAConstantExpression expressionInfo.span)
      ExprBreak breakValue => traverse_ checkNestedExpression breakValue
      ExprContinue => Right ()
      ExprReturn returnValue => traverse_ checkNestedExpression returnValue
      ExprCtrl _ => Left (NotAConstantExpression expressionInfo.span)
      ExprAdjoint _ => Left (NotAConstantExpression expressionInfo.span)
    where
      checkNestedExpression : ResolvedExpr -> Either TypeError ()
      checkNestedExpression nestedExpression =
        checkConstEligibilityOfExpression typeTables topLevelItems (assert_smaller expressionNode nestedExpression)

      checkNestedBlock : ResolvedBlock -> Either TypeError ()
      checkNestedBlock nestedBlock =
        checkConstEligibilityOfBlock typeTables topLevelItems (assert_smaller expressionNode nestedBlock)

      checkIfConstEligibility : ClassicalIfNode ResolvedAstPhase -> Either TypeError ()
      checkIfConstEligibility ifNode@(MkClassicalIfNode ifCondition thenBlock elseBranch) = do
        checkNestedExpression ifCondition
        checkNestedBlock thenBlock
        case elseBranch of
          Nothing => Right ()
          Just (ElseBlock elseBlock) => checkNestedBlock elseBlock
          Just (ElseChainedIf (MkAstNode _ _ chainedIfNode)) => checkIfConstEligibility (assert_smaller ifNode chainedIfNode)

  ||| `checkConstEligibilityOfExpression` for a block, such as the body of a
  ||| `const fn`, which is checked whether or not the function is ever called.
  export
  checkConstEligibilityOfBlock : TypeTables -> (topLevelItems : SortedMap SymbolId ResolvedItem) -> ResolvedBlock -> Either TypeError ()
  checkConstEligibilityOfBlock typeTables topLevelItems (MkAstNode _ _ blockNode@(MkBlockNode _ blockStatements finalExpression)) = do
    traverse_ (\statement => checkConstEligibilityOfStatement typeTables topLevelItems (assert_smaller blockNode statement)) blockStatements
    traverse_ (\expression => checkConstEligibilityOfExpression typeTables topLevelItems (assert_smaller blockNode expression)) finalExpression

  checkConstEligibilityOfStatement : TypeTables -> (topLevelItems : SortedMap SymbolId ResolvedItem) -> ResolvedStatement -> Either TypeError ()
  checkConstEligibilityOfStatement typeTables topLevelItems (MkAstNode _ _ statementNode) =
    case statementNode of
      StatementLet (MkLetBindingNode _ _ _ letInitializer) =>
        case letInitializer of
          Nothing => Right ()
          Just (MkLetInitializerNode (MkAstNode markerInfo _ marker) initializerValue) =>
            case marker of
              InitializerEquals => checkNestedExpression initializerValue
              InitializerAutoUncompute => Left (NotAConstantExpression markerInfo.span)
      StatementAssignment (MkAssignmentNode assignmentTarget _ assignedValue) => do
        checkAssignmentTarget assignmentTarget
        checkNestedExpression assignedValue
      StatementSemiExpression statementExpression => checkNestedExpression statementExpression
      StatementExpression statementExpression => checkNestedExpression statementExpression
    where
      checkNestedExpression : ResolvedExpr -> Either TypeError ()
      checkNestedExpression nestedExpression =
        checkConstEligibilityOfExpression typeTables topLevelItems (assert_smaller statementNode nestedExpression)

      checkAssignmentTarget : ResolvedAssignmentTarget -> Either TypeError ()
      checkAssignmentTarget (MkAstNode _ _ targetNode) =
        case targetNode of
          AssignTargetName _ => Right ()
          AssignTargetIndex indexedExpression indexExpression => do
            checkNestedExpression indexedExpression
            checkNestedExpression indexExpression
          AssignTargetField _ _ => notImplemented __FILE__ {function = "checkConstEligibilityOfStatement"} {feature = "field assignment in constant expressions"}
          AssignTargetTupleIndex tupleExpression _ => checkNestedExpression tupleExpression
          AssignTargetDereference referenceExpression => checkNestedExpression referenceExpression
