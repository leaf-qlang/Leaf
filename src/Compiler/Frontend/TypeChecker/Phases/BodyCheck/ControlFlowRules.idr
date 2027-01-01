module Compiler.Frontend.TypeChecker.Phases.BodyCheck.ControlFlowRules

import Compiler.Helper
import Data.List1
import Data.Maybe

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Pass B: conditionals
--------------------------------------------------------------------------------

reportInvalidConditionType : (constructName : String) -> (conditionSpan : SourceSpan) -> (conditionType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportInvalidConditionType constructName conditionSpan conditionType = do
  shownConditionType <- typeToShowInError conditionType
  liftTypeError (InvalidConditionType constructName shownConditionType conditionSpan)

||| The condition of an `if` or a `while` is a `bool`, or a `bit`, which is coerced to one. As
||| in Rust, a condition of type `!` never finishes, so it fits, and an open type becomes
||| `bool`. An {integer} variable may still become `bit`, so it is confirmed once its type is
||| final. No reference is a condition, whatever it refers to.
export
typeCondition : (constructName : String) ->
                (conditionSpan : SourceSpan) ->
                (conditionNodeId : NodeId) ->
                (conditionType : TcType) ->
                StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeCondition constructName conditionSpan conditionNodeId conditionType = do
  giveExpectedTypeToOpenType conditionSpan (TcPrimitiveType TypPrimBool) conditionType
  resolvedConditionType <- resolveTcTypeThroughFixedVariables conditionType
  case resolvedConditionType of
    TcPrimitiveType TypPrimBool => pure (GivesType (TcPrimitiveType TypPrimBool))
    TcPrimitiveType TypPrimBit => do
      recordCoercion conditionNodeId BitToBool
      pure (GivesType (TcPrimitiveType TypPrimBool))
    TcNeverType => pure (GivesType (TcPrimitiveType TypPrimBool))
    TcVariable IntegerLiteralDomain _ => pure (GivesTypeToConfirm (TcPrimitiveType TypPrimBool))
    TcVariable FloatLiteralDomain _ => reportInvalidConditionType constructName conditionSpan conditionType
    _ => reportInvalidConditionType constructName conditionSpan conditionType

||| Checks a value that a condition may have: the final expression of a block, a branch of an
||| `if` or a `break` value of a `loop` in the condition. As in Rust, a value of another type
||| than `bool` is a TypeMismatch where it is written: at `x` in `if { x } { }` with `x: i32`.
||| A `bit` is accepted too, since typeCondition coerces the whole condition to `bool`, and so
||| is a value of type `!`, which never exists. An open type and an {integer} variable may still
||| become either when the value is joined with another one, as in `if if c { v[i] } else { b }
||| { }` with `b: bit`, so they are left to typeCondition, which sees the whole condition, or,
||| under a `-` or a `!`, to checkOperandOfNegationOrLogicalNot, which sees the whole operand.
export
checkValueWhereConditionIsExpected : (valueSpan : SourceSpan) -> (valueType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkValueWhereConditionIsExpected valueSpan valueType = do
  resolvedValueType <- resolveTcTypeThroughFixedVariables valueType
  case resolvedValueType of
    TcPrimitiveType TypPrimBool => pure ()
    TcPrimitiveType TypPrimBit => pure ()
    TcNeverType => pure ()
    TcVariable GeneralTypeDomain _ => pure ()
    TcVariable IntegerLiteralDomain _ => pure ()
    _ => reportTypeMismatch valueSpan (TcPrimitiveType TypPrimBool) resolvedValueType

--------------------------------------------------------------------------------
-- Pass B: operands of `-` and `!`
--------------------------------------------------------------------------------

||| Checks the typed operand of a `-` or a `!` against what is expected of the operation, before
||| the operator could read through a reference. As in Rust, what is expected of the operation is
||| expected of its operand, also inside another `-` or `!`. The value of a block, an `if` or a
||| `loop` must then fit it, but a name or a part of one takes nothing from it: after `let v = [];`,
||| `let b: bool = !{ v[i] };` makes the elements of `v` `bool`s, and `let b: bool = !v[i];` is
||| CannotInferType. So with `r: &bool`, `let b: bool = !{ r };` is a TypeMismatch at `r`, while
||| the operator reads through the reference in `!r`.
|||
||| No operation has the type of a tuple, an array or a reference, but an operand that builds one
||| still hands the expected type on to its parts, so an error in a part comes before that of the
||| operation: `let t: (i32, bool) = !(x, b);` with `x: i64` is a TypeMismatch at `x`, and
||| InvalidUnaryOperand with `x: i32`. Where such a type is expected only in part, the operand as
||| a whole is not compared with it: the code around the operation finds that the operation has
||| another type.
|||
||| A `loop` hands an expected type that is still open to its first `break` value, which decides
||| it, as LoopContext says. A later one may still change the type of the `loop`, and the
||| operation is then checked against the type that the first one decided: with `m: &mut bool` and
||| `r: &bool`, `let e = !loop { if c { break m; } break r; };` is a TypeMismatch at the `!`.
|||
||| In a condition, a branch of an `if` or a `break` value of a `loop` may have had an open type
||| when it was checked, which later code in the `if` or the `loop` then decided. So the type that
||| these values share is checked again here: with an `x` whose type is open, `!if c { x } else {
||| let _: &bool = x; return; }` is a TypeMismatch at the `if`. The final expression of a block is
||| checked after all the code in it. A type that is still open becomes `bool` here, before the
||| operator needs it.
|||
||| Each construct has an arm of its own and there is no wildcard arm, so a new construct must
||| say how it is checked as an operand. One that is not checked, though its value comes from an
||| inner expression, makes Leaf accept a program that rustc rejects.
export
checkOperandOfNegationOrLogicalNot : (expectedOfOperation : TypeExpectation) -> (operand : ResolvedExpr) -> (operandType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
checkOperandOfNegationOrLogicalNot expectedOfOperation (MkAstNode operandInfo _ operandNode) operandType =
  case operandNode of
    ExprBlock _ =>
      case expectedOfOperation of
        NoTypeExpected => pure ()
        TypeExpected expectedType => checkValueFitsOrDecidesExpectedType operandInfo.span operandInfo.nodeId expectedType operandType
        ConditionExpected => giveExpectedTypeToOpenType operandInfo.span (TcPrimitiveType TypPrimBool) operandType
        TupleExpected _ => pure ()
        ArrayExpected _ => pure ()
        SliceElementsExpected _ => pure ()
    -- Each branch was checked against the expected type, or against the parts of it that are not
    -- open.
    ExprIf _ =>
      case expectedOfOperation of
        NoTypeExpected => pure ()
        TypeExpected _ => pure ()
        ConditionExpected => do
          checkValueWhereConditionIsExpected operandInfo.span operandType
          giveExpectedTypeToOpenType operandInfo.span (TcPrimitiveType TypPrimBool) operandType
        TupleExpected _ => pure ()
        ArrayExpected _ => pure ()
        SliceElementsExpected _ => pure ()
    -- The first `break` value was checked against the expected type, or decided its open part.
    ExprLoop _ =>
      case expectedOfOperation of
        NoTypeExpected => pure ()
        TypeExpected _ => pure ()
        ConditionExpected => do
          checkValueWhereConditionIsExpected operandInfo.span operandType
          giveExpectedTypeToOpenType operandInfo.span (TcPrimitiveType TypPrimBool) operandType
        TupleExpected _ => pure ()
        ArrayExpected _ => pure ()
        SliceElementsExpected _ => pure ()
    -- The value of any other operand is its own, so only the operator's rule checks its type.
    ExprLiteral _ => pure ()
    ExprPlace _ => pure ()
    ExprTuple _ => pure ()
    ExprArray _ => pure ()
    ExprRepeatedArray _ _ => pure ()
    ExprCall _ _ => pure ()
    ExprUnary _ _ => pure ()
    ExprBinary _ _ _ => pure ()
    ExprRange _ _ _ => pure ()
    ExprCast _ _ => pure ()
    ExprWhile _ _ => pure ()
    ExprFor _ _ _ => pure ()
    ExprBreak _ => pure ()
    ExprContinue => pure ()
    ExprReturn _ => pure ()
    ExprBuiltin _ => unreachable __FILE__ {function = "checkOperandOfNegationOrLogicalNot"} {reason = "typing a builtin outside the callee position never succeeds"}
    ExprMethodCall _ _ _ => unreachable __FILE__ {function = "checkOperandOfNegationOrLogicalNot"} {reason = "typing a method call never succeeds"}
    ExprPath _ => notImplemented __FILE__ {function = "checkOperandOfNegationOrLogicalNot"} {feature = "expression paths"}
    ExprSelf _ => notImplemented __FILE__ {function = "checkOperandOfNegationOrLogicalNot"} {feature = "self"}
    ExprStructLiteral _ _ => notImplemented __FILE__ {function = "checkOperandOfNegationOrLogicalNot"} {feature = "struct literals"}
    ExprQIf _ => notImplemented __FILE__ {function = "checkOperandOfNegationOrLogicalNot"} {feature = "qif"}
    ExprSIf _ => notImplemented __FILE__ {function = "checkOperandOfNegationOrLogicalNot"} {feature = "sif"}
    ExprMatch _ => notImplemented __FILE__ {function = "checkOperandOfNegationOrLogicalNot"} {feature = "match"}
    ExprQMatch _ => notImplemented __FILE__ {function = "checkOperandOfNegationOrLogicalNot"} {feature = "qmatch"}
    ExprSMatch _ => notImplemented __FILE__ {function = "checkOperandOfNegationOrLogicalNot"} {feature = "smatch"}
    ExprCtrl _ => notImplemented __FILE__ {function = "checkOperandOfNegationOrLogicalNot"} {feature = "ctrl blocks and stored controlled callables"}
    ExprAdjoint _ => notImplemented __FILE__ {function = "checkOperandOfNegationOrLogicalNot"} {feature = "adjoint"}

--------------------------------------------------------------------------------
-- Pass B: types expected of the parts of an `if`, a `loop` or a block
--------------------------------------------------------------------------------

||| What is expected of the branches of an `if` of which `expected` is expected. An open part of
||| a type is a hole for them: checking them in turn would fix that part to the first one's type,
||| where a join finds the type they share (for functions, with the least effect that allows them
||| all). The other parts are expected of them, and the branches are then joined: with an `x` whose
||| type is open and `s: &[i32]`, `t = if c { (x, &[1]) } else { (x, &[1, 2]) };` is accepted after
||| `let mut t = (x, s);`.
|||
||| A type that is expected only in part may still hold open parts, which become holes too: with
||| `k: classical fn()` and `h: fn()`, `[(h, []), if c { (h, [k; 0]) } else { (h, [h; 0]) }]` is
||| accepted in either order of the branches. The first element leaves a hole for its function, and
||| the element type of its `[]` is open.
export
typeExpectationOfBranches : (expected : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
typeExpectationOfBranches expected =
  case expected of
    TypeExpected expectedType => do
      resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
      pure (typeExpectationWithHoles resolvedTypeHoldsOpenGeneralVariable resolvedExpectedType)
    NoTypeExpected => pure NoTypeExpected
    ConditionExpected => pure ConditionExpected
    TupleExpected expectedOfComponents =>
      TupleExpected <$> traverse (\expectedOfComponent => typeExpectationOfBranches (assert_smaller expectedOfComponents expectedOfComponent)) expectedOfComponents
    ArrayExpected expectedOfElements => ArrayExpected <$> typeExpectationOfBranches expectedOfElements
    SliceElementsExpected expectedOfElements => SliceElementsExpected <$> typeExpectationOfBranches expectedOfElements

||| What is expected of the next branch of an `if`, where `expectedOfBranches` is expected of all
||| of them and `typeOfFirstBranch` is the type of the first one, or `!` before it. A type that is
||| expected only in part takes the type of the first branch where nothing else is expected, as
||| fillHolesWithTypeOfFirstValue says. That type is resolved anew for each branch, since the one
||| before may have decided an open part of it.
export
typeExpectationOfNextBranch : (expectedOfBranches : TypeExpectation) -> (typeOfFirstBranch : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
typeExpectationOfNextBranch expectedOfBranches typeOfFirstBranch =
  case expectedOfBranches of
    NoTypeExpected => pure NoTypeExpected
    _ => do
      resolvedTypeOfFirstBranch <- resolveTcTypeThroughFixedVariables typeOfFirstBranch
      pure (fillHolesWithTypeOfFirstValue expectedOfBranches resolvedTypeOfFirstBranch)

||| The type of the first branch of an `if` for the branches after a `then` block of type
||| `thenType`. `typeOfFirstBranch` is that type before the block, or `!` when there is none. It
||| stays, unless it tells nothing: when it is `!`, or still open as a whole, as that of
||| `{ { return } }` is, the `then` block counts as the first branch.
export
typeOfFirstBranchAfterThenBlock : (typeOfFirstBranch : TcType) -> (thenType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TcType
typeOfFirstBranchAfterThenBlock typeOfFirstBranch thenType = do
  resolvedTypeOfFirstBranch <- resolveTcTypeThroughFixedVariables typeOfFirstBranch
  pure $ case resolvedTypeOfFirstBranch of
    TcNeverType => thenType
    TcVariable GeneralTypeDomain _ => thenType
    _ => typeOfFirstBranch

||| What is expected of the `break` values of a `loop` of which `expected` is expected, when no type
||| is suggested to it or the suggested one is expected only in part: what is expected of the
||| branches of an `if`, but, as in Rust, the elements of an expected slice do not reach them.
export
typeExpectationOfBreakValues : (expected : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
typeExpectationOfBreakValues expected =
  case expected of
    SliceElementsExpected _ => pure NoTypeExpected
    _ => typeExpectationOfBranches expected

||| The type that is suggested to a `loop` of which `expected` is expected, if any: the first
||| `break` value must fit it, as LoopContext says. A known type is suggested, and, as in Rust,
||| so is a reference type with an open part. Any other type with an open part is not: that part,
||| or the type itself where it is open as a whole, may be a function, and functions are joined.
||| Nor is one that is expected only in part.
export
suggestedTypeOfLoop : (expected : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) (Maybe TcType)
suggestedTypeOfLoop expected =
  case expected of
    TypeExpected expectedType => do
      resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
      pure $ case resolvedExpectedType of
        TcReferenceType _ _ => Just resolvedExpectedType
        _ => if resolvedTypeHoldsOpenGeneralVariable resolvedExpectedType then Nothing else Just resolvedExpectedType
    NoTypeExpected => pure Nothing
    ConditionExpected => pure Nothing
    TupleExpected _ => pure Nothing
    ArrayExpected _ => pure Nothing
    SliceElementsExpected _ => pure Nothing

||| Whether a `break` value must fit `expectedType`, the type that its `loop` expects of it as
||| it was when the `loop` began, so that the value cannot change the type of the `loop`. As in
||| Rust, a value with another type changes it only when both types are references. A type with a
||| part that was open was not expected of the `loop`: it is that of a value before it, with
||| which any type may still be joined.
export
breakValueMustFitExpectedType : (expectedType : TcType) -> Bool
breakValueMustFitExpectedType expectedType =
  case expectedType of
    TcReferenceType _ _ => False
    _ => not (resolvedTypeHoldsOpenGeneralVariable expectedType)

||| Whether a type is expected that is still open as a whole, so that other code decides it.
export
expectedTypeIsOpenAsAWhole : (expected : TypeExpectation) -> StateT TypeCheckerState (Either CheckFailure) Bool
expectedTypeIsOpenAsAWhole expected =
  case expected of
    TypeExpected expectedType => do
      resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
      pure $ case resolvedExpectedType of
        TcVariable GeneralTypeDomain _ => True
        _ => False
    NoTypeExpected => pure False
    ConditionExpected => pure False
    TupleExpected _ => pure False
    ArrayExpected _ => pure False
    SliceElementsExpected _ => pure False

||| What is expected of the final expression of a block of which `expectedOfBlock` is expected,
||| once the statements of the block are checked. A statement may decide a type that was open as
||| a whole before the block, as a `break` of the loop around it does. That type is then expected
||| of the final expression too, unless it holds a function or a gate, since a join finds the
||| least effect that allows all the functions: with `k: classical fn()`, `h: fn()` and an `e`
||| whose type is open, `loop { if c { break e; } break { e = k; h }; };` is accepted.
export
typeExpectationOfBlockTail : (expectedOfBlock : TypeExpectation) -> (expectedTypeWasOpenBeforeBlock : Bool) -> StateT TypeCheckerState (Either CheckFailure) TypeExpectation
typeExpectationOfBlockTail expectedOfBlock expectedTypeWasOpenBeforeBlock =
  case expectedOfBlock of
    TypeExpected expectedType => do
      resolvedExpectedType <- resolveTcTypeThroughFixedVariables expectedType
      pure (if expectedTypeWasOpenBeforeBlock && resolvedTypeHoldsFunctionValue resolvedExpectedType then NoTypeExpected else expectedOfBlock)
    NoTypeExpected => pure NoTypeExpected
    ConditionExpected => pure ConditionExpected
    TupleExpected _ => pure expectedOfBlock
    ArrayExpected _ => pure expectedOfBlock
    SliceElementsExpected _ => pure expectedOfBlock

--------------------------------------------------------------------------------
-- Pass B: where the value of a block or a branch comes from
--------------------------------------------------------------------------------

||| Where a block's value comes from, for a diagnostic about that value: its tail expression, or the whole block when it has no tail.
export
blockTailSpanOrBlockSpan : Block ResolvedAstPhase -> SourceSpan
blockTailSpanOrBlockSpan (MkAstNode blockInfo _ (MkBlockNode _ _ finalExpression)) =
  case finalExpression of
    Just (MkAstNode tailInfo _ _) => tailInfo.span
    Nothing => blockInfo.span

||| The node of a block's value, where a coercion of that value is recorded: its tail expression, or the whole block when it has no tail.
export
blockTailNodeIdOrBlockNodeId : Block ResolvedAstPhase -> NodeId
blockTailNodeIdOrBlockNodeId (MkAstNode blockInfo _ (MkBlockNode _ _ finalExpression)) =
  case finalExpression of
    Just (MkAstNode tailInfo _ _) => tailInfo.nodeId
    Nothing => blockInfo.nodeId

||| The repetition `[value; count]` that is the value of an expression: the expression itself,
||| or the final expression of a block, also of a block inside another one. Any other
||| expression has none, such as an `if` with a repetition in each branch.
export
repetitionThatIsTheValueOf : ResolvedExpr -> Maybe ResolvedExpr
repetitionThatIsTheValueOf repetition@(MkAstNode _ _ (ExprRepeatedArray _ _)) = Just repetition
repetitionThatIsTheValueOf (MkAstNode _ _ (ExprBlock (MkAstNode _ _ (MkBlockNode _ _ (Just finalExpression))))) = repetitionThatIsTheValueOf finalExpression
repetitionThatIsTheValueOf _ = Nothing

||| Where an else branch's value comes from: the else block's tail or block, or the chained `if`.
export
elseBranchValueSpan : ClassicalElseNode ResolvedAstPhase -> SourceSpan
elseBranchValueSpan elseBranch =
  case elseBranch of
    ElseBlock elseBlock => blockTailSpanOrBlockSpan elseBlock
    ElseChainedIf chainedIf => chainedIf.astInfo.span

--------------------------------------------------------------------------------
-- Pass B: for loops
--------------------------------------------------------------------------------

reportNotIterable : (iterableSpan : SourceSpan) -> (iterableType : TcType) -> StateT TypeCheckerState (Either CheckFailure) a
reportNotIterable iterableSpan iterableType = do
  shownIterableType <- typeToShowInError iterableType
  liftTypeError (NotIterable shownIterableType iterableSpan)

||| As in Rust, only a range of integers can be iterated: a range of floats, angles, `bool`
||| or `bit` is NotIterable, and so is one whose endpoints all have type `!`. An {integer}
||| element may still become `bit`, and code after the start of the loop may still decide an
||| element's open type, so both are confirmed once the type is final.
typeForIterationOverRange : (iterableSpan : SourceSpan) -> (rangeType : TcType) -> (elementType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeForIterationOverRange iterableSpan rangeType elementType = do
  resolvedElementType <- resolveTcTypeThroughFixedVariables elementType
  case resolvedElementType of
    TcPrimitiveType elementPrimitive =>
      if isJust (integerBitWidth elementPrimitive)
        then pure (GivesType elementType)
        else reportNotIterable iterableSpan rangeType
    TcVariable GeneralTypeDomain _ => pure (GivesTypeToConfirm elementType)
    TcVariable IntegerLiteralDomain _ => pure (GivesTypeToConfirm elementType)
    TcVariable FloatLiteralDomain _ => reportNotIterable iterableSpan rangeType
    _ => reportNotIterable iterableSpan rangeType

||| The type that a `for` pattern takes from the value it iterates. A range with a start gives its
||| integer elements, and so does a range that `rev` reversed. An owned array gives its
||| elements, which the loop takes over. A reference to an array or a slice gives references
||| of the same kind to its elements: `&T`, or `&mut T` through a mutable reference, which is
||| always classical; qbit elements give Leaf's exclusive `&qbit`. A range without a start is
||| MissingRangeEndpoint "for", and any other type is NotIterable at the iterable expression.
||| As in Rust, `!` is one of those: `for i in return 1 { }` is rejected and
||| `for i in { return 1; 0..3 } { }` is not. The loop waits while the iterated type, or the
||| type that a reference refers to, is open: after `let v = [];`, `for j in v[i] { }` waits
||| for the type of `v`.
export
typeForIteration : (iterableSpan : SourceSpan) -> (iterableType : TcType) -> StateT TypeCheckerState (Either CheckFailure) TypingRuleAnswer
typeForIteration iterableSpan iterableType = do
  resolvedIterableType <- resolveTcTypeThroughFixedVariables iterableType
  case resolvedIterableType of
    TcRangeType (BoundedRange _) elementType => typeForIterationOverRange iterableSpan resolvedIterableType elementType
    TcRangeType (ReversedRange _) elementType => typeForIterationOverRange iterableSpan resolvedIterableType elementType
    TcRangeType FromRange elementType => typeForIterationOverRange iterableSpan resolvedIterableType elementType
    TcRangeType (ToRange _) _ => liftTypeError (MissingRangeEndpoint "for" iterableSpan)
    TcRangeType FullRange _ => liftTypeError (MissingRangeEndpoint "for" iterableSpan)
    TcArrayType elementType _ => pure (GivesType elementType)
    TcReferenceType borrowKind referencedType =>
      case referencedType of
        TcArrayType elementType _ => pure (GivesType (TcReferenceType borrowKind (removeQuantumUsageFromResolvedType elementType)))
        TcSliceType elementType => pure (GivesType (TcReferenceType borrowKind (removeQuantumUsageFromResolvedType elementType)))
        TcVariable GeneralTypeDomain _ => pure WaitsForAType
        _ => reportNotIterable iterableSpan resolvedIterableType
    TcVariable GeneralTypeDomain _ => pure WaitsForAType
    _ => reportNotIterable iterableSpan resolvedIterableType

--------------------------------------------------------------------------------
-- Pass B: returns
--------------------------------------------------------------------------------

||| Whether a return value is the `()` of the `return ();` that desugaring appends to a
||| function body that ends neither in an expression nor in a written `return`. Written code
||| never carries these provenances, and neither does the `()` that desugaring gives a
||| written `return;`.
export
isUnitValueOfDesugaredReturn : ResolvedExpr -> Bool
isUnitValueOfDesugaredReturn returnValue =
  case returnValue of
    MkAstNode _ (MkProvenanceMetadata DesugaredReturnStatement) (ExprLiteral (MkAstNode _ (MkProvenanceMetadata DesugaredUnitValue) LiteralUnit)) => True
    _ => False
