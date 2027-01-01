module Compiler.Frontend.TypeChecker.State

import Compiler.Helper
import Control.Monad.State
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.SortedSet

import Compiler.Frontend.Resolver.Data
import Compiler.Frontend.TypeChecker.ConstEval.Values
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.QuantumAnnotations
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token

%default total

--------------------------------------------------------------------------------
-- Type checker state
--------------------------------------------------------------------------------
-- Threaded through the checker in a State monad and dropped when checking
-- ends: later passes read only the TypeTables it builds.
--------------------------------------------------------------------------------

||| A value that is joined with others: a branch of an `if`, an element of an array or the
||| value of a `break`. `referenceTypesToReachValue` are the references that its place is
||| reached through, as referenceTypesToReachPlace gives them, not those in its own type. A
||| branch of an `if` has none: its block moves the value out, and a move out of a place
||| behind a reference is pass C's check. A value is moved unless `isReborrowed` is set:
||| joinValues and joinFirstBreakValueToSuggestedType set it when they coerce a reference or
||| give it the type of the values before it, and add the references that the coercion passed
||| to those that reach the value.
public export
record JoinedValue where
  constructor MkJoinedValue
  nodeId                     : NodeId
  span                       : SourceSpan
  referenceTypesToReachValue : List TcType
  isReborrowed               : Bool

||| The values that the branches of an `if`, the elements of an array or the breaks of a
||| `loop` may produce, joined so far. The common type may still change when another value is
||| joined, and each earlier value is then coerced to the new type at its own node. A value of
||| type `!` never exists, so it is left out. One whose type is open when it is typed and then
||| becomes `!` is left out when the next value is joined.
||| `typeOfFirstValue` is the first value's own type, or `!` while every value had type `!`
||| when it was typed; the parts of a later value must fit it (see inferLaterJoinedValue). For
||| a `loop` with a suggested type, or whose body decides its open type before a value of
||| another type than `!` is joined, it is that type instead. `values` holds the latest value
||| first.
public export
record ValuesJoinedSoFar where
  constructor MkValuesJoinedSoFar
  commonType       : TcType
  typeOfFirstValue : TcType
  values           : List JoinedValue

||| A loop around the code that is checked: a UnitLoop for a `while` or a `for`, and a ValueLoop
||| for a `loop`.
|||
||| `breakValues` holds the `break` values joined so far. Before the first `break` it holds no
||| value, but already a type for them, of one of two kinds:
|||   - A suggested type, which is also given as the type of the first value. A `loop` has one when
|||     a known type, or a reference type with an open part, is expected of it, or when it is
|||     joined with values before it, whose first one has that type, unless that is `!`. The first
|||     `break` value must fit the suggested type, and a later one may still change it.
|||   - An open type, with `!` as the type of the first value. It is the type expected of the
|||     `loop` where that is still open, as a whole or in a part, and a new one otherwise. The
|||     first `break` value decides it, for the code after the `break` and for the rest of a
|||     `break` value around it, unless the value has type `!`. What a function or a gate in the
|||     value would decide stays open (see joinFirstBreakValueToOpenType and
|||     joinBreakValueToTypeWithOpenPart).
|||
||| `expectedOfBreakValues` is what inferBreakType expects of each `break` value. It holds the
||| suggested type as it was when the `loop` began, so a part that was open then is still seen to
||| be one. It is `NoTypeExpected` when nothing is expected of the `loop`, and when the type that is
||| expected, or that of the values before it, says nothing about the parts of a value, as when it
||| is still open as a whole (see inferLaterJoinedValue). It is a type only in part when that type
||| has parts that are not expected of a value, such as a function, or an open part, which the first
||| value decides (see typeExpectationWithOpenParts). It is `ConditionExpected` for a `loop` in a
||| condition.
|||
||| `aBreakLetsItFinish` is True once the `loop` has had a break that lets it finish: as in
||| Rust, any break whose own value finishes, even one after a `return`. A `while` or a `for`
||| may finish without a break, so its entry does not say.
public export
data LoopContext : Type where
  UnitLoop  : LoopContext      -- while / for: break takes no value
  ValueLoop : (breakValues : ValuesJoinedSoFar) ->
              (expectedOfBreakValues : TypeExpectation) ->
              (aBreakHasBeenSeen : Bool) ->
              (aBreakLetsItFinish : Bool) ->
              LoopContext      -- `loop`: its break values joined so far and what it expects of each

||| The range check of an integer or float literal, left to writeback, which knows the
||| literal's final type. As in Rust, whose lint `overflowing_literals` runs after type
||| checking, writeback runs these checks after every type rule, so a type mismatch is
||| reported first.
public export
data LiteralRangeCheck
  = IntegerLiteralRangeCheck SourceSpan Integer TcType  -- literal span, literal value, literal type; `-128` is one literal, with the span of the negation
  | FloatLiteralRangeCheck SourceSpan String TcType     -- literal span, literal as written, literal type

||| A typing rule of pass B with the operation it is applied to, whose operand types may still
||| be open. answerOfTypingRule applies it. applyTypingRule also records what is left to do, so
||| no rule records itself.
public export
data TypingRule
  = NegationRule SourceSpan TcType                                         -- negation span, operand type
  | LogicalNotRule SourceSpan TcType                                       -- span of the logical not, operand type
  | BinaryOperationRule SourceSpan String BinaryOperator TcType TcType     -- operation span, operator as written (`+`), operator, left and right operand types
  | CompoundAssignmentRule SourceSpan String BinaryOperator TcType TcType  -- assignment span, operator as written (`+=`), operator, type of the assigned place, value type
  | IndexingRule SourceSpan TcType ResolvedExpr TcType                     -- indexing span, type of the indexed value, index, index type
  | DereferenceRule SourceSpan TcType                                      -- dereference span, operand type
  | BorrowRule SourceSpan BorrowKind TcType                                -- borrow span, borrow kind, type of the borrowed place or value
  | ConditionRule String SourceSpan NodeId TcType                          -- construct name (if, while), condition span, condition node, condition type
  | ForIterationRule SourceSpan TcType                                     -- iterable span, iterable type
  | ValueHeldByValueRule SourceSpan TcType                                 -- value span, the value's type
  | GateAngleRule SourceSpan TcType                                        -- span of an angle argument of a gate, argument type
  | MathArgumentRule SourceSpan String (List TypPrimName) TcType           -- span of an argument of a math function, the function's name, types of its overloads, argument type
  | TurnsArgumentRule SourceSpan (List TypPrimName) TcType                 -- span of an argument of `turns`, integer types it may have, argument type

||| What a typing rule answers. A rule that rejects its operation reports an error instead. The
||| type is that of the operation's result: the type of the elements that a `for` loop takes,
||| `bool` for a condition, a value's own type for the rule of values held by value, and the
||| type of the parameter for an angle argument of a gate and for an argument of a math
||| function or of `turns`.
public export
data TypingRuleAnswer
  = WaitsForAType              -- the type of an operand is still open, and the result's type depends on it
  | GivesType TcType           -- the rule accepts the operation, whatever other code decides
  | GivesTypeToConfirm TcType  -- the result's type is known, but the rule must accept the operation again once every type is final

||| A check left to writeback, which knows every final type.
public export
data DeferredTypeRuleCheck
  = DeferredTypingRule TypingRule                       -- a rule that answered GivesTypeToConfirm
  | DeferredCastCheck SourceSpan TcType LeafType        -- cast span, source type, target type
  | DeferredRepeatedElementCheck SourceSpan Nat TcType  -- element span, repeat count, element type
  | DeferredLinearQualifierCheck SourceSpan NodeId      -- span of the `linear` in a `let linear`, node of the `let`'s pattern

||| The check of a write to, or a mutable borrow of, a place that is reached through
||| references, left to writeback, which knows every referent's final type. As in Rust, whose
||| borrow checker runs after type checking, writeback runs these checks after every type rule,
||| so an invalid cast in the value that `r.0 = b as f64;` writes is reported before the write.
public export
data AccessThroughReferencesCheck
  = WriteThroughReferencesCheck SourceSpan (List TcType)          -- assignment target span, the reference types the write goes through
  | MutableBorrowThroughReferencesCheck SourceSpan (List TcType)  -- borrow span, the reference types the mutably borrowed place is reached through

||| An operation whose rule answered WaitsForAType: the type of an operand, an index, an
||| iterable, a gate's angle or an argument of `turns`, or the type that an operand or an
||| iterable refers to when it is a reference, is a general variable that is still open. A
||| comparison also waits while any part of an operand type is one. A `-` or a `!` waits only
||| while its operand is a reference to one, or a shared reference to an unsuffixed literal
||| whose type is open: an operand whose own type is open is CannotInferType at once. As in
||| Rust, later code may still decide the type: after `let v = [];`, the sum in `let b = v[i] +
||| 1;` waits until `let d: [i32; 0] = v;` makes its left operand an `i32`. Until then the
||| operation has the result type given here, as resultTypeOfWaitingOperation says.
||| completePendingOperations applies the rule again once the types it waits for may be known.
public export
record PendingOperation where
  constructor MkPendingOperation
  typingRule : TypingRule
  resultType : TcType

public export
record InferenceState where                                          -- per function, const initializer or isolated const context, emptied by writeback
  constructor MkInferenceState
  -- Position in the control flow of the code that pass B is checking.
  enclosingFunctionReturnType : Maybe LeafType                       -- declared return type of the function whose body is being checked; Nothing for a const
                                                                     -- initializer and in an isolated const context
  enclosingLoops              : List LoopContext                     -- stack of loops surrounding the code that pass B is checking right now, innermost first
  currentPathDiverges         : Bool                                 -- whether the path to the code that pass B is checking right now has diverged since the start
                                                                     -- of the innermost block or `break` value around it
  -- Inference variables, and the `let` types that locate an error about an open one.
  nextInferenceVariableId     : Nat                                  -- identifier of the next fresh inference variable
  inferenceVariables          : SortedMap Nat InferenceVariableState -- inference variables by their Nat identifier: placeholders for something the type checker doesn't know yet.
  letBindingTypes             : List (SourceSpan, TcType)            -- the span of each `let`'s pattern and the type it binds, the latest first: an error
                                                                     -- about an open general variable is reported at a `let` whose type holds it
  -- Recorded for writeback, or for completing an operation once its types are known.
  expressionTypes             : SortedMap NodeId TcType              -- type of every expression and assignment target in the body being checked
  placesTypedWhileOpen        : SortedSet NodeId                     -- the expressions that are places and whose whole type was still an open general variable once
                                                                     -- they were typed: as a qbit argument of a builtin or a gate, or as a control, such a place is
                                                                     -- moved, not reborrowed, even when the type later turns out to be a reference
  patternTypes                : SortedMap NodeId TcType              -- type of each pattern node in the body being checked
  binderTypes                 : SortedMap SymbolId TcType            -- type of each local bound so far in the body or const initializer being checked
  deferredTypeRuleChecks      : List DeferredTypeRuleCheck           -- the checks left to writeback, the latest first: the typing rules whose operand types were
                                                                     -- still open, and the checks of every cast, repeat expression and `let linear`
  accessThroughReferencesChecks : List AccessThroughReferencesCheck  -- the writes and mutable borrows through references, checked at writeback, the latest first
  literalRangeChecks          : List LiteralRangeCheck               -- the literals whose range is checked at writeback, the latest first
  pendingOperations           : List PendingOperation                -- the operations that wait for an operand type, the latest first

public export
emptyInferenceState : InferenceState
emptyInferenceState =
  MkInferenceState
    {enclosingFunctionReturnType = Nothing}
    {enclosingLoops = []}
    {currentPathDiverges = False}
    {nextInferenceVariableId = 0}
    {inferenceVariables = empty}
    {letBindingTypes = []}
    {expressionTypes = empty}
    {placesTypedWhileOpen = empty}
    {patternTypes = empty}
    {binderTypes = empty}
    {deferredTypeRuleChecks = []}
    {accessThroughReferencesChecks = []}
    {literalRangeChecks = []}
    {pendingOperations = []}

public export
record TypeCheckerState where
  constructor MkTypeCheckerState
  typeTables         : TypeTables
  inferenceState     : InferenceState                    -- pass B's (BodyCheck) scratch space for the one body it is checking right now
  topLevelItems      : SortedMap SymbolId ResolvedItem   -- maps each top-level item's symbol (const and fn for now) to that item's resolved AST node
  checkedBodies      : SortedSet SymbolId                -- set of functions whose bodies pass B (BodyCheck) has already finished, a `const fn` only once found const-eligible
  constExprs         : SortedMap NodeId Nat              -- memo table for evaluated array lengths, repeat counts and counts of `qalloc(n)`
  evaluatedConstants : SortedMap SymbolId MachineValue   -- each constant in typeTables.constValues, converted once into the form constant evaluation computes with
  turnsDenominators  : List ResolvedExpr                 -- the denominator of every `turns` call checked so far, the latest first: one with a constant value must be in
                                                         -- range, which is checked once every body is, since evaluating it may need any constant and any `const fn`

public export
data CheckFailure
  = Blocked SymbolId        -- needs this symbol's signature, value or checked body first
  | Failed TypeError

export
liftTypeError : TypeError -> StateT TypeCheckerState (Either CheckFailure) a
liftTypeError typeError = lift (Left (Failed typeError))

export
blocked : SymbolId -> StateT TypeCheckerState (Either CheckFailure) a
blocked awaitedSymbol = do
  checkerState <- get
  case lookup awaitedSymbol checkerState.topLevelItems of
    Just _  => lift (Left (Blocked awaitedSymbol))
    Nothing => unreachable __FILE__ {function = "blocked"} {reason = "symbol cannot be found in the checker state top-level items"}

--------------------------------------------------------------------------------
-- Recording results
--------------------------------------------------------------------------------

updatedTypedSymbolInfo : TypedSymbolInfo -> InferredType -> TypedSymbolInfo
updatedTypedSymbolInfo symbolInfo inferredType = { symbolType := inferredType } symbolInfo

export
recordSymbolType : SymbolId -> LeafType -> StateT TypeCheckerState (Either CheckFailure) ()
recordSymbolType symbolId leafType = do
  checkerState <- get
  case lookup symbolId checkerState.typeTables.symbols of
    Nothing => unreachable __FILE__ {function = "recordSymbolType"} {reason = "symbol cannot be found in the symbol table"}
    Just symbolInfo => do
      let updatedSymbolInfo = updatedTypedSymbolInfo symbolInfo (ResolvedType leafType)
      modify $ \currentState => { typeTables.symbols := insert symbolId updatedSymbolInfo currentState.typeTables.symbols } currentState

typedLocalVarQualifiers : TypedLocalVarQualifiers -> LeafType -> TypedLocalVarQualifiers
typedLocalVarQualifiers localVarQualifiers leafType =
  if hasOwnedQbit leafType
    then { quantumStorage := AssignedQbitStorage (MkQuantumStorageProperties NoAutomaticCleanup) } localVarQualifiers
    else { quantumStorage := NotQbitLocal } localVarQualifiers

export
recordLocalStorage : SymbolId -> LeafType -> StateT TypeCheckerState (Either CheckFailure) ()
recordLocalStorage symbolId leafType = do
  checkerState <- get
  case lookup symbolId checkerState.typeTables.localVarsMeta of
    Nothing => unreachable __FILE__ {function = "recordLocalStorage"} {reason = "symbol cannot be found in the local variable metadata"}
    Just localVariableQualifiers => do
      let classifiedQualifiers = typedLocalVarQualifiers localVariableQualifiers leafType
      modify $ \currentState => { typeTables.localVarsMeta := insert symbolId classifiedQualifiers currentState.typeTables.localVarsMeta } currentState

||| Records a constant's published value, with its type and in the form that constant
||| evaluation reads when another constant or a length uses this one.
export
recordConstValue : SymbolId -> (constantType : LeafType) -> ConstValue -> StateT TypeCheckerState (Either CheckFailure) ()
recordConstValue symbolId constantType constValue =
  modify $ \currentState =>
    { typeTables.constValues := insert symbolId constValue currentState.typeTables.constValues
    , evaluatedConstants := insert symbolId (machineValueOfConstant constantType constValue) currentState.evaluatedConstants
    } currentState

export
recordExpressionType : NodeId -> TcType -> StateT TypeCheckerState (Either CheckFailure) ()
recordExpressionType nodeId expressionType =
  modify $ \currentState => { inferenceState.expressionTypes := insert nodeId expressionType currentState.inferenceState.expressionTypes } currentState

export
recordPatternType : NodeId -> TcType -> StateT TypeCheckerState (Either CheckFailure) ()
recordPatternType nodeId patternType =
  modify $ \currentState => { inferenceState.patternTypes := insert nodeId patternType currentState.inferenceState.patternTypes } currentState

export
recordBinderType : SymbolId -> TcType -> StateT TypeCheckerState (Either CheckFailure) ()
recordBinderType symbolId binderType =
  modify $ \currentState => { inferenceState.binderTypes := insert symbolId binderType currentState.inferenceState.binderTypes } currentState

export
recordLiteralRangeCheck : LiteralRangeCheck -> StateT TypeCheckerState (Either CheckFailure) ()
recordLiteralRangeCheck literalRangeCheck =
  modify $ \currentState => { inferenceState.literalRangeChecks := literalRangeCheck :: currentState.inferenceState.literalRangeChecks } currentState

export
recordDeferredTypeRuleCheck : DeferredTypeRuleCheck -> StateT TypeCheckerState (Either CheckFailure) ()
recordDeferredTypeRuleCheck deferredTypeRuleCheck =
  modify $ \currentState => { inferenceState.deferredTypeRuleChecks := deferredTypeRuleCheck :: currentState.inferenceState.deferredTypeRuleChecks } currentState

export
recordAccessThroughReferencesCheck : AccessThroughReferencesCheck -> StateT TypeCheckerState (Either CheckFailure) ()
recordAccessThroughReferencesCheck accessThroughReferencesCheck =
  modify $ \currentState => { inferenceState.accessThroughReferencesChecks := accessThroughReferencesCheck :: currentState.inferenceState.accessThroughReferencesChecks } currentState

export
recordPendingOperation : PendingOperation -> StateT TypeCheckerState (Either CheckFailure) ()
recordPendingOperation pendingOperation =
  modify $ \currentState => { inferenceState.pendingOperations := pendingOperation :: currentState.inferenceState.pendingOperations } currentState

export
setCurrentPathDiverges : (pathDiverges : Bool) -> StateT TypeCheckerState (Either CheckFailure) ()
setCurrentPathDiverges pathDiverges =
  modify $ \currentState => { inferenceState.currentPathDiverges := pathDiverges } currentState

export
pushEnclosingLoop : LoopContext -> StateT TypeCheckerState (Either CheckFailure) ()
pushEnclosingLoop loopContext =
  modify $ \currentState => { inferenceState.enclosingLoops := loopContext :: currentState.inferenceState.enclosingLoops } currentState

export
popEnclosingLoop : StateT TypeCheckerState (Either CheckFailure) ()
popEnclosingLoop =
  modify $ \currentState => { inferenceState.enclosingLoops := drop 1 currentState.inferenceState.enclosingLoops } currentState

export
recordLetBindingType : (patternSpan : SourceSpan) -> (bindingType : TcType) -> StateT TypeCheckerState (Either CheckFailure) ()
recordLetBindingType patternSpan bindingType =
  modify $ \currentState => { inferenceState.letBindingTypes := (patternSpan, bindingType) :: currentState.inferenceState.letBindingTypes } currentState

||| Appends the coercion to the node's list, which holds them in the order they apply:
||| a later coercion applies to the result of the earlier ones.
export
recordCoercion : NodeId -> Coercion -> StateT TypeCheckerState (Either CheckFailure) ()
recordCoercion coercedNodeId coercion =
  modify $ \currentState =>
    let earlierCoercions = fromMaybe [] (lookup coercedNodeId currentState.typeTables.coercions)
    in { typeTables.coercions := insert coercedNodeId (earlierCoercions ++ [coercion]) currentState.typeTables.coercions } currentState

||| Records that the reference at a node is reborrowed. The reborrow comes before the
||| coercions already recorded there, which apply to the new reference.
export
recordReborrow : NodeId -> StateT TypeCheckerState (Either CheckFailure) ()
recordReborrow reborrowedNodeId =
  modify $ \currentState =>
    let recordedCoercions = fromMaybe [] (lookup reborrowedNodeId currentState.typeTables.coercions)
    in { typeTables.coercions := insert reborrowedNodeId (Reborrow :: recordedCoercions) currentState.typeTables.coercions } currentState

||| Records the denominator of a `turns` call for checkConstantTurnsDenominators.
export
recordTurnsDenominator : (denominator : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) ()
recordTurnsDenominator denominator =
  modify $ \currentState => { turnsDenominators := denominator :: currentState.turnsDenominators } currentState

export
recordCallResolution : NodeId -> CallResolution -> StateT TypeCheckerState (Either CheckFailure) ()
recordCallResolution callNodeId callResolution =
  modify $ \currentState => { typeTables.calls := insert callNodeId callResolution currentState.typeTables.calls } currentState
