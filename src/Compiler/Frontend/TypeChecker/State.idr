module Compiler.Frontend.TypeChecker.State

import Compiler.Helper
import Control.Monad.State
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.SortedSet

import Compiler.Frontend.Resolver.Data
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Phases.ConstEval.Values
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.QuantumAnnotations
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.Operator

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
||| joinValues sets it when it coerces the value or gives it the type of the values before
||| it, and adds the references that the coercion passed to those that reach the value.
public export
record JoinedValue where
  constructor MkJoinedValue
  nodeId                     : NodeId
  span                       : SourceSpan
  referenceTypesToReachValue : List TcType
  isReborrowed               : Bool

||| The values that the branches of an `if`, the elements of an array or the breaks of a
||| `loop` with a suggested type may produce, joined so far. The common type may still
||| change when another value is joined, and each earlier value is then coerced to the new
||| type at its own node. A value of type `!` never exists, so it is left out.
||| `typeOfFirstValue` is the first value's own type, or `!` while there is no value; the
||| parts of a later value must fit it (see inferLaterJoinedValue). For a `loop` with a
||| suggested type, it is that type instead. `values` holds the latest value first.
public export
record ValuesJoinedSoFar where
  constructor MkValuesJoinedSoFar
  commonType       : TcType
  typeOfFirstValue : TcType
  values           : List JoinedValue

public export
data LoopContext
  = ValueLoop (Maybe TcType)                            -- `loop`: the type its break values join to so far, Nothing until a break has been seen
  | ValueLoopWithExpectedType TcType Bool               -- `loop` checked against a type, as each of its break values is: True once a break has been seen
  | ValueLoopWithSuggestedType ValuesJoinedSoFar Bool   -- `loop` joined with values before it, whose type its first break value must fit and a later one may change:
                                                        -- its break values joined so far, True once a break has been seen
  | UnitLoop                                            -- while / for: break takes no value

public export
data DeferredTypeRuleCheck
  = DeferredUnaryOperatorCheck SourceSpan UnaryOperator TcType                  -- operation span, operator, operand type
  | DeferredBinaryOperatorCheck SourceSpan String BinaryOperator TcType TcType  -- operation span, operator as written (`+` or `+=`), operator, left and right operand types
  | DeferredCastCheck SourceSpan TcType LeafType                                -- cast span, source type, target type
  | DeferredFloatLiteralRangeCheck SourceSpan String TcType                     -- literal span, literal as written, literal type
  | DeferredConditionCheck String SourceSpan NodeId TcType                      -- construct name (if, while), condition span, condition node, condition type
  | DeferredRepeatedElementCheck SourceSpan Nat TcType                          -- element span, repeat count, element type
  | DeferredForRangeCheck SourceSpan TcType TcType                              -- iterable span, range type, range element type
  | DeferredUnsizedValueCheck SourceSpan TcType                                 -- value span, type of a value that holds a slice whose element type is still open
  | DeferredWriteThroughReferencesCheck SourceSpan (List TcType)                -- assignment target span, the reference types the write goes through
  | DeferredMutableBorrowThroughReferencesCheck SourceSpan (List TcType)        -- borrow span, the reference types the mutably borrowed place is reached through

public export
record InferenceState where                                          -- per function or const initializer, emptied by writeback
  constructor MkInferenceState
  enclosingFunctionReturnType : Maybe LeafType                       -- declared return type of the function whose body is being checked; Nothing for a const
                                                                     -- initializer and in an isolated const context
  nextInferenceVariableId     : Nat                                  -- identifier of the next fresh inference variable
  currentPathDiverges         : Bool                                 -- whether the path reaching the code that pass B is checking right now has already diverged
  enclosingBlockStartedOnDivergedPath : Bool                         -- a block between the innermost loop and the code being checked started on a diverged path,
                                                                     -- so a break there is unreachable, although the block cleared currentPathDiverges
  innermostLoopHasReachableBreak : Bool                              -- whether the innermost `loop` around the code being checked has had a reachable break so far,
                                                                     -- which lets it finish; a `while` or `for` leaves it as it is
  inferenceVariables          : SortedMap Nat InferenceVariableState -- inference variables by their Nat identifier: placeholders for something the type checker doesn't know yet.
  expressionTypes             : SortedMap NodeId TcType              -- type of every expression in the body being checked
  patternTypes                : SortedMap NodeId TcType              -- type of each pattern node in the body being checked
  binderTypes                 : SortedMap SymbolId TcType            -- locals of the function being checked
  scratchBinders              : List SymbolId                        -- list of the local bindings in the current body that were declared with let scratch
  uncomputeModeBinders        : List SymbolId                        -- list of the variables in the current function that were declared with :=
  integerLiterals             : List (SourceSpan, NodeId, Integer)   -- list of the integer literals in the current body whose range can't be checked yet
  deferredTypeRuleChecks      : List DeferredTypeRuleCheck           -- info for type rules (operators, casts, conditions, repeat expressions, unsized values,
                                                                     -- writes and mutable borrows through references) whose operand types were not yet
                                                                     -- resolved to be checked at writeback, and the range check of every float literal
  enclosingLoops              : List LoopContext                     -- stack of loops surrounding the code that pass B is checking right now, innermost first
  linearQualifiers            : List (SourceSpan, NodeId)            -- each remaining `let linear` qualifier's span and its pattern's NodeId, checked at writeback
  anyTypeDomainVariableSpans  : SortedMap Nat SourceSpan             -- where writeback reports CannotInferType for each AnyTypeDomain type variable still open
  variablesWithLetReportSpan  : SortedSet Nat                        -- AnyTypeDomain variables whose report span a let already moved to its pattern

 
public export
emptyInferenceState : InferenceState
emptyInferenceState = MkInferenceState Nothing 0 False False False empty empty empty empty [] [] [] [] [] [] empty Data.SortedSet.empty

public export
record TypeCheckerState where
  constructor MkTypeCheckerState
  typeTables         : TypeTables
  inferenceState     : InferenceState                    -- pass B's (BodyCheck) scratch space for the one body it is checking right now
  topLevelItems      : SortedMap SymbolId ResolvedItem   -- maps each top-level item's symbol (const and fn for now) to that item's resolved AST node
  checkedBodies      : SortedSet SymbolId                -- set of functions whose bodies pass B (BodyCheck) has already finished, a `const fn` only once found const-eligible
  constExprs         : SortedMap NodeId Nat              -- memo table for evaluated length expressions
  evaluatedConstants : SortedMap SymbolId MachineValue   -- each constant in typeTables.constValues, converted once into the form constant evaluation computes with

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
recordIntegerLiteral : SourceSpan -> NodeId -> (literalValue : Integer) -> StateT TypeCheckerState (Either CheckFailure) ()
recordIntegerLiteral literalSpan literalNodeId literalValue =
  modify $ \currentState => { inferenceState.integerLiterals := (literalSpan, literalNodeId, literalValue) :: currentState.inferenceState.integerLiterals } currentState

export
recordDeferredTypeRuleCheck : DeferredTypeRuleCheck -> StateT TypeCheckerState (Either CheckFailure) ()
recordDeferredTypeRuleCheck deferredTypeRuleCheck =
  modify $ \currentState => { inferenceState.deferredTypeRuleChecks := deferredTypeRuleCheck :: currentState.inferenceState.deferredTypeRuleChecks } currentState

export
setCurrentPathDiverges : (pathDiverges : Bool) -> StateT TypeCheckerState (Either CheckFailure) ()
setCurrentPathDiverges pathDiverges =
  modify $ \currentState => { inferenceState.currentPathDiverges := pathDiverges } currentState

export
setEnclosingBlockStartedOnDivergedPath : (blockStartedOnDivergedPath : Bool) -> StateT TypeCheckerState (Either CheckFailure) ()
setEnclosingBlockStartedOnDivergedPath blockStartedOnDivergedPath =
  modify $ \currentState => { inferenceState.enclosingBlockStartedOnDivergedPath := blockStartedOnDivergedPath } currentState

export
setInnermostLoopHasReachableBreak : (loopHasReachableBreak : Bool) -> StateT TypeCheckerState (Either CheckFailure) ()
setInnermostLoopHasReachableBreak loopHasReachableBreak =
  modify $ \currentState => { inferenceState.innermostLoopHasReachableBreak := loopHasReachableBreak } currentState

export
pushEnclosingLoop : LoopContext -> StateT TypeCheckerState (Either CheckFailure) ()
pushEnclosingLoop loopContext =
  modify $ \currentState => { inferenceState.enclosingLoops := loopContext :: currentState.inferenceState.enclosingLoops } currentState

export
popEnclosingLoop : StateT TypeCheckerState (Either CheckFailure) ()
popEnclosingLoop =
  modify $ \currentState => { inferenceState.enclosingLoops := drop 1 currentState.inferenceState.enclosingLoops } currentState

export
recordLinearQualifier : (qualifierSpan : SourceSpan) -> (patternNodeId : NodeId) -> StateT TypeCheckerState (Either CheckFailure) ()
recordLinearQualifier qualifierSpan patternNodeId =
  modify $ \currentState => { inferenceState.linearQualifiers := (qualifierSpan, patternNodeId) :: currentState.inferenceState.linearQualifiers } currentState

||| Appends the coercion to the node's list, in the order they apply,
||| a later conversion applies to the result of the earlier ones.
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

export
recordCallResolution : NodeId -> CallResolution -> StateT TypeCheckerState (Either CheckFailure) ()
recordCallResolution callNodeId callResolution =
  modify $ \currentState => { typeTables.calls := insert callNodeId callResolution currentState.typeTables.calls } currentState
