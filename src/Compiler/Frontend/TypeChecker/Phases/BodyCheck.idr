module Compiler.Frontend.TypeChecker.Phases.BodyCheck

import Compiler.Helper
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.SortedSet

import Control.Monad.State
import Compiler.Frontend.TypeChecker.ConstEligibility
import Compiler.Frontend.TypeChecker.ConstEval
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.BindingRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Writeback
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.ExpressionsAndStatements
import Compiler.Frontend.TypeChecker.TypeError

%default total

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

