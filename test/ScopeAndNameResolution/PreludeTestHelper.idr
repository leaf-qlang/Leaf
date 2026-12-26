module ScopeAndNameResolution.PreludeTestHelper

import Compiler.Frontend.Prelude
import Compiler.Frontend.Resolver.Data
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Name
import ScopeAndNameResolution.Helper

import Data.List
import Data.Maybe
import Data.SnocList
import Data.SortedMap

%default total

isPrelude : SymbolOrigin -> Bool
isPrelude (PreludeSymbol _) = True
isPrelude _ = False

isPublic : SymbolVisibility -> Bool
isPublic PublicVisibility = True
isPublic _ = False

isModuleScope : ScopeKind -> Bool
isModuleScope ModuleScope = True
isModuleScope _ = False

isPreludeModule : ResolvedSymbolInfo -> Bool
isPreludeModule symbolInfo = case (symbolInfo.symbolKind, symbolInfo.origin) of
  (SymbolModule, PreludeModuleSymbol) => True
  _ => False

-- Check ownership, lexical ancestry and declaration order independently of
-- the general validator, which deliberately does not require complete tables.
export
preludeLayoutProblems : ResolvedModule -> List String
preludeLayoutProblems resolvedModule = either (\problem => [problem]) id $ do
  let scopeTables = resolvedModule.scopeTables
  Just rootScope <- pure (lookup resolvedModule.rootScopeId scopeTables.scopes)
    | Nothing => Left "the source module has no root scope"
  Just preludeScopeId <- pure rootScope.parent
    | Nothing => Left "the root scope has no prelude parent"
  Just preludeScope <- pure (lookup preludeScopeId scopeTables.scopes)
    | Nothing => Left "the prelude scope is missing"
  [preludeModuleSymbol] <- pure (filter isPreludeModule (map snd (SortedMap.toList scopeTables.symbols)))
    | _ => Left "expected exactly one prelude module symbol"
  let preludeBindings = map snd (SortedMap.toList preludeScope.valueBindings)
  let declaredNames = traverse (\symbolId => map (.declaredName) (lookup symbolId scopeTables.symbols))
                               (preludeScope.declaredSymbolsInOrder <>> [])
  pure $
    problemUnless (scopeTables.currentScopeId == resolvedModule.rootScopeId)
      "the scope cursor was not restored to the root" ++
    problemUnless (isModuleScope scopeTables.currentScopeKind)
      "the scope cursor kind is not ModuleScope" ++
    problemUnless (scopeTables.currentModuleSymbolId == resolvedModule.rootSymbolId)
      "the module cursor was not restored to the source module" ++
    problemUnless (isModuleScope rootScope.kind) "the root scope is not a ModuleScope" ++
    problemUnless (isModuleScope preludeScope.kind) "the prelude scope is not a ModuleScope" ++
    problemUnless (case preludeScope.origin of PreludeScope => True; _ => False)
      "the prelude scope has the wrong origin" ++
    problemUnless (isNothing preludeScope.parent) "the prelude scope unexpectedly has a parent" ++
    problemUnless (preludeModuleSymbol.declaringScope == resolvedModule.rootScopeId)
      "the prelude module is not declared in the root scope" ++
    problemUnless (preludeModuleSymbol.declaringModule == resolvedModule.rootSymbolId)
      "the prelude module is not owned by the source module" ++
    problemUnless (lookup preludeModuleSymbol.symbolId scopeTables.memberScopes == Just preludeScopeId)
      "the prelude module's member scope is not the prelude scope" ++
    problemUnless (lookup resolvedModule.rootSymbolId scopeTables.memberScopes == Just resolvedModule.rootScopeId)
      "the source module's member scope is not the root scope" ++
    problemUnless (elem preludeModuleSymbol.symbolId (rootScope.declaredSymbolsInOrder <>> []))
      "the root scope's declaration order omits the prelude module" ++
    problemUnless (sort (map (.writtenName) preludeBindings) == sort (map preludeFunctionName everyPreludeFunction))
      "the prelude bindings do not contain exactly the specified names" ++
    problemUnless (sort (preludeScope.declaredSymbolsInOrder <>> []) == sort (map (.target) preludeBindings))
      "the prelude declaration order does not contain exactly its bound symbols" ++
    problemUnless (declaredNames == Just (map preludeFunctionName everyPreludeFunction))
      "the prelude declaration order differs from everyPreludeFunction" ++
    concatMap (bindingProblems scopeTables preludeScopeId preludeModuleSymbol.symbolId) preludeBindings
  where
    bindingProblems : ScopeTables -> ScopeId -> SymbolId -> ScopeBinding -> List String
    bindingProblems scopeTables preludeScopeId preludeModuleId preludeBinding =
      case lookup preludeBinding.target scopeTables.symbols of
        Nothing => ["prelude binding \{preludeBinding.writtenName} targets a missing symbol"]
        Just functionSymbol =>
          let name = preludeBinding.writtenName
          in problemUnless (case preludeBinding.bindingKind of PreludeBinding => True; _ => False)
               "\{name}: expected a PreludeBinding" ++
             problemUnless (isNothing preludeBinding.introducedAt) "\{name}: prelude binding has a source span" ++
             problemUnless (isPublic preludeBinding.bindingVisibility) "\{name}: prelude binding is not public" ++
             problemUnless (case functionSymbol.symbolKind of SymbolFunction => True; _ => False)
               "\{name}: prelude target is not a function" ++
             problemUnless (case functionSymbol.origin of PreludeSymbol preludeFunction => preludeFunctionName preludeFunction == name; _ => False)
               "\{name}: target is not the prelude function of that name" ++
             problemUnless (isPublic functionSymbol.visibility) "\{name}: prelude symbol is not public" ++
             problemUnless (functionSymbol.symbolId == preludeBinding.target) "\{name}: target symbol ID disagrees with its key" ++
             problemUnless (functionSymbol.declaredName == name) "\{name}: target declares a different name" ++
             problemUnless (functionSymbol.declaringScope == preludeScopeId) "\{name}: target is declared outside the prelude scope" ++
             problemUnless (functionSymbol.declaringModule == preludeModuleId) "\{name}: target is owned by a different module" ++
             problemUnless (isNothing (lookup functionSymbol.symbolId scopeTables.localVarsMeta))
               "\{name}: prelude function has local-variable metadata"

||| Describes value uses and rejects prelude uses that target the wrong registration.
export
valueReferenceOrigins : ResolvedModule -> Either String (List (String, String))
valueReferenceOrigins resolvedModule = traverse describeReferenceOrigin (valueReferences resolvedModule)
  where
    describeReferenceOrigin : SymbolReference -> Either String (String, String)
    describeReferenceOrigin reference = do
      Just targetSymbol <- pure (lookup reference.target resolvedModule.scopeTables.symbols)
        | Nothing => Left "\{reference.writtenName}: reference targets a missing symbol"
      if isPrelude targetSymbol.origin
        then do
          Just expectedBinding <- pure (preludeBindingNamed reference.writtenName resolvedModule)
            | Nothing => Left "\{reference.writtenName}: no prelude binding is registered under this name"
          if reference.target == expectedBinding.target
            then pure (reference.writtenName, "prelude")
            else Left "prelude use \{reference.writtenName} targets \{targetSymbol.declaredName} instead of its registered symbol"
        else pure (reference.writtenName, kindText targetSymbol.symbolKind)

export
constantShadowingPreludeProblems : ResolvedModule -> Either String (List String)
constantShadowingPreludeProblems resolvedModule = do
  MkSourceFileNode _ [MkAstNode _ _ (ItemFunction functionDeclaration), MkAstNode _ _ (ItemConst constDeclaration)] <- pure resolvedModule.ast.nodeValue
    | _ => Left "expected a function followed by the shadowing constant"
  MkAstNode _ _ (StatementSemiExpression sinExpression) :: _ <- pure functionDeclaration.functionBody.nodeValue.blockStatements
    | _ => Left "expected the function body to start with a use of sin"
  ExprPlace (PlaceName sinName) <- pure sinExpression.nodeValue
    | _ => Left "expected the first expression to be a name"
  Just rootScope <- pure (lookup resolvedModule.rootScopeId resolvedModule.scopeTables.scopes)
    | Nothing => Left "the source module has no root scope"
  Just preludeScopeId <- pure rootScope.parent
    | Nothing => Left "the root scope has no prelude parent"
  Just sourceBinding <- pure (lookup "sin" rootScope.valueBindings)
    | Nothing => Left "the root scope has no binding for sin"
  Just preludeBinding <- pure (preludeBindingNamed "sin" resolvedModule)
    | Nothing => Left "the prelude has no binding for sin"
  Just sourceSymbol <- pure (lookup sourceBinding.target resolvedModule.scopeTables.symbols)
    | Nothing => Left "the source sin binding targets a missing symbol"
  Just preludeSymbol <- pure (lookup preludeBinding.target resolvedModule.scopeTables.symbols)
    | Nothing => Left "the prelude sin binding targets a missing symbol"
  Just bodyScope <- pure (lookup functionDeclaration.functionBody.astInfo.nodeId resolvedModule.scopeTables.nodeScopes)
    | Nothing => Left "the function body has no scope"
  [sinReference] <- pure (valueReferences resolvedModule)
    | _ => Left "expected exactly one value reference to sin"
  pure $
    preludeLayoutProblems resolvedModule ++
    problemUnless (sourceBinding.target /= preludeBinding.target) "the constant reused the prelude symbol ID" ++
    problemUnless (sourceBinding.target == constDeclaration.constName.nodeValue.nameNodeSymbolId)
      "the root binding does not target the constant declared in the AST" ++
    problemUnless (sinName.nodeValue.nameNodeSymbolId == sourceBinding.target)
      "the name in the function body does not resolve to the constant" ++
    problemUnless (case sourceBinding.bindingKind of DeclaredBinding => True; _ => False)
      "the constant's binding is not a DeclaredBinding" ++
    problemUnless (case sourceBinding.bindingVisibility of ModuleVisibility => True; _ => False)
      "the constant's binding does not have module visibility" ++
    problemUnless (case sourceSymbol.symbolKind of SymbolConstant => True; _ => False)
      "the source binding does not target a constant symbol" ++
    problemUnless (case sourceSymbol.origin of SourceSymbol _ => True; _ => False)
      "the constant does not have a source origin" ++
    problemUnless (sourceSymbol.declaringScope == resolvedModule.rootScopeId)
      "the constant is not declared in the root scope" ++
    problemUnless (sourceSymbol.declaringModule == resolvedModule.rootSymbolId)
      "the constant is not owned by the source module" ++
    problemUnless (isPrelude preludeSymbol.origin) "the original sin symbol lost its prelude origin" ++
    problemUnless (preludeSymbol.declaringScope == preludeScopeId) "the original sin symbol left the prelude scope" ++
    problemUnless (case preludeBinding.bindingKind of PreludeBinding => True; _ => False)
      "the original sin binding is no longer a PreludeBinding" ++
    problemUnless (isPublic preludeBinding.bindingVisibility) "the original sin binding is no longer public" ++
    problemUnless (sinReference.target == sourceBinding.target) "the sin reference does not target the constant" ++
    problemUnless (sinReference.writtenName == "sin") "the sin reference records a different spelling" ++
    problemUnless (sinReference.occurrence.nodeId == sinName.astInfo.nodeId) "the sin reference records a different name node" ++
    problemUnless (spanKey sinReference.occurrence.span == spanKey sinName.astInfo.span) "the sin reference records a different span" ++
    problemUnless (sinReference.contextNode == sinExpression.astInfo.nodeId) "the sin reference records a different expression node" ++
    problemUnless (sinReference.enclosingScope == bodyScope) "the sin reference is outside the function body scope" ++
    problemUnless (lookup sinExpression.astInfo.nodeId resolvedModule.scopeTables.nodeScopes == Just bodyScope)
      "the sin expression is not mapped to the function body scope" ++
    problemUnless (lookup sinName.astInfo.nodeId resolvedModule.scopeTables.nodeScopes == Just bodyScope)
      "the sin name is not mapped to the function body scope" ++
    problemUnless (isNothing (lookup preludeBinding.target resolvedModule.scopeTables.references))
      "the shadowed prelude sin unexpectedly has references" ++
    problemUnless (length (allReferences resolvedModule) == 3) "expected two declarations and one value reference"
