||| Lists what a resolved AST contains, for the consistency check of the
||| resolver tests: the nodes that resolution records a scope for, each
||| resolved name with the position it is in, and the blocks.
|||
||| The walk only reads the AST. It never decides what a name means: the
||| target of each name is the SymbolId the resolver wrote into the AST.
|||
||| Every constructor is matched by name, with no catch-all case, so a new AST
||| constructor breaks the build until the walk handles it. Constructs that the
||| resolver does not support yet are listed as uncovered instead of walked.
module ScopeAndNameResolution.ResolvedAstWalk

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Contract
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Pattern
import Compiler.Frontend.Syntax.Type

import Data.List1

%default total

||| The position a resolved name is in. It decides the reference role the
||| resolver must record for the name.
public export
data NamePosition
  = FunctionNamePosition (Maybe VisibilityQualifier)  -- `f` in `fn f() {}` or `pub fn f() {}`
  | ConstantNamePosition (Maybe VisibilityQualifier)  -- `N` in `const N: i32 = 1;` or `pub const N: i32 = 1;`
  | ParameterNamePosition (Maybe Mutability)          -- `x` in `fn f(x: i32)`: a new parameter, or a constant pattern
  | BinderNamePosition (Maybe Mutability)             -- `x` in `let x = 1;` or `for x in ...`
  | ConstantPatternPosition                           -- `U` in `let U = ();` when `U` is a constant
  | ValuePosition                                     -- `x` in `x + 1`
  | AssignedNamePosition                              -- `x` in `x = 1;`

||| A resolved name, with the node whose position gives the name its role: the
||| item, parameter, pattern, expression or assignment target containing it.
public export
record ResolvedNameOccurrence where
  constructor MkResolvedNameOccurrence
  nameInfo     : AstInfo
  nameText     : String
  targetSymbol : SymbolId
  contextInfo  : AstInfo
  namePosition : NamePosition

||| A node that resolution records a scope for, with the nearest enclosing
||| node that resolution also records a scope for.
public export
record ScopedNode where
  constructor MkScopedNode
  nodeInfo        : AstInfo
  parentNodeId    : Maybe NodeId  -- Nothing for the source file
  nodeDescription : String        -- for messages: "expression", "type", ...

public export
record ResolvedAstContents where
  constructor MkResolvedAstContents
  scopedNodes         : List ScopedNode
  resolvedNames       : List ResolvedNameOccurrence
  blocks              : List AstInfo
  uncoveredConstructs : List (AstInfo, String)

public export
Semigroup ResolvedAstContents where
  firstContents <+> secondContents =
    MkResolvedAstContents
      (firstContents.scopedNodes ++ secondContents.scopedNodes)
      (firstContents.resolvedNames ++ secondContents.resolvedNames)
      (firstContents.blocks ++ secondContents.blocks)
      (firstContents.uncoveredConstructs ++ secondContents.uncoveredConstructs)

public export
Monoid ResolvedAstContents where
  neutral = MkResolvedAstContents [] [] [] []

scopedNode : (parentNodeId : NodeId) -> (nodeDescription : String) -> AstInfo -> ResolvedAstContents
scopedNode parentNodeId nodeDescription nodeInfo =
  MkResolvedAstContents [MkScopedNode nodeInfo (Just parentNodeId) nodeDescription] [] [] []

uncoveredConstruct : AstInfo -> (constructDescription : String) -> ResolvedAstContents
uncoveredConstruct constructInfo constructDescription =
  MkResolvedAstContents [] [] [] [(constructInfo, constructDescription)]

-- A resolved name also has a scope; its parent node is its context node.
resolvedName : NamePosition -> (contextInfo : AstInfo) -> ResolvedName -> ResolvedAstContents
resolvedName namePosition contextInfo (MkAstNode nameInfo _ (MkResolvedNameNode nameText targetSymbol)) =
  MkResolvedAstContents
    [MkScopedNode nameInfo (Just contextInfo.nodeId) "name"]
    [MkResolvedNameOccurrence nameInfo nameText targetSymbol contextInfo namePosition]
    [] []

-- The functions below recurse through lists of child nodes, which the
-- totality checker cannot see to be smaller. Each recursive call is on a
-- child node, so they terminate; `resolvedAstContents` asserts it once.

covering
walkPattern : (parentNodeId : NodeId) -> ResolvedPattern -> ResolvedAstContents
walkPattern parentNodeId (MkAstNode patternInfo _ patternNode) =
  scopedNode parentNodeId "pattern" patternInfo <+>
    (case patternNode of
      PatternWildcard => neutral
      PatternName mutability binderName =>
        resolvedName (BinderNamePosition mutability) patternInfo binderName
      -- The resolver turns a bare constant name in a pattern into a path of one segment.
      PatternPath (MkAstNode pathInfo _ (MkResolvedPathNode constantText [] constantSymbol)) =>
        MkResolvedAstContents
          [MkScopedNode pathInfo (Just patternInfo.nodeId) "name"]
          [MkResolvedNameOccurrence pathInfo constantText constantSymbol patternInfo ConstantPatternPosition]
          [] []
      PatternPath (MkAstNode pathInfo _ (MkResolvedPathNode _ (_ :: _) _)) =>
        uncoveredConstruct pathInfo "path patterns"
      PatternLiteral _ => neutral
      PatternParenthesized innerPattern => walkPattern patternInfo.nodeId innerPattern
      PatternTuple elementPatterns => concatMap (walkPattern patternInfo.nodeId) elementPatterns
      PatternArray elementPatterns => concatMap (walkPattern patternInfo.nodeId) elementPatterns
      PatternStruct _ _ => uncoveredConstruct patternInfo "struct patterns"
      PatternEnumTuple _ _ => uncoveredConstruct patternInfo "enum variant patterns")

mutual
  covering
  walkExpression : (parentNodeId : NodeId) -> ResolvedExpr -> ResolvedAstContents
  walkExpression parentNodeId (MkAstNode expressionInfo _ expressionNode) =
    scopedNode parentNodeId "expression" expressionInfo <+>
      (case expressionNode of
        ExprLiteral _ => neutral
        ExprName valueName => resolvedName ValuePosition expressionInfo valueName
        ExprPath _ => uncoveredConstruct expressionInfo "value paths"
        ExprBuiltin _ => neutral
        ExprSelf _ => uncoveredConstruct expressionInfo "self"
        ExprParenthesized innerExpression => walkExpression expressionInfo.nodeId innerExpression
        ExprTuple tupleElements => concatMap (walkExpression expressionInfo.nodeId) tupleElements
        ExprArray arrayElements => concatMap (walkExpression expressionInfo.nodeId) arrayElements
        ExprRepeatedArray repeatedElement repeatCount =>
          walkExpression expressionInfo.nodeId repeatedElement <+> walkExpression expressionInfo.nodeId repeatCount
        ExprStructLiteral _ _ => uncoveredConstruct expressionInfo "struct literals"
        ExprCall callee callArguments =>
          walkExpression expressionInfo.nodeId callee <+> concatMap (walkExpression expressionInfo.nodeId) callArguments
        ExprMethodCall receiver methodName methodArguments =>
          walkExpression expressionInfo.nodeId receiver <+>
          scopedNode expressionInfo.nodeId "member name" methodName.astInfo <+>
          concatMap (walkExpression expressionInfo.nodeId) methodArguments
        ExprField fieldObject fieldName =>
          walkExpression expressionInfo.nodeId fieldObject <+> scopedNode expressionInfo.nodeId "member name" fieldName.astInfo
        ExprTupleIndex indexedTuple _ => walkExpression expressionInfo.nodeId indexedTuple
        ExprIndex indexedObject indexExpression =>
          walkExpression expressionInfo.nodeId indexedObject <+> walkExpression expressionInfo.nodeId indexExpression
        ExprUnary _ operand => walkExpression expressionInfo.nodeId operand
        ExprBinary _ leftOperand rightOperand =>
          walkExpression expressionInfo.nodeId leftOperand <+> walkExpression expressionInfo.nodeId rightOperand
        ExprRange rangeStart _ rangeEnd =>
          concatMap (walkExpression expressionInfo.nodeId) rangeStart <+> concatMap (walkExpression expressionInfo.nodeId) rangeEnd
        ExprCast castOperand castTarget =>
          walkExpression expressionInfo.nodeId castOperand <+> walkType expressionInfo.nodeId castTarget
        ExprBlock blockExpression => walkBlock expressionInfo.nodeId blockExpression
        ExprIf ifExpression => walkClassicalIf expressionInfo.nodeId ifExpression
        ExprQIf _ => uncoveredConstruct expressionInfo "qif expressions"
        ExprSIf _ => uncoveredConstruct expressionInfo "sif expressions"
        ExprMatch _ => uncoveredConstruct expressionInfo "match expressions"
        ExprQMatch _ => uncoveredConstruct expressionInfo "qmatch expressions"
        ExprSMatch _ => uncoveredConstruct expressionInfo "smatch expressions"
        ExprLoop loopBody => walkBlock expressionInfo.nodeId loopBody
        ExprWhile whileCondition whileBody =>
          walkExpression expressionInfo.nodeId whileCondition <+> walkBlock expressionInfo.nodeId whileBody
        ExprFor forPattern forIterExpression forBody =>
          walkPattern expressionInfo.nodeId forPattern <+>
          walkExpression expressionInfo.nodeId forIterExpression <+>
          walkBlock expressionInfo.nodeId forBody
        ExprBreak breakValue => concatMap (walkExpression expressionInfo.nodeId) breakValue
        ExprContinue => neutral
        ExprReturn returnValue => concatMap (walkExpression expressionInfo.nodeId) returnValue
        ExprCtrl (ControlledCallable controlQbits _ controlledCallable) =>
          concatMap (walkExpression expressionInfo.nodeId) controlQbits <+> walkExpression expressionInfo.nodeId controlledCallable
        ExprCtrl (ControlledBlock controlQbits _ controlledBlock) =>
          concatMap (walkExpression expressionInfo.nodeId) controlQbits <+> walkBlock expressionInfo.nodeId controlledBlock
        ExprAdjoint (AdjointOfCallable adjointedCallable) => walkExpression expressionInfo.nodeId adjointedCallable
        ExprAdjoint (AdjointBlock adjointedBlock) => walkBlock expressionInfo.nodeId adjointedBlock)

  covering
  walkClassicalIf : (parentNodeId : NodeId) -> ClassicalIfNode ResolvedAstPhase -> ResolvedAstContents
  walkClassicalIf parentNodeId (MkClassicalIfNode ifCondition ifThenBlock ifElseBranch) =
    walkExpression parentNodeId ifCondition <+>
    walkBlock parentNodeId ifThenBlock <+>
      (case ifElseBranch of
        Nothing => neutral
        Just (ElseBlock elseBlock) => walkBlock parentNodeId elseBlock
        Just (ElseChainedIf (MkAstNode chainedIfInfo _ chainedIf)) =>
          scopedNode parentNodeId "else-if" chainedIfInfo <+> walkClassicalIf chainedIfInfo.nodeId chainedIf)

  covering
  walkBlock : (parentNodeId : NodeId) -> ResolvedBlock -> ResolvedAstContents
  walkBlock parentNodeId (MkAstNode blockInfo _ (MkBlockNode _ blockStatements finalExpression)) =
    scopedNode parentNodeId "block" blockInfo <+>
    MkResolvedAstContents [] [] [blockInfo] [] <+>
    concatMap (walkStatement blockInfo.nodeId) blockStatements <+>
    concatMap (walkExpression blockInfo.nodeId) finalExpression

  covering
  walkStatement : (parentNodeId : NodeId) -> ResolvedStatement -> ResolvedAstContents
  walkStatement parentNodeId (MkAstNode statementInfo _ statementNode) =
    scopedNode parentNodeId "statement" statementInfo <+>
      (case statementNode of
        StatementLet (MkLetBindingNode _ letPattern letTypeAnnotation letInitializer) =>
          walkPattern statementInfo.nodeId letPattern <+>
          concatMap (walkType statementInfo.nodeId) letTypeAnnotation <+>
          concatMap (walkExpression statementInfo.nodeId . (.initializerValue)) letInitializer
        StatementAssignment (MkAssignmentNode assignmentTarget _ assignmentValue) =>
          walkAssignmentTarget statementInfo.nodeId assignmentTarget <+> walkExpression statementInfo.nodeId assignmentValue
        StatementSemiExpression statementExpression => walkExpression statementInfo.nodeId statementExpression
        StatementExpression statementExpression => walkExpression statementInfo.nodeId statementExpression)

  covering
  walkAssignmentTarget : (parentNodeId : NodeId) -> ResolvedAssignmentTarget -> ResolvedAstContents
  walkAssignmentTarget parentNodeId (MkAstNode targetInfo _ targetNode) =
    scopedNode parentNodeId "assignment target" targetInfo <+>
      (case targetNode of
        AssignTargetName targetName => resolvedName AssignedNamePosition targetInfo targetName
        AssignTargetIndex targetObject indexExpression =>
          walkExpression targetInfo.nodeId targetObject <+> walkExpression targetInfo.nodeId indexExpression
        AssignTargetField targetObject fieldName =>
          walkExpression targetInfo.nodeId targetObject <+> scopedNode targetInfo.nodeId "member name" fieldName.astInfo
        AssignTargetTupleIndex targetObject _ => walkExpression targetInfo.nodeId targetObject
        AssignTargetDereference targetReference => walkExpression targetInfo.nodeId targetReference)

  covering
  walkType : (parentNodeId : NodeId) -> ResolvedTy -> ResolvedAstContents
  walkType parentNodeId (MkAstNode typeInfo _ typeNode) =
    scopedNode parentNodeId "type" typeInfo <+>
      (case typeNode of
        TyPrimitive _ => neutral
        TyPath _ => uncoveredConstruct typeInfo "type paths"
        TyUnit => neutral
        TyParenthesized innerType => walkType typeInfo.nodeId innerType
        TyTuple elementTypes => concatMap (walkType typeInfo.nodeId) elementTypes
        TyArray elementType sizeExpression =>
          walkType typeInfo.nodeId elementType <+> walkExpression typeInfo.nodeId sizeExpression
        TySlice elementType => walkType typeInfo.nodeId elementType
        TyReference _ referencedType => walkType typeInfo.nodeId referencedType
        TyQualified _ qualifiedType => walkType typeInfo.nodeId qualifiedType
        TyFunction _ functionParameters returnType =>
          concatMap (walkFunctionTypeParameter typeInfo.nodeId) functionParameters <+>
          concatMap (walkType typeInfo.nodeId) returnType)

  -- The parameter name of a function type is never resolved and has no scope.
  covering
  walkFunctionTypeParameter : (parentNodeId : NodeId) -> AstNode ResolvedAstPhase (FunctionTypeParameterNode ResolvedAstPhase ResolvedExpr) ->
                              ResolvedAstContents
  walkFunctionTypeParameter parentNodeId (MkAstNode parameterInfo _ (MkFunctionTypeParameterNode _ parameterType)) =
    scopedNode parentNodeId "function type parameter" parameterInfo <+> walkType parameterInfo.nodeId parameterType

covering
walkFunctionParameter : (parentNodeId : NodeId) -> ResolvedFunctionParameter -> ResolvedAstContents
walkFunctionParameter parentNodeId (MkAstNode parameterInfo _ parameterNode) =
  scopedNode parentNodeId "parameter" parameterInfo <+>
    (case parameterNode of
      NormalParameter _ parameterMutability parameterName parameterType =>
        resolvedName (ParameterNamePosition (map (.nodeValue) parameterMutability)) parameterInfo parameterName <+>
        walkType parameterInfo.nodeId parameterType
      ReceiverParameter _ _ => uncoveredConstruct parameterInfo "self parameters")

covering
walkContractPredicate : (parentNodeId : NodeId) -> ResolvedContractPredicate -> ResolvedAstContents
walkContractPredicate parentNodeId (MkAstNode predicateInfo _ predicateNode) =
  scopedNode parentNodeId "contract predicate" predicateInfo <+>
    (case predicateNode of
      ContractClean qbitArgument => walkExpression predicateInfo.nodeId qbitArgument
      ContractBasis qbitArgument _ => walkExpression predicateInfo.nodeId qbitArgument
      ContractSeparable qbitArgument => walkExpression predicateInfo.nodeId qbitArgument
      ContractIsolated qbitArgument => walkExpression predicateInfo.nodeId qbitArgument
      ContractProduct firstQbitSet otherQbitSets =>
        walkExpression predicateInfo.nodeId firstQbitSet <+> concatMap (walkExpression predicateInfo.nodeId) otherQbitSets
      ContractStabilized qbitArgument stabilizerTerms =>
        walkExpression predicateInfo.nodeId qbitArgument <+>
        concatMap (\stabilizerTerm => scopedNode predicateInfo.nodeId "stabilizer term" stabilizerTerm.astInfo) stabilizerTerms)

covering
walkContractClause : (parentNodeId : NodeId) -> ResolvedContractClause -> ResolvedAstContents
walkContractClause parentNodeId (MkAstNode clauseInfo _ clauseNode) =
  scopedNode parentNodeId "contract clause" clauseInfo <+>
    (case clauseNode of
      RequiresClause predicate => walkContractPredicate clauseInfo.nodeId predicate
      EnsuresClause predicate => walkContractPredicate clauseInfo.nodeId predicate)

covering
walkItem : (parentNodeId : NodeId) -> ResolvedItem -> ResolvedAstContents
walkItem parentNodeId (MkAstNode itemInfo _ itemNode) =
  scopedNode parentNodeId "item" itemInfo <+>
    (case itemNode of
      ItemModule _ => uncoveredConstruct itemInfo "module declarations"
      ItemUse _ => uncoveredConstruct itemInfo "use declarations"
      ItemConst (MkConstDeclarationNode _ constVisibility constName constType constValue) =>
        resolvedName (ConstantNamePosition (map (.nodeValue) constVisibility)) itemInfo constName <+>
        walkType itemInfo.nodeId constType <+>
        walkExpression itemInfo.nodeId constValue
      ItemEnum _ => uncoveredConstruct itemInfo "enum declarations"
      ItemQEnum _ => uncoveredConstruct itemInfo "qenum declarations"
      ItemStruct _ => uncoveredConstruct itemInfo "struct declarations"
      ItemImpl _ => uncoveredConstruct itemInfo "impl declarations"
      ItemFunction (MkFunctionDeclarationNode _ _ functionVisibility _ _ functionName functionParameters returnType _ contractClauses functionBody) =>
        resolvedName (FunctionNamePosition (map (.nodeValue) functionVisibility)) itemInfo functionName <+>
        concatMap (walkFunctionParameter itemInfo.nodeId) functionParameters <+>
        concatMap (walkType itemInfo.nodeId) returnType <+>
        concatMap (walkContractClause itemInfo.nodeId) contractClauses <+>
        walkBlock itemInfo.nodeId functionBody)

||| The scoped nodes, resolved names, blocks and uncovered constructs of a
||| resolved source file.
export
resolvedAstContents : ResolvedSourceFile -> ResolvedAstContents
resolvedAstContents (MkAstNode fileInfo _ (MkSourceFileNode _ sourceFileItems)) =
  MkResolvedAstContents [MkScopedNode fileInfo Nothing "source file"] [] [] [] <+>
  assert_total (concatMap (walkItem fileInfo.nodeId) sourceFileItems)
