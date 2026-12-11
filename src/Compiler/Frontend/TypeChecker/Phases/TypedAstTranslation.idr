module Compiler.Frontend.TypeChecker.Phases.TypedAstTranslation

import Compiler.Helper
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Syntax.AST
import Data.List1
import Compiler.Frontend.Syntax.Attribute
import Compiler.Frontend.Syntax.Contract
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Doc
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Syntax.Pattern
import Compiler.Frontend.Syntax.Type

%default total

translateNode : AstInfo -> ProvenanceMetadata -> a -> TypedAstNode a
translateNode astInfo (MkProvenanceMetadata provenance) =
  typedAstNode astInfo provenance

translateAstNode : {a : Type} -> AstNode ResolvedAstPhase a -> AstNode TypedAstPhase a
translateAstNode (MkAstNode docInfo (MkProvenanceMetadata provenance) value) = translateNode docInfo (MkProvenanceMetadata provenance) value

translateName : ResolvedName -> TypedName
translateName (MkAstNode nameInfo (MkProvenanceMetadata provenance) (MkResolvedNameNode nameText symbolId)) =
  translateNode nameInfo (MkProvenanceMetadata provenance) $
    MkResolvedNameNode nameText symbolId

translateMemberName : AstNode ResolvedAstPhase (MemberNameFor ResolvedAstPhase) -> TypedName
translateMemberName = notImplemented __FILE__ {function = "translateMemberName"} {feature = "MemberName"}

translateAttribute : ResolvedAttribute -> TypedAttribute
translateAttribute (MkAstNode attributeInfo (MkProvenanceMetadata provenance) (MkAttributeNode name arguments)) =
  translateNode attributeInfo (MkProvenanceMetadata provenance) $
    MkAttributeNode
      (translateAstNode name)
      (map (map translateAstNode) arguments)

translatePath : ResolvedPath -> TypedPath
translatePath (MkAstNode pathAstInfo (MkProvenanceMetadata provenance) (MkResolvedPathNode firstSegmentText remainingSegmentTexts targetSymbolId)) =
  translateNode pathAstInfo (MkProvenanceMetadata provenance) $
    MkResolvedPathNode firstSegmentText remainingSegmentTexts targetSymbolId

translatePattern : ResolvedPattern -> TypedPattern
translatePattern (MkAstNode patternInfo (MkProvenanceMetadata provenance) patternNode) =
  translateNode patternInfo (MkProvenanceMetadata provenance) $
    case patternNode of
      PatternWildcard =>
        PatternWildcard
      PatternName mutability binderName =>
        PatternName mutability (translateName binderName)
      PatternPath valuePath =>
        PatternPath (translatePath valuePath)
      PatternLiteral literal =>
        PatternLiteral (translateAstNode literal)
      PatternParenthesized innerPattern =>
        unreachable __FILE__ {function = "translatePattern"} {reason = "parenthesized patterns should have been removed during desugaring"}
      PatternTuple elementPatterns =>
        PatternTuple (map recur elementPatterns)
      PatternArray elementPatterns =>
        PatternArray (map recur elementPatterns)
      PatternStruct structPath fieldPatterns =>
        PatternStruct
          (translatePath structPath)
          (map translateStructPatternField fieldPatterns)
      PatternEnumTuple variantPath argumentPatterns =>
        PatternEnumTuple
          (translatePath variantPath)
          (map recur argumentPatterns)
  where
    recur : ResolvedPattern -> TypedPattern
    recur pattern =
      translatePattern (assert_smaller patternNode pattern)

    translateStructPatternField : ResolvedStructPatternField -> TypedStructPatternField
    translateStructPatternField (MkAstNode fieldInfo (MkProvenanceMetadata provenance) fieldNode) =
      translateNode fieldInfo (MkProvenanceMetadata provenance) $
        case fieldNode of
          StructPatternFieldShorthand mutability fieldAndBinderName =>
            StructPatternFieldShorthand
              mutability
              (translateName fieldAndBinderName)
          StructPatternFieldExplicit fieldName fieldPattern =>
            StructPatternFieldExplicit
              (translateName fieldName)
              (recur fieldPattern)

mutual
  translateExpressionNode : ExpressionNode ResolvedAstPhase -> ExpressionNode TypedAstPhase
  translateExpressionNode expression =
    case expression of
      ExprLiteral literal => ExprLiteral (translateAstNode literal)
      ExprName name => ExprName (translateName name)
      ExprPath path => ExprPath (translatePath path)
      ExprBuiltin builtin => ExprBuiltin builtin
      ExprSelf selfReceiver => ExprSelf selfReceiver
      ExprParenthesized inner => unreachable __FILE__ {function = "translateExpressionNode"} {reason = "parenthesized expressions should have been removed during desugaring"}
      ExprTuple elements => ExprTuple (map translateNestedExpression elements)
      ExprArray elements => ExprArray (map translateNestedExpression elements)
      ExprRepeatedArray element count => ExprRepeatedArray (translateNestedExpression element) (translateNestedExpression count)
      ExprStructLiteral path fields => notImplemented __FILE__ {function = "translateExpressionNode"} {feature = "ExprStructLiteral"}
      ExprCall callee arguments => ExprCall (translateNestedExpression callee) (map translateNestedExpression arguments)
      ExprMethodCall receiver name arguments => ExprMethodCall (translateNestedExpression receiver) (translateMemberName name) (map translateNestedExpression arguments)
      ExprField object name => ExprField (translateNestedExpression object) (translateMemberName name)
      ExprTupleIndex tuple indexText => ExprTupleIndex (translateNestedExpression tuple) indexText
      ExprIndex object index => ExprIndex (translateNestedExpression object) (translateNestedExpression index)
      ExprUnary operator operand => ExprUnary (translateAstNode operator) (translateNestedExpression operand)
      ExprBinary operator left right => ExprBinary (translateAstNode operator) (translateNestedExpression left) (translateNestedExpression right)
      ExprRange start operator end => ExprRange (map translateNestedExpression start) (translateAstNode operator) (map translateNestedExpression end)
      ExprCast operand target => ExprCast (translateNestedExpression operand) (translateType target)
      ExprBlock block => ExprBlock (translateBlockExpression block)
      ExprIf ifNode => ExprIf (translateIfNode ifNode)
      ExprQIf ifNode => notImplemented __FILE__ {function = "translateExpressionNode"} {feature = "ExprQIf"}
      ExprSIf ifNode => notImplemented __FILE__ {function = "translateExpressionNode"} {feature = "ExprSIf"}
      ExprMatch matchNode => notImplemented __FILE__ {function = "translateExpressionNode"} {feature = "ExprMatch"}
      ExprQMatch matchNode => notImplemented __FILE__ {function = "translateExpressionNode"} {feature = "ExprQMatch"}
      ExprSMatch matchNode => notImplemented __FILE__ {function = "translateExpressionNode"} {feature = "ExprSMatch"}
      ExprLoop body => ExprLoop (translateBlockExpression body)
      ExprWhile condition body => ExprWhile (translateNestedExpression condition) (translateBlockExpression body)
      ExprFor pattern iterator body => ExprFor (translatePattern pattern) (translateNestedExpression iterator) (translateBlockExpression body)
      ExprBreak value => ExprBreak (map translateNestedExpression value)
      ExprContinue => ExprContinue
      ExprReturn value => ExprReturn (map translateNestedExpression value)
      ExprCtrl control => ExprCtrl (translateControlExpressionNode control)
      ExprAdjoint adjoint => ExprAdjoint (translateAdjointExpressionNode adjoint)
    where
      translateNestedExpression : ResolvedExpr -> TypedExpr
      translateNestedExpression nestedExpression =
        translateExpression (assert_smaller expression nestedExpression)
      translateBlockExpression : ResolvedBlock -> TypedBlock
      translateBlockExpression 
        (MkAstNode blockAstInfo (MkProvenanceMetadata provenance) (MkBlockNode blockInnerDocs blockStatements finalExpression)) =
        translateNode blockAstInfo (MkProvenanceMetadata provenance) $
          MkBlockNode 
            (map translateAstNode blockInnerDocs) 
            (map (\statement => translateStatement (assert_smaller expression statement)) blockStatements) 
            (map translateNestedExpression finalExpression)
      translateIfNode : ClassicalIfNode ResolvedAstPhase -> ClassicalIfNode TypedAstPhase
      translateIfNode ifNode@(MkClassicalIfNode ifCondition ifThenBlock ifElseBranch) =
        MkClassicalIfNode
          (translateNestedExpression ifCondition)
          (translateBlockExpression ifThenBlock)
          (map translateElseNode ifElseBranch)
        where
          translateElseNode : ClassicalElseNode ResolvedAstPhase -> ClassicalElseNode TypedAstPhase
          translateElseNode (ElseBlock elseBlock) =
            ElseBlock (translateBlockExpression elseBlock)
          translateElseNode (ElseChainedIf (MkAstNode chainedIfInfo (MkProvenanceMetadata provenance) chainedIfNode)) =
            ElseChainedIf $
              translateNode chainedIfInfo (MkProvenanceMetadata provenance) $
                translateIfNode (assert_smaller ifNode chainedIfNode)
      translateControlExpressionNode : ControlExpressionNode ResolvedAstPhase -> ControlExpressionNode TypedAstPhase
      translateControlExpressionNode (ControlledCallable controlQbits onBasisRaw controlledCallable) =
        ControlledCallable
          (map translateNestedExpression controlQbits)
          (map translateAstNode onBasisRaw)
          (translateNestedExpression controlledCallable)
      translateControlExpressionNode (ControlledBlock controlQbits onBasisRaw controlledBlock) =
        ControlledBlock
          (map translateNestedExpression controlQbits)
          (map translateAstNode onBasisRaw)
          (translateBlockExpression controlledBlock)
      translateAdjointExpressionNode : AdjointExpressionNode ResolvedAstPhase -> AdjointExpressionNode TypedAstPhase
      translateAdjointExpressionNode (AdjointOfCallable adjointedCallable) = AdjointOfCallable (translateNestedExpression adjointedCallable)
      translateAdjointExpressionNode (AdjointBlock adjointedBlock) = AdjointBlock (translateBlockExpression adjointedBlock)

  translateExpression : ResolvedExpr -> TypedExpr
  translateExpression (MkAstNode expressionInfo (MkProvenanceMetadata provenance) expressionNode) =
    translateNode expressionInfo (MkProvenanceMetadata provenance) (translateExpressionNode expressionNode)

  translateType : Ty ResolvedAstPhase (Expr ResolvedAstPhase) -> Ty TypedAstPhase (Expr TypedAstPhase)
  translateType (MkAstNode tyAstInfo (MkProvenanceMetadata provenance) typeNode) =
    translateNode tyAstInfo (MkProvenanceMetadata provenance) $
      case typeNode of
        TyPrimitive primitiveName =>
          TyPrimitive primitiveName
        TyPath typePath =>
          TyPath (translatePath typePath)
        TyUnit =>
          TyUnit
        TyParenthesized innerType =>
          unreachable __FILE__ {function = "translateType"} {reason = "parenthesized types should have been removed during desugaring"}
        TyTuple elementTypes =>
          TyTuple (map translateNestedType elementTypes)
        TyArray elementType sizeExpression =>
          TyArray 
            (translateNestedType elementType) 
            (translateExpression sizeExpression)
        TySlice elementType =>
          TySlice (translateNestedType elementType)
        TyReference borrowKind referencedType =>
          TyReference 
            (translateAstNode borrowKind) 
            (translateNestedType referencedType)
        TyQualified storageQualifiers qualifiedType =>
          TyQualified (translateAstNode storageQualifiers) (translateNestedType qualifiedType)
        TyFunction functionEffect functionParameters returnType =>
          TyFunction
            (map translateAstNode functionEffect)
            (map translateParameter functionParameters)
            (map translateNestedType returnType)
      where
        translateNestedType : ResolvedTy -> TypedTy
        translateNestedType nestedType =
          translateType (assert_smaller typeNode nestedType)
        translateParameter : ResolvedAstNode (FunctionTypeParameterNode ResolvedAstPhase (ResolvedAstNode (ExpressionNode ResolvedAstPhase))) ->
          TypedAstNode (FunctionTypeParameterNode TypedAstPhase (TypedAstNode (ExpressionNode TypedAstPhase)))
        translateParameter (MkAstNode parameterAstInfo (MkProvenanceMetadata provenance) (MkFunctionTypeParameterNode parameterName parameterType)) =
          translateNode parameterAstInfo (MkProvenanceMetadata provenance) $
            -- Not translateName: a function-type parameter name is never a
            -- symbol (see the comment on FunctionTypeParameterNode in
            -- Syntax/Type.idr), so only its AstNode wrapping is updated.
            MkFunctionTypeParameterNode (translateAstNode parameterName) (translateNestedType parameterType)

  translateFunctionParameter: AstNode ResolvedAstPhase (FunctionParameterNode ResolvedAstPhase) -> AstNode TypedAstPhase (FunctionParameterNode TypedAstPhase)
  translateFunctionParameter (MkAstNode parameterInfo (MkProvenanceMetadata provenance) (NormalParameter parameterDocs parameterMutability parameterName parameterType)) =
    translateNode parameterInfo (MkProvenanceMetadata provenance) $
      NormalParameter
        (map translateAstNode parameterDocs)
        (map translateAstNode parameterMutability)
        (translateName parameterName)
        (translateType parameterType)
  translateFunctionParameter (MkAstNode parameterInfo (MkProvenanceMetadata provenance) (ReceiverParameter receiverDocs receiverBorrow)) =
    translateNode parameterInfo (MkProvenanceMetadata provenance) $
      ReceiverParameter
        (map translateAstNode receiverDocs)
        (map translateAstNode receiverBorrow)

  translateSignedPauliTerm : SignedPauliTerm ResolvedAstPhase -> SignedPauliTerm TypedAstPhase
  translateSignedPauliTerm (MkAstNode termInfo (MkProvenanceMetadata provenance) (MkSignedPauliTermNode sign pauliString)) =
    translateNode termInfo (MkProvenanceMetadata provenance) $
      MkSignedPauliTermNode sign (translateAstNode pauliString)

  translateContractPredicate : ResolvedContractPredicate -> TypedContractPredicate
  translateContractPredicate (MkAstNode predicateInfo (MkProvenanceMetadata provenance) predicateNode) =
    translateNode predicateInfo (MkProvenanceMetadata provenance) $
      case predicateNode of
        ContractClean qbitArgument =>
          ContractClean (translateExpression qbitArgument)
        ContractBasis qbitArgument pauliString =>
          ContractBasis
            (translateExpression qbitArgument)
            (translateAstNode pauliString)
        ContractSeparable qbitArgument =>
          ContractSeparable (translateExpression qbitArgument)
        ContractIsolated qbitArgument =>
          ContractIsolated (translateExpression qbitArgument)
        ContractProduct firstQbitSet otherQbitSets =>
          ContractProduct
            (translateExpression firstQbitSet)
            (map translateExpression otherQbitSets)
        ContractStabilized qbitArgument stabilizerTerms =>
          ContractStabilized
            (translateExpression qbitArgument)
            (map translateSignedPauliTerm stabilizerTerms)

  translateContractClause : ContractClause ResolvedAstPhase (Expr ResolvedAstPhase) -> ContractClause TypedAstPhase (Expr TypedAstPhase) 
  translateContractClause (MkAstNode contractAstInfo (MkProvenanceMetadata provenance) contractClauseNode) =
    translateNode contractAstInfo (MkProvenanceMetadata provenance) $
      case contractClauseNode of
        RequiresClause predicate => RequiresClause (translateContractPredicate predicate)
        EnsuresClause predicate => EnsuresClause (translateContractPredicate predicate)

  translateLetInitializer : LetInitializerNode ResolvedAstPhase -> LetInitializerNode TypedAstPhase
  translateLetInitializer (MkLetInitializerNode marker value) =
    MkLetInitializerNode (translateAstNode marker) (translateExpression value)

  translateAssignmentTarget : ResolvedAstNode (AssignmentTargetNode ResolvedAstPhase) -> TypedAstNode (AssignmentTargetNode TypedAstPhase)
  translateAssignmentTarget (MkAstNode assignmentTargetAstInfo (MkProvenanceMetadata provenance) assignmentTargetNode) =
    translateNode assignmentTargetAstInfo (MkProvenanceMetadata provenance) $
      case assignmentTargetNode of
        AssignTargetName targetName =>
          AssignTargetName (translateName targetName)
        AssignTargetIndex targetObject indexExpression =>
          AssignTargetIndex
            (translateExpression targetObject)
            (translateExpression indexExpression)
        AssignTargetField targetObject fieldName =>
          AssignTargetField
            (translateExpression targetObject)
            (translateMemberName fieldName)
        AssignTargetTupleIndex targetObject tupleIndexRawText =>
          AssignTargetTupleIndex
            (translateExpression targetObject)
            tupleIndexRawText
        AssignTargetDereference targetReference =>
          AssignTargetDereference (translateExpression targetReference)

  translateStatement : Statement ResolvedAstPhase -> Statement TypedAstPhase
  translateStatement (MkAstNode statementAstInfo (MkProvenanceMetadata provenance) statementNode) =
    translateNode statementAstInfo (MkProvenanceMetadata provenance) $
      case statementNode of
        StatementLet (MkLetBindingNode qualifiers pattern typeAnnotation initializer) =>
          StatementLet $
            MkLetBindingNode
              (map translateAstNode qualifiers)
              (translatePattern pattern)
              (map (\ty => translateType (assert_smaller statementNode ty)) typeAnnotation)
              (map (\init => translateLetInitializer (assert_smaller statementNode init)) initializer)
        StatementAssignment (MkAssignmentNode assignmentTarget assignmentOperator assignmentValue) =>
          StatementAssignment $
            MkAssignmentNode
              (translateAssignmentTarget assignmentTarget)
              (translateAstNode assignmentOperator)
              (translateExpression assignmentValue)
        StatementSemiExpression statementExpression =>
          StatementSemiExpression (translateExpression statementExpression)
        StatementExpression statementExpression =>
          StatementExpression (translateExpression statementExpression)
 
translateFunctionBody : Block ResolvedAstPhase -> Block TypedAstPhase
translateFunctionBody (MkAstNode functionBodyAstInfo (MkProvenanceMetadata provenance) (MkBlockNode blockInnerDocs blockStatements finalExpression)) =
  translateNode functionBodyAstInfo (MkProvenanceMetadata provenance) $
    MkBlockNode
      (map translateAstNode blockInnerDocs)
      (map translateStatement blockStatements)
      (map translateExpression finalExpression)

translateItem : ResolvedItem -> TypedItem
translateItem (MkAstNode itemInfo (MkProvenanceMetadata provenance) item) =
  translateNode itemInfo (MkProvenanceMetadata provenance) $
    case item of
      ItemModule declaration => notImplemented __FILE__ {function = "translateItem"} {feature = "ItemModule"}
      ItemUse declaration => notImplemented __FILE__ {function = "translateItem"} {feature = "ItemUse"}
      ItemConst declaration => ItemConst $ translateConstDeclaration declaration
      ItemEnum declaration => notImplemented __FILE__ {function = "translateItem"} {feature = "ItemEnum"}
      ItemQEnum declaration => notImplemented __FILE__ {function = "translateItem"} {feature = "ItemQEnum"}
      ItemStruct declaration => notImplemented __FILE__ {function = "translateItem"} {feature = "ItemStruct"}
      ItemImpl declaration => notImplemented __FILE__ {function = "translateItem"} {feature = "ItemImpl"}
      ItemFunction declaration => ItemFunction $ translateFunctionDeclaration declaration
    where
      translateConstDeclaration : ConstDeclarationNode ResolvedAstPhase -> ConstDeclarationNode TypedAstPhase
      translateConstDeclaration
          (MkConstDeclarationNode
            constDocs
            constVisibility
            (MkAstNode constNameInfo constNameMetadata constNameNode)
            constType
            constValue) =
              MkConstDeclarationNode
                (map translateAstNode constDocs)
                (map translateAstNode constVisibility)
                (translateName (MkAstNode constNameInfo constNameMetadata constNameNode))
                (translateType constType)
                (translateExpression constValue)
      translateFunctionDeclaration : FunctionDeclarationNode ResolvedAstPhase -> FunctionDeclarationNode TypedAstPhase
      translateFunctionDeclaration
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
          ) = MkFunctionDeclarationNode
                (map translateAstNode functionDocs)
                (map translateAttribute functionAttributes)
                (map translateAstNode functionVisibility)
                (map translateAstNode functionConstness)
                (map translateAstNode functionEffect)
                (translateName functionName)
                (map translateFunctionParameter functionParameters)
                (map translateType returnType)
                (map translateAstNode supportClause)
                (map translateContractClause contractClauses)
                (translateFunctionBody functionBody)

translateResolvedSyntax : ResolvedSourceFile -> TypedSourceFile
translateResolvedSyntax (MkAstNode fileInfo (MkProvenanceMetadata provenance) (MkSourceFileNode docs items)) =
  translateNode fileInfo (MkProvenanceMetadata provenance) $
    MkSourceFileNode
      (map translateAstNode docs)
      (map translateItem items)

export
translateAst : TypeTables -> ResolvedSourceFile -> TypedSourceFile
translateAst _ = translateResolvedSyntax


