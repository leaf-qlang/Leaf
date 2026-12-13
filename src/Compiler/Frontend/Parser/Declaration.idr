module Compiler.Frontend.Parser.Declaration

import Text.Bounds
import Text.Parse.Manual
import Text.Parse.Syntax

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Attribute
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Contract
import Compiler.Frontend.Syntax.Doc
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Type
import Compiler.Frontend.Parser.Block
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Expression
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.RuleTypes
import Compiler.Frontend.Parser.Type

%default total

||| Starts a type in a declaration. Each array length can enter the expression
||| parser on a strict suffix of this type's input.
parseType : Rule True SurfaceTy
parseType nodeId tokens acc =
  parseTypeWithin nodeId tokens (expressionSmaller acc True) acc

||| Starts a function body with a fresh expression entry for its statements and
||| trailing expression.
||| Tested by: `fn empty() {}`.
parseBracedBlock : Rule True SurfaceBlock
parseBracedBlock nodeId tokens acc =
  parseBracedBlockWithin (expressionSmaller acc True) nodeId tokens Same acc

||| Detects an outer documentation comment before a parameter and reports that
||| function outer documentation comments are not supported yet. Otherwise it
||| leaves the token stream untouched and returns no comments.
||| Tested by: `fn f(\n/// docs\nx: i32) {}`.
parseParameterDocComments : Rule False (List SurfaceDocComment)
parseParameterDocComments _ ((B (TokOuterDoc _) bounds) :: _) _ =
  failWithCustomError
    (UnsupportedFeature
      "Documentation comments on function parameters are not yet supported.")
    bounds
parseParameterDocComments nodeId tokens _ =
  Succ0 ([], nodeId) tokens

||| Parses an optional `mut` modifier on a function parameter.
||| Tested by: `fn increment(mut x: i32) -> i32 { x += 1; x }`.
parseParameterMutability : Rule False (Maybe (SurfaceAstNode Mutability))
parseParameterMutability nodeId ((B (TokKw KwMut) bounds) :: remaining) _ =
  let (mutabilityNodeId, nextNodeId) = reserveNodeId nodeId
      mutability = surfaceAstNode
        (MkAstInfo mutabilityNodeId (sourceSpan bounds)) Mutable
   in Succ0 (Just mutability, nextNodeId) remaining
parseParameterMutability nodeId tokens _ =
  Succ0 (Nothing, nodeId) tokens

||| Parses one function parameter, including docs, mutability, name, and type.
||| Tested by: `fn increment(mut x: i32) -> i32 { x += 1; x }`.
parseFunctionParameter : Rule True (SurfaceFunctionParameter)
parseFunctionParameter nodeId tokens acc =
    let (parameterNodeId, nextNodeId) = reserveNodeId nodeId
        Succ0 (parameterDocs, afterDocsNodeId) afterDocs @{docsSuffix} :=
              parseParameterDocComments nextNodeId tokens acc
          | Fail0 parseError => Fail0 parseError
        Succ0 (mutability, afterMutabilityNodeId) afterMutability @{mutabilitySuffix} :=
              parseParameterMutability afterDocsNodeId afterDocs suffixAcc
          | Fail0 parseError => Fail0 parseError
        Succ0 (parameterName, afterNameNodeId) afterName @{nameSuffix} :=
              parseName "parameter name" afterMutabilityNodeId afterMutability suffixAcc
          | Fail0 parseError => Fail0 parseError
        _ :: _ := afterName
          | [] => Fail0 (B EOI NoBounds)
        Succ0 (parameterType, finalNodeId) finalTokens @{typeSuffix} :=
              (exact (TokSym SymColon) *>
                    Text.Parse.Manual.acc (parseType afterNameNodeId)) afterName
          | Fail0 parseError => Fail0 parseError
        parameterSpan =
              mergeSpans
                (parameterStartSpan parameterDocs mutability parameterName)
                parameterType.astInfo.span
        parameter =
              surfaceAstNode
                (MkAstInfo parameterNodeId parameterSpan)
                (NormalParameter parameterDocs mutability parameterName parameterType)
     in Succ0 (parameter, finalNodeId) finalTokens
          @{trans typeSuffix $ trans nameSuffix $ trans mutabilitySuffix docsSuffix}

||| Parses comma-separated function parameters until the closing `)`.
||| Parsed parameters accumulate in a `SnocList`, then become an ordinary list only
||| at the delimiter. The helper consumes both commas and the closing parenthesis;
||| after a comma, parsing continues with another parameter unless the next token
||| is `)`, which accepts a trailing comma.
||| Tested by: `fn add(i: i32, point: (i32, i32)) {}`.
parseFunctionParameterList :
     SnocList (SurfaceFunctionParameter)
  -> Rule True (List (SurfaceFunctionParameter))
parseFunctionParameterList _ _ [] _ = Fail0 (B EOI NoBounds)
parseFunctionParameterList parsedParameters nodeId
    ((B token tokenBounds) :: remaining) acc@(SA recur) =
  if token == TokSym SymRParen
    then Succ0 (parsedParameters <>> [], nodeId) remaining
    else
      case parseFunctionParameter nodeId
             (B token tokenBounds :: remaining) acc of
        Fail0 parseError => Fail0 parseError
        Succ0 (parameter, nextNodeId) afterParameter =>
          case afterParameter of
            [] => Fail0 (B EOI NoBounds)
            (B (TokSym symbol) symbolBounds) :: afterSymbol =>
              if symbol == SymRParen
                then Succ0 (parsedParameters <>> [parameter], nextNodeId) afterSymbol
                else if symbol == SymComma
                  then succT $
                    parseFunctionParameterList (parsedParameters :< parameter)
                      nextNodeId afterSymbol recur
                  else
                    Fail0
                      (B (Expected [",", ")"] (describeToken (TokSym symbol)))
                         symbolBounds)
            (B unexpected unexpectedBounds) :: _ =>
              Fail0
                (B (Expected [",", ")"] (describeToken unexpected)) unexpectedBounds)

||| Parses a function declaration's parenthesized parameter list.
||| Tested by: `fn add(i: i32, point: (i32, i32)) {}`.
parseFunctionParameters : Rule True (List (SurfaceFunctionParameter))
parseFunctionParameters _ [] _ = Fail0 (B EOI NoBounds)
parseFunctionParameters nodeId tokens@(_ :: _) _ =
    (exact (TokSym SymLParen) *> acc (parseFunctionParameterList [<] nodeId)) tokens

||| Parses an optional `-> type` return annotation.
||| Tested by: `fn empty() -> () {}`.
parseOptionalReturnType : Rule False (Maybe SurfaceTy)
parseOptionalReturnType nodeId
    ((B (TokSym SymArrow) _) :: remaining) (SA recur) =
  case succF $ parseType nodeId remaining recur of
    Fail0 parseError => Fail0 parseError
    Succ0 (returnType, nextNodeId) finalTokens =>
      Succ0 (Just returnType, nextNodeId) finalTokens
parseOptionalReturnType nodeId tokens _ =
  Succ0 (Nothing, nodeId) tokens

||| Detects an optional `supports` clause and reports it as unsupported. When no
||| clause is present, it leaves the token stream untouched and returns an empty list.
||| Tested by: `fn f() supports adjoint {}`.
parseOptionalSupportClause : Rule False (List (SurfaceAstNode SupportKind))
parseOptionalSupportClause _ ((B (TokKw KwSupports) bounds) :: _) _ =
  failWithCustomError
    (UnsupportedFeature "Function `supports` clauses are not yet supported.")
    bounds
parseOptionalSupportClause nodeId tokens _ =
  Succ0 ([], nodeId) tokens

||| The shared diagnostic reported for quantum contract clauses.
unsupportedContract :
     Bounds
  -> Res False Token tokens CustomParseError (List SurfaceContractClause, Nat)
unsupportedContract bounds =
  failWithCustomError
    (UnsupportedFeature
      "Quantum contracts `requires` and/or `ensures` are not yet supported.")
    bounds

||| Detects a leading `requires` or `ensures` contract clause and reports quantum
||| contracts as unsupported. Otherwise it leaves the tokens untouched.
||| Tested by: `fn f() requires clean(q) {}` and `fn f() ensures basis(q, X) {}`.
parseContractClauses : Rule False (List SurfaceContractClause)
parseContractClauses _ ((B (TokKw KwRequires) bounds) :: _) _ =
  unsupportedContract bounds
parseContractClauses _ ((B (TokKw KwEnsures) bounds) :: _) _ =
  unsupportedContract bounds
parseContractClauses nodeId tokens _ =
  Succ0 ([], nodeId) tokens

||| Parses a function declaration from its modifiers through parameters, contracts, and body.
||| Modifiers and attributes are supplied by the top-level dispatchers; this function
||| starts immediately after the dispatcher-consumed `fn` token. It reserves the
||| function item node before parsing its children and threads the next free node ID
||| through every optional phase. The final item span starts at `declarationStart`,
||| so preceding attributes, visibility, `const`, or effects are included even though
||| they were parsed by another function.
||| Tested by: `const fn square(x: i64) -> i64 { x * x }`.
export
parseFunctionDeclaration :
    (itemNodeId : NodeId)
  -> (declarationStart : Bounds)
  -> (attributes : List SurfaceAttribute)
  -> (visibility : Maybe (SurfaceAstNode VisibilityQualifier))
  -> (constness : Maybe (SurfaceAstNode FunctionConstness))
  -> (functionEffect : Maybe (SurfaceAstNode FunctionEffect))
  -> Rule True SurfaceItem
parseFunctionDeclaration itemNodeId declarationStart attributes visibility
    constness functionEffect nodeId tokens acc =
  let Succ0 (functionName, afterNameNodeId) afterName :=
            parseName "function name" nodeId tokens acc
        | Fail0 parseError => Fail0 parseError
      Succ0 (functionParameters, afterParametersNodeId) afterParameters :=
            succT $ parseFunctionParameters afterNameNodeId afterName suffixAcc
        | Fail0 parseError => Fail0 parseError
      Succ0 (returnType, afterReturnTypeNodeId) afterReturnType :=
            succT $ parseOptionalReturnType
                      afterParametersNodeId afterParameters suffixAcc
        | Fail0 parseError => Fail0 parseError
      Succ0 (supportClause, afterSupportNodeId) afterSupport :=
            succT $ parseOptionalSupportClause
                      afterReturnTypeNodeId afterReturnType suffixAcc
        | Fail0 parseError => Fail0 parseError
      Succ0 (contractClauses, afterContractsNodeId) afterContracts :=
            succT $ parseContractClauses
                      afterSupportNodeId afterSupport suffixAcc
        | Fail0 parseError => Fail0 parseError
      Succ0 (functionBody, finalNodeId) finalTokens :=
            succT $ parseBracedBlock
                      afterContractsNodeId afterContracts suffixAcc
        | Fail0 parseError => Fail0 parseError
      declaration =
            MkFunctionDeclarationNode
              []                  -- docs
              attributes
              visibility
              constness
              functionEffect
              functionName
              functionParameters
              returnType
              supportClause
              contractClauses
              functionBody
      itemSpan =
            mergeSpans (sourceSpan declarationStart) functionBody.astInfo.span
   in Succ0
        (surfaceAstNode (MkAstInfo itemNodeId itemSpan) (ItemFunction declaration),
         finalNodeId)
        finalTokens

||| Parses a typed constant value declaration after its `const` prefix.
||| Tested by: `const N: i64 = 4;`.
export
parseConstantDeclaration :
    (itemNodeId : NodeId)
  -> (declarationStart : Bounds)
  -> (attributes : List SurfaceAttribute)
  -> (visibility : Maybe (SurfaceAstNode VisibilityQualifier))
  -> Rule True SurfaceItem
parseConstantDeclaration _ declarationStart (_ :: _) _ _ _ _ =
  failWithCustomError
    (ParseErrorWithMessage "Attributes on const declarations are not yet supported.")
    declarationStart
parseConstantDeclaration _ _ [] _ _ [] _ = Fail0 (B EOI NoBounds)
parseConstantDeclaration itemNodeId declarationStart [] visibility nodeId
    ((B token tokenBounds) :: remaining) acc =
  let Succ0 (constName, afterNameNodeId) afterName :=
            parseName "constant name" nodeId
              (B token tokenBounds :: remaining) acc
        | Fail0 parseError => Fail0 parseError
      (B (TokSym SymColon) _) :: afterColon := afterName
        | (B unexpected bounds) :: _ =>
            failWithCustomError
              (ParseErrorWithMessage
                "Expected `:` after constant name, found instead: `\{interpolate unexpected}`.")
              bounds
        | [] => Fail0 (B EOI NoBounds)
      Succ0 (constType, afterTypeNodeId) afterType :=
            succT $ parseType afterNameNodeId afterColon suffixAcc
        | Fail0 parseError => Fail0 parseError
      (B (TokSym SymEq) _) :: afterEquals := afterType
        | (B unexpected bounds) :: _ =>
            failWithCustomError
              (ParseErrorWithMessage
                "Expected `=` in const declaration, found instead: `\{interpolate unexpected}`.")
              bounds
        | [] => Fail0 (B EOI NoBounds)
      Succ0 (constValue, finalNodeId) afterValue :=
            succT $ parseExpression afterTypeNodeId afterEquals suffixAcc
        | Fail0 parseError => Fail0 parseError
      (B (TokSym SymSemi) semiBounds) :: finalTokens := afterValue
        | (B unexpected bounds) :: _ =>
            failWithCustomError
              (ParseErrorWithMessage
                "Expected `;` after const declaration, found instead: `\{interpolate unexpected}`.")
              bounds
        | [] => Fail0 (B EOI NoBounds)
      declaration = MkConstDeclarationNode [] visibility constName constType constValue
   in Succ0
        (surfaceAstNode
          (MkAstInfo itemNodeId (sourceSpan (declarationStart <+> semiBounds)))
          (ItemConst declaration),
         finalNodeId)
        finalTokens
