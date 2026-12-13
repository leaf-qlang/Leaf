module Compiler.Frontend.Parser.Statement

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Syntax.Pattern
import Compiler.Frontend.Syntax.Type
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.Pattern
import Compiler.Frontend.Parser.RuleTypes
import Compiler.Frontend.Parser.Type

%default total

||| Collects quantum-storage qualifiers preceding a `let` pattern.
||| Tested by: `fn allocate() {let scratch linear qs: [qbit; 2] = qalloc(2);}`.
parseLetQualifiers :
     StorageQualifiers
  -> Rule False (List (SurfaceAstNode QuantumStorageQualifier))
parseLetQualifiers qualifiers nodeId
    ((B (TokKw keyword) qualifierBounds) :: remaining) (SA recur) =
  case storageQualifierFromKeyword keyword of
    Just qualifier => consume qualifier
    Nothing => Succ0 (qualifiers.ordered <>> [], nodeId)
      (B (TokKw keyword) qualifierBounds :: remaining) @{Same}
  where
    consume :
         QuantumStorageQualifier
      -> Res False Token
           (B (TokKw keyword) qualifierBounds :: remaining)
           CustomParseError
           (List (SurfaceAstNode QuantumStorageQualifier), Nat)
    consume qualifier =
      let (qualifierNodeId, nextNodeId) = reserveNodeId nodeId
          locatedQualifier = surfaceAstNode
            (MkAstInfo qualifierNodeId (sourceSpan qualifierBounds)) qualifier
       in case addStorageQualifier qualifiers locatedQualifier of
            Left message =>
              failWithCustomError (ParseErrorWithMessage message) qualifierBounds
            Right updated =>
              succF $
                parseLetQualifiers updated nextNodeId remaining recur
parseLetQualifiers qualifiers nodeId tokens _ =
  Succ0 (qualifiers.ordered <>> [], nodeId) tokens @{Same}

||| Builds a let initializer after its `=` or `:=` marker and parses the value.
||| Tested by: `fn compute() {let result := compute_value();}`.
parseLetInitializerValue :
     {0 root : List (Bounded Token)}
  -> InitializerMarker
  -> Bounds
  -> NestedRule True (LetInitializerNode SurfaceAstPhase) root
parseLetInitializerValue markerValue markerBounds smaller nodeId tokens suffix _ =
  let (markerNodeId, nextNodeId) = reserveNodeId nodeId
      marker = surfaceAstNode (MkAstInfo markerNodeId (sourceSpan markerBounds))
                              markerValue
   in case smaller.entry CompleteExpression nextNodeId tokens suffix of
        Fail0 parseError => Fail0 parseError
        Succ0 (initializerValue, finalNodeId) finalTokens =>
          Succ0 (MkLetInitializerNode marker initializerValue, finalNodeId) finalTokens

||| Parses either an ordinary `=` or auto-uncompute `:=` let initializer.
||| Tested by: `fn compute() {let q: qbit := f(q);}`.
parseLetInitializer :
     {0 root : List (Bounded Token)}
  -> NestedRule True (LetInitializerNode SurfaceAstPhase) root
parseLetInitializer _ _ [] _ _ = Fail0 (B EOI NoBounds)
parseLetInitializer smaller nodeId
    ((B (TokSym symbol) bounds) :: remaining) suffix (SA recur) =
  case initializerMarker symbol of
    Just marker =>
      succT $
        parseLetInitializerValue marker bounds smaller nodeId remaining
          (suffixWithinStrict (uncons Same) suffix) recur
    Nothing =>
      Fail0 (B (Expected ["=", ":=", ";"] (describeToken (TokSym symbol))) bounds)
parseLetInitializer _ _ ((B token bounds) :: _) _ _ =
  Fail0 (B (Expected ["=", ":=", ";"] (describeToken token)) bounds)

||| Parses a `let` statement with qualifiers, pattern, optional type, and optional initializer.
||| The phases are deliberately ordered as they appear in source: storage qualifiers,
||| pattern, optional `: type`, then optional `=`/`:=` initializer. A semicolon is
||| always consumed by this function. As in Rust, both the type and the initializer may
||| be omitted (`let x;`), and the binding is then initialized and typed by a later
||| assignment. Malformed punctuation after any completed phase is reported at that token.
||| Tested by:
||| `fn mutable() { let mut x: i32 = 0; x = 5; let mut values = [0, 0]; values[0] = 10; }`.
export
parseLetStatement :
     {0 root : List (Bounded Token)}
  -> NestedRule True SurfaceStatement root
parseLetStatement _ _ [] _ _ = Fail0 (B EOI NoBounds)
parseLetStatement smaller nodeId
    ((B (TokKw KwLet) letBounds) :: remaining) suffix (SA recur) =
  let (statementNodeId, afterStatementNodeId) = reserveNodeId nodeId
      Succ0 (qualifiers, afterQualifiersNodeId) afterQualifiers
            @{qualifiersSuffix} :=
            succT $ parseLetQualifiers emptyStorageQualifiers afterStatementNodeId
              remaining recur
        | Fail0 parseError => Fail0 parseError
      Succ0 (letPattern, afterPatternNodeId) afterPattern @{patternSuffix} :=
            succT $ parsePattern afterQualifiersNodeId afterQualifiers
              (recur @{qualifiersSuffix})
        | Fail0 parseError => Fail0 parseError
      makeLetStatement :
           Maybe SurfaceTy
        -> Maybe (LetInitializerNode SurfaceAstPhase)
        -> Bounds
        -> SurfaceStatement
      makeLetStatement typeAnnotation initializer semiBounds =
        let binding = MkLetBindingNode qualifiers letPattern typeAnnotation initializer
         in surfaceAstNode
              (MkAstInfo statementNodeId
                (sourceSpan (letBounds <+> semiBounds)))
              (StatementLet binding)
   in case afterPattern of
        (B (TokSym SymColon) _) :: afterColon =>
          let 0 afterColonWithin =
                    suffixWithinStrict (uncons patternSuffix) suffix
              Succ0 (typeAnnotation, afterTypeNodeId) afterType @{typeSuffix} :=
                    succT $
                      parseTypeWithin afterPatternNodeId afterColon
                        (rebaseSmaller smaller afterColonWithin)
                        (recur @{uncons patternSuffix})
                | Fail0 parseError => Fail0 parseError
           in case afterType of
                (B (TokSym SymSemi) semiBounds) :: finalTokens =>
                  Succ0
                    (makeLetStatement (Just typeAnnotation) Nothing semiBounds,
                     afterTypeNodeId)
                    finalTokens
                _ =>
                  let Succ0 (initializer, finalNodeId) afterInitializer :=
                            succT $
                              parseLetInitializer smaller afterTypeNodeId afterType
                                (suffixWithinStrict typeSuffix suffix)
                                (recur @{typeSuffix})
                        | Fail0 parseError => Fail0 parseError
                      (B (TokSym SymSemi) semiBounds) :: finalTokens := afterInitializer
                        | (B unexpected bounds) :: _ =>
                            Fail0 (B (Expected [";"] (describeToken unexpected)) bounds)
                        | [] => Fail0 (B EOI NoBounds)
                   in Succ0
                        (makeLetStatement (Just typeAnnotation) (Just initializer) semiBounds,
                         finalNodeId)
                        finalTokens
        (B (TokSym SymSemi) semiBounds) :: finalTokens =>
          Succ0
            (makeLetStatement Nothing Nothing semiBounds, afterPatternNodeId)
            finalTokens
        (B (TokSym symbol) markerBounds) :: afterMarker =>
          case initializerMarker symbol of
            Nothing =>
              Fail0 (B (Expected [":", "=", ":=", ";"] (describeToken (TokSym symbol)))
                markerBounds)
            Just _ =>
              let Succ0 (initializer, finalNodeId) afterInitializer :=
                        succT $
                          parseLetInitializer smaller afterPatternNodeId
                            (B (TokSym symbol) markerBounds :: afterMarker)
                            (suffixWithinStrict patternSuffix suffix)
                            (recur @{patternSuffix})
                  | Fail0 parseError => Fail0 parseError
                  (B (TokSym SymSemi) semiBounds) :: finalTokens := afterInitializer
                    | (B unexpected bounds) :: _ =>
                        Fail0 (B (Expected [";"] (describeToken unexpected)) bounds)
                    | [] => Fail0 (B EOI NoBounds)
               in Succ0
                    (makeLetStatement Nothing (Just initializer) semiBounds,
                     finalNodeId)
                    finalTokens
        (B unexpected bounds) :: _ =>
          Fail0 (B (Expected [":", "=", ":=", ";"] (describeToken unexpected)) bounds)
        [] => Fail0 (B EOI NoBounds)
parseLetStatement _ _ ((B token bounds) :: _) _ _ =
  Fail0 (B (Expected ["let"] (describeToken token)) bounds)

||| Converts a valid target expression plus an assignment operator and value into a statement.
||| Only names, field access, indexing and dereference can become assignment targets. The target
||| is normalized into a dedicated assignment-target AST node before the right-hand
||| expression is parsed. This parser also consumes the required trailing semicolon,
||| so callers resume directly at the next block item.
||| The caller has already consumed and classified the operator, and supplies its
||| bounds together with the tokens that follow it.
||| Tested by: `fn assign() {a[i] = 1; p.x = 2;}`.
export
parseAssignmentStatement :
     {0 root : List (Bounded Token)}
  -> SurfaceExpr
  -> (writtenAssignmentOperator : AssignmentOperator)
  -> (operatorBounds : Bounds)
  -> NestedRule True SurfaceStatement root
parseAssignmentStatement targetExpression writtenAssignmentOperator operatorBounds smaller nodeId
    afterOperator suffix _ =
  case assignmentTargetFromExpression targetExpression of
    Nothing =>
      failWithCustomError
        (ParseErrorWithMessage "Expression is not a valid assignment target.")
        operatorBounds
    Just targetValue =>
      let (statementNodeId, afterStatementNodeId) = reserveNodeId nodeId
          (targetNodeId, afterTargetNodeId) = reserveNodeId afterStatementNodeId
          (operatorNodeId, afterOperatorNodeId) = reserveNodeId afterTargetNodeId
          assignmentTarget = surfaceAstNode
            (MkAstInfo targetNodeId targetExpression.astInfo.span) targetValue
          locatedOperator = surfaceAstNode
            (MkAstInfo operatorNodeId (sourceSpan operatorBounds)) writtenAssignmentOperator
       in case smaller.entry CompleteExpression afterOperatorNodeId afterOperator suffix of
            Fail0 parseError => Fail0 parseError
            Succ0 (assignedValue, finalNodeId) afterValue =>
              case afterValue of
                (B (TokSym SymSemi) semiBounds) :: finalTokens =>
                  let assignment = MkAssignmentNode assignmentTarget locatedOperator assignedValue
                   in Succ0
                        (surfaceAstNode
                          (MkAstInfo statementNodeId
                            (mergeSpans targetExpression.astInfo.span
                              (sourceSpan semiBounds)))
                          (StatementAssignment assignment),
                         finalNodeId)
                        finalTokens
                (B unexpected unexpectedBounds) :: _ =>
                  Fail0 (B (Expected [";"] (describeToken unexpected)) unexpectedBounds)
                [] => Fail0 (B EOI NoBounds)
