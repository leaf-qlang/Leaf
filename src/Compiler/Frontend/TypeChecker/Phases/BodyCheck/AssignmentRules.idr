module Compiler.Frontend.TypeChecker.Phases.BodyCheck.AssignmentRules

import Compiler.Helper
import Data.SortedMap

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Operator

%default total

--------------------------------------------------------------------------------
-- Pass B: assignment
--------------------------------------------------------------------------------

||| The type pass B recorded for an expression it has already typed, resolved.
recordedResolvedExpressionType : (typedExpression : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) TcType
recordedResolvedExpressionType typedExpression = do
  checkerState <- get
  case lookup typedExpression.astInfo.nodeId checkerState.inferenceState.expressionTypes of
    Just expressionType => liftInferenceOperationIntoTypeChecker (resolveTcTypeThroughParentReferences expressionType)
    Nothing => unreachable __FILE__ {function = "recordedResolvedExpressionType"} {reason = "an expression on an assignment target's path was not typed before the path"}

mutual
  ||| The reference types a write to an element or a component of `placeObject` goes
  ||| through: every reference around the object, which indexing and tuple indexing read
  ||| through, then the references the object's own place is reached through.
  referenceTypesWrittenThroughToReachPartOf : (placeObject : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) (List TcType)
  referenceTypesWrittenThroughToReachPartOf placeObject = do
    objectType <- recordedResolvedExpressionType placeObject
    referenceTypesToReachObject <- referenceTypesWrittenThroughToReachPlace placeObject
    pure (referenceTypesAround objectType ++ referenceTypesToReachObject)

  ||| The reference types a write to the place an expression names goes through, as in
  ||| Rust's place expressions: an index or a tuple index reaches its place through its
  ||| object, and a dereference through the one reference it dereferences. Any other
  ||| expression, such as a local's name or a call, starts the path, so the references in
  ||| its own type are not written through: `r = s;` writes `r` itself.
  referenceTypesWrittenThroughToReachPlace : (placeExpression : ResolvedExpr) -> StateT TypeCheckerState (Either CheckFailure) (List TcType)
  referenceTypesWrittenThroughToReachPlace (MkAstNode _ _ placeNode) =
    case placeNode of
      ExprIndex indexedObject _ => referenceTypesWrittenThroughToReachPartOf indexedObject
      ExprTupleIndex tupleObject _ => referenceTypesWrittenThroughToReachPartOf tupleObject
      ExprUnary (MkAstNode _ _ UnaryDereference) dereferencedReference => do
        referenceType <- recordedResolvedExpressionType dereferencedReference
        referenceTypesToReachReference <- referenceTypesWrittenThroughToReachPlace dereferencedReference
        pure (referenceType :: referenceTypesToReachReference)
      _ => pure []

||| The reference types a write to an assignment target goes through, once the target and
||| the assigned value are typed.
export
referenceTypesWrittenThroughToReachAssignmentTarget : AssignmentTargetNode ResolvedAstPhase -> StateT TypeCheckerState (Either CheckFailure) (List TcType)
referenceTypesWrittenThroughToReachAssignmentTarget targetNode =
  case targetNode of
    AssignTargetName _ => pure []
    AssignTargetIndex indexedObject _ => referenceTypesWrittenThroughToReachPartOf indexedObject
    AssignTargetTupleIndex tupleObject _ => referenceTypesWrittenThroughToReachPartOf tupleObject
    AssignTargetField _ _ => unreachable __FILE__ {function = "referenceTypesWrittenThroughToReachAssignmentTarget"} {reason = "typing a field target never succeeds"}
    AssignTargetDereference dereferencedReference => do
      referenceType <- recordedResolvedExpressionType dereferencedReference
      referenceTypesToReachReference <- referenceTypesWrittenThroughToReachPlace dereferencedReference
      pure (referenceType :: referenceTypesToReachReference)
