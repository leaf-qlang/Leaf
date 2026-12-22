module Compiler.Frontend.TypeChecker.Helper

import Compiler.Helper
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Type
import Data.List
import Data.List1
import Data.Maybe
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Syntax.Type
import Compiler.Frontend.Token

%default total

pathReferencedSymbolId : {astPhase : AstPhase} -> Path astPhase -> SymbolId
pathReferencedSymbolId {astPhase = SurfaceAstPhase} _ = unreachable __FILE__ {function = "pathReferencedSymbolId"} {reason = "paths are not yet resolved"}
pathReferencedSymbolId {astPhase = CanonicalAstPhase} _ = unreachable __FILE__ {function = "pathReferencedSymbolId"} {reason = "paths are not yet resolved"}
pathReferencedSymbolId {astPhase = ResolvedAstPhase} resolvedPath = resolvedPath.nodeValue.referencedSymbolId
pathReferencedSymbolId {astPhase = TypedAstPhase} typedPath = typedPath.nodeValue.referencedSymbolId

export
writtenLeafTypeM :  {astPhase : AstPhase} -> Monad m => (resolveLength : Expr astPhase -> m Nat) -> Ty astPhase (Expr astPhase) -> m LeafType
writtenLeafTypeM resolveLength typeAstNode@(MkAstNode _ _ typeNode) =
  case typeNode of
    TyPrimitive primitiveName => pure (LeafPrimitiveType primitiveName)
    TyPath typePath           => pure (LeafNamedType (pathReferencedSymbolId typePath))
    TyUnit                    => pure LeafUnitType
    TyParenthesized innerType => recur innerType
    TyTuple elementTypes      => LeafTupleType <$> traverse recur elementTypes
    TyArray elementType sizeExpression => LeafArrayType <$> recur elementType <*> resolveLength sizeExpression
    TySlice elementType => LeafSliceType <$> recur elementType
    TyReference borrowKind referencedType => quantumUsageFreeReference borrowKind.nodeValue <$> recur referencedType
    TyQualified quantumUsageQualifier qualifiedType => LeafQuantumQualifiedType quantumUsageQualifier.nodeValue <$> recur qualifiedType
    TyFunction functionEffect functionParameters returnType =>
      LeafFunctionType (maybe EffectGeneral (.nodeValue) functionEffect) []
        <$> traverse (\functionTypeParameter => recur functionTypeParameter.nodeValue.parameterType) functionParameters
        <*> maybe (pure LeafUnitType) recur returnType
  where
    recur : Ty astPhase (Expr astPhase) -> m LeafType
    recur nestedType = writtenLeafTypeM resolveLength (assert_smaller typeAstNode nestedType)

||| The number of references in a written type, each counting as one lifetime would in Rust's
||| lifetime elision: a tuple of two references counts two, and so does a reference
||| to a reference (`& &i32`) or a slice of references (`&[&i32]`). The references inside a
||| function type are not counted: as with Rust's function pointer types, they are
||| the function type's own, tied to its calls rather than to the value holding it.
||| Only the shape of the type matters, so array lengths are never evaluated.
export
countReferencesInWrittenType : {astPhase : AstPhase} -> Ty astPhase (Expr astPhase) -> Nat
countReferencesInWrittenType typeAstNode@(MkAstNode _ _ typeNode) =
  case typeNode of
    TyPrimitive primitiveName => 0
    TyPath typePath => 0
    TyUnit => 0
    TyParenthesized innerType => recur innerType
    TyTuple elementTypes => sum (map recur (forget elementTypes))
    TyArray elementType sizeExpression => recur elementType
    TySlice elementType => recur elementType
    TyReference borrowKind referencedType => 1 + recur referencedType
    TyQualified quantumUsageQualifier qualifiedType => recur qualifiedType
    TyFunction functionEffect functionParameters returnType => 0
  where
    recur : Ty astPhase (Expr astPhase) -> Nat
    recur nestedType = countReferencesInWrittenType (assert_smaller typeAstNode nestedType)

export
toInferredType : {astPhase : AstPhase} -> Ty astPhase (Expr astPhase) -> InferredType
toInferredType = maybe TypeNotYetResolved ResolvedType . writtenLeafTypeM literalArrayLength
  where
    literalArrayLength : Expr astPhase -> Maybe Nat
    literalArrayLength (MkAstNode _ _ (ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)))) =
      case (integerLiteralValue rawLiteralText, arrayLengthProblem rawLiteralText) of
        (Just arrayLength, Nothing) => if arrayLength <= usizeMaximum then Just arrayLength else Nothing
        (Just _, Just _) => unreachable __FILE__ {function = "toInferredType"} {reason = "post-parse validation rejects this array length: " ++ rawLiteralText}
        (Nothing, _) => unreachable __FILE__ {function = "toInferredType"} {reason = "the lexer accepted a malformed integer literal: " ++ rawLiteralText}
    literalArrayLength _ = Nothing

||| Check the known slice endpoints in order, then check for a backwards
||| range. Return the exclusive end when known, keeping the written end for
||| diagnostics. Pass B supplies only literal endpoints. During evaluation
||| every written endpoint is known, so only an omitted end needs a default.
export
checkSliceRangeBounds : (indexingSpan : SourceSpan) -> (rangeSpan : SourceSpan) -> (indexedLength : Nat) ->
                        (knownStart : Maybe Nat) -> RangeOperator -> (knownEnd : Maybe Nat) -> Either TypeError (Maybe Nat)
checkSliceRangeBounds indexingSpan rangeSpan indexedLength knownStart rangeOperator knownEnd = do
  for_ knownStart $ \startValue =>
    when (startValue > indexedLength) $
      Left (IndexOutOfBounds (cast startValue) indexedLength indexingSpan)
  case knownEnd of
    Nothing => Right Nothing
    Just endValue => do
      let exclusiveEnd = if rangeOperator == RangeInclusive then S endValue else endValue
      when (exclusiveEnd > indexedLength) $
        Left (IndexOutOfBounds (cast endValue) indexedLength indexingSpan)
      for_ knownStart $ \startValue =>
        when (startValue > exclusiveEnd) $
          Left (BackwardsRange (cast startValue) rangeOperator (cast endValue) rangeSpan)
      Right (Just exclusiveEnd)

export
isEffectAtMost : (effect : FunctionEffect) -> (upperBoundEffect : FunctionEffect) -> Bool
isEffectAtMost EffectClassical  _                = True
isEffectAtMost _                EffectGeneral    = True
isEffectAtMost EffectUncompsafe upperBoundEffect = upperBoundEffect /= EffectClassical
isEffectAtMost EffectUnitary    upperBoundEffect = upperBoundEffect `elem` [EffectUnitary, EffectIsometry, EffectCoisometry]
isEffectAtMost EffectIsometry   upperBoundEffect = upperBoundEffect == EffectIsometry
isEffectAtMost EffectCoisometry upperBoundEffect = upperBoundEffect == EffectCoisometry
isEffectAtMost EffectGeneral    _                = False

||| The greatest lower bound of two effects
export
meetEffects : (leftEffect : FunctionEffect) -> (rightEffect : FunctionEffect) -> FunctionEffect
meetEffects leftEffect rightEffect =
  if isEffectAtMost leftEffect rightEffect then leftEffect
  else if isEffectAtMost rightEffect leftEffect then rightEffect
  else EffectUnitary

||| The least upper bound of two effects
export
joinEffects : (leftEffect : FunctionEffect) -> (rightEffect : FunctionEffect) -> FunctionEffect
joinEffects leftEffect rightEffect =
  if isEffectAtMost leftEffect rightEffect then rightEffect
  else if isEffectAtMost rightEffect leftEffect then leftEffect
  else EffectGeneral
