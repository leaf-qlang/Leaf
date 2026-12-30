module Compiler.Frontend.TypeChecker.WrittenTypes

import Compiler.Helper
import Data.List1

import Control.Monad.State
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Syntax.Type

%default total

--------------------------------------------------------------------------------
-- Types as written in the source
--------------------------------------------------------------------------------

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

||| Checks a written type, such as that of a parameter, a result, a constant, a `let`
||| annotation or a cast's target, with every type inside it. A slice type `[T]` has no
||| length known at compile time, so it is UnsizedValue anywhere but directly behind a reference:
||| `&[T]` carries both a pointer to its first element and its length. Only the annotation
||| of a `let _` may be one, which checkLetStatement allows. `affine` is
||| UnsupportedFeature, and a function type whose result holds a reference is
||| AmbiguousReturnedReference when its parameter types hold two or more references.
||| `resolveLength` gives the array lengths in the slice type that an UnsizedValue shows; no
||| other length is evaluated.
export
checkWrittenTypeIsSizedAndSupported : (resolveLength : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) Nat) -> ResolvedTy -> StateT TypeCheckerState (Either CheckFailure) ()
checkWrittenTypeIsSizedAndSupported resolveLength writtenType = walk False writtenType
  where
    walk : (unsizedAllowed : Bool) -> ResolvedTy -> StateT TypeCheckerState (Either CheckFailure) ()
    walk unsizedAllowed typeAstNode@(MkAstNode astInfo metadata typeNode) =
      case typeNode of
        TyPrimitive primitiveName => pure ()
        TyPath typePath => notImplemented __FILE__ {function = "checkWrittenTypeIsSizedAndSupported"} {feature = "structs, enums or qenums"}
        TyUnit => pure ()
        TyTuple elementTypes => traverse_ (\element => walk False (assert_smaller typeNode element)) elementTypes
        TyArray elementType sizeExpression => walk False (assert_smaller typeNode elementType)
        TySlice elementType =>
          if unsizedAllowed
            then walk False (assert_smaller typeNode elementType)
            else do
              leafType <- writtenLeafTypeM resolveLength typeAstNode
              liftTypeError (UnsizedValue (leafTypeToTcType leafType) astInfo.span)
        TyReference borrowKind referencedType => walk True (assert_smaller typeNode referencedType)
        TyQualified (MkAstNode qualifierInfo _ quantumUsageQualifier) qualifiedType =>
          case quantumUsageQualifier of
            QuantumUsageAffine => liftTypeError (UnsupportedFeature "affine" qualifierInfo.span)
            QuantumUsageLinear => walk unsizedAllowed (assert_smaller typeNode qualifiedType)
        -- A result holding a reference borrows from a parameter, chosen by elision as in
        -- Rust; with two or more references in the parameter types, none can be chosen.
        -- With none in them, where Rust rejects the result, it must reach something that
        -- outlives the call, such as a constant: that is pass C's check.
        TyFunction functionEffect functionParameters returnType => do
          traverse_ (\parameter => walk False (assert_smaller typeNode parameter.nodeValue.parameterType)) functionParameters
          traverse_ (\result => walk False (assert_smaller typeNode result)) returnType
          case returnType of
            Nothing => pure ()
            Just writtenResultType =>
              when (countReferencesInWrittenType writtenResultType > 0 &&
                    sum (map (\parameter => countReferencesInWrittenType parameter.nodeValue.parameterType) functionParameters) >= 2) $
                liftTypeError (AmbiguousReturnedReference writtenResultType.astInfo.span)
