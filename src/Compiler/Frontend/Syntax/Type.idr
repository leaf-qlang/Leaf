module Compiler.Frontend.Syntax.Type

import Control.Applicative.Const
import Control.Monad.Identity
import Data.List1
import Compiler.Frontend.Token
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Operator

%default total

--------------------------------------------------------------------------------
-- Written type syntax
--------------------------------------------------------------------------------
-- Represents types exactly as the USER WROTE THEM: annotations on lets,
-- parameters, fields, returns, casts. No inference, no checking, no
-- canonicalization -- `[i32; 2 + 2]` stays `2 + 2`, it does not become 4.
--
-- Breaking the Ty/Expr module cycle:
--
--   * a type can contain an expression   ([T; N] -- N is written as an
--     expression; that it must be CONST is a semantic check, not syntax)
--   * an expression can contain a type   (casts `e as T`, typed lets)
--
-- Rather than making the modules mutually recursive, `TyNode` is
-- parameterized over the expression type used for array sizes. Expr.idr
-- ties the knot:
--
--   SurfaceTy : Type
--   SurfaceTy = Ty SurfaceAstPhase SurfaceExpr
--
-- The parameter does NOT leak beyond that point: every module downstream of
-- Expr.idr (Stmt, Contract, Decl, ...) uses the concrete SurfaceTy alias and
-- never mentions arraySizeExprType.
--
-- Representable examples:
--
--   qbit                          TyPrimitive
--   Person                         TyPath
--   my_module::Config              TyPath
--   ()                             TyUnit
--   (i32, f64)                     TyTuple
--   (qbit,)                       TyTuple (one element; trailing comma)
--   [i32; 2 + 2]                   TyArray
--   &[i32]  &mut [i32]             TyReference around TySlice
--   &qbit                         TyReference
--   affine qbit                   TyQualified
--   unitary fn(qs: [qbit; 4], target: qbit) -> ([qbit; 4], qbit)
--                                  TyFunction
--
-- Semantic rules that are deliberately REPRESENTABLE here and rejected later,
-- with the relevant spans available for diagnostics:
--
--   * `&mut qbit` / `&mut [qbit]`   -- mut is never written on qbit refs
--   * `[T; N]` with non-const N       -- const-ness of the size expression
--   * `[T; 3i8]`  `[T; 256u8]`        -- a literal array length with a signed
--                                        suffix, or too large for its suffix
--
-- `linear [qbit; 2]` and `affine (qbit, qbit)` are representable too, but
-- the parser never produces them: a quantum usage qualifier applies to a single
-- `qbit`, so collections qualify their elements (`[linear qbit; 2]`).
--------------------------------------------------------------------------------

-- A function-type parameter's name (`qs` in `fn(qs: [qbit; 4]) -> ...`),
-- used by FunctionTypeParameterNode below. Deliberately AstNode-wrapped for
-- a source span (diagnostics still point at the exact written name) but with
-- the SurfaceAstPhase/CanonicalAstPhase payload (NameNode, i.e. spelling
-- only) reused UNCHANGED at every phase -- unlike `Name phase = AstNode
-- phase (NameFor phase)`, which switches to ResolvedNameNode from
-- ResolvedAstPhase onward. See the comment on FunctionTypeParameterNode
-- below for why this name is never resolved to a symbol.
public export
FunctionTypeParameterName : AstPhase -> Type
FunctionTypeParameterName phase = AstNode phase NameNode

mutual

  public export
  data TyNode : (phase : AstPhase) -> (arraySizeExprType : Type) -> Type where

    -- Built-in primitive type name: qbit, qstate, bit, i32, f64, angle64,
    -- param, bool, ... Reuses the lexer's authoritative enumeration.
    TyPrimitive :
         (primitiveName : TypPrimName)
      -> TyNode phase arraySizeExprType

    -- User-defined named type: struct, enum, or qenum, possibly behind a
    -- module path (Person, my_module::Config). Which of those it actually
    -- names is resolution's job; here it is just a written path.
    TyPath :
         (typePath : Path phase)
      -> TyNode phase arraySizeExprType

    -- The unit TYPE `()`. A dedicated constructor: `()` is never an
    -- empty tuple, so TyTuple below cannot represent it (List1 requires at
    -- least one element).
    TyUnit :
         TyNode phase arraySizeExprType

    -- A parenthesized type `(T)`. Kept explicit in the surface AST because
    -- Leaf has one-element tuple types `(T,)`: with both in the grammar,
    -- `(T)` and `(T,)` differ by a single token, and diagnostics like
    -- "help: `(T)` is a parenthesized type, not a 1-tuple -- add a trailing
    -- comma" need the written form. Discarded during canonicalization, so only
    -- the surface phase has it.
    TyParenthesized :
         (innerType : AstNode SurfaceAstPhase (TyNode SurfaceAstPhase arraySizeExprType))
      -> TyNode SurfaceAstPhase arraySizeExprType

    -- Tuple type with AT LEAST one element: (i32, f64), (qbit,).
    -- The List1 shape makes a zero-element tuple type unrepresentable --
    -- that source form is TyUnit. Whether the user wrote a trailing comma
    -- is only semantically visible in the one-element case, where it is
    -- the entire difference between TyTuple and TyParenthesized.
    TyTuple :
         (elementTypes : List1 (AstNode phase (TyNode phase arraySizeExprType)))
      -> TyNode phase arraySizeExprType

    -- Fixed-size array type [T; N]. The size is stored as a WRITTEN
    -- EXPRESSION (integer literal, `2 + 2`, a named constant N, ...);
    -- requiring it to be a const expression is a later pass's check.
    TyArray :
         (elementType    : AstNode phase (TyNode phase arraySizeExprType))
      -> (sizeExpression : arraySizeExprType)
      -> TyNode phase arraySizeExprType

    -- Slice type [T]. In well-formed Leaf source this only occurs behind a
    -- reference (&[T], &mut [T]) -- as TyReference wrapping TySlice -- but
    -- the AST does not enforce "slices only behind references"; a bare
    -- `[T]` annotation is a semantic (sizedness) error with a good span.
    TySlice :
         (elementType : AstNode phase (TyNode phase arraySizeExprType))
      -> TyNode phase arraySizeExprType

    -- Reference type: &T or &mut T, reusing BorrowKind so shared-vs-mutable
    -- is spelled once for both expressions and types. The borrow kind is
    -- located so "`mut` is never written on a qbit reference" can point at
    -- the `&mut` itself rather than the whole type. A reference borrows its
    -- referent without owning it, so the referent never holds a quantum usage
    -- qualifier at an owned position: the parser rejects one written directly
    -- after `&` (`&affine qbit`), post-parse validation one nested deeper
    -- (`&[linear qbit]`), and desugaring inserts none.
    TyReference :
         (borrowKind     : AstNode phase BorrowKind)
      -> (referencedType : AstNode phase (TyNode phase arraySizeExprType))
      -> TyNode phase arraySizeExprType

    -- Quantum usage-qualified type: linear qbit, affine qbit. Exactly one
    -- qualifier, located so diagnostics can point at the keyword. `scratch`
    -- is unrepresentable here: it describes cleanup at the end of a binding's
    -- scope and is only valid on `let` bindings. The parser accepts only
    -- `qbit` after the qualifier, so it rejects a second qualifier
    -- (`linear affine qbit`) and a qualified collection (`linear [qbit; 2]`,
    -- `affine (qbit, qbit)`) at the span of the token following it.
    TyQualified :
         (quantumUsageQualifier : AstNode phase QuantumUsageQualifier)
      -> (qualifiedType      : AstNode phase (TyNode phase arraySizeExprType))
      -> TyNode phase arraySizeExprType

    -- Function type, as used for higher-order parameters:
    --
    --   unitary fn(qs: [qbit; 4], target: qbit) -> ([qbit; 4], qbit)
    --
    -- The effect is optional exactly as on declarations: `Nothing` means no
    -- qualifier written, `Just` a located EffectGeneral means the user
    -- explicitly wrote `general`. The return type is optional: `Nothing`
    -- means no `->` was written, distinct from an explicit `-> ()`.
    TyFunction :
         (functionEffect     : Maybe (AstNode phase FunctionEffect))
      -> (functionParameters : List (AstNode phase (FunctionTypeParameterNode phase arraySizeExprType)))
      -> (returnType         : Maybe (AstNode phase (TyNode phase arraySizeExprType)))
      -> TyNode phase arraySizeExprType

  -- One parameter inside a FUNCTION TYPE: `qs: [qbit; 4]`. The name is
  -- required because every function-type parameter in the spec is written
  -- name-first; if Leaf ever admits Rust-style anonymous fn-type parameters
  -- (fn(i32) -> i32), this becomes `Maybe (FunctionTypeParameterName phase)`
  -- -- a one-line change.
  -- Distinct from the (richer) declaration-side parameter in Decl.idr, which
  -- additionally carries doc comments and mutability.
  --
  -- parameterName is deliberately NOT `Name phase`: it stays plain written
  -- text (`FunctionTypeParameterName phase`, defined below) at EVERY AST
  -- phase, instead of gaining a resolved SymbolId from ResolvedAstPhase
  -- onward the way an ordinary Name phase does. A function-type parameter
  -- name is documentation only, exactly like the optional names in Rust's
  -- own `fn(i32)` vs `fn(x: i32)` function-pointer types:
  --
  --   * it is never itself in scope -- nothing in the grammar can write an
  --     occurrence that refers back to it;
  --   * it does not correspond to any runtime binding a caller supplies by
  --     name (call sites pass positional arguments);
  --   * `fn(x: i32) -> i32` and `fn(y: i32) -> i32` must be the very same
  --     type, so the name cannot be part of the type's identity either.
  --
  -- Resolving it would force minting a SymbolId for an identifier with no
  -- possible occurrence to resolve to it, and answering questions the rest
  -- of the design has no good answer for: which ScopeKind would host it (no
  -- existing kind models "the parameter list of a function TYPE" as opposed
  -- to a function DECLARATION's FunctionScope), and what declaringScope a
  -- symbol with no real lexical home would even record. Leaving it
  -- unresolved sidesteps all of that -- see ASTData.idr's SymbolKind, which
  -- correspondingly has no case for it.
  public export
  record FunctionTypeParameterNode (phase : AstPhase) (arraySizeExprType : Type) where
    constructor MkFunctionTypeParameterNode
    parameterName : FunctionTypeParameterName phase
    parameterType : AstNode phase (TyNode phase arraySizeExprType)

--------------------------------------------------------------------------------
-- AST-wrapped type
--------------------------------------------------------------------------------
-- Expr.idr / AST.idr tie the knot by instantiating `arraySizeExprType` with the
-- located expression type at the same phase:
--
--   SurfaceTy : Type
--   SurfaceTy = Ty SurfaceAstPhase SurfaceExpr
--------------------------------------------------------------------------------

public export
Ty : (phase : AstPhase) -> (arraySizeExprType : Type) -> Type
Ty phase arraySizeExprType = AstNode phase (TyNode phase arraySizeExprType)

--------------------------------------------------------------------------------
-- Owned positions
--------------------------------------------------------------------------------
-- The parts of a type that a quantum usage qualifier (`linear`, `affine`)
-- applies to. Post-parse validation and desugaring both use this, so they
-- agree on where a qualifier may be written and where one is inserted.
--
-- A type's OWNED POSITIONS are its qbits, each either unqualified (`qbit`)
-- or with its quantum usage qualifier (`affine qbit`, a TyQualified), found by
-- entering parentheses, tuples, arrays and slices. Nothing else is entered:
--
--   * a reference borrows its referent, so the referent is not owned and
--     holds no quantum usage qualifier (see TyReference)
--   * a function type's parameters and result belong to the function's
--     calls, not to the value the type describes
--
--   (qbit, i32, [affine qbit; 2], &qbit, fn(q: qbit))
--     owned positions: `qbit`, `affine qbit`
--------------------------------------------------------------------------------

-- Applies `visitOwnedPosition` to every owned position, rebuilding the type around the results.
traverseOwnedPositions :
     {0 phase : AstPhase}
  -> {0 arraySizeExprType : Type}
  -> Applicative f
  => (visitOwnedPosition : Ty phase arraySizeExprType -> f (Ty phase arraySizeExprType))
  -> Ty phase arraySizeExprType
  -> f (Ty phase arraySizeExprType)
traverseOwnedPositions visitOwnedPosition typeAstNode@(MkAstNode typeInfo metadata typeNode) =
  case typeNode of
    TyPrimitive TypPrimQbit => visitOwnedPosition typeAstNode
    TyQualified _ _ => visitOwnedPosition typeAstNode
    TyParenthesized innerType => rebuildWithSameNodeInfo . TyParenthesized <$> recur innerType
    TyTuple elementTypes => rebuildWithSameNodeInfo . TyTuple <$> traverse recur elementTypes
    TyArray elementType sizeExpression =>
      rebuildWithSameNodeInfo . (\traversedElementType => TyArray traversedElementType sizeExpression) <$> recur elementType
    TySlice elementType => rebuildWithSameNodeInfo . TySlice <$> recur elementType
    _ => pure typeAstNode
  where
    rebuildWithSameNodeInfo : TyNode phase arraySizeExprType -> Ty phase arraySizeExprType
    rebuildWithSameNodeInfo = MkAstNode typeInfo metadata

    recur : Ty phase arraySizeExprType -> f (Ty phase arraySizeExprType)
    recur nestedType = traverseOwnedPositions visitOwnedPosition (assert_smaller typeAstNode nestedType)

||| Every owned position of a type, in source order.
export
ownedPositions : Ty phase arraySizeExprType -> List (Ty phase arraySizeExprType)
ownedPositions = runConst . traverseOwnedPositions (\ownedPosition => MkConst [ownedPosition])

||| Rewrites every owned position of a type.
export
mapOwnedPositions :
     (Ty phase arraySizeExprType -> Ty phase arraySizeExprType)
  -> Ty phase arraySizeExprType
  -> Ty phase arraySizeExprType
mapOwnedPositions rewritePosition = runIdentity . traverseOwnedPositions (Id . rewritePosition)

||| The quantum usage qualifier written at an owned position, if any.
export
positionQualifier : Ty phase arraySizeExprType -> Maybe (AstNode phase QuantumUsageQualifier)
positionQualifier (MkAstNode _ _ (TyQualified quantumUsageQualifier _)) = Just quantumUsageQualifier
positionQualifier _ = Nothing
