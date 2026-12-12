module DSL.Classical

import public Data.List.Elem

import Control.Function
import DSL.Angle

%default total

public export
data ClassicalType =
  UnitTy
  | BitTy
  | BitsTy Nat     -- Nat is the number of bits
  | AngleTy Nat    -- Nat w represents an angle mod 4π, written with bit width w

public export
ClassicalContext : Type
ClassicalContext = List ClassicalType

public export
data AngleExpr : ClassicalContext -> Type where
  Const : Angle -> AngleExpr ctx
  Var   : {w : Nat} -> {auto 0 validBitWidth : So (w >= 32 && w <= 64)} -> Elem (AngleTy w) ctx -> AngleExpr ctx
  Neg   : AngleExpr ctx -> AngleExpr ctx
  Add   : AngleExpr ctx -> AngleExpr ctx -> AngleExpr ctx
  Times : Integer -> AngleExpr ctx -> AngleExpr ctx

-- `ContextExtension ctx extended` proves that `extended` is `ctx` with zero or
-- more variables bound after it, innermost first. For given contexts there is
-- at most one proof, so automatic search cannot pick a wrong one.
public export
data ContextExtension : (ctx : ClassicalContext) -> (extended : ClassicalContext) -> Type where
  ExtendedByNothing : ContextExtension ctx ctx
  ExtendedByOneMoreVariable : ContextExtension ctx extended -> ContextExtension ctx (newType :: extended)

-- A variable keeps pointing at the same value in every extension of the
-- context it was bound in: each later binding moves it out by one.
public export
variableInExtendedContext : ContextExtension ctx extended -> Elem t ctx -> Elem t extended
variableInExtendedContext ExtendedByNothing variable = variable
variableInExtendedContext (ExtendedByOneMoreVariable extension) variable =
  There (variableInExtendedContext extension variable)

public export
contextExtensionDepth : ContextExtension original extended -> Nat
contextExtensionDepth ExtendedByNothing = 0
contextExtensionDepth (ExtendedByOneMoreVariable extension) = S (contextExtensionDepth extension)

export
0 variableExtensionIsInjective : (extension : ContextExtension original extended) ->
  (left, right : Elem t original) ->
  variableInExtendedContext extension left = variableInExtendedContext extension right -> left = right
variableExtensionIsInjective ExtendedByNothing left right equalPositions = equalPositions
variableExtensionIsInjective (ExtendedByOneMoreVariable extension) left right equalPositions =
  variableExtensionIsInjective extension left right (injective equalPositions)

export
0 variablePositionAfterExtension : (extension : ContextExtension original extended) ->
  (variable : Elem t original) -> elemToNat (variableInExtendedContext extension variable) =
                                  contextExtensionDepth extension + elemToNat variable
variablePositionAfterExtension ExtendedByNothing variable = Refl
variablePositionAfterExtension (ExtendedByOneMoreVariable extension) variable =
  cong S (variablePositionAfterExtension extension variable)
