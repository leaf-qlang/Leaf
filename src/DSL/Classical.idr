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

public export
negateAngleExpr : AngleExpr ctx -> AngleExpr ctx
negateAngleExpr (Const theta) = Const (negateAngle theta)
negateAngleExpr (Neg e)       = e
negateAngleExpr e             = Neg e

-- What a def parameter accepts from the caller.
public export
ClassicalArgument : ClassicalContext -> ClassicalType -> Type
ClassicalArgument ctx (AngleTy _) = AngleExpr ctx   -- any angle expression
ClassicalArgument ctx t           = Elem t ctx      -- a variable

-- pi/2, as a constant with the bit width of the given angle expression, Add takes the width of its left operand.
public export
halfPiAngleExprWithBitWidthOf : AngleExpr ctx -> AngleExpr ctx
halfPiAngleExprWithBitWidthOf (Const theta) = Const (halfPiAngleWithBitWidthOf theta)
halfPiAngleExprWithBitWidthOf (Var {w} {validBitWidth} _) = Const (MkAngle 1 2 w Oh Oh Oh Oh validBitWidth)
halfPiAngleExprWithBitWidthOf (Neg angle) = halfPiAngleExprWithBitWidthOf angle
halfPiAngleExprWithBitWidthOf (Add left _) = halfPiAngleExprWithBitWidthOf left
halfPiAngleExprWithBitWidthOf (Times _ angle) = halfPiAngleExprWithBitWidthOf angle

-- The context of a gate body: q angle parameters of width w.
public export
AngleParameters : (q : Nat) -> (w : Nat) -> ClassicalContext
AngleParameters 0     w = []
AngleParameters (S q) w = AngleTy w :: AngleParameters q w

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
