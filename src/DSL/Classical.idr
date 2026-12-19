module DSL.Classical

import public Data.List.Elem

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

-- An angle expression of the given bit width: its constants and variables all
-- have that width, which is the width of the OpenQASM angle[w] it is written as.
public export
data AngleExpr : ClassicalContext -> (bitWidth : Nat) -> Type where
  Const : Angle bitWidth -> AngleExpr ctx bitWidth
  Var   : {auto 0 validBitWidth : So (bitWidth >= 32 && bitWidth <= 64)} -> Elem (AngleTy bitWidth) ctx -> AngleExpr ctx bitWidth
  Neg   : AngleExpr ctx bitWidth -> AngleExpr ctx bitWidth
  Add   : AngleExpr ctx bitWidth -> AngleExpr ctx bitWidth -> AngleExpr ctx bitWidth
  Times : Integer -> AngleExpr ctx bitWidth -> AngleExpr ctx bitWidth

public export
negateAngleExpr : AngleExpr ctx bitWidth -> AngleExpr ctx bitWidth
negateAngleExpr (Const theta) = Const (negateAngle theta)
negateAngleExpr (Neg e)       = e
negateAngleExpr e             = Neg e

-- What a def parameter accepts from the caller.
public export
ClassicalArgument : ClassicalContext -> ClassicalType -> Type
ClassicalArgument ctx (AngleTy bitWidth) = AngleExpr ctx bitWidth   -- an angle expression of the parameter's width
ClassicalArgument ctx t                  = Elem t ctx               -- a variable

-- pi/2, as a constant with the bit width of the given angle expression, whose
-- constants and variables carry the proof that the width is valid.
public export
halfPiAngleExprWithBitWidthOf : AngleExpr ctx bitWidth -> AngleExpr ctx bitWidth
halfPiAngleExprWithBitWidthOf (Const theta) = Const (halfPiAngleWithBitWidthOf theta)
halfPiAngleExprWithBitWidthOf (Var {validBitWidth} _) = Const (MkAngle 1 2 Oh Oh Oh Oh validBitWidth)
halfPiAngleExprWithBitWidthOf (Neg angle) = halfPiAngleExprWithBitWidthOf angle
halfPiAngleExprWithBitWidthOf (Add left _) = halfPiAngleExprWithBitWidthOf left
halfPiAngleExprWithBitWidthOf (Times _ angle) = halfPiAngleExprWithBitWidthOf angle

-- The context of a gate body: q angle parameters of width w.
public export
AngleParameters : (q : Nat) -> (w : Nat) -> ClassicalContext
AngleParameters 0     w = []
AngleParameters (S q) w = AngleTy w :: AngleParameters q w
