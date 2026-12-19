module DSL.Classical

-- Variables in a classical context are represented by Elem proofs.
import public Data.List.Elem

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

-- The context of a gate body: q angle parameters of width w.
public export
AngleParameters : (q : Nat) -> (w : Nat) -> ClassicalContext
AngleParameters 0     w = []
AngleParameters (S q) w = AngleTy w :: AngleParameters q w
