module DSL.Gates

import Data.Fin
import Data.Vect
import Data.Vect.Quantifiers
import DSL.Classical
import DSL.Core
import public DSL.Control

%default total

public export
prependControlWiresToInnerWires : {k : Nat} -> Vect k (Fin n) -> (m ** Vect m (Fin n)) -> (m ** Vect m (Fin n))
prependControlWiresToInnerWires {k} controlWires inner = (k + fst inner ** controlWires ++ snd inner)

-- The constructor checks disjointness against the inner gate's complete wire list.
mutual
  public export
  data UnitaryGate : (ctx : ClassicalContext) -> Nat -> Type where
    -- 1-qbit (Clifford + T and friends)
    Id    : (q : Fin n) -> UnitaryGate ctx n
    X     : (q : Fin n) -> UnitaryGate ctx n
    Y     : (q : Fin n) -> UnitaryGate ctx n
    Z     : (q : Fin n) -> UnitaryGate ctx n
    H     : (q : Fin n) -> UnitaryGate ctx n
    S     : (q : Fin n) -> UnitaryGate ctx n
    SDG   : (q : Fin n) -> UnitaryGate ctx n
    T     : (q : Fin n) -> UnitaryGate ctx n
    TDG   : (q : Fin n) -> UnitaryGate ctx n
    SX    : (q : Fin n) -> UnitaryGate ctx n
    SXDG  : (q : Fin n) -> UnitaryGate ctx n

    -- Parametric 1-qbit rotations
    RX    : AngleExpr ctx -> (q : Fin n) -> UnitaryGate ctx n
    RY    : AngleExpr ctx -> (q : Fin n) -> UnitaryGate ctx n
    RZ    : AngleExpr ctx -> (q : Fin n) -> UnitaryGate ctx n

    -- OpenQASM 2 primitives / U-family
    U     : AngleExpr ctx -> AngleExpr ctx -> AngleExpr ctx -> (q : Fin n) -> UnitaryGate ctx n    -- U(θ, φ, λ)
    U1    : AngleExpr ctx -> (q : Fin n) -> UnitaryGate ctx n                                      -- U1(λ)   == U(0, 0, λ)
    U2    : AngleExpr ctx -> AngleExpr ctx -> (q : Fin n) -> UnitaryGate ctx n                     -- U2(φ,λ) == gphase(-(φ+λ+π/2)/2) U(π/2, φ, λ), as in OpenQASM 3
    U3    : AngleExpr ctx -> AngleExpr ctx -> AngleExpr ctx -> (q : Fin n) -> UnitaryGate ctx n    -- U3(θ,φ,λ) == gphase(-(φ+λ+θ)/2) U(θ, φ, λ), as in OpenQASM 3

    -- Global phase e^{iθ} on the whole register. It has no
    -- qubit operands, so a register of any width accepts it.
    GPHASE : AngleExpr ctx -> UnitaryGate ctx n

    -- Controlled GPHASE, mirrors the OpenQASM definition of p(λ)
    P     : AngleExpr ctx -> (q : Fin n) -> UnitaryGate ctx n

    -- 2-qbit (with a proof that control ≠ target)
    CX    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n
    CY    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n
    CZ    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n
    CH    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n
    CS    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n
    CSDG  : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n
    CT    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n
    CTDG  : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n
    CSX   : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n
    CSXDG : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n

    CRX   : AngleExpr ctx -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n
    CRY   : AngleExpr ctx -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n
    CRZ   : AngleExpr ctx -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n

    -- CU1, CU2 and CU3 apply U1, U2 and U3 to t where c is |1⟩, global phase
    -- included. Under the control that phase is a relative phase on c, so the
    -- angles of CU2 and CU3 repeat every 4π, like those of U2 and U3.
    CU1   : AngleExpr ctx -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n
    CU2   : AngleExpr ctx -> AngleExpr ctx -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n
    CU3   : AngleExpr ctx -> AngleExpr ctx -> AngleExpr ctx -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n
    CU    : AngleExpr ctx -> AngleExpr ctx -> AngleExpr ctx -> AngleExpr ctx -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n
    CP    : AngleExpr ctx -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate ctx n

    SWAP  : (a,b : Fin n) -> {auto 0 neq : Not (a = b)} -> UnitaryGate ctx n

    -- RXX, RYY, RZZ and RZX are exp(-iθ/2 P⊗Q), with P acting on a and Q on b
    RXX   : AngleExpr ctx -> (a,b : Fin n) -> {auto 0 neq : Not (a = b)} -> UnitaryGate ctx n
    RYY   : AngleExpr ctx -> (a,b : Fin n) -> {auto 0 neq : Not (a = b)} -> UnitaryGate ctx n
    RZZ   : AngleExpr ctx -> (a,b : Fin n) -> {auto 0 neq : Not (a = b)} -> UnitaryGate ctx n
    RZX   : AngleExpr ctx -> (a,b : Fin n) -> {auto 0 neq : Not (a = b)} -> UnitaryGate ctx n

    -- 3-qbit (all distinct)
    CCX   : (c1,c2,t : Fin n)
          -> {auto 0 d12 : Not (c1 = c2)}
          -> {auto 0 d1t : Not (c1 = t)}
          -> {auto 0 d2t : Not (c2 = t)}
          -> UnitaryGate ctx n
    CSWAP : (c,a,b : Fin n)
          -> {auto 0 ab  : Not (a = b)}
          -> {auto 0 ca  : Not (c = a)}
          -> {auto 0 cb  : Not (c = b)}
          -> UnitaryGate ctx n

    CallGate : {q, w, k : Nat} ->
               (definition : GateDefinition q w k) ->
               (inverted : Bool) ->
               (arguments : Vect q (AngleExpr ctx)) ->
               (wires : Vect k (Fin n)) ->
               {auto 0 distinct : AllDistinct wires} ->
               UnitaryGate ctx n

    -- Generic controlled wrapper, with at least one control, so that a gate
    -- without controls has a single form: the gate itself.
    Controlled :
      {k : Nat} ->
      (cs : Vect k (Fin n)) ->           -- control wires
      (bs : Vect k QState) ->            -- control wires polarities: 0, 1, +, -, +i, -i
      (inner : UnitaryGate ctx n) ->     -- original gate
      {auto 0 hasControls : IsSucc k} ->
      {auto 0 distinct : AllDistinct cs} ->
      {auto 0 disjoint : Disjoint cs (snd (wiresUnitary inner))} ->
      UnitaryGate ctx n

  public export
  record GateDefinition (q : Nat) (w : Nat) (k : Nat) where
    constructor MkGateDefinition
    name : String
    body : List (UnitaryGate (AngleParameters q w) k)

  public export
  wiresUnitary : UnitaryGate ctx n -> (m ** Vect m (Fin n))
  wiresUnitary (Id q)                    = (1 ** [q])
  wiresUnitary (X q)                     = (1 ** [q])
  wiresUnitary (Y q)                     = (1 ** [q])
  wiresUnitary (Z q)                     = (1 ** [q])
  wiresUnitary (H q)                     = (1 ** [q])
  wiresUnitary (S q)                     = (1 ** [q])
  wiresUnitary (SDG q)                   = (1 ** [q])
  wiresUnitary (T q)                     = (1 ** [q])
  wiresUnitary (TDG q)                   = (1 ** [q])
  wiresUnitary (SX q)                    = (1 ** [q])
  wiresUnitary (SXDG q)                  = (1 ** [q])
  wiresUnitary (RX _ q)                  = (1 ** [q])
  wiresUnitary (RY _ q)                  = (1 ** [q])
  wiresUnitary (RZ _ q)                  = (1 ** [q])
  wiresUnitary (U _ _ _ q)               = (1 ** [q])
  wiresUnitary (U1 _ q)                  = (1 ** [q])
  wiresUnitary (U2 _ _ q)                = (1 ** [q])
  wiresUnitary (U3 _ _ _ q)              = (1 ** [q])
  wiresUnitary (GPHASE _)                = (0 ** [])
  wiresUnitary (P _ q)                   = (1 ** [q])
  wiresUnitary (CX c t)                  = (2 ** [c, t])
  wiresUnitary (CY c t)                  = (2 ** [c, t])
  wiresUnitary (CZ c t)                  = (2 ** [c, t])
  wiresUnitary (CH c t)                  = (2 ** [c, t])
  wiresUnitary (CS c t)                  = (2 ** [c, t])
  wiresUnitary (CSDG c t)                = (2 ** [c, t])
  wiresUnitary (CT c t)                  = (2 ** [c, t])
  wiresUnitary (CTDG c t)                = (2 ** [c, t])
  wiresUnitary (CSX c t)                 = (2 ** [c, t])
  wiresUnitary (CSXDG c t)               = (2 ** [c, t])
  wiresUnitary (CRX _ c t)               = (2 ** [c, t])
  wiresUnitary (CRY _ c t)               = (2 ** [c, t])
  wiresUnitary (CRZ _ c t)               = (2 ** [c, t])
  wiresUnitary (CU1 _ c t)               = (2 ** [c, t])
  wiresUnitary (CU2 _ _ c t)             = (2 ** [c, t])
  wiresUnitary (CU3 _ _ _ c t)           = (2 ** [c, t])
  wiresUnitary (CU _ _ _ _ c t)          = (2 ** [c, t])
  wiresUnitary (CP _ c t)                = (2 ** [c, t])
  wiresUnitary (SWAP a b)                = (2 ** [a, b])
  wiresUnitary (RXX _ a b)               = (2 ** [a, b])
  wiresUnitary (RYY _ a b)               = (2 ** [a, b])
  wiresUnitary (RZZ _ a b)               = (2 ** [a, b])
  wiresUnitary (RZX _ a b)               = (2 ** [a, b])
  wiresUnitary (CCX c1 c2 t)             = (3 ** [c1, c2, t])
  wiresUnitary (CSWAP c a b)             = (3 ** [c, a, b])
  wiresUnitary (CallGate {k} _ _ _ wires) = (k ** wires)
  wiresUnitary (Controlled controlWires _ inner) =
    prependControlWiresToInnerWires controlWires (wiresUnitary inner)
