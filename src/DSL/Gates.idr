module DSL.Gates

import Data.Fin
import Data.Vect
import Data.Vect.Quantifiers
import DSL.Core
import public DSL.Control

%default total

public export
prependControlWiresToInnerWires : {k : Nat} -> Vect k (Fin n) -> (m ** Vect m (Fin n)) -> (m ** Vect m (Fin n))
prependControlWiresToInnerWires {k} controlWires inner = (k + fst inner ** controlWires ++ snd inner)

-- angle is the type of the gate angles, such as Angle32 or Angle64 of DSL.Angle.
-- The constructor checks disjointness against the inner gate's complete wire list.
mutual
  public export
  data UnitaryGate : (angle : Type) -> Nat -> Type where
    -- 1-qbit (Clifford + T and friends)
    Id    : (q : Fin n) -> UnitaryGate angle n
    X     : (q : Fin n) -> UnitaryGate angle n
    Y     : (q : Fin n) -> UnitaryGate angle n
    Z     : (q : Fin n) -> UnitaryGate angle n
    H     : (q : Fin n) -> UnitaryGate angle n
    S     : (q : Fin n) -> UnitaryGate angle n
    SDG   : (q : Fin n) -> UnitaryGate angle n
    T     : (q : Fin n) -> UnitaryGate angle n
    TDG   : (q : Fin n) -> UnitaryGate angle n
    SX    : (q : Fin n) -> UnitaryGate angle n
    SXDG  : (q : Fin n) -> UnitaryGate angle n

    -- Parametric 1-qbit rotations
    RX    : angle -> (q : Fin n) -> UnitaryGate angle n
    RY    : angle -> (q : Fin n) -> UnitaryGate angle n
    RZ    : angle -> (q : Fin n) -> UnitaryGate angle n

    -- OpenQASM 2 primitives / U-family
    U     : angle -> angle -> angle -> (q : Fin n) -> UnitaryGate angle n    -- U(θ, φ, λ)
    U1    : angle -> (q : Fin n) -> UnitaryGate angle n                      -- U1(λ)   == U(0, 0, λ)
    U2    : angle -> angle -> (q : Fin n) -> UnitaryGate angle n             -- U2(φ,λ) == gphase(-(φ+λ+π/2)/2) U(π/2, φ, λ), as in OpenQASM 3
    U3    : angle -> angle -> angle -> (q : Fin n) -> UnitaryGate angle n    -- U3(θ,φ,λ) == gphase(-(φ+λ+θ)/2) U(θ, φ, λ), as in OpenQASM 3

    -- Global phase e^{iθ} on the whole register. It has no
    -- qubit operands, so a register of any width accepts it.
    GPHASE : angle -> UnitaryGate angle n

    -- Controlled GPHASE, mirrors the OpenQASM definition of p(λ)
    P     : angle -> (q : Fin n) -> UnitaryGate angle n

    -- 2-qbit (with a proof that control ≠ target)
    CX    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n
    CY    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n
    CZ    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n
    CH    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n
    CS    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n
    CSDG  : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n
    CT    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n
    CTDG  : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n
    CSX   : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n
    CSXDG : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n

    CRX   : angle -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n
    CRY   : angle -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n
    CRZ   : angle -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n

    -- CU1, CU2 and CU3 apply U1, U2 and U3 to t where c is |1⟩, global phase
    -- included. Under the control that phase is a relative phase on c, so the
    -- angles of CU2 and CU3 repeat every 4π, like those of U2 and U3.
    CU1   : angle -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n
    CU2   : angle -> angle -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n
    CU3   : angle -> angle -> angle -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n
    CU    : angle -> angle -> angle -> angle -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n
    CP    : angle -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate angle n

    SWAP  : (a,b : Fin n) -> {auto 0 neq : Not (a = b)} -> UnitaryGate angle n

    -- RXX, RYY, RZZ and RZX are exp(-iθ/2 P⊗Q), with P acting on a and Q on b
    RXX   : angle -> (a,b : Fin n) -> {auto 0 neq : Not (a = b)} -> UnitaryGate angle n
    RYY   : angle -> (a,b : Fin n) -> {auto 0 neq : Not (a = b)} -> UnitaryGate angle n
    RZZ   : angle -> (a,b : Fin n) -> {auto 0 neq : Not (a = b)} -> UnitaryGate angle n
    RZX   : angle -> (a,b : Fin n) -> {auto 0 neq : Not (a = b)} -> UnitaryGate angle n

    -- 3-qbit (all distinct)
    CCX   : (c1,c2,t : Fin n)
          -> {auto 0 d12 : Not (c1 = c2)}
          -> {auto 0 d1t : Not (c1 = t)}
          -> {auto 0 d2t : Not (c2 = t)}
          -> UnitaryGate angle n
    CSWAP : (c,a,b : Fin n)
          -> {auto 0 ab  : Not (a = b)}
          -> {auto 0 ca  : Not (c = a)}
          -> {auto 0 cb  : Not (c = b)}
          -> UnitaryGate angle n

    -- Generic controlled wrapper, with at least one control, so that a gate
    -- without controls has a single form: the gate itself.
    Controlled :
      {k : Nat} ->
      (cs : Vect k (Fin n)) ->           -- control wires
      (bs : Vect k QState) ->            -- control wires polarities: 0, 1, +, -, +i, -i
      (inner : UnitaryGate angle n) ->   -- original gate
      {auto 0 hasControls : IsSucc k} ->
      {auto 0 distinct : AllDistinct cs} ->
      {auto 0 disjoint : Disjoint cs (snd (wiresUnitary inner))} ->
      UnitaryGate angle n

  public export
  wiresUnitary : UnitaryGate angle n -> (m ** Vect m (Fin n))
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
  wiresUnitary (Controlled controlWires _ inner) =
    prependControlWiresToInnerWires controlWires (wiresUnitary inner)
