module DSL.Adjoint

import Data.Fin
import Data.Vect
import Data.Vect.Quantifiers
import DSL.Angle
import DSL.Control
import DSL.Core
import DSL.Gates

%default total

mutual
  public export
  adjointUnitary : Int4PiAngle angle => UnitaryGate angle n -> UnitaryGate angle n

  -- 1-qbit Clifford + T
  adjointUnitary (Id q)    = Id q
  adjointUnitary (X q)     = X q
  adjointUnitary (Y q)     = Y q
  adjointUnitary (Z q)     = Z q
  adjointUnitary (H q)     = H q
  adjointUnitary (S q)     = SDG q
  adjointUnitary (SDG q)   = S q
  adjointUnitary (T q)     = TDG q
  adjointUnitary (TDG q)   = T q
  adjointUnitary (SX q)    = SXDG q
  adjointUnitary (SXDG q)  = SX q

  adjointUnitary (RX theta q) = RX (negateAngle theta) q
  adjointUnitary (RY theta q) = RY (negateAngle theta) q
  adjointUnitary (RZ theta q) = RZ (negateAngle theta) q

  -- U-family
  adjointUnitary (U  theta phi lambda q) =
    U (negateAngle theta) (negateAngle lambda) (negateAngle phi) q

  adjointUnitary (U1 lambda q) =
    U1 (negateAngle lambda) q

  -- OpenQASM defines U2(φ, λ) as U3(π/2, φ, λ), including its phase.
  adjointUnitary (U2 phi lambda q) =
    U3 (negateAngle halfPiAngle) (negateAngle lambda) (negateAngle phi) q

  adjointUnitary (U3 theta phi lambda q) =
    U3 (negateAngle theta) (negateAngle lambda) (negateAngle phi) q

  adjointUnitary (GPHASE theta) = GPHASE (negateAngle theta)

  adjointUnitary (P lambda q) = P (negateAngle lambda) q

  -- 2-qbit + 3-qbit: many of these are self-adjoint
  adjointUnitary (CX c t {neq})       = CX c t {neq = neq}
  adjointUnitary (CY c t {neq})       = CY c t {neq = neq}
  adjointUnitary (CZ c t {neq})       = CZ c t {neq = neq}
  adjointUnitary (CH c t {neq})       = CH c t {neq = neq}
  adjointUnitary (CS c t {neq})       = CSDG c t {neq = neq}
  adjointUnitary (CSDG c t {neq})     = CS c t {neq = neq}
  adjointUnitary (CT c t {neq})       = CTDG c t {neq = neq}
  adjointUnitary (CTDG c t {neq})     = CT c t {neq = neq}
  adjointUnitary (CSX c t {neq})      = CSXDG c t {neq = neq}
  adjointUnitary (CSXDG c t {neq})    = CSX c t {neq = neq}

  adjointUnitary (CRX theta c t {neq}) =
    CRX (negateAngle theta) c t {neq = neq}
  adjointUnitary (CRY theta c t {neq}) =
    CRY (negateAngle theta) c t {neq = neq}
  adjointUnitary (CRZ theta c t {neq}) =
    CRZ (negateAngle theta) c t {neq = neq}

  adjointUnitary (CU1 lambda c t {neq}) =
    CU1 (negateAngle lambda) c t {neq = neq}
  adjointUnitary (CU2 phi lambda c t {neq}) =
    CU3 (negateAngle halfPiAngle) (negateAngle lambda) (negateAngle phi) c t {neq = neq}
  adjointUnitary (CU3 theta phi lambda c t {neq}) =
    CU3 (negateAngle theta) (negateAngle lambda) (negateAngle phi) c t {neq = neq}
  -- Inverting p(γ-θ/2) on c and ctrl @ U(θ, φ, λ) gives p(-γ+θ/2) on c and
  -- ctrl @ U(-θ, -λ, -φ), which is CU(-θ, -λ, -φ, -γ).
  adjointUnitary (CU theta phi lambda gamma c t {neq}) =
    CU (negateAngle theta) (negateAngle lambda) (negateAngle phi) (negateAngle gamma) c t {neq = neq}
  adjointUnitary (CP lambda c t {neq}) =
    CP (negateAngle lambda) c t {neq = neq}

  adjointUnitary (SWAP a b {neq})     = SWAP a b {neq = neq}
  adjointUnitary (RXX theta a b {neq}) =
    RXX (negateAngle theta) a b {neq = neq}
  adjointUnitary (RYY theta a b {neq}) =
    RYY (negateAngle theta) a b {neq = neq}
  adjointUnitary (RZZ theta a b {neq}) =
    RZZ (negateAngle theta) a b {neq = neq}
  adjointUnitary (RZX theta a b {neq}) =
    RZX (negateAngle theta) a b {neq = neq}

  adjointUnitary (CCX c1 c2 t {d12} {d1t} {d2t}) =
    CCX c1 c2 t {d12 = d12} {d1t = d1t} {d2t = d2t}

  adjointUnitary (CSWAP c a b {ab} {ca} {cb}) =
    CSWAP c a b {ab = ab} {ca = ca} {cb = cb}

  adjointUnitary (Controlled cs bs inner {hasControls} {distinct} {disjoint}) =
    Controlled cs bs (adjointUnitary inner)
      {hasControls = hasControls}
      {distinct = distinct}
      {disjoint = rewrite adjointUnitaryPreservesWires inner in disjoint}

  ||| Taking an adjoint preserves every operand, including nested controls.
  public export
  0 adjointUnitaryPreservesWires : Int4PiAngle angle => (gate : UnitaryGate angle n) ->
    wiresUnitary (adjointUnitary gate) = wiresUnitary gate
  adjointUnitaryPreservesWires (Id q) = Refl
  adjointUnitaryPreservesWires (X q) = Refl
  adjointUnitaryPreservesWires (Y q) = Refl
  adjointUnitaryPreservesWires (Z q) = Refl
  adjointUnitaryPreservesWires (H q) = Refl
  adjointUnitaryPreservesWires (S q) = Refl
  adjointUnitaryPreservesWires (SDG q) = Refl
  adjointUnitaryPreservesWires (T q) = Refl
  adjointUnitaryPreservesWires (TDG q) = Refl
  adjointUnitaryPreservesWires (SX q) = Refl
  adjointUnitaryPreservesWires (SXDG q) = Refl
  adjointUnitaryPreservesWires (RX theta q) = Refl
  adjointUnitaryPreservesWires (RY theta q) = Refl
  adjointUnitaryPreservesWires (RZ theta q) = Refl
  adjointUnitaryPreservesWires (U  theta phi lambda q) = Refl
  adjointUnitaryPreservesWires (U1 lambda q) = Refl
  adjointUnitaryPreservesWires (U2 phi lambda q) = Refl
  adjointUnitaryPreservesWires (U3 theta phi lambda q) = Refl
  adjointUnitaryPreservesWires (GPHASE theta) = Refl
  adjointUnitaryPreservesWires (P lambda q) = Refl
  adjointUnitaryPreservesWires (CX c t {neq}) = Refl
  adjointUnitaryPreservesWires (CY c t {neq}) = Refl
  adjointUnitaryPreservesWires (CZ c t {neq}) = Refl
  adjointUnitaryPreservesWires (CH c t {neq}) = Refl
  adjointUnitaryPreservesWires (CS c t {neq}) = Refl
  adjointUnitaryPreservesWires (CSDG c t {neq}) = Refl
  adjointUnitaryPreservesWires (CT c t {neq}) = Refl
  adjointUnitaryPreservesWires (CTDG c t {neq}) = Refl
  adjointUnitaryPreservesWires (CSX c t {neq}) = Refl
  adjointUnitaryPreservesWires (CSXDG c t {neq}) = Refl
  adjointUnitaryPreservesWires (CRX theta c t {neq}) = Refl
  adjointUnitaryPreservesWires (CRY theta c t {neq}) = Refl
  adjointUnitaryPreservesWires (CRZ theta c t {neq}) = Refl
  adjointUnitaryPreservesWires (CU1 lambda c t {neq}) = Refl
  adjointUnitaryPreservesWires (CU2 phi lambda c t {neq}) = Refl
  adjointUnitaryPreservesWires (CU3 theta phi lambda c t {neq}) = Refl
  adjointUnitaryPreservesWires (CU theta phi lambda gamma c t {neq}) = Refl
  adjointUnitaryPreservesWires (CP lambda c t {neq}) = Refl
  adjointUnitaryPreservesWires (SWAP a b {neq}) = Refl
  adjointUnitaryPreservesWires (RXX theta a b {neq}) = Refl
  adjointUnitaryPreservesWires (RYY theta a b {neq}) = Refl
  adjointUnitaryPreservesWires (RZZ theta a b {neq}) = Refl
  adjointUnitaryPreservesWires (RZX theta a b {neq}) = Refl
  adjointUnitaryPreservesWires (CCX c1 c2 t {d12} {d1t} {d2t}) = Refl
  adjointUnitaryPreservesWires (CSWAP c a b {ab} {ca} {cb}) = Refl
  adjointUnitaryPreservesWires (Controlled cs bs inner) =
    cong (prependControlWiresToInnerWires cs) (adjointUnitaryPreservesWires inner)
