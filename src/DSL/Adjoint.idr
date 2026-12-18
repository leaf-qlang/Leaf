module DSL.Adjoint

import Data.Fin
import Data.Vect
import DSL.Angle
import DSL.Classical
import DSL.Core
import DSL.Gates

%default total

public export
adjointGateKind : {0 ctx : ClassicalContext} -> GateKind ctx arity -> GateKind ctx arity

-- 1-qbit Clifford + T
adjointGateKind Id    = Id
adjointGateKind X     = X
adjointGateKind Y     = Y
adjointGateKind Z     = Z
adjointGateKind H     = H
adjointGateKind S     = SDG
adjointGateKind SDG   = S
adjointGateKind T     = TDG
adjointGateKind TDG   = T
adjointGateKind SX    = SXDG
adjointGateKind SXDG  = SX

adjointGateKind (RX theta) = RX (negateAngleExpr theta)
adjointGateKind (RY theta) = RY (negateAngleExpr theta)
adjointGateKind (RZ theta) = RZ (negateAngleExpr theta)

-- U-family
adjointGateKind (U  theta phi lambda) =
  U (negateAngleExpr theta) (negateAngleExpr lambda) (negateAngleExpr phi)

adjointGateKind (U1 lambda) =
  U1 (negateAngleExpr lambda)

-- OpenQASM defines U2(φ, λ) as U3(π/2, φ, λ), including its phase.
adjointGateKind (U2 phi lambda) =
  U3 (negateAngleExpr (halfPiAngleExprWithBitWidthOf phi)) (negateAngleExpr lambda) (negateAngleExpr phi)

adjointGateKind (U3 theta phi lambda) =
  U3 (negateAngleExpr theta) (negateAngleExpr lambda) (negateAngleExpr phi)

adjointGateKind (GPHASE theta) = GPHASE (negateAngleExpr theta)

adjointGateKind (P lambda) = P (negateAngleExpr lambda)

-- 2-qbit + 3-qbit: many of these are self-adjoint
adjointGateKind CX    = CX
adjointGateKind CY    = CY
adjointGateKind CZ    = CZ
adjointGateKind CH    = CH
adjointGateKind CS    = CSDG
adjointGateKind CSDG  = CS
adjointGateKind CT    = CTDG
adjointGateKind CTDG  = CT
adjointGateKind CSX   = CSXDG
adjointGateKind CSXDG = CSX

adjointGateKind (CRX theta) = CRX (negateAngleExpr theta)
adjointGateKind (CRY theta) = CRY (negateAngleExpr theta)
adjointGateKind (CRZ theta) = CRZ (negateAngleExpr theta)

adjointGateKind (CU1 lambda) =
  CU1 (negateAngleExpr lambda)
adjointGateKind (CU2 phi lambda) =
  CU3 (negateAngleExpr (halfPiAngleExprWithBitWidthOf phi)) (negateAngleExpr lambda) (negateAngleExpr phi)
adjointGateKind (CU3 theta phi lambda) =
  CU3 (negateAngleExpr theta) (negateAngleExpr lambda) (negateAngleExpr phi)
-- Inverting p(γ-θ/2) on c and ctrl @ U(θ, φ, λ) gives p(-γ+θ/2) on c and
-- ctrl @ U(-θ, -λ, -φ), which is CU(-θ, -λ, -φ, -γ).
adjointGateKind (CU theta phi lambda gamma) =
  CU (negateAngleExpr theta) (negateAngleExpr lambda) (negateAngleExpr phi) (negateAngleExpr gamma)
adjointGateKind (CP lambda) =
  CP (negateAngleExpr lambda)

adjointGateKind SWAP = SWAP
adjointGateKind (RXX theta) = RXX (negateAngleExpr theta)
adjointGateKind (RYY theta) = RYY (negateAngleExpr theta)
adjointGateKind (RZZ theta) = RZZ (negateAngleExpr theta)
adjointGateKind (RZX theta) = RZX (negateAngleExpr theta)

adjointGateKind CCX   = CCX
adjointGateKind CSWAP = CSWAP

adjointGateKind (CallGate definition inverted arguments) =
  CallGate definition (not inverted) arguments

adjointGateKind (Controlled bs inner {hasControls}) =
  Controlled bs (adjointGateKind inner) {hasControls = hasControls}

-- The adjoint acts on the same wires as the gate, so the proof that they are
-- distinct carries over unchanged.
public export
adjointUnitary : {0 ctx : ClassicalContext} -> UnitaryGate ctx n -> UnitaryGate ctx n
adjointUnitary (ApplyGate kind wires {distinct}) = ApplyGate (adjointGateKind kind) wires {distinct = distinct}
