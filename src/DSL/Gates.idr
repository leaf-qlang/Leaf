module DSL.Gates

import Data.Fin
import Data.Vect
import DSL.AngleExpression
import DSL.Core
import public DSL.Wires

%default total

-- A gate is a gate kind applied to the wires it acts on. The kind fixes the
-- number of operand wires, and ApplyGate checks that the wires are distinct,
-- so taking the adjoint of a kind leaves the wires, and their proof, as they are.
--
-- Each angle of a gate has its own bit width, an implicit argument that is
-- kept when the program runs: the serializer reads it to write the angle as an
-- OpenQASM angle[w].
mutual
  public export
  data GateKind : (ctx : ClassicalContext) -> (arity : Nat) -> Type where
    -- 1-qubit (Clifford + T and friends)
    Id    : GateKind ctx 1
    X     : GateKind ctx 1
    Y     : GateKind ctx 1
    Z     : GateKind ctx 1
    H     : GateKind ctx 1
    S     : GateKind ctx 1
    SDG   : GateKind ctx 1
    T     : GateKind ctx 1
    TDG   : GateKind ctx 1
    SX    : GateKind ctx 1
    SXDG  : GateKind ctx 1

    -- Parametric 1-qubit rotations
    RX    : {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> GateKind ctx 1
    RY    : {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> GateKind ctx 1
    RZ    : {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> GateKind ctx 1

    -- OpenQASM 2 primitives / U-family
    -- U(θ, φ, λ)
    U     : {thetaBitWidth, phiBitWidth, lambdaBitWidth : Nat} ->
            AngleExpr ctx thetaBitWidth -> AngleExpr ctx phiBitWidth -> AngleExpr ctx lambdaBitWidth -> GateKind ctx 1
    -- U1(λ)   == U(0, 0, λ)
    U1    : {lambdaBitWidth : Nat} -> AngleExpr ctx lambdaBitWidth -> GateKind ctx 1
    -- U2(φ,λ) == gphase(-(φ+λ+π/2)/2) U(π/2, φ, λ), as in OpenQASM 3
    U2    : {phiBitWidth, lambdaBitWidth : Nat} ->
            AngleExpr ctx phiBitWidth -> AngleExpr ctx lambdaBitWidth -> GateKind ctx 1
    -- U3(θ,φ,λ) == gphase(-(φ+λ+θ)/2) U(θ, φ, λ), as in OpenQASM 3
    U3    : {thetaBitWidth, phiBitWidth, lambdaBitWidth : Nat} ->
            AngleExpr ctx thetaBitWidth -> AngleExpr ctx phiBitWidth -> AngleExpr ctx lambdaBitWidth -> GateKind ctx 1

    -- Global phase e^{iθ} on the whole register. It has no
    -- qubit operands, so a register of any width accepts it.
    GPHASE : {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> GateKind ctx 0

    -- Controlled GPHASE, mirrors the OpenQASM definition of p(λ)
    P     : {lambdaBitWidth : Nat} -> AngleExpr ctx lambdaBitWidth -> GateKind ctx 1

    -- 2-qubit: the control wire, then the target wire
    CX    : GateKind ctx 2
    CY    : GateKind ctx 2
    CZ    : GateKind ctx 2
    CH    : GateKind ctx 2
    CS    : GateKind ctx 2
    CSDG  : GateKind ctx 2
    CT    : GateKind ctx 2
    CTDG  : GateKind ctx 2
    CSX   : GateKind ctx 2
    CSXDG : GateKind ctx 2

    CRX   : {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> GateKind ctx 2
    CRY   : {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> GateKind ctx 2
    CRZ   : {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> GateKind ctx 2

    -- CU1, CU2 and CU3 apply U1, U2 and U3 to the target where the control is
    -- |1>, global phase included. Under the control that phase is a relative
    -- phase on the control, so the angles of CU2 and CU3 repeat every 4 pi,
    -- like those of U2 and U3.
    CU1   : {lambdaBitWidth : Nat} -> AngleExpr ctx lambdaBitWidth -> GateKind ctx 2
    CU2   : {phiBitWidth, lambdaBitWidth : Nat} ->
            AngleExpr ctx phiBitWidth -> AngleExpr ctx lambdaBitWidth -> GateKind ctx 2
    CU3   : {thetaBitWidth, phiBitWidth, lambdaBitWidth : Nat} ->
            AngleExpr ctx thetaBitWidth -> AngleExpr ctx phiBitWidth -> AngleExpr ctx lambdaBitWidth -> GateKind ctx 2
    -- CU(theta, phi, lambda, gamma) is p(gamma - theta/2) on the control, then
    -- ctrl @ U(theta, phi, lambda), as in the body of cu in stdgates.inc.
    CU    : {thetaBitWidth, phiBitWidth, lambdaBitWidth, gammaBitWidth : Nat} ->
            AngleExpr ctx thetaBitWidth -> AngleExpr ctx phiBitWidth -> AngleExpr ctx lambdaBitWidth ->
            AngleExpr ctx gammaBitWidth -> GateKind ctx 2
    CP    : {lambdaBitWidth : Nat} -> AngleExpr ctx lambdaBitWidth -> GateKind ctx 2

    SWAP  : GateKind ctx 2

    -- RXX, RYY, RZZ and RZX are exp(-i theta/2 P (x) Q), with P acting on the
    -- first wire and Q on the second
    RXX   : {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> GateKind ctx 2
    RYY   : {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> GateKind ctx 2
    RZZ   : {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> GateKind ctx 2
    RZX   : {thetaBitWidth : Nat} -> AngleExpr ctx thetaBitWidth -> GateKind ctx 2

    -- 3-qubit: CCX takes its two controls and then its target, CSWAP its
    -- control and then the two wires it swaps
    CCX   : GateKind ctx 3
    CSWAP : GateKind ctx 3

    -- A call of a gate definition, or of its inverse when inverted is True.
    CallGate : {q, w, k : Nat} ->
               (definition : GateDefinition q w k) ->
               (inverted : Bool) ->
               (arguments : Vect q (AngleExpr ctx w)) ->
               GateKind ctx k

    -- Generic controlled wrapper, with at least one control, so that a gate
    -- without controls has a single form: the gate itself. The k control
    -- wires come first, followed by the wires of the inner gate, so nested
    -- controls list the outer controls first.
    Controlled :
      {k : Nat} ->
      (bs : Vect k QState) ->            -- the state of each control wire: 0, 1, +, -, +i, -i
      (inner : GateKind ctx arity) ->    -- original gate
      {auto 0 hasControls : IsSucc k} ->
      GateKind ctx (k + arity)

  public export
  data UnitaryGate : (ctx : ClassicalContext) -> Nat -> Type where
    ApplyGate : {arity : Nat} ->
                (kind : GateKind ctx arity) ->
                (wires : Vect arity (Fin n)) ->
                {auto 0 distinct : AllDistinct wires} ->
                UnitaryGate ctx n

  -- An OpenQASM gate definition lists at least one qubit. Its q angle
  -- parameters share the bit width w.
  public export
  record GateDefinition (q : Nat) (w : Nat) (k : Nat) where
    constructor MkGateDefinition
    name : String
    body : List (UnitaryGate (AngleParameters q w) k)
    {auto 0 hasQubits : IsSucc k}
