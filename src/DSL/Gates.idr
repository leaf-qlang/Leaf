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

-- The constructor checks disjointness against the inner gate's complete wire list.
mutual
  public export
  data UnitaryGate : Nat -> Type where
    -- 1-qbit (Clifford + T and friends)
    Id    : (q : Fin n) -> UnitaryGate n
    X     : (q : Fin n) -> UnitaryGate n
    Y     : (q : Fin n) -> UnitaryGate n
    Z     : (q : Fin n) -> UnitaryGate n
    H     : (q : Fin n) -> UnitaryGate n
    S     : (q : Fin n) -> UnitaryGate n
    SDG   : (q : Fin n) -> UnitaryGate n
    T     : (q : Fin n) -> UnitaryGate n
    TDG   : (q : Fin n) -> UnitaryGate n
    SX    : (q : Fin n) -> UnitaryGate n
    SXDG  : (q : Fin n) -> UnitaryGate n

    -- Parametric 1-qbit rotations
    RX    : Radians -> (q : Fin n) -> UnitaryGate n
    RY    : Radians -> (q : Fin n) -> UnitaryGate n
    RZ    : Radians -> (q : Fin n) -> UnitaryGate n

    -- OpenQASM 2 primitives / U-family
    U     : Radians -> Radians -> Radians -> (q : Fin n) -> UnitaryGate n      -- U(θ, φ, λ)
    U1    : Radians -> (q : Fin n) -> UnitaryGate n                            -- U1(λ)   == U(0, 0, λ)
    U2    : Radians -> Radians -> (q : Fin n) -> UnitaryGate n                 -- U2(φ,λ) == gphase(-(φ+λ+π/2)/2) U(π/2, φ, λ), as in OpenQASM 3
    U3    : Radians -> Radians -> Radians -> (q : Fin n) -> UnitaryGate n      -- U3(θ,φ,λ) == gphase(-(φ+λ+θ)/2) U(θ, φ, λ), as in OpenQASM 3

    -- 2-qbit (with a proof that control ≠ target)
    CX    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate n
    CY    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate n
    CZ    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate n
    CH    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate n
    CS    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate n
    CSDG  : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate n
    CT    : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate n
    CTDG  : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate n
    CSX   : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate n
    CSXDG : (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate n

    CRX   : Radians -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate n
    CRY   : Radians -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate n
    CRZ   : Radians -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate n
    CU1   : Radians -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate n
    CU2   : Radians -> Radians -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate n
    CU3   : Radians -> Radians -> Radians -> (c,t : Fin n) -> {auto 0 neq : Not (c = t)} -> UnitaryGate n

    SWAP  : (a,b : Fin n) -> {auto 0 neq : Not (a = b)} -> UnitaryGate n
    RXX   : Radians -> (a,b : Fin n) -> {auto 0 neq : Not (a = b)} -> UnitaryGate n
    RYY   : Radians -> (a,b : Fin n) -> {auto 0 neq : Not (a = b)} -> UnitaryGate n
    RZZ   : Radians -> (a,b : Fin n) -> {auto 0 neq : Not (a = b)} -> UnitaryGate n
    RZX   : Radians -> (a,b : Fin n) -> {auto 0 neq : Not (a = b)} -> UnitaryGate n

    -- 3-qbit (all distinct)
    CCX   : (c1,c2,t : Fin n)
          -> {auto 0 d12 : Not (c1 = c2)}
          -> {auto 0 d1t : Not (c1 = t)}
          -> {auto 0 d2t : Not (c2 = t)}
          -> UnitaryGate n
    CSWAP : (c,a,b : Fin n)
          -> {auto 0 ab  : Not (a = b)}
          -> {auto 0 ca  : Not (c = a)}
          -> {auto 0 cb  : Not (c = b)}
          -> UnitaryGate n

    -- Generic controlled wrapper
    Controlled :
      {k : Nat} ->
      (cs : Vect k (Fin n)) ->           -- control wires
      (bs : Vect k QState) ->            -- control wires polarities: 0, 1, +, -, +i, -i
      (inner : UnitaryGate n) ->         -- original gate
      {auto 0 distinct : AllDistinct cs} ->
      {auto 0 disjoint : Disjoint cs (snd (wiresUnitary inner))} ->
      UnitaryGate n

  public export
  wiresUnitary : UnitaryGate n -> (m ** Vect m (Fin n))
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
  wiresUnitary (SWAP a b)                = (2 ** [a, b])
  wiresUnitary (RXX _ a b)               = (2 ** [a, b])
  wiresUnitary (RYY _ a b)               = (2 ** [a, b])
  wiresUnitary (RZZ _ a b)               = (2 ** [a, b])
  wiresUnitary (RZX _ a b)               = (2 ** [a, b])
  wiresUnitary (CCX c1 c2 t)             = (3 ** [c1, c2, t])
  wiresUnitary (CSWAP c a b)             = (3 ** [c, a, b])
  wiresUnitary (Controlled controlWires _ inner) =
    prependControlWiresToInnerWires controlWires (wiresUnitary inner)

||| Move the controls of every nested layer below `outer` into one layer. Each
||| step separates the existing disjointness evidence and keeps the states in
||| the same order as the wires.
public export
gatherControlLayers : {k : Nat} -> (outer : Vect k (Fin n)) -> Vect k QState ->
  (gate : UnitaryGate n) -> (0 distinct : AllDistinct outer) ->
  (0 disjoint : Disjoint outer (snd (wiresUnitary gate))) -> UnitaryGate n
gatherControlLayers outer outerStates (Controlled more moreStates gate {distinct = moreDistinct} {disjoint = moreDisjoint})
                    outerDistinct outerDisjoint =
  gatherControlLayers (outer ++ more) (outerStates ++ moreStates) gate
    (allDistinctAppend outerDistinct moreDistinct (fst (splitDisjointOnAppend more outerDisjoint)))
    (snd (splitDisjointOnAppend more outerDisjoint) ++ moreDisjoint)
gatherControlLayers outer outerStates gate distinct disjoint = Controlled outer outerStates gate {distinct} {disjoint}

||| Coalesce all outer control layers into one.
public export
flattenUnitaryControls : UnitaryGate n -> UnitaryGate n
flattenUnitaryControls (Controlled controls states inner {distinct} {disjoint}) =
  gatherControlLayers controls states inner distinct disjoint
flattenUnitaryControls gate = gate

--------------------------------------------------------------------------------
-- Flattening control layers
--------------------------------------------------------------------------------

0 consPreservesEquality : {0 first : a} -> {rest : Vect n a} -> {other : Vect m a} ->
  rest ~=~ other -> first :: rest ~=~ first :: other
consPreservesEquality Refl = Refl

0 appendIsAssociative : (first : Vect a t) -> (second : Vect b t) -> (third : Vect c t) ->
  (first ++ second) ++ third ~=~ first ++ (second ++ third)
appendIsAssociative [] second third = Refl
appendIsAssociative (value :: rest) second third = consPreservesEquality (appendIsAssociative rest second third)

-- Equal wire vectors have equal lengths, since their types mention the lengths.
0 wireListsEqual : {firstWires : Vect firstCount (Fin n)} -> {secondWires : Vect secondCount (Fin n)} ->
  firstWires ~=~ secondWires -> the (m ** Vect m (Fin n)) (firstCount ** firstWires) = (secondCount ** secondWires)
wireListsEqual Refl = Refl

-- Prepending two control lists one after the other is prepending their concatenation.
0 prependingControlsTwice : (outer : Vect k (Fin n)) -> (more : Vect j (Fin n)) -> (inner : (m ** Vect m (Fin n))) ->
  prependControlWiresToInnerWires (outer ++ more) inner =
    prependControlWiresToInnerWires outer (prependControlWiresToInnerWires more inner)
prependingControlsTwice outer more (count ** wires) = wireListsEqual (appendIsAssociative outer more wires)

||| Gathering control layers keeps every operand, in order: the outer controls,
||| then the nested controls, then the primitive gate's operands.
export
0 gatheringControlsPreservesWires : {k : Nat} -> (outer : Vect k (Fin n)) -> (states : Vect k QState) ->
  (gate : UnitaryGate n) -> (0 distinct : AllDistinct outer) -> (0 disjoint : Disjoint outer (snd (wiresUnitary gate))) ->
  wiresUnitary (gatherControlLayers outer states gate distinct disjoint) =
    prependControlWiresToInnerWires outer (wiresUnitary gate)
gatheringControlsPreservesWires outer states (Controlled more moreStates gate {distinct = moreDistinct} {disjoint = moreDisjoint})
                                outerDistinct outerDisjoint =
  trans (gatheringControlsPreservesWires (outer ++ more) (states ++ moreStates) gate _ _)
        (prependingControlsTwice outer more (wiresUnitary gate))
gatheringControlsPreservesWires outer states (Id q) _ _ = Refl
gatheringControlsPreservesWires outer states (X q) _ _ = Refl
gatheringControlsPreservesWires outer states (Y q) _ _ = Refl
gatheringControlsPreservesWires outer states (Z q) _ _ = Refl
gatheringControlsPreservesWires outer states (H q) _ _ = Refl
gatheringControlsPreservesWires outer states (S q) _ _ = Refl
gatheringControlsPreservesWires outer states (SDG q) _ _ = Refl
gatheringControlsPreservesWires outer states (T q) _ _ = Refl
gatheringControlsPreservesWires outer states (TDG q) _ _ = Refl
gatheringControlsPreservesWires outer states (SX q) _ _ = Refl
gatheringControlsPreservesWires outer states (SXDG q) _ _ = Refl
gatheringControlsPreservesWires outer states (RX _ q) _ _ = Refl
gatheringControlsPreservesWires outer states (RY _ q) _ _ = Refl
gatheringControlsPreservesWires outer states (RZ _ q) _ _ = Refl
gatheringControlsPreservesWires outer states (U _ _ _ q) _ _ = Refl
gatheringControlsPreservesWires outer states (U1 _ q) _ _ = Refl
gatheringControlsPreservesWires outer states (U2 _ _ q) _ _ = Refl
gatheringControlsPreservesWires outer states (U3 _ _ _ q) _ _ = Refl
gatheringControlsPreservesWires outer states (CX c t) _ _ = Refl
gatheringControlsPreservesWires outer states (CY c t) _ _ = Refl
gatheringControlsPreservesWires outer states (CZ c t) _ _ = Refl
gatheringControlsPreservesWires outer states (CH c t) _ _ = Refl
gatheringControlsPreservesWires outer states (CS c t) _ _ = Refl
gatheringControlsPreservesWires outer states (CSDG c t) _ _ = Refl
gatheringControlsPreservesWires outer states (CT c t) _ _ = Refl
gatheringControlsPreservesWires outer states (CTDG c t) _ _ = Refl
gatheringControlsPreservesWires outer states (CSX c t) _ _ = Refl
gatheringControlsPreservesWires outer states (CSXDG c t) _ _ = Refl
gatheringControlsPreservesWires outer states (CRX _ c t) _ _ = Refl
gatheringControlsPreservesWires outer states (CRY _ c t) _ _ = Refl
gatheringControlsPreservesWires outer states (CRZ _ c t) _ _ = Refl
gatheringControlsPreservesWires outer states (CU1 _ c t) _ _ = Refl
gatheringControlsPreservesWires outer states (CU2 _ _ c t) _ _ = Refl
gatheringControlsPreservesWires outer states (CU3 _ _ _ c t) _ _ = Refl
gatheringControlsPreservesWires outer states (SWAP a b) _ _ = Refl
gatheringControlsPreservesWires outer states (RXX _ a b) _ _ = Refl
gatheringControlsPreservesWires outer states (RYY _ a b) _ _ = Refl
gatheringControlsPreservesWires outer states (RZZ _ a b) _ _ = Refl
gatheringControlsPreservesWires outer states (RZX _ a b) _ _ = Refl
gatheringControlsPreservesWires outer states (CCX c1 c2 t) _ _ = Refl
gatheringControlsPreservesWires outer states (CSWAP c a b) _ _ = Refl

||| Flattening changes how controls are grouped, never which wires a gate uses.
export
0 flatteningControlsPreservesWires : (gate : UnitaryGate n) -> wiresUnitary (flattenUnitaryControls gate) = wiresUnitary gate
flatteningControlsPreservesWires (Controlled controls states inner {distinct} {disjoint}) =
  gatheringControlsPreservesWires controls states inner distinct disjoint
flatteningControlsPreservesWires (Id q) = Refl
flatteningControlsPreservesWires (X q) = Refl
flatteningControlsPreservesWires (Y q) = Refl
flatteningControlsPreservesWires (Z q) = Refl
flatteningControlsPreservesWires (H q) = Refl
flatteningControlsPreservesWires (S q) = Refl
flatteningControlsPreservesWires (SDG q) = Refl
flatteningControlsPreservesWires (T q) = Refl
flatteningControlsPreservesWires (TDG q) = Refl
flatteningControlsPreservesWires (SX q) = Refl
flatteningControlsPreservesWires (SXDG q) = Refl
flatteningControlsPreservesWires (RX _ q) = Refl
flatteningControlsPreservesWires (RY _ q) = Refl
flatteningControlsPreservesWires (RZ _ q) = Refl
flatteningControlsPreservesWires (U _ _ _ q) = Refl
flatteningControlsPreservesWires (U1 _ q) = Refl
flatteningControlsPreservesWires (U2 _ _ q) = Refl
flatteningControlsPreservesWires (U3 _ _ _ q) = Refl
flatteningControlsPreservesWires (CX c t) = Refl
flatteningControlsPreservesWires (CY c t) = Refl
flatteningControlsPreservesWires (CZ c t) = Refl
flatteningControlsPreservesWires (CH c t) = Refl
flatteningControlsPreservesWires (CS c t) = Refl
flatteningControlsPreservesWires (CSDG c t) = Refl
flatteningControlsPreservesWires (CT c t) = Refl
flatteningControlsPreservesWires (CTDG c t) = Refl
flatteningControlsPreservesWires (CSX c t) = Refl
flatteningControlsPreservesWires (CSXDG c t) = Refl
flatteningControlsPreservesWires (CRX _ c t) = Refl
flatteningControlsPreservesWires (CRY _ c t) = Refl
flatteningControlsPreservesWires (CRZ _ c t) = Refl
flatteningControlsPreservesWires (CU1 _ c t) = Refl
flatteningControlsPreservesWires (CU2 _ _ c t) = Refl
flatteningControlsPreservesWires (CU3 _ _ _ c t) = Refl
flatteningControlsPreservesWires (SWAP a b) = Refl
flatteningControlsPreservesWires (RXX _ a b) = Refl
flatteningControlsPreservesWires (RYY _ a b) = Refl
flatteningControlsPreservesWires (RZZ _ a b) = Refl
flatteningControlsPreservesWires (RZX _ a b) = Refl
flatteningControlsPreservesWires (CCX c1 c2 t) = Refl
flatteningControlsPreservesWires (CSWAP c a b) = Refl

||| True for a Controlled wrapper, False for a primitive gate.
public export
isControlledGate : UnitaryGate n -> Bool
isControlledGate (Controlled _ _ _) = True
isControlledGate _ = False

||| At most one layer of controls: a Controlled gate does not directly wrap another.
public export
0 ControlLayersAreFlat : UnitaryGate n -> Type
ControlLayersAreFlat (Controlled _ _ inner) = So (not (isControlledGate inner))
ControlLayersAreFlat _ = ()

export
0 gatheredControlsAreFlat : {k : Nat} -> (outer : Vect k (Fin n)) -> (states : Vect k QState) ->
  (gate : UnitaryGate n) -> (0 distinct : AllDistinct outer) -> (0 disjoint : Disjoint outer (snd (wiresUnitary gate))) ->
  ControlLayersAreFlat (gatherControlLayers outer states gate distinct disjoint)
gatheredControlsAreFlat outer states (Controlled more moreStates gate) _ _ =
  gatheredControlsAreFlat (outer ++ more) (states ++ moreStates) gate _ _
gatheredControlsAreFlat outer states (Id q) _ _ = Oh
gatheredControlsAreFlat outer states (X q) _ _ = Oh
gatheredControlsAreFlat outer states (Y q) _ _ = Oh
gatheredControlsAreFlat outer states (Z q) _ _ = Oh
gatheredControlsAreFlat outer states (H q) _ _ = Oh
gatheredControlsAreFlat outer states (S q) _ _ = Oh
gatheredControlsAreFlat outer states (SDG q) _ _ = Oh
gatheredControlsAreFlat outer states (T q) _ _ = Oh
gatheredControlsAreFlat outer states (TDG q) _ _ = Oh
gatheredControlsAreFlat outer states (SX q) _ _ = Oh
gatheredControlsAreFlat outer states (SXDG q) _ _ = Oh
gatheredControlsAreFlat outer states (RX _ q) _ _ = Oh
gatheredControlsAreFlat outer states (RY _ q) _ _ = Oh
gatheredControlsAreFlat outer states (RZ _ q) _ _ = Oh
gatheredControlsAreFlat outer states (U _ _ _ q) _ _ = Oh
gatheredControlsAreFlat outer states (U1 _ q) _ _ = Oh
gatheredControlsAreFlat outer states (U2 _ _ q) _ _ = Oh
gatheredControlsAreFlat outer states (U3 _ _ _ q) _ _ = Oh
gatheredControlsAreFlat outer states (CX c t) _ _ = Oh
gatheredControlsAreFlat outer states (CY c t) _ _ = Oh
gatheredControlsAreFlat outer states (CZ c t) _ _ = Oh
gatheredControlsAreFlat outer states (CH c t) _ _ = Oh
gatheredControlsAreFlat outer states (CS c t) _ _ = Oh
gatheredControlsAreFlat outer states (CSDG c t) _ _ = Oh
gatheredControlsAreFlat outer states (CT c t) _ _ = Oh
gatheredControlsAreFlat outer states (CTDG c t) _ _ = Oh
gatheredControlsAreFlat outer states (CSX c t) _ _ = Oh
gatheredControlsAreFlat outer states (CSXDG c t) _ _ = Oh
gatheredControlsAreFlat outer states (CRX _ c t) _ _ = Oh
gatheredControlsAreFlat outer states (CRY _ c t) _ _ = Oh
gatheredControlsAreFlat outer states (CRZ _ c t) _ _ = Oh
gatheredControlsAreFlat outer states (CU1 _ c t) _ _ = Oh
gatheredControlsAreFlat outer states (CU2 _ _ c t) _ _ = Oh
gatheredControlsAreFlat outer states (CU3 _ _ _ c t) _ _ = Oh
gatheredControlsAreFlat outer states (SWAP a b) _ _ = Oh
gatheredControlsAreFlat outer states (RXX _ a b) _ _ = Oh
gatheredControlsAreFlat outer states (RYY _ a b) _ _ = Oh
gatheredControlsAreFlat outer states (RZZ _ a b) _ _ = Oh
gatheredControlsAreFlat outer states (RZX _ a b) _ _ = Oh
gatheredControlsAreFlat outer states (CCX c1 c2 t) _ _ = Oh
gatheredControlsAreFlat outer states (CSWAP c a b) _ _ = Oh

||| Flattening leaves at most one layer of controls.
export
0 flattenedControlsAreFlat : (gate : UnitaryGate n) -> ControlLayersAreFlat (flattenUnitaryControls gate)
flattenedControlsAreFlat (Controlled controls states inner {distinct} {disjoint}) =
  gatheredControlsAreFlat controls states inner distinct disjoint
flattenedControlsAreFlat (Id q) = ()
flattenedControlsAreFlat (X q) = ()
flattenedControlsAreFlat (Y q) = ()
flattenedControlsAreFlat (Z q) = ()
flattenedControlsAreFlat (H q) = ()
flattenedControlsAreFlat (S q) = ()
flattenedControlsAreFlat (SDG q) = ()
flattenedControlsAreFlat (T q) = ()
flattenedControlsAreFlat (TDG q) = ()
flattenedControlsAreFlat (SX q) = ()
flattenedControlsAreFlat (SXDG q) = ()
flattenedControlsAreFlat (RX _ q) = ()
flattenedControlsAreFlat (RY _ q) = ()
flattenedControlsAreFlat (RZ _ q) = ()
flattenedControlsAreFlat (U _ _ _ q) = ()
flattenedControlsAreFlat (U1 _ q) = ()
flattenedControlsAreFlat (U2 _ _ q) = ()
flattenedControlsAreFlat (U3 _ _ _ q) = ()
flattenedControlsAreFlat (CX c t) = ()
flattenedControlsAreFlat (CY c t) = ()
flattenedControlsAreFlat (CZ c t) = ()
flattenedControlsAreFlat (CH c t) = ()
flattenedControlsAreFlat (CS c t) = ()
flattenedControlsAreFlat (CSDG c t) = ()
flattenedControlsAreFlat (CT c t) = ()
flattenedControlsAreFlat (CTDG c t) = ()
flattenedControlsAreFlat (CSX c t) = ()
flattenedControlsAreFlat (CSXDG c t) = ()
flattenedControlsAreFlat (CRX _ c t) = ()
flattenedControlsAreFlat (CRY _ c t) = ()
flattenedControlsAreFlat (CRZ _ c t) = ()
flattenedControlsAreFlat (CU1 _ c t) = ()
flattenedControlsAreFlat (CU2 _ _ c t) = ()
flattenedControlsAreFlat (CU3 _ _ _ c t) = ()
flattenedControlsAreFlat (SWAP a b) = ()
flattenedControlsAreFlat (RXX _ a b) = ()
flattenedControlsAreFlat (RYY _ a b) = ()
flattenedControlsAreFlat (RZZ _ a b) = ()
flattenedControlsAreFlat (RZX _ a b) = ()
flattenedControlsAreFlat (CCX c1 c2 t) = ()
flattenedControlsAreFlat (CSWAP c a b) = ()
