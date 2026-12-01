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

    -- Generic controlled wrapper, with at least one control, so that a gate
    -- without controls has a single form: the gate itself.
    Controlled :
      {k : Nat} ->
      (cs : Vect k (Fin n)) ->           -- control wires
      (bs : Vect k QState) ->            -- control wires polarities: 0, 1, +, -, +i, -i
      (inner : UnitaryGate n) ->         -- original gate
      {auto 0 hasControls : IsSucc k} ->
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

--------------------------------------------------------------------------------
-- Control view
--------------------------------------------------------------------------------

-- A function whose last clause covers every primitive gate, such as
-- isControlledGate, does not reduce on a gate variable. A proof about such a
-- function would have to list every gate constructor. Matching on ControlView
-- leaves two cases instead: controlView lists the constructors once and records
-- what those last clauses give for a primitive gate.

||| Tells a Controlled wrapper apart from a primitive gate. IsControlled carries
||| the wrapper's fields, so a function can match on the view alone.
public export
data ControlView : UnitaryGate n -> Type where
  IsControlled : {controlCount : Nat} -> (controls : Vect controlCount (Fin n)) ->
                 (states : Vect controlCount QState) -> (inner : UnitaryGate n) ->
                 {0 hasControls : IsSucc controlCount} ->
                 {0 distinct : AllDistinct controls} ->
                 {0 disjoint : Disjoint controls (snd (wiresUnitary inner))} ->
                 ControlView (Controlled controls states inner {hasControls} {distinct} {disjoint})
  IsPrimitive : (0 notControlled : So (not (isControlledGate gate))) ->
                (0 primitiveIsFlat : ControlLayersAreFlat gate) ->
                ControlView gate

public export
controlView : (gate : UnitaryGate n) -> ControlView gate
controlView (Controlled controls states inner {hasControls} {distinct} {disjoint}) =
  IsControlled controls states inner {hasControls} {distinct} {disjoint}
controlView (Id _)             = IsPrimitive Oh ()
controlView (X _)              = IsPrimitive Oh ()
controlView (Y _)              = IsPrimitive Oh ()
controlView (Z _)              = IsPrimitive Oh ()
controlView (H _)              = IsPrimitive Oh ()
controlView (S _)              = IsPrimitive Oh ()
controlView (SDG _)            = IsPrimitive Oh ()
controlView (T _)              = IsPrimitive Oh ()
controlView (TDG _)            = IsPrimitive Oh ()
controlView (SX _)             = IsPrimitive Oh ()
controlView (SXDG _)           = IsPrimitive Oh ()
controlView (RX _ _)           = IsPrimitive Oh ()
controlView (RY _ _)           = IsPrimitive Oh ()
controlView (RZ _ _)           = IsPrimitive Oh ()
controlView (U _ _ _ _)        = IsPrimitive Oh ()
controlView (U1 _ _)           = IsPrimitive Oh ()
controlView (U2 _ _ _)         = IsPrimitive Oh ()
controlView (U3 _ _ _ _)       = IsPrimitive Oh ()
controlView (CX _ _)           = IsPrimitive Oh ()
controlView (CY _ _)           = IsPrimitive Oh ()
controlView (CZ _ _)           = IsPrimitive Oh ()
controlView (CH _ _)           = IsPrimitive Oh ()
controlView (CS _ _)           = IsPrimitive Oh ()
controlView (CSDG _ _)         = IsPrimitive Oh ()
controlView (CT _ _)           = IsPrimitive Oh ()
controlView (CTDG _ _)         = IsPrimitive Oh ()
controlView (CSX _ _)          = IsPrimitive Oh ()
controlView (CSXDG _ _)        = IsPrimitive Oh ()
controlView (CRX _ _ _)        = IsPrimitive Oh ()
controlView (CRY _ _ _)        = IsPrimitive Oh ()
controlView (CRZ _ _ _)        = IsPrimitive Oh ()
controlView (CU1 _ _ _)        = IsPrimitive Oh ()
controlView (CU2 _ _ _ _)      = IsPrimitive Oh ()
controlView (CU3 _ _ _ _ _)    = IsPrimitive Oh ()
controlView (SWAP _ _)         = IsPrimitive Oh ()
controlView (RXX _ _ _)        = IsPrimitive Oh ()
controlView (RYY _ _ _)        = IsPrimitive Oh ()
controlView (RZZ _ _ _)        = IsPrimitive Oh ()
controlView (RZX _ _ _)        = IsPrimitive Oh ()
controlView (CCX _ _ _)        = IsPrimitive Oh ()
controlView (CSWAP _ _ _)      = IsPrimitive Oh ()

--------------------------------------------------------------------------------
-- Flattening control layers
--------------------------------------------------------------------------------

-- The functions below match on the view of each gate they unwrap, never on the
-- gate itself, so the proofs about them need one case for a Controlled wrapper
-- and one for a primitive gate. The primitive case comes first in each of them:
-- Idris first splits on an argument that the first clause matches against a
-- constructor. With the Controlled case first, it would fill in the gate as a
-- Controlled pattern and split on the gate, and the primitive case would again
-- not reduce on a gate variable.

||| Appending more controls to a list that has at least one keeps it non-empty.
export
0 appendingKeepsControlsNonEmpty : IsSucc k -> IsSucc (k + j)
appendingKeepsControlsNonEmpty ItIsSucc = ItIsSucc

||| Move the controls of every nested layer below `outer` into one layer. Each
||| step separates the existing disjointness evidence and keeps the states in
||| the same order as the wires.
public export
gatherControlLayers : {k : Nat} -> (outer : Vect k (Fin n)) -> Vect k QState ->
  (gate : UnitaryGate n) -> (0 hasControls : IsSucc k) -> (0 distinct : AllDistinct outer) ->
  (0 disjoint : Disjoint outer (snd (wiresUnitary gate))) -> UnitaryGate n
gatherControlLayers outer outerStates gate hasControls distinct disjoint with (controlView gate)
  gatherControlLayers outer outerStates gate hasControls distinct disjoint | IsPrimitive _ _ =
    Controlled outer outerStates gate {hasControls} {distinct} {disjoint}
  gatherControlLayers outer outerStates _ outerHasControls outerDistinct outerDisjoint
    | IsControlled more moreStates gate {distinct = moreDistinct} {disjoint = moreDisjoint} =
      gatherControlLayers (outer ++ more) (outerStates ++ moreStates) gate
        (appendingKeepsControlsNonEmpty outerHasControls)
        (allDistinctAppend outerDistinct moreDistinct (fst (splitDisjointOnAppend more outerDisjoint)))
        (snd (splitDisjointOnAppend more outerDisjoint) ++ moreDisjoint)

||| Coalesce all outer control layers into one.
public export
flattenUnitaryControls : UnitaryGate n -> UnitaryGate n
flattenUnitaryControls gate with (controlView gate)
  flattenUnitaryControls gate | IsPrimitive _ _ = gate
  flattenUnitaryControls _ | IsControlled controls states inner {hasControls} {distinct} {disjoint} =
    gatherControlLayers controls states inner hasControls distinct disjoint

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
  (gate : UnitaryGate n) -> (0 hasControls : IsSucc k) -> (0 distinct : AllDistinct outer) ->
  (0 disjoint : Disjoint outer (snd (wiresUnitary gate))) ->
  wiresUnitary (gatherControlLayers outer states gate hasControls distinct disjoint) =
    prependControlWiresToInnerWires outer (wiresUnitary gate)
gatheringControlsPreservesWires outer states gate hasControls distinct disjoint with (controlView gate)
  gatheringControlsPreservesWires outer states gate hasControls distinct disjoint | IsPrimitive _ _ = Refl
  gatheringControlsPreservesWires outer states _ outerHasControls outerDistinct outerDisjoint
    | IsControlled more moreStates gate {distinct = moreDistinct} {disjoint = moreDisjoint} =
      trans (gatheringControlsPreservesWires (outer ++ more) (states ++ moreStates) gate _ _ _)
            (prependingControlsTwice outer more (wiresUnitary gate))

||| Flattening changes how controls are grouped, never which wires a gate uses.
export
0 flatteningControlsPreservesWires : (gate : UnitaryGate n) -> wiresUnitary (flattenUnitaryControls gate) = wiresUnitary gate
flatteningControlsPreservesWires gate with (controlView gate)
  flatteningControlsPreservesWires gate | IsPrimitive _ _ = Refl
  flatteningControlsPreservesWires _ | IsControlled controls states inner {hasControls} {distinct} {disjoint} =
    gatheringControlsPreservesWires controls states inner hasControls distinct disjoint

export
0 gatheredControlsAreFlat : {k : Nat} -> (outer : Vect k (Fin n)) -> (states : Vect k QState) ->
  (gate : UnitaryGate n) -> (0 hasControls : IsSucc k) -> (0 distinct : AllDistinct outer) ->
  (0 disjoint : Disjoint outer (snd (wiresUnitary gate))) ->
  ControlLayersAreFlat (gatherControlLayers outer states gate hasControls distinct disjoint)
gatheredControlsAreFlat outer states gate hasControls distinct disjoint with (controlView gate)
  gatheredControlsAreFlat outer states gate hasControls distinct disjoint | IsPrimitive notControlled _ = notControlled
  gatheredControlsAreFlat outer states _ _ _ _ | IsControlled more moreStates gate =
    gatheredControlsAreFlat (outer ++ more) (states ++ moreStates) gate _ _ _

||| Flattening leaves at most one layer of controls.
export
0 flattenedControlsAreFlat : (gate : UnitaryGate n) -> ControlLayersAreFlat (flattenUnitaryControls gate)
flattenedControlsAreFlat gate with (controlView gate)
  flattenedControlsAreFlat gate | IsPrimitive _ primitiveIsFlat = primitiveIsFlat
  flattenedControlsAreFlat _ | IsControlled controls states inner {hasControls} {distinct} {disjoint} =
    gatheredControlsAreFlat controls states inner hasControls distinct disjoint
