module DSL.GatesCompileTimeTest

-- Compile-time checks for DSL.Gates: the wire list of each gate, the control
-- view, and the flattening of control layers. Each test states an equation
-- that must hold by evaluation alone, so Refl proves it while the module is
-- type checked; a test also fails if a function stops being public export.
-- Selected wrong equations sit in failing blocks to show that Refl does not
-- accept every equation. A broken check stops the test package from
-- compiling; nothing runs at test time.
-- Expected values are written out in full: Idris may stop reducing when one
-- side of the equation is the name of a top-level definition.

import Data.Fin
import Data.Vect
import DSL.Core
import DSL.Gates

%default total

-- wiresUnitary computes the wire list checked by the Controlled constructor.

-- A single-wire gate uses exactly its operand, for any wire.
wiresOfSingleWireGate : {n : Nat} -> (q : Fin n) -> wiresUnitary (H q) = (1 ** [q])
wiresOfSingleWireGate q = Refl

-- A two-wire gate lists its control before its target, for any wires.
wiresOfTwoWireGateListControlFirst : {n : Nat} -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} -> wiresUnitary (CX c t) = (2 ** [c, t])
wiresOfTwoWireGateListControlFirst c t = Refl

-- Rejects an equation listing the target of a two-wire gate before its control.
failing "Mismatch between"
  wiresOfTwoWireGateListTargetFirst :
    wiresUnitary (CX {n = 2} 0 1) = (2 ** [1, 0])
  wiresOfTwoWireGateListTargetFirst = Refl

-- SWAP keeps its operands in the order they were given.
wiresOfSwapKeepOperandOrder : {n : Nat} -> (a, b : Fin n) ->
  {auto 0 neq : Not (a = b)} -> wiresUnitary (SWAP a b) = (2 ** [a, b])
wiresOfSwapKeepOperandOrder a b = Refl

-- A Toffoli gate lists both controls and then its target.
wiresOfToffoliListControlsThenTarget : {n : Nat} -> (c1, c2, t : Fin n) ->
  {auto 0 d12 : Not (c1 = c2)} -> {auto 0 d1t : Not (c1 = t)} ->
  {auto 0 d2t : Not (c2 = t)} -> wiresUnitary (CCX c1 c2 t) = (3 ** [c1, c2, t])
wiresOfToffoliListControlsThenTarget c1 c2 t = Refl

-- A Fredkin gate lists its control and then both swap targets.
wiresOfFredkinListControlThenTargets : {n : Nat} -> (c, a, b : Fin n) ->
  {auto 0 ab : Not (a = b)} -> {auto 0 ca : Not (c = a)} ->
  {auto 0 cb : Not (c = b)} -> wiresUnitary (CSWAP c a b) = (3 ** [c, a, b])
wiresOfFredkinListControlThenTargets c a b = Refl

-- An empty control list adds no wires to the inner gate.
wiresOfEmptyControlsAreInnerWires :
  wiresUnitary (the (UnitaryGate 1) (Controlled [] [] (X 0))) = (1 ** [0])
wiresOfEmptyControlsAreInnerWires = Refl

-- Generic controls come first, in order, followed by the inner gate's wires.
wiresOfControlledGateListControlsFirst :
  wiresUnitary (the (UnitaryGate 3) (Controlled [0, 1] [One, Zero] (X 2)))
    = (3 ** [0, 1, 2])
wiresOfControlledGateListControlsFirst = Refl

-- Nested controls are flattened, outer controls first.
wiresOfNestedControlledGateListOuterControlsFirst :
  wiresUnitary (the (UnitaryGate 4) (Controlled [0] [Zero] (Controlled [1] [One] (CX 2 3))))
    = (4 ** [0, 1, 2, 3])
wiresOfNestedControlledGateListOuterControlsFirst = Refl

-- Rejects an equation that omits the wires of a nested Controlled gate.
failing "Mismatch between"
  wiresOfNestedControlledGateOmitInnerControls :
    wiresUnitary (the (UnitaryGate 4) (Controlled [0] [Zero] (Controlled [1] [One] (CX 2 3))))
      = (3 ** [0, 2, 3])
  wiresOfNestedControlledGateOmitInnerControls = Refl

-- controlView tells a Controlled wrapper apart from a primitive gate.

-- A primitive gate is classified as primitive for any wires.
controlViewOfPrimitiveGateIsPrimitive : {n : Nat} -> (c, t : Fin n) ->
  {auto 0 neq : Not (c = t)} -> controlView (CX c t) = IsPrimitive Oh ()
controlViewOfPrimitiveGateIsPrimitive c t = Refl

-- A Controlled wrapper is classified as controlled, with its own controls,
-- states and inner gate.
controlViewOfControlledGateIsControlled :
  controlView (the (UnitaryGate 2) (Controlled [0] [One] (X 1))) = IsControlled [0] [One] (X 1)
controlViewOfControlledGateIsControlled = Refl

-- Only the outer layer of nested controls is unwrapped.
controlViewOfNestedControlledGateUnwrapsOuterLayer :
  controlView (the (UnitaryGate 3) (Controlled [0] [One] (Controlled [1] [Zero] (X 2))))
    = IsControlled [0] [One] (Controlled [1] [Zero] (X 2))
controlViewOfNestedControlledGateUnwrapsOuterLayer = Refl

-- flattenUnitaryControls merges nested control layers into one.

-- Flattening leaves a primitive gate unchanged, for any wire.
flatteningKeepsPrimitiveGate : {n : Nat} -> (q : Fin n) -> flattenUnitaryControls (H q) = H q
flatteningKeepsPrimitiveGate q = Refl

-- Flattening leaves a single control layer unchanged.
flatteningKeepsSingleControlLayer :
  flattenUnitaryControls (the (UnitaryGate 2) (Controlled [0] [One] (X 1))) = Controlled [0] [One] (X 1)
flatteningKeepsSingleControlLayer = Refl

-- Match exactly one wrapper around X so another control layer would fail the test.
singleControlLayerOnX : UnitaryGate n -> Maybe (List (Fin n), List QState, Fin n)
singleControlLayerOnX (Controlled controls states (X target)) = Just (toList controls, toList states, target)
singleControlLayerOnX _ = Nothing

-- Three differently polarized layers become one wrapper with the same ordered controls.
flattenThreeControlLayers :
  singleControlLayerOnX (flattenUnitaryControls
    (Controlled {n = 4} [2] [MinusI] (Controlled [0] [Plus] (Controlled [3] [Zero] (X 1))))) =
    Just ([2, 0, 3], [MinusI, Plus, Zero], 1)
flattenThreeControlLayers = Refl

-- Rejects an equation in which flattening keeps two control layers.
failing "Mismatch between"
  flatteningKeepsTwoControlLayers :
    flattenUnitaryControls (the (UnitaryGate 3) (Controlled [0] [One] (Controlled [1] [Zero] (X 2))))
      = Controlled [0] [One] (Controlled [1] [Zero] (X 2))
  flatteningKeepsTwoControlLayers = Refl

-- A flattened gate has at most one control layer, checked by evaluation.
flattenedNestedGateHasOneControlLayer :
  ControlLayersAreFlat (flattenUnitaryControls (the (UnitaryGate 3) (Controlled [0] [One] (Controlled [1] [Zero] (X 2)))))
flattenedNestedGateHasOneControlLayer = Oh

-- Rejects a nested gate that has not been flattened as having one control layer.
failing "Mismatch between"
  nestedGateHasOneControlLayer :
    ControlLayersAreFlat (the (UnitaryGate 3) (Controlled [0] [One] (Controlled [1] [Zero] (X 2))))
  nestedGateHasOneControlLayer = Oh
