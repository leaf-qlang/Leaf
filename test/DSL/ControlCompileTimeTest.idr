module DSL.ControlCompileTimeTest

-- Compile-time checks for DSL.Control and DSL.WireDeletion: wire literals and
-- the decisions the wire-inequality proof hint relies on, the evidence types
-- NotElem, AllDistinct and Disjoint, the hint itself on gate operands, and the
-- deletion of distinct wires from a register. The hint is defined in
-- DSL.Proofs.WireInequality and reaches clients through DSL.Control.
--
-- Each rejection sits in a failing block, which the compiler accepts only if
-- the code inside fails to type check with the expected error. Each rejection
-- is followed by an accepted construction that differs only in the invalid
-- part; the accepted constructions guard against unrelated proof-search
-- failures in the rejection tests.
--
-- Each equation is proved by Refl, so it must hold by evaluation alone; a test
-- also fails if a function it evaluates stops being public export. Selected
-- wrong equations sit in failing blocks to show that Refl does not accept
-- every equation. Expected values are written out in full: Idris may stop
-- reducing when one side of an equation is the name of a top-level definition.
--
-- A broken check stops the test package from compiling; nothing runs at test time.

import Data.Fin
import Data.Maybe
import Data.Vect
import DSL.Circuit
import DSL.Control
import DSL.Core
import DSL.Gates
import DSL.WireDeletion

%default total

-- Wire literals and inequality decisions reduce to concrete values.

-- A literal reduces to the matching Fin constructors.
literalReducesToFinConstructors : natToFinLT {n = 3} 2 = FS (FS FZ)
literalReducesToFinConstructors = Refl

-- Rejects an equation in which a literal reduces to a smaller index.
failing "Mismatch between"
  literalReducesToSmallerIndex : natToFinLT {n = 3} 2 = FS FZ
  literalReducesToSmallerIndex = Refl

-- Rejects a numeric literal equal to the Fin bound.
failing "Can't find an implementation for LTE"
  literalAtRegisterBound : Fin 2
  literalAtRegisterBound = natToFinLT 2

-- Accepts the same literal once it is below the Fin bound.
literalWithinBounds : Fin 3
literalWithinBounds = natToFinLT 2

-- Rejects any numeric literal for the uninhabited type Fin 0.
failing "Can't find an implementation for LTE"
  literalInEmptyRegister : Fin 0
  literalInEmptyRegister = natToFinLT 0

-- Accepts literal 0 for Fin 1, its only inhabitant.
literalInSingleWireRegister : Fin 1
literalInSingleWireRegister = natToFinLT 0

-- decEq decides wire inequality; the proof hint in DSL.Proofs.WireInequality,
-- re-exported through DSL.Control, relies on it reducing in client modules.

-- Deciding equality of different wires returns the inequality proof (No case).
inequalityOfDifferentWiresIsDecided : isNo (decEq (the (Fin 2) 0) 1) = True
inequalityOfDifferentWiresIsDecided = Refl

-- Deciding equality of a repeated wire returns an equality proof (Yes case).
inequalityOfRepeatedWireIsRefuted : isYes (decEq (the (Fin 2) 1) 1) = True
inequalityOfRepeatedWireIsRefuted = Refl

-- Proof constructors must not manufacture evidence for repeated wires.

-- Rejects a proof that a wire is absent from a list containing only itself.
failing "Can't find an implementation for Void"
  wireAbsentFromItself : NotElem (the (Fin 1) 0) [0]
  wireAbsentFromItself = NotThere NotHere

-- Accepts a proof that a wire is absent from a list holding a different wire.
wireAbsentFromSingleOtherWire : NotElem (the (Fin 2) 0) [1]
wireAbsentFromSingleOtherWire = NotThere NotHere

-- Rejects a proof that a wire is absent when it occurs later in the list.
failing "Can't find an implementation for Void"
  wireAbsentFromTailContainingIt : NotElem (the (Fin 2) 0) [1, 0]
  wireAbsentFromTailContainingIt = NotThere (NotThere NotHere)

-- Accepts the same proof shape when no element of the list equals the wire.
wireAbsentFromOtherWires : NotElem (the (Fin 3) 0) [1, 2]
wireAbsentFromOtherWires = NotThere (NotThere NotHere)

-- Rejects a distinctness proof for a vector that repeats a wire.
failing "Can't find an implementation for NotElem"
  repeatedWiresAreDistinct : AllDistinct (the (Vect 2 (Fin 1)) [0, 0])
  repeatedWiresAreDistinct = ADCons %search (ADCons NotHere ADNil)

-- Accepts the same distinctness proof shape for two different wires.
differentWiresAreDistinct : AllDistinct (the (Vect 2 (Fin 2)) [0, 1])
differentWiresAreDistinct = ADCons %search (ADCons NotHere ADNil)

-- Rejects a disjointness proof for two vectors sharing a wire.
failing "Can't find an implementation for NotElem"
  overlappingWiresAreDisjoint : Disjoint (the (Vect 2 (Fin 3)) [0, 1]) [1, 2]
  overlappingWiresAreDisjoint = [%search, %search]

-- Accepts a disjointness proof for two vectors with no wire in common.
separateWiresAreDisjoint : Disjoint (the (Vect 2 (Fin 3)) [0, 1]) [2]
separateWiresAreDisjoint = [%search, %search]

-- The accepted calls must infer every inequality using the production proof
-- hint. Nonzero operands and permutations catch hints that prematurely choose FZ.

-- Accepts CX on distinct nonzero wires in both operand orders.
cxWithDistinctNonzeroWires : List (UnitaryGate [] 3)
cxWithDistinctNonzeroWires = [ApplyGate CX [1, 2], ApplyGate CX [2, 1]]

-- Accepts SWAP of distinct high-index wires in both operand orders.
swapWithDistinctNonzeroWires : List (UnitaryGate [] 5)
swapWithDistinctNonzeroWires = [ApplyGate SWAP [3, 4], ApplyGate SWAP [4, 3]]

-- Accepts Toffoli gates in every wire order, with all three inequalities
-- inferred automatically.
toffoliWirePermutations : List (UnitaryGate [] 3)
toffoliWirePermutations =
  [ApplyGate CCX [0, 1, 2], ApplyGate CCX [0, 2, 1], ApplyGate CCX [1, 0, 2], ApplyGate CCX [1, 2, 0], ApplyGate CCX [2, 0, 1], ApplyGate CCX [2, 1, 0]]

-- Accepts Fredkin gates in every wire order, with all three inequalities
-- inferred automatically.
fredkinWirePermutations : List (UnitaryGate [] 3)
fredkinWirePermutations =
  [ApplyGate CSWAP [0, 1, 2], ApplyGate CSWAP [0, 2, 1], ApplyGate CSWAP [1, 0, 2], ApplyGate CSWAP [1, 2, 0], ApplyGate CSWAP [2, 0, 1], ApplyGate CSWAP [2, 1, 0]]

-- Absence is decidable at the head, deeper in the vector, and in the empty vector.
absenceDecisions : ( isNo (decNotElem (the (Fin 3) 1) [1, 2]) = True
                   , isNo (decNotElem (the (Fin 3) 1) [0, 2, 1]) = True
                   , isYes (decNotElem (the (Fin 3) 1) []) = True )
absenceDecisions = (Refl, Refl, Refl)

-- The decision supplies the erased constructor argument for an unknown measurement vector.
checkedMeasurement : {k : Nat} -> (wires : Vect k (Fin n)) -> Maybe (Circuit [] n n (BitsTy k))
checkedMeasurement wires = case decAllDistinct wires of
  Yes distinct => Just (MeasureMany wires {distinct})
  No _ => Nothing

-- An unsorted measurement succeeds, a nonadjacent duplicate fails, and zero wires are valid.
measurementDecisions :
  ( isJust (checkedMeasurement (the (Vect 3 (Fin 3)) [2, 0, 1])) = True
  , isNothing (checkedMeasurement (the (Vect 3 (Fin 3)) [2, 0, 2])) = True
  , isJust (checkedMeasurement (the (Vect 0 (Fin 0)) [])) = True )
measurementDecisions = (Refl, Refl, Refl)

-- The positive decisions can be passed directly to a generic Controlled gate.
checkedControl : {k, arity : Nat} -> (controls : Vect k (Fin n)) -> Vect k QState -> GateKind [] arity -> (targets : Vect arity (Fin n)) ->
                 Maybe (UnitaryGate [] n)
checkedControl controls states kind targets = case isItSucc k of
  No _ => Nothing
  Yes hasControls => case decAllDistinct (controls ++ targets) of
    No _ => Nothing
    Yes distinct => Just (ApplyGate (Controlled states kind {hasControls}) (controls ++ targets) {distinct})

-- A later outer control colliding with an inner control is rejected. The empty control list is rejected.
nestedControlDecisions :
  ( isNothing (checkedControl {n = 4} [0, 2] [One, Zero] (Controlled [One] X) [2, 3]) = True
  , isJust (checkedControl {n = 4} [0, 1] [One, Zero] (Controlled [One] X) [2, 3]) = True
  , isNothing (checkedControl {n = 1} [] [] X [0]) = True )
nestedControlDecisions = (Refl, Refl, Refl)

-- Nested controls and a two-wire primitive can together use every slot of a
-- register. ApplyGate checks that the four operands are distinct,
-- and proof search finds the same for a measurement of all of them.
measureOperandsOfFullRegisterGate : Circuit [] 4 4 (BitsTy 4)
measureOperandsOfFullRegisterGate =
  MeasureMany (snd (wiresUnitary (the (UnitaryGate [] 4) (ApplyGate (Controlled [One] (Controlled [Zero] CX)) [3, 1, 2, 0]))))

-- deleteAtDistinctWires keeps the other entries in order, for wires listed in any order.

-- Deletes two wires listed in decreasing order.
deleteTwoWiresInDecreasingOrder : deleteAtDistinctWires {n = 2} [2, 0] %search ['a', 'b', 'c', 'd'] = ['b', 'd']
deleteTwoWiresInDecreasingOrder = Refl

-- Rejects an equation that keeps a deleted entry.
failing "Mismatch between"
  deleteTwoWiresKeepingDeletedEntry : deleteAtDistinctWires {n = 2} [2, 0] %search ['a', 'b', 'c', 'd'] = ['a', 'd']
  deleteTwoWiresKeepingDeletedEntry = Refl

-- Deletes three wires listed out of order, so later wires move down past earlier deletions.
deleteThreeWiresOutOfOrder : deleteAtDistinctWires {n = 2} [1, 3, 0] %search ['a', 'b', 'c', 'd', 'e'] = ['c', 'e']
deleteThreeWiresOutOfOrder = Refl

-- Deleting no wire keeps every entry.
deleteNoWire : deleteAtDistinctWires {n = 3} [] %search ['a', 'b', 'c'] = ['a', 'b', 'c']
deleteNoWire = Refl
