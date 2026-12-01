module DSL.CircuitWireLayout

import Control.Function
import Data.Either
import Data.Vect
import public DSL.Circuit
import DSL.CircuitInverse
import DSL.CircuitRenaming
import DSL.Core
import DSL.Gates
import DSL.WireMapping

%default total

||| Track the input labels of physical slots through a circuit. Fresh slots
||| have no input label. Gates change qubit states while keeping the slots.
public export
wireLayoutAfter : Circuit ctx n m t -> Vect n (Maybe label) -> Vect m (Maybe label)
wireLayoutAfter EmptyCircuit layout = layout
wireLayoutAfter (SingleGate _) layout = layout
wireLayoutAfter (Sequence first second) layout = wireLayoutAfter second (wireLayoutAfter first layout)
wireLayoutAfter (Parallel {n1} left right) layout =
  let (leftInput, rightInput) = splitAt n1 layout
  in wireLayoutAfter left leftInput ++ wireLayoutAfter right rightInput
wireLayoutAfter (AllocateQubits states) layout = layout ++ replicate (length states) Nothing
wireLayoutAfter (DiscardQubit wire) layout = deleteAt wire layout
wireLayoutAfter (Reset _) layout = layout
wireLayoutAfter (Measure _) layout = layout
wireLayoutAfter (MeasureArray _) layout = layout
wireLayoutAfter (Bind value body) layout = wireLayoutAfter body (wireLayoutAfter value layout)
wireLayoutAfter (Return _) layout = layout
wireLayoutAfter (ReturnBitTuple _) layout = layout
wireLayoutAfter (ReturnBitArray _) layout = layout

0 splitAppendedLayout : {m : Nat} -> (left : Vect m a) -> (right : Vect n a) ->
  splitAt m (left ++ right) = (left, right)
splitAppendedLayout [] right = Refl
splitAppendedLayout (first :: rest) right = rewrite splitAppendedLayout rest right in Refl

||| Split at the left input width. After both branches run, a right output
||| starts at the left output width, even if either branch allocated or discarded.
export
0 parallelOutputWireOrigin : {n1, m1 : Nat} -> (left : Circuit ctx n1 m1 UnitType) ->
  (right : Circuit ctx n2 m2 UnitType) -> (leftInput : Vect n1 (Maybe label)) ->
  (rightInput : Vect n2 (Maybe label)) -> (wire : Either (Fin m1) (Fin m2)) ->
  index (indexSum wire) (wireLayoutAfter (Parallel left right) (leftInput ++ rightInput)) =
    either (\i => index i (wireLayoutAfter left leftInput)) (\i => index i (wireLayoutAfter right rightInput)) wire
parallelOutputWireOrigin left right leftInput rightInput wire =
  rewrite splitAppendedLayout leftInput rightInput in
  lookupInAppendedRegister (wireLayoutAfter left leftInput) (wireLayoutAfter right rightInput) wire

--------------------------------------------------------------------------------
-- Vector lemmas used below
--------------------------------------------------------------------------------

0 indexReplicate : (position : Fin replicatedCount) -> (value : a) -> index position (replicate replicatedCount value) = value
indexReplicate FZ value = Refl
indexReplicate (FS position) value = indexReplicate position value

0 transitivelyEqual : {0 first : a} -> {0 middle : b} -> {0 last : c} ->
  first ~=~ middle -> middle ~=~ last -> first ~=~ last
transitivelyEqual Refl Refl = Refl

0 appendPreservesEquality : {left : Vect leftWidth t} -> {left' : Vect leftWidth' t} ->
  {right : Vect rightWidth t} -> {right' : Vect rightWidth' t} ->
  left ~=~ left' -> right ~=~ right' -> left ++ right ~=~ left' ++ right'
appendPreservesEquality Refl Refl = Refl

-- first :: rest evaluates to [first] ++ rest, so appending to the singleton
-- [first] carries the equality of the tails.
0 appendEmptyRightNeutral : (values : Vect n a) -> values ++ [] ~=~ values
appendEmptyRightNeutral [] = Refl
appendEmptyRightNeutral (first :: rest) =
  appendPreservesEquality {left = [first]} {left' = [first]} Refl (appendEmptyRightNeutral rest)

0 splitAtRecombines : (count : Nat) -> (values : Vect (count + rest) a) ->
  fst (splitAt count {m = rest} values) ++ snd (splitAt count {m = rest} values) = values
splitAtRecombines Z values = Refl
splitAtRecombines (S count) (first :: others) with (splitAt count others) proof splitOthers
  splitAtRecombines (S count) (first :: others) | (taken, dropped) =
    cong (first ::) (replace {p = \pair => fst pair ++ snd pair = others} splitOthers (splitAtRecombines count others))

0 slotOfAppendedLayout : {leftWidth : Nat} -> (left : Vect leftWidth a) -> (right : Vect rightWidth a) ->
  (slot : Fin (leftWidth + rightWidth)) ->
  index slot (left ++ right) = either (\i => index i left) (\i => index i right) (splitSum slot)
slotOfAppendedLayout left right slot =
  replace {p = \position => index position (left ++ right) = either (\i => index i left) (\i => index i right) (splitSum slot)}
    (indexOfSplitSumInverse slot) (lookupInAppendedRegister left right (splitSum slot))

--------------------------------------------------------------------------------
-- Renaming, allocation and inversion
--------------------------------------------------------------------------------

-- A Parallel layout is the two branch layouts appended, once the input is
-- written as the two branch inputs appended.
0 parallelLayoutOfAppendedInput : {n1, m1 : Nat} -> (left : Circuit ctx n1 m1 UnitType) ->
  (right : Circuit ctx n2 m2 UnitType) -> (leftInput : Vect n1 (Maybe label)) -> (rightInput : Vect n2 (Maybe label)) ->
  wireLayoutAfter (Parallel left right) (leftInput ++ rightInput) =
    wireLayoutAfter left leftInput ++ wireLayoutAfter right rightInput
parallelLayoutOfAppendedInput left right leftInput rightInput = rewrite splitAppendedLayout leftInput rightInput in Refl

||| Renaming classical variables does not move qubits.
export
0 renamingVariablesKeepsLayout : (rename : VariableRenaming source target) -> (circuit : Circuit source n m t) ->
  (layout : Vect n (Maybe label)) ->
  wireLayoutAfter (renameCircuitVariables rename circuit) layout = wireLayoutAfter circuit layout
renamingVariablesKeepsLayout rename EmptyCircuit layout = Refl
renamingVariablesKeepsLayout rename (SingleGate _) layout = Refl
renamingVariablesKeepsLayout rename (Sequence first second) layout =
  trans (cong (wireLayoutAfter (renameCircuitVariables rename second)) (renamingVariablesKeepsLayout rename first layout))
        (renamingVariablesKeepsLayout rename second (wireLayoutAfter first layout))
renamingVariablesKeepsLayout rename (Parallel {n1} {n2} left right) layout =
  replace {p = \whole => wireLayoutAfter (Parallel (renameCircuitVariables rename left) (renameCircuitVariables rename right)) whole =
                         wireLayoutAfter (Parallel left right) whole}
    (splitAtRecombines n1 layout) (sameOnAppendedInput (fst (splitAt n1 layout)) (snd (splitAt n1 layout)))
  where
    sameOnAppendedInput : (leftInput : Vect n1 (Maybe label)) -> (rightInput : Vect n2 (Maybe label)) ->
      wireLayoutAfter (Parallel (renameCircuitVariables rename left) (renameCircuitVariables rename right)) (leftInput ++ rightInput) =
        wireLayoutAfter (Parallel left right) (leftInput ++ rightInput)
    sameOnAppendedInput leftInput rightInput =
      trans (parallelLayoutOfAppendedInput (renameCircuitVariables rename left) (renameCircuitVariables rename right) leftInput rightInput)
            (trans (appendPreservesEquality (renamingVariablesKeepsLayout rename left leftInput)
                                            (renamingVariablesKeepsLayout rename right rightInput))
                   (sym (parallelLayoutOfAppendedInput left right leftInput rightInput)))
renamingVariablesKeepsLayout rename (AllocateQubits _) layout = Refl
renamingVariablesKeepsLayout rename (DiscardQubit _) layout = Refl
renamingVariablesKeepsLayout rename (Reset _) layout = Refl
renamingVariablesKeepsLayout rename (Measure _) layout = Refl
renamingVariablesKeepsLayout rename (MeasureArray _) layout = Refl
renamingVariablesKeepsLayout rename (Bind value body) layout =
  trans (cong (wireLayoutAfter (renameCircuitVariables (liftVariableRenaming rename) body))
              (renamingVariablesKeepsLayout rename value layout))
        (renamingVariablesKeepsLayout (liftVariableRenaming rename) body (wireLayoutAfter value layout))
renamingVariablesKeepsLayout rename (Return _) layout = Refl
renamingVariablesKeepsLayout rename (ReturnBitTuple _) layout = Refl
renamingVariablesKeepsLayout rename (ReturnBitArray _) layout = Refl

||| An allocation keeps every existing slot and its label.
export
0 allocationKeepsExistingLabels : {n : Nat} -> (states : List QState) -> (layout : Vect n (Maybe label)) ->
  (wire : Fin n) ->
  index (indexSum {m = n} {n = length states} (Left wire)) (wireLayoutAfter (AllocateQubits {ctx} states) layout) = index wire layout
allocationKeepsExistingLabels states layout wire = lookupInAppendedRegister layout _ (Left wire)

||| The slots an allocation appends carry no input label.
export
0 allocatedWiresHaveNoLabel : {n : Nat} -> (states : List QState) -> (layout : Vect n (Maybe label)) ->
  (fresh : Fin (length states)) ->
  index (indexSum {m = n} {n = length states} (Right fresh)) (wireLayoutAfter (AllocateQubits {ctx} states) layout) = Nothing
allocatedWiresHaveNoLabel states layout fresh =
  trans (lookupInAppendedRegister layout (replicate (length states) Nothing) (Right fresh)) (indexReplicate fresh Nothing)

0 parallelKeepsLayout : {n1, m1 : Nat} -> {left : Circuit ctx n1 m1 UnitType} -> {right : Circuit ctx n2 m2 UnitType} ->
  ((input : Vect n1 (Maybe label)) -> wireLayoutAfter left input ~=~ input) ->
  ((input : Vect n2 (Maybe label)) -> wireLayoutAfter right input ~=~ input) ->
  (layout : Vect (n1 + n2) (Maybe label)) -> wireLayoutAfter (Parallel left right) layout ~=~ layout
parallelKeepsLayout leftKeeps rightKeeps layout =
  replace {p = \whole => wireLayoutAfter (Parallel left right) whole ~=~ whole} (splitAtRecombines n1 layout)
    (transitivelyEqual (parallelLayoutOfAppendedInput left right (fst (splitAt n1 layout)) (snd (splitAt n1 layout)))
       (appendPreservesEquality (leftKeeps (fst (splitAt n1 layout))) (rightKeeps (snd (splitAt n1 layout)))))

||| A circuit that inv accepts moves no qubit: its layout is its input layout.
export
0 supportedCircuitKeepsLayout : {circuit : Circuit ctx n m UnitType} -> SupportsInverse circuit ->
  (layout : Vect n (Maybe label)) -> wireLayoutAfter circuit layout ~=~ layout
supportedCircuitKeepsLayout InvertEmptyCircuit layout = Refl
supportedCircuitKeepsLayout InvertSingleGate layout = Refl
supportedCircuitKeepsLayout {circuit = Sequence first second} (InvertSequence firstSupport secondSupport) layout =
  transitivelyEqual (supportedCircuitKeepsLayout secondSupport (wireLayoutAfter first layout))
                    (supportedCircuitKeepsLayout firstSupport layout)
supportedCircuitKeepsLayout (InvertParallel leftSupport rightSupport) layout =
  parallelKeepsLayout (supportedCircuitKeepsLayout leftSupport) (supportedCircuitKeepsLayout rightSupport) layout
supportedCircuitKeepsLayout InvertEmptyAllocation layout = appendEmptyRightNeutral layout
supportedCircuitKeepsLayout InvertUnitReturn layout = Refl

||| Running a circuit and then its inverse leaves every qubit where it started.
export
0 inverseRestoresLayout : (circuit : Circuit ctx n m UnitType) -> inv circuit = Just inverse ->
  (layout : Vect n (Maybe label)) -> wireLayoutAfter inverse (wireLayoutAfter circuit layout) = layout
inverseRestoresLayout circuit success layout =
  transitivelyEqual (supportedCircuitKeepsLayout (inverseResultIsSupported (successfulInverseHasStructure circuit success))
                                                 (wireLayoutAfter circuit layout))
        (supportedCircuitKeepsLayout (inverseSuccessImpliesSupport circuit (replace {p = IsJust} (sym success) ItIsJust)) layout)

--------------------------------------------------------------------------------
-- No qubit is duplicated
--------------------------------------------------------------------------------

||| No label occurs in two slots. Unlabelled slots may repeat.
public export
0 UniqueLabels : Vect n (Maybe label) -> Type
UniqueLabels layout = (first, second : Fin n) -> {0 value : label} ->
  index first layout = Just value -> index second layout = Just value -> first = second

||| Every label of the output layout is the label of some input slot.
public export
0 LabelsComeFrom : (input : Vect n (Maybe label)) -> (output : Vect m (Maybe label)) -> Type
LabelsComeFrom input output = (slot : Fin m) -> {0 value : label} -> index slot output = Just value ->
  (origin : Fin n ** index origin input = Just value)

0 appendedSlotOrigin : (left : Vect leftWidth (Maybe label)) -> (side : Either (Fin leftWidth) (Fin appendedCount)) ->
  either (\i => index i left) (\i => index i (replicate appendedCount Nothing)) side = Just value ->
  (origin : Fin leftWidth ** index origin left = Just value)
appendedSlotOrigin left (Left slot) same = (slot ** same)
appendedSlotOrigin left (Right slot) same = absurd (trans (sym (indexReplicate slot Nothing)) same)

0 parallelSideOrigin : {n1 : Nat} -> (leftInput : Vect n1 (Maybe label)) -> (rightInput : Vect n2 (Maybe label)) ->
  LabelsComeFrom leftInput leftOutput -> LabelsComeFrom rightInput rightOutput ->
  (side : Either (Fin m1) (Fin m2)) ->
  either (\i => index i leftOutput) (\i => index i rightOutput) side = Just value ->
  (origin : Fin (n1 + n2) ** index origin (leftInput ++ rightInput) = Just value)
parallelSideOrigin leftInput rightInput leftOrigins rightOrigins (Left slot) same =
  let (origin ** originSame) = leftOrigins slot same
  in (indexSum (Left origin) ** trans (lookupInAppendedRegister leftInput rightInput (Left origin)) originSame)
parallelSideOrigin leftInput rightInput leftOrigins rightOrigins (Right slot) same =
  let (origin ** originSame) = rightOrigins slot same
  in (indexSum (Right origin) ** trans (lookupInAppendedRegister leftInput rightInput (Right origin)) originSame)

0 parallelLabelsComeFromAppendedInput : {n1, m1 : Nat} -> (left : Circuit ctx n1 m1 UnitType) ->
  (right : Circuit ctx n2 m2 UnitType) -> (leftInput : Vect n1 (Maybe label)) -> (rightInput : Vect n2 (Maybe label)) ->
  LabelsComeFrom leftInput (wireLayoutAfter left leftInput) ->
  LabelsComeFrom rightInput (wireLayoutAfter right rightInput) ->
  LabelsComeFrom (leftInput ++ rightInput) (wireLayoutAfter (Parallel left right) (leftInput ++ rightInput))
parallelLabelsComeFromAppendedInput left right leftInput rightInput leftOrigins rightOrigins slot same =
  let sameInBranches = trans (sym (slotOfAppendedLayout (wireLayoutAfter left leftInput) (wireLayoutAfter right rightInput) slot))
                             (trans (sym (cong (index slot) (parallelLayoutOfAppendedInput left right leftInput rightInput))) same)
  in parallelSideOrigin leftInput rightInput leftOrigins rightOrigins (splitSum slot) sameInBranches

||| Every label after a circuit was the label of an input slot: no circuit
||| invents a qubit's identity.
export
0 outputLabelsComeFromInput : (circuit : Circuit ctx n m t) -> (layout : Vect n (Maybe label)) ->
  LabelsComeFrom layout (wireLayoutAfter circuit layout)
outputLabelsComeFromInput EmptyCircuit layout slot same = (slot ** same)
outputLabelsComeFromInput (SingleGate _) layout slot same = (slot ** same)
outputLabelsComeFromInput (Sequence first second) layout slot same =
  let (middle ** middleSame) = outputLabelsComeFromInput second (wireLayoutAfter first layout) slot same
  in outputLabelsComeFromInput first layout middle middleSame
outputLabelsComeFromInput (Parallel {n1} left right) layout slot same =
  replace {p = \whole => LabelsComeFrom whole (wireLayoutAfter (Parallel left right) whole)} (splitAtRecombines n1 layout)
    (parallelLabelsComeFromAppendedInput left right (fst (splitAt n1 layout)) (snd (splitAt n1 layout))
       (outputLabelsComeFromInput left (fst (splitAt n1 layout)))
       (outputLabelsComeFromInput right (snd (splitAt n1 layout))))
    slot same
outputLabelsComeFromInput (AllocateQubits states) layout slot same =
  appendedSlotOrigin layout (splitSum slot)
    (trans (sym (slotOfAppendedLayout layout (replicate (length states) Nothing) slot)) same)
outputLabelsComeFromInput (DiscardQubit wire) layout slot same =
  (wireBeforeDiscard wire slot ** trans (sym (lookupAfterDiscard layout wire slot)) same)
outputLabelsComeFromInput (Reset _) layout slot same = (slot ** same)
outputLabelsComeFromInput (Measure _) layout slot same = (slot ** same)
outputLabelsComeFromInput (MeasureArray _) layout slot same = (slot ** same)
outputLabelsComeFromInput (Bind value body) layout slot same =
  let (middle ** middleSame) = outputLabelsComeFromInput body (wireLayoutAfter value layout) slot same
  in outputLabelsComeFromInput value layout middle middleSame
outputLabelsComeFromInput (Return _) layout slot same = (slot ** same)
outputLabelsComeFromInput (ReturnBitTuple _) layout slot same = (slot ** same)
outputLabelsComeFromInput (ReturnBitArray _) layout slot same = (slot ** same)

0 leftPartLabelsAreUnique : {leftWidth : Nat} -> (left : Vect leftWidth (Maybe label)) ->
  (right : Vect rightWidth (Maybe label)) -> UniqueLabels (left ++ right) -> UniqueLabels left
leftPartLabelsAreUnique left right unique first second firstSame secondSame =
  injective {f = Left} (injective @{parallelWireEmbeddingIsInjective} {x = Left first} {y = Left second}
    (unique (indexSum (Left first)) (indexSum (Left second))
       (trans (lookupInAppendedRegister left right (Left first)) firstSame)
       (trans (lookupInAppendedRegister left right (Left second)) secondSame)))

0 rightPartLabelsAreUnique : {leftWidth : Nat} -> (left : Vect leftWidth (Maybe label)) ->
  (right : Vect rightWidth (Maybe label)) -> UniqueLabels (left ++ right) -> UniqueLabels right
rightPartLabelsAreUnique left right unique first second firstSame secondSame =
  injective {f = Right} (injective @{parallelWireEmbeddingIsInjective} {x = Right first} {y = Right second}
    (unique (indexSum (Right first)) (indexSum (Right second))
       (trans (lookupInAppendedRegister left right (Right first)) firstSame)
       (trans (lookupInAppendedRegister left right (Right second)) secondSame)))

0 sameSideOfAppendedLayout : (left : Vect leftWidth (Maybe label)) -> (right : Vect rightWidth (Maybe label)) ->
  UniqueLabels left -> UniqueLabels right ->
  ((a : Fin leftWidth) -> (b : Fin rightWidth) -> {0 value : label} ->
    index a left = Just value -> index b right = Just value -> Void) ->
  (first, second : Either (Fin leftWidth) (Fin rightWidth)) ->
  either (\i => index i left) (\i => index i right) first = Just value ->
  either (\i => index i left) (\i => index i right) second = Just value -> first = second
sameSideOfAppendedLayout left right leftUnique rightUnique separate (Left a) (Left b) firstSame secondSame =
  cong Left (leftUnique a b firstSame secondSame)
sameSideOfAppendedLayout left right leftUnique rightUnique separate (Right a) (Right b) firstSame secondSame =
  cong Right (rightUnique a b firstSame secondSame)
sameSideOfAppendedLayout left right leftUnique rightUnique separate (Left a) (Right b) firstSame secondSame =
  void (separate a b firstSame secondSame)
sameSideOfAppendedLayout left right leftUnique rightUnique separate (Right a) (Left b) firstSame secondSame =
  void (separate b a secondSame firstSame)

0 appendedLabelsAreUnique : {leftWidth : Nat} -> (left : Vect leftWidth (Maybe label)) ->
  (right : Vect rightWidth (Maybe label)) -> UniqueLabels left -> UniqueLabels right ->
  ((a : Fin leftWidth) -> (b : Fin rightWidth) -> {0 value : label} ->
    index a left = Just value -> index b right = Just value -> Void) ->
  UniqueLabels (left ++ right)
appendedLabelsAreUnique left right leftUnique rightUnique separate first second firstSame secondSame =
  let sameSide = sameSideOfAppendedLayout left right leftUnique rightUnique separate (splitSum first) (splitSum second)
                   (trans (sym (slotOfAppendedLayout left right first)) firstSame)
                   (trans (sym (slotOfAppendedLayout left right second)) secondSame)
  in trans (sym (indexOfSplitSumInverse first)) (trans (cong indexSum sameSide) (indexOfSplitSumInverse second))

0 parallelKeepsAppendedLabelsUnique : {n1, m1 : Nat} -> (left : Circuit ctx n1 m1 UnitType) ->
  (right : Circuit ctx n2 m2 UnitType) -> (leftInput : Vect n1 (Maybe label)) -> (rightInput : Vect n2 (Maybe label)) ->
  (UniqueLabels leftInput -> UniqueLabels (wireLayoutAfter left leftInput)) ->
  (UniqueLabels rightInput -> UniqueLabels (wireLayoutAfter right rightInput)) ->
  UniqueLabels (leftInput ++ rightInput) ->
  UniqueLabels (wireLayoutAfter (Parallel left right) (leftInput ++ rightInput))
parallelKeepsAppendedLabelsUnique {m1} {m2} left right leftInput rightInput leftKeeps rightKeeps unique =
  replace {p = UniqueLabels} (sym (parallelLayoutOfAppendedInput left right leftInput rightInput))
    (appendedLabelsAreUnique (wireLayoutAfter left leftInput) (wireLayoutAfter right rightInput)
       (leftKeeps (leftPartLabelsAreUnique leftInput rightInput unique))
       (rightKeeps (rightPartLabelsAreUnique leftInput rightInput unique))
       separate)
  where
    separate : (a : Fin m1) -> (b : Fin m2) -> {0 value : label} ->
               index a (wireLayoutAfter left leftInput) = Just value ->
               index b (wireLayoutAfter right rightInput) = Just value -> Void
    separate a b leftSame rightSame with (outputLabelsComeFromInput left leftInput a leftSame)
      separate a b leftSame rightSame | (leftOrigin ** leftOriginSame) with (outputLabelsComeFromInput right rightInput b rightSame)
        separate a b leftSame rightSame | (leftOrigin ** leftOriginSame) | (rightOrigin ** rightOriginSame) =
          parallelWireEmbeddingsAreDisjoint leftOrigin rightOrigin
            (unique (indexSum (Left leftOrigin)) (indexSum (Right rightOrigin))
               (trans (lookupInAppendedRegister leftInput rightInput (Left leftOrigin)) leftOriginSame)
               (trans (lookupInAppendedRegister leftInput rightInput (Right rightOrigin)) rightOriginSame))

||| No circuit duplicates a qubit: if every input label occurs at most once,
||| so does every output label.
export
0 circuitKeepsLabelsUnique : (circuit : Circuit ctx n m t) -> (layout : Vect n (Maybe label)) ->
  UniqueLabels layout -> UniqueLabels (wireLayoutAfter circuit layout)
circuitKeepsLabelsUnique EmptyCircuit layout unique = unique
circuitKeepsLabelsUnique (SingleGate _) layout unique = unique
circuitKeepsLabelsUnique (Sequence first second) layout unique =
  circuitKeepsLabelsUnique second (wireLayoutAfter first layout) (circuitKeepsLabelsUnique first layout unique)
circuitKeepsLabelsUnique (Parallel {n1} left right) layout unique =
  replace {p = \whole => UniqueLabels (wireLayoutAfter (Parallel left right) whole)} (splitAtRecombines n1 layout)
    (parallelKeepsAppendedLabelsUnique left right (fst (splitAt n1 layout)) (snd (splitAt n1 layout))
       (circuitKeepsLabelsUnique left (fst (splitAt n1 layout)))
       (circuitKeepsLabelsUnique right (snd (splitAt n1 layout)))
       (replace {p = UniqueLabels} (sym (splitAtRecombines n1 layout)) unique))
circuitKeepsLabelsUnique (AllocateQubits states) layout unique =
  appendedLabelsAreUnique layout (replicate (length states) Nothing) unique
    (\first, second, firstSame, secondSame => absurd (trans (sym (indexReplicate first Nothing)) firstSame))
    (\a, b, leftSame, rightSame => absurd (trans (sym (indexReplicate b Nothing)) rightSame))
circuitKeepsLabelsUnique (DiscardQubit wire) layout unique = \first, second, firstSame, secondSame =>
  injective @{wireBeforeDiscardIsInjective wire}
    (unique (wireBeforeDiscard wire first) (wireBeforeDiscard wire second)
       (trans (sym (lookupAfterDiscard layout wire first)) firstSame)
       (trans (sym (lookupAfterDiscard layout wire second)) secondSame))
circuitKeepsLabelsUnique (Reset _) layout unique = unique
circuitKeepsLabelsUnique (Measure _) layout unique = unique
circuitKeepsLabelsUnique (MeasureArray _) layout unique = unique
circuitKeepsLabelsUnique (Bind value body) layout unique =
  circuitKeepsLabelsUnique body (wireLayoutAfter value layout) (circuitKeepsLabelsUnique value layout unique)
circuitKeepsLabelsUnique (Return _) layout unique = unique
circuitKeepsLabelsUnique (ReturnBitTuple _) layout unique = unique
circuitKeepsLabelsUnique (ReturnBitArray _) layout unique = unique

||| With unique labels, the qubit on the discarded wire is in no slot afterwards.
export
0 discardRemovesTheDiscardedLabel : (wire : Fin (S n)) -> (layout : Vect (S n) (Maybe label)) ->
  UniqueLabels layout -> index wire layout = Just value ->
  (slot : Fin n) -> Not (index slot (deleteAt wire layout) = Just value)
discardRemovesTheDiscardedLabel wire layout unique discardedSame slot survivingSame =
  survivingWireAvoidsDiscard wire slot
    (unique wire (wireBeforeDiscard wire slot) discardedSame
       (trans (sym (lookupAfterDiscard layout wire slot)) survivingSame))

||| The qubit on every wire other than the discarded one is still in some slot afterwards.
export
0 discardKeepsEveryOtherLabel : (wire : Fin (S n)) -> (layout : Vect (S n) (Maybe label)) ->
  (kept : Fin (S n)) -> Not (wire = kept) -> index kept layout = Just value ->
  (slot : Fin n ** index slot (deleteAt wire layout) = Just value)
discardKeepsEveryOtherLabel wire layout kept different keptSame =
  let Element slot recoversKept = wireAfterDiscard wire kept different
  in (slot ** trans (lookupAfterDiscard layout wire slot) (trans (cong (\input => index input layout) recoversKept) keptSame))
