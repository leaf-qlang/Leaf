module DSL.WireMapping

import Control.Function
import public Data.DPair
import Data.Either
import public Data.Fin.Split
import Data.Vect

%default total

-- In a Parallel register, weakenN embeds a left wire and shift embeds a right
-- wire. The same split separates existing wires from the wires appended by an
-- allocation. Use the input widths before a circuit and the output widths after it.

export
0 parallelWireEmbeddingIsInjective : {leftWidth, rightWidth : Nat} ->
  Injective (indexSum {m = leftWidth} {n = rightWidth})
parallelWireEmbeddingIsInjective = MkInjective $ \samePosition =>
  trans (sym (splitOfIndexSumInverse _))
        (trans (cong splitSum samePosition) (splitOfIndexSumInverse _))

export
0 leftWireEmbeddingIsInjective : {leftWidth, rightWidth : Nat} ->
  Injective (weakenN {m = leftWidth} rightWidth)
leftWireEmbeddingIsInjective = MkInjective $ \samePosition =>
  injective {f = Left} (injective @{parallelWireEmbeddingIsInjective} {x = Left _} {y = Left _} samePosition)

export
0 rightWireEmbeddingIsInjective : {leftWidth, rightWidth : Nat} ->
  Injective (shift {n = rightWidth} leftWidth)
rightWireEmbeddingIsInjective = MkInjective $ \samePosition =>
  injective {f = Right} (injective @{parallelWireEmbeddingIsInjective} {x = Right _} {y = Right _} samePosition)

export
0 parallelWireEmbeddingsAreDisjoint : (left : Fin leftWidth) -> (right : Fin rightWidth) ->
  Not (weakenN rightWidth left = shift leftWidth right)
parallelWireEmbeddingsAreDisjoint left right samePosition =
  absurd (injective @{parallelWireEmbeddingIsInjective} {x = Left left} {y = Right right} samePosition)

||| A combined register selects the same wire as a lookup in the original
||| branch. For allocation, the right vector contains the freshly added wires.
export
0 lookupInAppendedRegister : (left : Vect m a) -> (right : Vect n a) -> (wire : Either (Fin m) (Fin n)) ->
  index (indexSum wire) (left ++ right) = either (\i => index i left) (\i => index i right) wire
lookupInAppendedRegister [] right (Left wire) = absurd wire
lookupInAppendedRegister [] right (Right wire) = Refl
lookupInAppendedRegister (_ :: _) right (Left FZ) = Refl
lookupInAppendedRegister (_ :: rest) right (Left (FS wire)) = lookupInAppendedRegister rest right (Left wire)
lookupInAppendedRegister (_ :: rest) right (Right wire) = lookupInAppendedRegister rest right (Right wire)

||| Recover the input slot of an output wire by skipping the discarded slot.
public export
wireBeforeDiscard : (discarded : Fin (S width)) -> Fin width -> Fin (S width)
wireBeforeDiscard FZ output = FS output
wireBeforeDiscard (FS _) FZ = FZ
wireBeforeDiscard (FS discarded) (FS output) = FS (wireBeforeDiscard discarded output)

export
0 survivingWireAvoidsDiscard : (discarded : Fin (S width)) -> (output : Fin width) ->
  Not (discarded = wireBeforeDiscard discarded output)
survivingWireAvoidsDiscard FZ output = absurd
survivingWireAvoidsDiscard (FS _) FZ = absurd
survivingWireAvoidsDiscard (FS discarded) (FS output) =
  survivingWireAvoidsDiscard discarded output . injective

export
0 wireBeforeDiscardIsInjective : (discarded : Fin (S width)) -> Injective (wireBeforeDiscard discarded)
wireBeforeDiscardIsInjective discarded = MkInjective (recoverEqualOutputs discarded _ _)
  where
    recoverEqualOutputs : (removed : Fin (S n)) -> (left, right : Fin n) ->
      wireBeforeDiscard removed left = wireBeforeDiscard removed right -> left = right
    recoverEqualOutputs FZ left right sameInput = injective sameInput
    recoverEqualOutputs (FS _) FZ FZ _ = Refl
    recoverEqualOutputs (FS _) FZ (FS _) Refl impossible
    recoverEqualOutputs (FS _) (FS _) FZ Refl impossible
    recoverEqualOutputs (FS removed) (FS left) (FS right) sameInput =
      cong FS (recoverEqualOutputs removed left right (injective sameInput))

public export
0 wireRequiresNonemptyRegister : Fin width -> IsSucc width
wireRequiresNonemptyRegister FZ = ItIsSucc
wireRequiresNonemptyRegister (FS _) = ItIsSucc

||| Every input other than the discarded wire has an output. The erased
||| equality certifies that looking up that output recovers the original input.
public export
wireAfterDiscard : {0 width : Nat} -> (discarded, input : Fin (S width)) ->
  (0 different : Not (discarded = input)) ->
  Subset (Fin width) (\output => wireBeforeDiscard discarded output = input)
wireAfterDiscard FZ FZ different = void (different Refl)
wireAfterDiscard FZ (FS input) _ = Element input Refl
wireAfterDiscard (FS discarded) input different with 0 (wireRequiresNonemptyRegister discarded)
  wireAfterDiscard (FS discarded) input different | ItIsSucc =
    case input of
      FZ => Element FZ Refl
      FS earlierInput =>
        let Element output sameInput = wireAfterDiscard discarded earlierInput (\equal => different (cong FS equal))
        in Element (FS output) (cong FS sameInput)

||| Removing an entry from a wire layout and then indexing it agrees with
||| translating the output index back into the original layout.
export
0 lookupAfterDiscard : (register : Vect (S width) a) -> (discarded : Fin (S width)) -> (output : Fin width) ->
  index output (deleteAt discarded register) = index (wireBeforeDiscard discarded output) register
lookupAfterDiscard (_ :: _) FZ output = Refl
lookupAfterDiscard (_ :: rest@(_ :: _)) (FS _) FZ = Refl
lookupAfterDiscard (_ :: rest@(_ :: _)) (FS discarded) (FS output) = lookupAfterDiscard rest discarded output
