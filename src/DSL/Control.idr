module DSL.Control

import Data.Vect
import Data.Fin
import Data.So
-- Clients must see the All constructors to build Disjoint proofs by search.
import public Data.Vect.Quantifiers
-- Clients must be able to reduce the decision used by the public proof hint.
import public Decidable.Decidable
import public Decidable.Equality

%default total

-- Decide inequality only after the wire indices are known. Structural hints
-- such as Not (FZ = FS q) can otherwise force an unresolved index to FZ while
-- Idris is still elaborating the gate's arguments.
%hint
public export
wireIndicesAreDifferent : {left, right : Fin n} ->
  {auto 0 different : So (isNo (decEq left right))} -> Not (left = right)
wireIndicesAreDifferent {left} {right} {different} with (decEq left right)
  wireIndicesAreDifferent {different = Oh} | Yes _ impossible
  wireIndicesAreDifferent | No inequalityProof = inequalityProof

public export
data NotElem : (x : a) -> Vect n a -> Type where
  NotHere  : NotElem x []
  NotThere : NotElem x xs -> {auto 0 neq : Not (x = y)} -> NotElem x (y :: xs)

public export
data AllDistinct : Vect n a -> Type where
  ADNil  : AllDistinct []
  ADCons : {xs : Vect n a} ->
           NotElem x xs ->
           AllDistinct xs ->
           AllDistinct (x :: xs)

public export
Disjoint : {a : Type} -> Vect m a -> Vect n a -> Type
Disjoint xs ys = Data.Vect.Quantifiers.All.All (\x => NotElem x ys) xs

||| Decide absence even when the vector is computed at run time.
public export
decNotElem : DecEq a => (value : a) -> (values : Vect n a) -> Dec (NotElem value values)
decNotElem value [] = Yes NotHere
decNotElem value (first :: rest) with (decEq value first)
  decNotElem value (value :: rest) | Yes Refl =
    No (\(NotThere _ {neq}) => void (neq Refl))
  decNotElem value (first :: rest) | No different =
    case decNotElem value rest of
      Yes absent => Yes (NotThere absent {neq = different})
      No present => No (\(NotThere absent) => present absent)

public export
decAllDistinct : DecEq a => (values : Vect n a) -> Dec (AllDistinct values)
decAllDistinct [] = Yes ADNil
decAllDistinct (first :: rest) =
  case decNotElem first rest of
    No repeated => No (\(ADCons absent _) => repeated absent)
    Yes absent => case decAllDistinct rest of
      No repeated => No (\(ADCons _ distinct) => repeated distinct)
      Yes distinct => Yes (ADCons absent distinct)

public export
decDisjoint : DecEq a => (left : Vect m a) -> (right : Vect n a) -> Dec (Disjoint left right)
decDisjoint left right = All.all (\value => decNotElem value right) left

public export
0 notElemAppend : NotElem value left -> NotElem value right -> NotElem value (left ++ right)
notElemAppend NotHere rightAbsent = rightAbsent
notElemAppend (NotThere leftAbsent) rightAbsent = NotThere (notElemAppend leftAbsent rightAbsent)

0 splitAbsenceOnAppend : (left : Vect m a) -> NotElem wire (left ++ right) ->
                         (NotElem wire left, NotElem wire right)
splitAbsenceOnAppend [] absent = (NotHere, absent)
splitAbsenceOnAppend (_ :: rest) (NotThere absent) =
  let (absentFromRest, absentFromRight) = splitAbsenceOnAppend rest absent
  in (NotThere absentFromRest, absentFromRight)

||| Separate the evidence that outer controls avoid both inner controls and targets.
export
0 splitDisjointOnAppend : (left : Vect m a) -> Disjoint controls (left ++ right) ->
                          (Disjoint controls left, Disjoint controls right)
splitDisjointOnAppend left [] = ([], [])
splitDisjointOnAppend left (absent :: remaining) =
  let (absentFromLeft, absentFromRight) = splitAbsenceOnAppend left absent
      (remainingLeft, remainingRight) = splitDisjointOnAppend left remaining
  in (absentFromLeft :: remainingLeft, absentFromRight :: remainingRight)

||| Concatenating two lists of operands preserves distinctness exactly when
||| operands from the first list also avoid the second.
public export
0 allDistinctAppend : AllDistinct left -> AllDistinct right -> Disjoint left right ->
                      AllDistinct (left ++ right)
allDistinctAppend ADNil rightDistinct [] = rightDistinct
allDistinctAppend (ADCons absent restDistinct) rightDistinct (absentFromRight :: restDisjoint) =
  ADCons (notElemAppend absent absentFromRight) (allDistinctAppend restDistinct rightDistinct restDisjoint)

||| An injective change of wire positions preserves each operand constraint.
public export
0 mapPreservesNotElem : {values : Vect n a} -> (rename : a -> b) -> Injective rename =>
                        NotElem value values -> NotElem (rename value) (map rename values)
mapPreservesNotElem rename NotHere = NotHere
mapPreservesNotElem rename (NotThere absent {neq}) =
  NotThere (mapPreservesNotElem rename absent) {neq = neq . injective}

public export
0 mapPreservesAllDistinct : {values : Vect n a} -> (rename : a -> b) -> Injective rename =>
                            AllDistinct values -> AllDistinct (map rename values)
mapPreservesAllDistinct rename ADNil = ADNil
mapPreservesAllDistinct rename (ADCons absent distinct) =
  ADCons (mapPreservesNotElem rename absent) (mapPreservesAllDistinct rename distinct)

public export
0 mapPreservesDisjoint : {left : Vect m a} -> {right : Vect n a} ->
                         (rename : a -> b) -> Injective rename =>
                         Disjoint left right -> Disjoint (map rename left) (map rename right)
mapPreservesDisjoint rename [] = []
mapPreservesDisjoint rename (absent :: rest) =
  mapPreservesNotElem rename absent :: mapPreservesDisjoint rename rest
