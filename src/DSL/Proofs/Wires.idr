module DSL.Proofs.Wires

import Data.Vect
import DSL.Wires

%default total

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
