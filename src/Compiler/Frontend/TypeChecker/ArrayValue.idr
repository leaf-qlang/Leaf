module Compiler.Frontend.TypeChecker.ArrayValue

import Data.List
import Data.SortedMap

%default total

--------------------------------------------------------------------------------
-- Array values
--------------------------------------------------------------------------------
-- An array value held compactly, so that its memory grows with the elements set
-- in it, not with its length: the elements set one by one, by index, and a fill
-- value for every other index. `[e; n]` is the fill `e` with no element set, the
-- same for any `n`, and an array literal sets each of its elements. Reading or
-- replacing an element takes time logarithmic in the number of elements set.
-- Only the functions below build an array value, so an array has a fill value
-- exactly when some index is not set: `[e; 0]` has none, and an array drops its
-- fill when its last index holding it is set, so no traversal visits a value
-- that no element has.
--------------------------------------------------------------------------------

export
record ArrayValue element where
  constructor MkArrayValue
  arrayLength : Nat
  fillElement : Maybe element                                                      -- the value at every index not set; Nothing exactly when every index is set
  unsetIndexCount : Nat                                                            -- how many indexes below the length are not set; kept because a SortedMap does not know its size
  setElements : SortedMap Nat element                                              -- elements by index, each index below the length

||| The indexes 0, 1, ... below a count, in order.
indexesBelow : (indexCount : Nat) -> List Nat
indexesBelow indexCount = prependIndexesBelow indexCount []
  where
    prependIndexesBelow : Nat -> (laterIndexes : List Nat) -> List Nat
    prependIndexesBelow Z laterIndexes = laterIndexes
    prependIndexesBelow (S lastIndex) laterIndexes = prependIndexesBelow lastIndex (lastIndex :: laterIndexes)

||| `[repeatedElement; arrayLength]`. With length 0 no index holds the element,
||| so it is not kept.
export
repeatedArrayValue : (arrayLength : Nat) -> (repeatedElement : element) -> ArrayValue element
repeatedArrayValue Z repeatedElement = MkArrayValue Z Nothing Z empty
repeatedArrayValue arrayLength repeatedElement = MkArrayValue arrayLength (Just repeatedElement) arrayLength empty

||| The array of the given elements, in order.
export
arrayValueOfElements : List element -> ArrayValue element
arrayValueOfElements elements =
  MkArrayValue (length elements) Nothing Z (fromList (zip (indexesBelow (length elements)) elements))

export
arrayValueLength : ArrayValue element -> Nat
arrayValueLength arrayValue = arrayValue.arrayLength

||| The element at an index, or Nothing past the array's end.
export
arrayValueElementAt : (elementIndex : Nat) -> ArrayValue element -> Maybe element
arrayValueElementAt elementIndex arrayValue =
  if elementIndex >= arrayValue.arrayLength
    then Nothing
    else case lookup elementIndex arrayValue.setElements of
           Just setElement => Just setElement
           Nothing => arrayValue.fillElement

||| The array with the element at an index updated. An index past the array's
||| end leaves it unchanged. Setting the last index that held the fill value
||| drops the fill.
export
arrayValueWithElementUpdated : (elementIndex : Nat) -> (updateElement : element -> element) -> ArrayValue element -> ArrayValue element
arrayValueWithElementUpdated elementIndex updateElement arrayValue =
  if elementIndex >= arrayValue.arrayLength
    then arrayValue
    else case (lookup elementIndex arrayValue.setElements, arrayValue.fillElement) of
           (Just setElement, _) => { setElements $= insert elementIndex (updateElement setElement) } arrayValue
           (Nothing, Just currentFillElement) =>
             let remainingUnsetIndexCount = minus arrayValue.unsetIndexCount 1
             in MkArrayValue arrayValue.arrayLength
                  (if remainingUnsetIndexCount == 0 then Nothing else Just currentFillElement)
                  remainingUnsetIndexCount
                  (insert elementIndex (updateElement currentFillElement) arrayValue.setElements)
           (Nothing, Nothing) => arrayValue                                        -- cannot happen: an array without a fill value has every index set

||| The `sliceLength` elements from `sliceStart` on, as an array of their own,
||| or Nothing when they run past the array's end. The time grows with the
||| elements set within the slice, not with those set elsewhere or with either
||| length, and the slice keeps the fill only when one of its own indexes holds
||| it. A slice of the whole array is the array itself.
export
arrayValueSlice : (sliceStart : Nat) -> (sliceLength : Nat) -> ArrayValue element -> Maybe (ArrayValue element)
arrayValueSlice sliceStart sliceLength arrayValue =
  if sliceStart + sliceLength > arrayValue.arrayLength
    then Nothing
    else if sliceStart == 0 && sliceLength == arrayValue.arrayLength
      then Just arrayValue
      else let setElementCount = minus arrayValue.arrayLength arrayValue.unsetIndexCount
               setElementsOfSlice = setElementsOfSliceFrom setElementCount sliceStart
               unsetIndexCountOfSlice = minus sliceLength (length setElementsOfSlice)
           in Just (MkArrayValue sliceLength
                      (if unsetIndexCountOfSlice == 0 then Nothing else arrayValue.fillElement)
                      unsetIndexCountOfSlice
                      (fromList setElementsOfSlice))
  where
    firstSetElementFrom : (elementIndex : Nat) -> Maybe (Nat, element)
    firstSetElementFrom elementIndex =
      case lookup elementIndex arrayValue.setElements of
        Just setElement => Just (elementIndex, setElement)
        Nothing => snd (lookupBetween elementIndex arrayValue.setElements)

    -- The set elements of the slice from an index of the array on, by their
    -- index in the slice. Each call finds one more, so the count of elements
    -- set in the array bounds the calls.
    setElementsOfSliceFrom : (remainingSetElementCount : Nat) -> (elementIndex : Nat) -> List (Nat, element)
    setElementsOfSliceFrom Z _ = []
    setElementsOfSliceFrom (S remainingSetElementCount) elementIndex =
      case firstSetElementFrom elementIndex of
        Just (setIndex, setElement) =>
          if setIndex < sliceStart + sliceLength
            then (minus setIndex sliceStart, setElement) :: setElementsOfSliceFrom remainingSetElementCount (S setIndex)
            else []
        Nothing => []

||| Every element, in order. This takes time and memory proportional to the
||| array's length, so it suits only an array whose length is bounded by the
||| source, such as one an array pattern matches.
export
arrayValueElementsInOrder : ArrayValue element -> List element
arrayValueElementsInOrder arrayValue =
  mapMaybe (\elementIndex => arrayValueElementAt elementIndex arrayValue) (indexesBelow arrayValue.arrayLength)

||| The array of the results of a function applied to each element, the fill value
||| once, however many indexes it stands for.
export
Functor ArrayValue where
  map transformElement (MkArrayValue arrayLength fillElement unsetIndexCount setElements) =
    MkArrayValue arrayLength (map transformElement fillElement) unsetIndexCount (map transformElement setElements)

||| The array of the results of an effectful function applied to each element
||| the array holds: the fill value once, however many indexes it stands for,
||| if some index holds it, then each element set by index, in index order. The
||| length stays, and the time grows with the elements held, not with the
||| length.
export
traverseArrayValueStoredElements : Applicative effect => (element -> effect newElement) -> ArrayValue element -> effect (ArrayValue newElement)
traverseArrayValueStoredElements transformElement (MkArrayValue arrayLength fillElement unsetIndexCount setElements) =
  MkArrayValue arrayLength <$> traverse transformElement fillElement <*> pure unsetIndexCount <*> traverse transformElement setElements

||| Two arrays are equal when they have the same length and the same element at
||| every index, however each holds its elements: `[7, 7]` equals `[7; 2]`. Only
||| the indexes set in either array and, when some index is set in neither, the
||| fill values are compared, so the time does not grow with the length.
export
Eq element => Eq (ArrayValue element) where
  leftArray == rightArray =
    let indexesSetInEitherArray = keys (mergeLeft leftArray.setElements rightArray.setElements)
        someIndexSetInNeitherArray = length indexesSetInEitherArray < leftArray.arrayLength
    in leftArray.arrayLength == rightArray.arrayLength
         && all (\elementIndex => arrayValueElementAt elementIndex leftArray == arrayValueElementAt elementIndex rightArray) indexesSetInEitherArray
         && (not someIndexSetInNeitherArray || leftArray.fillElement == rightArray.fillElement)
