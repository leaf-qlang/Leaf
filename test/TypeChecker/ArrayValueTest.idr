module TypeChecker.ArrayValueTest

import Control.Monad.State
import Data.List
import Data.Maybe
import TestFramework

import Compiler.Frontend.TypeChecker.ArrayValue

%default total

-- The largest usize, an array length that no list could hold.
usizeMaximumLength : Nat
usizeMaximumLength = 18446744073709551615

export
runArrayValueTests : IO Bool
runArrayValueTests = runTests $ Test.do

  test "a repeated array has its element at every index, up to the last, and none past its end" $
    map (\elementIndex => arrayValueElementAt elementIndex (repeatedArrayValue 3 'x')) [0, 2, 3]
      `shouldBe` [Just 'x', Just 'x', Nothing]

  test "an array of elements has them in order, and none past its end" $
    map (\elementIndex => arrayValueElementAt elementIndex (arrayValueOfElements ['a', 'b', 'c'])) [0, 1, 2, 3]
      `shouldBe` [Just 'a', Just 'b', Just 'c', Nothing]

  test "updating an element changes that element only" $
    arrayValueElementsInOrder (arrayValueWithElementUpdated 1 (+ 10) (repeatedArrayValue 3 (the Integer 7)))
      `shouldBe` [7, 17, 7]

  test "updating an element twice applies both updates" $
    arrayValueElementsInOrder (arrayValueWithElementUpdated 0 (* 2) (arrayValueWithElementUpdated 0 (+ 1) (arrayValueOfElements [the Integer 5, 6])))
      `shouldBe` [12, 6]

  test "updating an index past the end changes nothing" $
    arrayValueElementsInOrder (arrayValueWithElementUpdated 2 (+ 1) (arrayValueOfElements [the Integer 1, 2]))
      `shouldBe` [1, 2]

  test "an array of the largest usize length reads and updates its last element" $
    let lastIndex = minus usizeMaximumLength 1
        updatedArray = arrayValueWithElementUpdated lastIndex (const 'y') (repeatedArrayValue usizeMaximumLength 'x')
    in (arrayValueLength updatedArray, arrayValueElementAt lastIndex updatedArray, arrayValueElementAt 0 updatedArray, arrayValueElementAt usizeMaximumLength updatedArray)
         `shouldBe` (usizeMaximumLength, Just 'y', Just 'x', Nothing)

  test "a traversal visits the repeated element once, whatever the length, and then each updated element once, in index order" $
    let updatedArray = arrayValueWithElementUpdated 3 (const 2) (arrayValueWithElementUpdated 5 (const 4) (repeatedArrayValue usizeMaximumLength (the Integer 1)))
        (visitedElementsLastFirst, tripledArray) = runState (the (List Integer) []) (traverseArrayValueStoredElements (\element => do modify (element ::); pure (element * 3)) updatedArray)
    in (reverse visitedElementsLastFirst, arrayValueLength tripledArray, map (\elementIndex => arrayValueElementAt elementIndex tripledArray) [0, 3, 5])
         `shouldBe` ([1, 2, 4], usizeMaximumLength, [Just 3, Just 6, Just 12])

  test "an empty repeated array holds no element for a traversal to visit" $
    fst (runState (the Nat 0) (traverseArrayValueStoredElements (\element => do modify S; pure element) (repeatedArrayValue 0 'x')))
      `shouldBe` 0

  test "a repeated array whose every index is set no longer holds the repeated element" $
    let overwrittenArray = arrayValueWithElementUpdated 1 (const 'z') (arrayValueWithElementUpdated 0 (const 'y') (repeatedArrayValue 2 'x'))
        (visitCount, _) = runState (the Nat 0) (traverseArrayValueStoredElements (\element => do modify S; pure element) overwrittenArray)
    in (visitCount, arrayValueElementsInOrder overwrittenArray)
         `shouldBe` (2, ['y', 'z'])

  test "setting one index twice, and then another, keeps the repeated element at the index not set" $
    let setTwiceArray = arrayValueWithElementUpdated 0 (const 'z') (arrayValueWithElementUpdated 0 (const 'y') (repeatedArrayValue 3 'x'))
    in arrayValueElementsInOrder (arrayValueWithElementUpdated 1 (const 'w') setTwiceArray)
         `shouldBe` ['z', 'w', 'x']

  test "arrays with the same elements are equal however they hold them" $
    ( arrayValueOfElements [the Integer 7, 7, 7] == repeatedArrayValue 3 7
    , arrayValueWithElementUpdated 0 (const 1) (repeatedArrayValue 1 (the Integer 0)) == arrayValueOfElements [1]
    , arrayValueOfElements [] == repeatedArrayValue 0 (the Integer 5)
    ) `shouldBe` (True, True, True)

  test "arrays that differ in length, in one element or in the repeated element are not equal" $
    ( repeatedArrayValue 3 (the Integer 7) == repeatedArrayValue 4 7
    , arrayValueWithElementUpdated 1 (+ 1) (repeatedArrayValue 3 (the Integer 7)) == repeatedArrayValue 3 7
    , arrayValueWithElementUpdated 1 (const 0) (repeatedArrayValue 3 (the Integer 7)) == arrayValueWithElementUpdated 1 (const 0) (repeatedArrayValue 3 8)
    ) `shouldBe` (False, False, False)

  test "arrays of the largest usize length compare without visiting every index" $
    let updatedAtFirst = arrayValueWithElementUpdated 0 (const 'y') (repeatedArrayValue usizeMaximumLength 'x')
        updatedAtLast = arrayValueWithElementUpdated (minus usizeMaximumLength 1) (const 'y') (repeatedArrayValue usizeMaximumLength 'x')
    in (updatedAtFirst == updatedAtFirst, updatedAtFirst == updatedAtLast)
         `shouldBe` (True, False)

  test "every slice of an array holds the elements from its start on, up to its length" $
    let everyIndexSet = arrayValueOfElements [the Integer 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
        someIndexesSet = foldl (\arrayValue, elementIndex => arrayValueWithElementUpdated elementIndex (const (cast elementIndex)) arrayValue)
                           (repeatedArrayValue 12 (the Integer 100)) [1, 2, 5, 9, 11]
        sliceBounds = [(sliceStart, sliceLength) | sliceStart <- [0 .. 12], sliceLength <- [0 .. minus 12 sliceStart]]
        slicesDifferingFromLists = \arrayValue =>
          filter (\(sliceStart, sliceLength) =>
                    map arrayValueElementsInOrder (arrayValueSlice sliceStart sliceLength arrayValue)
                      /= Just (take sliceLength (drop sliceStart (arrayValueElementsInOrder arrayValue))))
                 sliceBounds
    in (slicesDifferingFromLists everyIndexSet, slicesDifferingFromLists someIndexesSet)
         `shouldBe` ([], [])

  test "a slice that runs past the array's end is Nothing, however the array holds its elements" $
    let boundsPastTheEnd = [(3, 1), (2, 2), (0, 4), (4, 0)]
        slicesPastTheEnd = \arrayValue => map (\(sliceStart, sliceLength) => arrayValueSlice sliceStart sliceLength arrayValue) boundsPastTheEnd
    in (all isNothing (slicesPastTheEnd (arrayValueOfElements [the Integer 1, 2, 3])), all isNothing (slicesPastTheEnd (repeatedArrayValue 3 (the Integer 7))))
         `shouldBe` (True, True)

  test "a slice holds the repeated element only when one of its own indexes does" $
    let updatedArray = arrayValueWithElementUpdated 2 (const 'z') (arrayValueWithElementUpdated 1 (const 'y') (repeatedArrayValue usizeMaximumLength 'x'))
        visitCountOfSlice = \sliceStart, sliceLength =>
          map (\slice => fst (runState (the Nat 0) (traverseArrayValueStoredElements (\element => do modify S; pure element) slice))) (arrayValueSlice sliceStart sliceLength updatedArray)
    in (visitCountOfSlice 1 2, visitCountOfSlice 2 (minus usizeMaximumLength 2), visitCountOfSlice 3 5)
         `shouldBe` (Just 2, Just 2, Just 1)
