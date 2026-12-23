module TypeChecker.EffectLatticeTest

import Data.List
import TestFramework

import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.TypeChecker.EffectOrder

%default total

-- The effect order is
--
--   classical ≤ uncompsafe ≤ unitary ≤ {isometry, coisometry} ≤ general
--
-- with isometry and coisometry incomparable. The expected results below are
-- computed from documentedUpperBounds, which spells the order out, never from
-- the functions under test.

allEffects : List FunctionEffect
allEffects = [EffectClassical, EffectUncompsafe, EffectUnitary, EffectIsometry, EffectCoisometry, EffectGeneral]

allEffectPairs : List (FunctionEffect, FunctionEffect)
allEffectPairs = [(firstEffect, secondEffect) | firstEffect <- allEffects, secondEffect <- allEffects]

allEffectTriples : List (FunctionEffect, FunctionEffect, FunctionEffect)
allEffectTriples =
  [(firstEffect, secondEffect, thirdEffect) | firstEffect <- allEffects, secondEffect <- allEffects, thirdEffect <- allEffects]

||| Every effect that is at least the given one, the effect itself included.
documentedUpperBounds : FunctionEffect -> List FunctionEffect
documentedUpperBounds effect =
  case effect of
    EffectClassical  => [EffectClassical, EffectUncompsafe, EffectUnitary, EffectIsometry, EffectCoisometry, EffectGeneral]
    EffectUncompsafe => [EffectUncompsafe, EffectUnitary, EffectIsometry, EffectCoisometry, EffectGeneral]
    EffectUnitary    => [EffectUnitary, EffectIsometry, EffectCoisometry, EffectGeneral]
    EffectIsometry   => [EffectIsometry, EffectGeneral]
    EffectCoisometry => [EffectCoisometry, EffectGeneral]
    EffectGeneral    => [EffectGeneral]

documentedIsAtMost : (effect : FunctionEffect) -> (upperBoundEffect : FunctionEffect) -> Bool
documentedIsAtMost effect upperBoundEffect = upperBoundEffect `elem` documentedUpperBounds effect

||| The greatest common lower bound of two effects in the documented order, found by
||| searching every effect.
documentedMeet : FunctionEffect -> FunctionEffect -> Maybe FunctionEffect
documentedMeet firstEffect secondEffect =
  let commonLowerBounds = filter (\candidate => documentedIsAtMost candidate firstEffect && documentedIsAtMost candidate secondEffect) allEffects
  in find (\candidate => all (\lowerBound => documentedIsAtMost lowerBound candidate) commonLowerBounds) commonLowerBounds

||| The least common upper bound of two effects in the documented order, found by
||| searching every effect.
documentedJoin : FunctionEffect -> FunctionEffect -> Maybe FunctionEffect
documentedJoin firstEffect secondEffect =
  let commonUpperBounds = filter (\candidate => documentedIsAtMost firstEffect candidate && documentedIsAtMost secondEffect candidate) allEffects
  in find (\candidate => all (\upperBound => documentedIsAtMost candidate upperBound) commonUpperBounds) commonUpperBounds

testOrderOfPair : (FunctionEffect, FunctionEffect) -> List TestResult
testOrderOfPair (effect, upperBoundEffect) =
  test "isEffectAtMost \{show effect} \{show upperBoundEffect}" $
    isEffectAtMost effect upperBoundEffect `shouldBe` documentedIsAtMost effect upperBoundEffect

testMeetOfPair : (FunctionEffect, FunctionEffect) -> List TestResult
testMeetOfPair (firstEffect, secondEffect) =
  test "meetEffects \{show firstEffect} \{show secondEffect}" $
    Just (meetEffects firstEffect secondEffect) `shouldBe` documentedMeet firstEffect secondEffect

testJoinOfPair : (FunctionEffect, FunctionEffect) -> List TestResult
testJoinOfPair (firstEffect, secondEffect) =
  test "joinEffects \{show firstEffect} \{show secondEffect}" $
    Just (joinEffects firstEffect secondEffect) `shouldBe` documentedJoin firstEffect secondEffect

export
runEffectLatticeTests : IO Bool
runEffectLatticeTests = runTests $ Test.do
  concatMap testOrderOfPair allEffectPairs

  test "the effect order is reflexive" $
    all (\effect => isEffectAtMost effect effect) allEffects `shouldBe` True

  test "the effect order is antisymmetric" $
    filter (\(firstEffect, secondEffect) => isEffectAtMost firstEffect secondEffect && isEffectAtMost secondEffect firstEffect && firstEffect /= secondEffect) allEffectPairs
      `shouldBe` []

  test "the effect order is transitive" $
    filter (\(firstEffect, secondEffect, thirdEffect) => isEffectAtMost firstEffect secondEffect && isEffectAtMost secondEffect thirdEffect && not (isEffectAtMost firstEffect thirdEffect)) allEffectTriples
      `shouldBe` []

  test "isometry and coisometry are incomparable" $
    (isEffectAtMost EffectIsometry EffectCoisometry, isEffectAtMost EffectCoisometry EffectIsometry) `shouldBe` (False, False)

  concatMap testMeetOfPair allEffectPairs

  test "the meet of isometry and coisometry is unitary" $
    (meetEffects EffectIsometry EffectCoisometry, meetEffects EffectCoisometry EffectIsometry) `shouldBe` (EffectUnitary, EffectUnitary)

  concatMap testJoinOfPair allEffectPairs

  test "the join of isometry and coisometry is general" $
    (joinEffects EffectIsometry EffectCoisometry, joinEffects EffectCoisometry EffectIsometry) `shouldBe` (EffectGeneral, EffectGeneral)
