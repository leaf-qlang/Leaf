module DSL.RadiansTest

-- Run-time checks for Radians: the facts that Idris does not evaluate while a
-- module type checks, namely the sign of -0.0 and the fallback of the arithmetic.
-- Facts that Idris does evaluate are checked in DSL.RadiansCompileTimeTest.

import DSL.Core
import TestFramework

%default total

-- shouldBe compares with ==, which cannot see the sign of zero.
angleIsNegativeZero : Radians -> Bool
angleIsNegativeZero (MkRadians angle) = isNegativeZero angle

export
runRadiansTests : IO Bool
runRadiansTests = runTests $ Test.do
  -- Force a failed native candidate and recover the wrapped sum from the two original operands.
  test "the arithmetic fallback retains the sum modulo the stored period" $
    let ticks = angleTicks 4.0 + angleTicks 4.0
    in reduceArithmeticResult (0.0 / 0.0) ticks `shouldBe` MkRadians (8.0 - fourPi)

  test "importing -0.0 gives 0.0" $
    map angleIsNegativeZero (radiansFromDouble (-0.0)) `shouldBe` Just False
