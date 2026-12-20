module DSL.AngleExpression

import public DSL.Angle
import public DSL.Classical

%default total

||| Every constant and variable in an expression has the same bit width.
public export
data AngleExpr : ClassicalContext -> (bitWidth : Nat) -> Type where
  Const : Angle bitWidth -> AngleExpr ctx bitWidth
  Var   : Elem (AngleTy bitWidth) ctx -> AngleExpr ctx bitWidth
  Neg   : AngleExpr ctx bitWidth -> AngleExpr ctx bitWidth
  Add   : AngleExpr ctx bitWidth -> AngleExpr ctx bitWidth -> AngleExpr ctx bitWidth
  Times : Integer -> AngleExpr ctx bitWidth -> AngleExpr ctx bitWidth

-- Negates an expression: a constant is negated directly, and the negation of
-- a negation is the inner expression.
public export
negateAngleExpr : AngleExpr ctx bitWidth -> AngleExpr ctx bitWidth
negateAngleExpr (Const theta) = Const (negateAngle theta)
negateAngleExpr (Neg e)       = e
negateAngleExpr e             = Neg e

-- pi/2, as a constant with the bit width of the given angle expression.
public export
halfPiAngleExprWithBitWidthOf : AngleExpr ctx bitWidth -> AngleExpr ctx bitWidth
halfPiAngleExprWithBitWidthOf _ = Const (MkAngle 1 2 Oh Oh Oh Oh)

--------------------------------------------------------------------------------
-- Constant evaluation
--
-- Rounding after each step would let Times multiply the rounding error and
-- make the result depend on how the expression is grouped.
--------------------------------------------------------------------------------

-- An angle numerator*pi/denominator, kept modulo 4pi in [-2pi, 2pi) and in
-- lowest terms like an Angle, but whose denominator may exceed
-- largestAngleDenominator, so that no step of an evaluation loses anything.
record ExactAngle where
  constructor MkExactAngle
  exactNumerator : Integer
  exactDenominator : Integer

-- The exact angle numerator*pi/denominator, for a positive denominator, reduced
-- modulo 4pi into [-2pi, 2pi) and to lowest terms, as angleFromFractionOfPi
-- reduces an Angle, but with no bound on the denominator.
exactAngleFromFractionOfPi : (numerator, denominator : Integer) -> ExactAngle
exactAngleFromFractionOfPi numerator denominator =
  let numeratorInRange = (numerator + 2 * denominator) `mod` (4 * denominator) - 2 * denominator
      commonDivisor = greatestCommonDivisor numeratorInRange denominator
  in MkExactAngle (numeratorInRange `div` commonDivisor) (denominator `div` commonDivisor)

exactAngleOf : AngleExpr ctx bitWidth -> Maybe ExactAngle
exactAngleOf (Const (MkAngle numerator denominator _ _ _ _)) =
  Just (MkExactAngle numerator denominator)
exactAngleOf (Var _) = Nothing
exactAngleOf (Neg angle) = do
  MkExactAngle numerator denominator <- exactAngleOf angle
  pure (exactAngleFromFractionOfPi (negate numerator) denominator)
exactAngleOf (Add left right) = do
  MkExactAngle leftNumerator leftDenominator <- exactAngleOf left
  MkExactAngle rightNumerator rightDenominator <- exactAngleOf right
  pure (exactAngleFromFractionOfPi
          (leftNumerator * rightDenominator + rightNumerator * leftDenominator)
          (leftDenominator * rightDenominator))
exactAngleOf (Times multiplier angle) = do
  MkExactAngle numerator denominator <- exactAngleOf angle
  pure (exactAngleFromFractionOfPi (multiplier * numerator) denominator)

-- Values whose denominator exceeds largestAngleDenominator are rounded to the
-- nearest multiple of pi/largestAngleDenominator, with halfway cases rounded up.
-- Exact angles have positive denominators, which Idris cannot prove for Integer.
angleRoundedToLargestDenominator : ExactAngle -> Angle bitWidth
angleRoundedToLargestDenominator (MkExactAngle numerator denominator) =
  let roundedNumerator =
        (2 * numerator * largestAngleDenominator + denominator) `div` (2 * denominator)
  in case (soIfTrue (denominator > 0), soIfTrue (denominator <= largestAngleDenominator)) of
       (Just denominatorPos, Just denominatorBounded) =>
         angleFromFractionOfPi bitWidth numerator denominator
       (Just _, Nothing) =>
         angleFromFractionOfPi bitWidth roundedNumerator largestAngleDenominator
       (Nothing, _) =>
         assert_total (idris_crash "angleRoundedToLargestDenominator: the denominator of an exact angle is not positive")

||| Evaluate a constant expression exactly, rounding only the final value to
||| fit the denominator bound of Angle. Return Nothing if a variable occurs.
export
constantAngleOf : AngleExpr ctx bitWidth -> Maybe (Angle bitWidth)
constantAngleOf expression = map angleRoundedToLargestDenominator (exactAngleOf expression)
