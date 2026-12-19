module DSL.AngleExpressionCompileTimeTest

-- Angle expressions can be constructed and reduced without importing gates
-- or circuits. A variable gets its bit width from the classical context.

import DSL.AngleExpression

%default total

failing "Mismatch between"
  variableWithWrongBitWidth : AngleExpr [AngleTy 32] 64
  variableWithWrongBitWidth = Var Here

variableWithDeclaredBitWidth : AngleExpr [AngleTy 32] 32
variableWithDeclaredBitWidth = Var Here

-- Negating an existing Neg recovers the original symbolic expression.
negateNegatedExpression : (expr : AngleExpr ctx width) -> negateAngleExpr (Neg expr) = expr
negateNegatedExpression expr = Refl

-- The variable supplies the width proof even when there is no constant.
halfPiFromSymbolicExpression :
  halfPiAngleExprWithBitWidthOf (the (AngleExpr [AngleTy 64] 64) (Times 2 (Neg (Var Here))))
    = Const (angleFromFractionOfPi 64 1 2)
halfPiFromSymbolicExpression = Refl
