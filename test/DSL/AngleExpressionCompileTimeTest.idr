module DSL.AngleExpressionCompileTimeTest

-- Angle expressions can be constructed and reduced without importing gates
-- or circuits. A variable gets its bit width from the classical context.

import DSL.AngleExpression

%default total

-- Rejects a variable used with a bit width other than that of its context entry.
failing "Mismatch between"
  variableWithWrongBitWidth : AngleExpr [AngleTy 32] 64
  variableWithWrongBitWidth = Var Here

-- Accepts the same variable with the bit width of its context entry.
variableWithDeclaredBitWidth : AngleExpr [AngleTy 32] 32
variableWithDeclaredBitWidth = Var Here

-- Negating an existing Neg recovers the original symbolic expression.
negateNegatedExpression : (expr : AngleExpr ctx width) -> negateAngleExpr (Neg expr) = expr
negateNegatedExpression expr = Refl
