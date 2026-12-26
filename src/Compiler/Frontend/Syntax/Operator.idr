module Compiler.Frontend.Syntax.Operator

import Derive.Prelude
import Language.Reflection

%default total
%language ElabReflection

--------------------------------------------------------------------------------
-- Operator vocabulary
--------------------------------------------------------------------------------
-- Centralizes the operator names used by expression, assignment, and type
-- nodes. These are VOCABULARY, not located AST nodes: an operator by itself
-- has no phase-dependent content, so there are no SurfaceAstPhase/CanonicalAstPhase/...
-- wrappers here. If a diagnostic needs to point at the operator itself
-- ("cannot apply `+` to operands of type `qbit`"), the owning expression
-- node should carry the operator's SourceSpan alongside the operator value --
-- that decision belongs to AST.idr, not here.
--
-- Each enum comes with a `show...Leaf` function giving the exact source
-- spelling, following the Token.idr convention, so diagnostics can quote the
-- operator as written. There are no `fromString` inverses: operators are
-- recognized by the parser from `Symbol` tokens, never from strings. Binary
-- precedence is shared here so parsing and pretty-printing use the same
-- binding strengths.
--------------------------------------------------------------------------------

--------------------------------------------------------------------------------
-- Borrows
--------------------------------------------------------------------------------

public export
data BorrowKind
  = SharedBorrow   -- &x
  | MutableBorrow  -- &mut x

%runElab derive "BorrowKind" [Eq]

public export
showBorrowKindLeaf : BorrowKind -> String
showBorrowKindLeaf borrowKind =
  case borrowKind of
    SharedBorrow  => "&"
    MutableBorrow => "&mut"

public export
implementation Show BorrowKind where
  show = showBorrowKindLeaf

--------------------------------------------------------------------------------
-- Unary operators
--------------------------------------------------------------------------------

-- The prefix `*` is not among them: `*x` names the place behind the reference x
-- (PlaceDereference in AST.idr).
public export
data UnaryOperator
  = UnaryNegate             -- -x
  | UnaryLogicalNot         -- !x: logical not on bool, flip on bit, bitwise not on integers
  | UnaryBorrow BorrowKind  -- &x / &mut x

%runElab derive "UnaryOperator" [Eq]

public export
showUnaryOperatorLeaf : UnaryOperator -> String
showUnaryOperatorLeaf unaryOperator =
  case unaryOperator of
    UnaryNegate     => "-"
    UnaryLogicalNot => "!"
    UnaryBorrow borrowKind => showBorrowKindLeaf borrowKind

public export
implementation Show UnaryOperator where
  show = showUnaryOperatorLeaf

--------------------------------------------------------------------------------
-- Binary operators
--------------------------------------------------------------------------------
-- Everything that appears between two expressions, EXCEPT:
--   * ranges (.. / ..=)      -- see RangeOperator; range endpoints are
--                               optional (a.., ..5, ..), which no ordinary
--                               binary node can express
--   * `as` casts             -- right operand is a TYPE, not an expression;
--                               AST.idr gives casts their own node
--   * `.tensor(...)` etc.    -- method-call syntax, not an operator
--
-- Note `+`, `-`, `*` also build qstate expressions
-- (zero - phase(turns(1, 3)) * one); surface-syntactically they are the
-- same operators, and the quantum reading is a typing concern.
--------------------------------------------------------------------------------

public export
data BinaryOperator
  = BinaryAdd           -- +
  | BinarySubtract      -- -
  | BinaryMultiply      -- *
  | BinaryDivide        -- /
  | BinaryRemainder     -- %
  | BinaryEqual         -- ==
  | BinaryNotEqual      -- !=
  | BinaryGreater       -- >
  | BinaryGreaterEqual  -- >=
  | BinaryLess          -- <
  | BinaryLessEqual     -- <=
  | BinaryLogicalAnd    -- &&
  | BinaryLogicalOr     -- ||
  | BinaryBitAnd        -- &
  | BinaryBitOr         -- |
  | BinaryBitXor        -- ^
  | BinaryShiftLeft     -- <<
  | BinaryShiftRight    -- >>

%runElab derive "BinaryOperator" [Eq]

public export
showBinaryOperatorLeaf : BinaryOperator -> String
showBinaryOperatorLeaf binaryOperator =
  case binaryOperator of
    BinaryAdd          => "+"
    BinarySubtract     => "-"
    BinaryMultiply     => "*"
    BinaryDivide       => "/"
    BinaryRemainder    => "%"
    BinaryEqual        => "=="
    BinaryNotEqual     => "!="
    BinaryGreater      => ">"
    BinaryGreaterEqual => ">="
    BinaryLess         => "<"
    BinaryLessEqual    => "<="
    BinaryLogicalAnd   => "&&"
    BinaryLogicalOr    => "||"
    BinaryBitAnd       => "&"
    BinaryBitOr        => "|"
    BinaryBitXor       => "^"
    BinaryShiftLeft    => "<<"
    BinaryShiftRight   => ">>"

public export
implementation Show BinaryOperator where
  show = showBinaryOperatorLeaf

||| Binary operator precedence. Higher values bind more tightly.
||| Casts, unary operators and postfix expressions bind more tightly
||| than these operators; ranges bind less tightly.
public export
binaryOperatorPrecedence : BinaryOperator -> Nat
binaryOperatorPrecedence binaryOperator =
  case binaryOperator of
    BinaryMultiply     => 80
    BinaryDivide       => 80
    BinaryRemainder    => 80
    BinaryAdd          => 75
    BinarySubtract     => 75
    BinaryShiftLeft    => 70
    BinaryShiftRight   => 70
    BinaryBitAnd       => 65
    BinaryBitXor       => 60
    BinaryBitOr        => 55
    BinaryEqual        => 50
    BinaryNotEqual     => 50
    BinaryGreater      => 50
    BinaryGreaterEqual => 50
    BinaryLess         => 50
    BinaryLessEqual    => 50
    BinaryLogicalAnd   => 45
    BinaryLogicalOr    => 40

--------------------------------------------------------------------------------
-- Assignment operators
--------------------------------------------------------------------------------
-- Operators of assignment STATEMENTS (x = 5; x += 1; x <<= 1; ...), used
-- together with an assignment-target node in AST.idr.
--
-- Compound assignments keep their operator through the whole frontend:
-- desugaring does not rewrite `x += e` into `x = x + e`, since copying the
-- target would evaluate it twice (`xs[i()] += 1`). They are expanded only
-- when lowering to the core IR, once types and places are known.
--------------------------------------------------------------------------------

public export
data AssignmentOperator
  = AssignValue       -- =
  | AssignAdd         -- +=
  | AssignSubtract    -- -=
  | AssignMultiply    -- *=
  | AssignDivide      -- /=
  | AssignRemainder   -- %=
  | AssignBitAnd      -- &=
  | AssignBitOr       -- |=
  | AssignBitXor      -- ^=
  | AssignShiftLeft   -- <<=
  | AssignShiftRight  -- >>=

%runElab derive "AssignmentOperator" [Eq]

public export
showAssignmentOperatorLeaf : AssignmentOperator -> String
showAssignmentOperatorLeaf assignmentOperator =
  case assignmentOperator of
    AssignValue      => "="
    AssignAdd        => "+="
    AssignSubtract   => "-="
    AssignMultiply   => "*="
    AssignDivide     => "/="
    AssignRemainder  => "%="
    AssignBitAnd     => "&="
    AssignBitOr      => "|="
    AssignBitXor     => "^="
    AssignShiftLeft  => "<<="
    AssignShiftRight => ">>="

public export
implementation Show AssignmentOperator where
  show = showAssignmentOperatorLeaf

--------------------------------------------------------------------------------
-- Let-binding operators
--------------------------------------------------------------------------------
-- The operator between a let-binder and its initializer:
--
--   let q: qbit = f(q);    -- ordinary binding
--   let q: qbit := f(q);   -- := marks the binding for AUTOMATIC UNCOMPUTATION
--                           -- when the enclosing function returns
--
-- `:=` is deliberately NOT an AssignmentOperator: it is legal only in `let`
-- bindings, never in assignment statements (there is no `x := e;`), and it
-- changes the binding's semantics rather than performing a different
-- operation. Keeping it in a separate two-value enum lets the Let node in
-- AST.idr require exactly one of these two markers, and makes `x := 5;`
-- unrepresentable as an assignment statement by construction.
--------------------------------------------------------------------------------

public export
data LetBindingOperator
  = LetBindEquals         -- =
  | LetBindAutoUncompute  -- :=

%runElab derive "LetBindingOperator" [Eq]

public export
showLetBindingOperatorLeaf : LetBindingOperator -> String
showLetBindingOperatorLeaf letBindingOperator =
  case letBindingOperator of
    LetBindEquals        => "="
    LetBindAutoUncompute => ":="

public export
implementation Show LetBindingOperator where
  show = showLetBindingOperatorLeaf

--------------------------------------------------------------------------------
-- Range operators
--------------------------------------------------------------------------------
-- Distinguishes only inclusive vs. exclusive. The optionality of the
-- endpoints (a..b, a.., ..b, ..=b, ..) is represented on the range
-- EXPRESSION node in AST.idr as `Maybe` start / `Maybe` end -- the operator
-- itself is the same `..` in `1..6` and in a bare `..`.
--
-- (`..= ` with no end, i.e. `a..=`, is not valid source; that is a parser
-- rejection, not an AST-level impossibility.)
--------------------------------------------------------------------------------

public export
data RangeOperator
  = RangeExclusive  -- ..
  | RangeInclusive  -- ..=

%runElab derive "RangeOperator" [Eq]

public export
showRangeOperatorLeaf : RangeOperator -> String
showRangeOperatorLeaf rangeOperator =
  case rangeOperator of
    RangeExclusive => ".."
    RangeInclusive => "..="

public export
implementation Show RangeOperator where
  show = showRangeOperatorLeaf

public export
data RangeShape = BoundedRange RangeOperator   -- a..b, a..=b
                | ReversedRange RangeOperator  -- rev(a..b), rev(a..=b)
                | FromRange                    -- a..
                | ToRange RangeOperator        -- ..b, ..=b
                | FullRange

%runElab derive "RangeShape" [Eq]

public export
showRangeShape : RangeShape -> String
showRangeShape rangeShape =
  case rangeShape of
    BoundedRange rangeOperator => "a" ++ showRangeOperatorLeaf rangeOperator ++ "b"
    ReversedRange rangeOperator => "rev(a" ++ showRangeOperatorLeaf rangeOperator ++ "b)"
    FromRange => "a.."
    ToRange rangeOperator => showRangeOperatorLeaf rangeOperator ++ "b"
    FullRange => ".."

public export
implementation Show RangeShape where
  show = showRangeShape
