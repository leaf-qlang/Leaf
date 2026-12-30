module Compiler.Frontend.TypeChecker.TypeError

import Data.String

import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator

%default total

--------------------------------------------------------------------------------
-- Type checker errors
--------------------------------------------------------------------------------
-- Every diagnostic of the type checker, with its message for the user. Some belong
-- to checks that are not implemented yet, such as most of those about ownership and
-- cleanup, so nothing reports them for now.
--
-- An error that may be about a type not known in full holds a TcType, whose unknown parts
-- are shown as `_`. An error that is reported only once every type is final holds a LeafType.
--------------------------------------------------------------------------------

public export
data TypeError
  = TypeMismatch TcType TcType SourceSpan                      -- expected type, actual type
  | CannotInferType SourceSpan                                 -- insufficient information to determine a type
  | NotCallable TcType SourceSpan                              -- attempted to call a value whose type is not callable
  | WrongArgumentCount Nat Nat SourceSpan                      -- expected count, actual count
  | InvalidUnaryOperand String TcType SourceSpan               -- operator, operand type
  | InvalidBinaryOperands String TcType TcType SourceSpan      -- operator, left type, right type
  | NotIndexable TcType SourceSpan                             -- attempted indexing on an unsupported type
  | NotIterable TcType SourceSpan                              -- attempted iterating over a value of a type that does not support iteration
  | DecimalLiteralExpected String SourceSpan                   -- tuple index that is not a decimal number without leading zeros, as written, ex: t.01
  | IntegerLiteralOutOfRange Integer LeafType SourceSpan       -- literal value, target type
  | FloatLiteralOutOfRange String LeafType SourceSpan          -- literal as written, target type, ex: let x: f32 = 1e39;
  | InvalidCast LeafType LeafType SourceSpan                   -- source type, target type
  | InvalidQuantumQualifier String LeafType SourceSpan         -- qualifier, type of the binding, ex: let linear n: i32 = 5;
  | InvalidQbitReference SourceSpan                            -- explicit 'mut' on a qbit reference, ex: &mut q where q: qbit or q: &qbit
  | InvalidConditionType String TcType SourceSpan              -- construct (if or while), actual type, ex: if q { ... } where q: qbit
  | QuantumWidthMismatch String Nat Nat SourceSpan             -- context, expected width, actual width. ex: ctrl(&q0, &q1).on(bs"1").apply(H)(&target);
  | EffectViolation FunctionEffect FunctionEffect SourceSpan   -- enclosing effect restriction, offending operation's effect, ex: measr(&q) inside a unitary function, or a const fn declared unitary
  | MissingCapability String SourceSpan                        -- required capability (adjoint or ctrl), ex: adjoint(f) when f has no established adjoint support
  | InvalidQuantumPattern String SourceSpan                    -- explanation of the invalid pattern: mixing integer and basis-string patterns in one qmatch, using _ in smatch.
  | CyclicDeclaration (List String) SourceSpan                 -- symbols involved in a declaration dependency cycle
  -- Constant evaluation
  | NotAConstantExpression SourceSpan                          -- non-const or indirect call, for loop, quantum operation or comparison of non-primitives in a const context,
                                                               -- a mutable reference in a constant's value, or an angle from NaN, an infinity or a literal of 10^309 or more
  | IncorrectArrayLengthType TcType SourceSpan                 -- type of a length, repeat count or qalloc count that is not usize
  | ArithmeticOverflow LeafType SourceSpan                     -- type of the overflowing operation, ex: 255u8 + 1 or 1u8 << 8
  | DivisionByZeroInConstant SourceSpan                        -- in a constant, or in a function's body when the divisor is known
  | TurnsDenominatorOutOfRange Integer SourceSpan              -- constant denominator of turns(n, d) outside 1..2^62
  | ConstEvaluationLimitExceeded SourceSpan                    -- constant evaluation ran out of steps
  | InvalidConstantControlFlow String SourceSpan               -- jump keyword leaving a constant expression, ex: qalloc({ break; 3 })
  -- Expressions, patterns and places
  | UnknownMember String SourceSpan                            -- member name; no supported type has named fields or methods
  | InvalidBuiltinContext String SourceSpan                    -- builtin used outside a call or a valid position, ex: let m = measr;
  | UnsupportedFeature String SourceSpan                       -- excluded construct, ex: let scratch, or a string literal outside Param
  | ParamNameNotStringLiteral SourceSpan                       -- Param argument that is not a direct string literal, ex: Param(names[i]) or Param(5)
  | IndexOutOfBounds Integer Nat SourceSpan                    -- index, length
  | UnsizedValue TcType SourceSpan                             -- unsized type used by value, ex: let s = a[1..3];
  | RepeatedElementNotCopyable LeafType SourceSpan             -- element type, ex: [q; 3] with q: qbit
  | NotARange TcType SourceSpan                                -- type of a rev operand that is not a range, ex: rev(5)
  | NotAnArrayOrSlice TcType SourceSpan                        -- type of a len operand that is neither an array nor a slice, ex: len(5)
  | InvalidMathArgument String TcType SourceSpan               -- math function, type of an argument that none of its overloads takes, ex: abs(5u8) or sin(true)
  | MissingRangeEndpoint String SourceSpan                     -- construct needing the endpoint (rev or for), ex: rev(1..)
  | BackwardsRange Integer RangeOperator Integer SourceSpan    -- start, operator, end, ex: &a[3..=1]
  | WrongPatternArity Nat Nat SourceSpan                       -- value's element count, pattern's element count
  | PatternShapeMismatch String TcType SourceSpan              -- pattern kind (tuple or array), value's type, ex: let (a, b) = 5;
  | RefutableBindingPattern SourceSpan                         -- ex: let ZERO = 0; where ZERO is a constant
  | QuantumUsageMismatch QuantumUsageQualifier QuantumUsageQualifier SourceSpan  -- required, actual, ex: let affine r = H(q); with q linear
  | BreakValueInUnitLoop SourceSpan                            -- break with a value inside while or for
  | AssignmentThroughSharedReference SourceSpan                -- ex: r[0] = 0; where r: &[i32]
  | MutableBorrowThroughSharedReference SourceSpan             -- ex: &mut r.0 where r: &(i32, i32), or &mut *r where r: &i32
  | InvalidAssignmentTarget String String SourceSpan           -- symbol kind (constant, function), name, ex: N = 2; or N[0] = 2; where N is a constant
  | AssignmentThroughQbitReference SourceSpan                  -- ex: p.1 = 5; where p: &(qbit, i32), or qs[0] = q; where qs: &[qbit]
  | DereferenceOfQbitReference SourceSpan                      -- ex: *q where q: &qbit, or *p where p: &(qbit, i32)
  -- Effects and attributes
  | InvalidAttributeEffect String FunctionEffect SourceSpan    -- attribute, function effect, ex: #[qasm_gate] general fn
  | JumpOutOfQuantumBlock String SourceSpan                    -- jump keyword leaving a ctrl or adjoint block
  -- Ownership, initialization and cleanup
  | LinearQbitNotConsumed SourceSpan                           -- binding or temporary holding a linear qbit that is never consumed
  | UseAfterMove String SourceSpan                             -- local used after it was moved
  | UntrackedElementMove SourceSpan                            -- move out of an array through a dynamic index
  | MoveOutOfBorrow SourceSpan                                 -- move of an owned qbit out through a reference
  | OverlappingBorrow SourceSpan                               -- access conflicting with a live exclusive loan
  | MutableBorrowOfImmutable String SourceSpan                 -- local borrowed with &mut but not declared mut
  | ImmutableAssignment String SourceSpan                      -- local written again without mut
  | UninitializedPlace String SourceSpan                       -- local read before it is definitely initialized
  | EscapingReference SourceSpan                               -- reference that outlives its referent
  | AmbiguousReturnedReference SourceSpan                      -- result holding a reference, with two or more references in the parameter types to borrow from
  | UnprovableCleanup SourceSpan                               -- scratch, := or uncompute without a valid inverse and release
  | UnprovableTransformation String SourceSpan                 -- adjoint or ctrl region that cannot be transformed

export
showTypeError : TypeError -> String
showTypeError typeError =
  case typeError of
    TypeMismatch expectedType actualType sourceSpan =>
      at sourceSpan $ "Expected type '" ++ show expectedType ++ "', but found '" ++ show actualType ++ "'."
    CannotInferType sourceSpan =>
      at sourceSpan "Cannot infer the type; add a type annotation."
    NotCallable calleeType sourceSpan =>
      at sourceSpan $ "Cannot call a value of type '" ++ show calleeType ++ "'."
    WrongArgumentCount expectedCount actualCount sourceSpan =>
      at sourceSpan $ "Expected " ++ show expectedCount ++ " argument(s), but received " ++ show actualCount ++ "."
    InvalidUnaryOperand operatorName operandType sourceSpan =>
      at sourceSpan $ "Operator '" ++ operatorName ++ "' cannot be applied to type '" ++ show operandType ++ "'."
    InvalidBinaryOperands operatorName leftType rightType sourceSpan =>
      at sourceSpan $ "Operator '" ++ operatorName ++ "' cannot be applied to types '" ++ show leftType ++ "' and '" ++ show rightType ++ "'."
    NotIndexable indexedType sourceSpan =>
      at sourceSpan $ "Cannot index a value of type '" ++ show indexedType ++ "'."
    NotIterable iterateType sourceSpan =>
      at sourceSpan $ "Cannot iterate over a value of type '" ++ show iterateType ++ "'."
    DecimalLiteralExpected literalString sourceSpan =>
      at sourceSpan $ "Expected a decimal number but got '" ++ literalString ++ "'."
    IntegerLiteralOutOfRange literalValue targetType sourceSpan =>
      at sourceSpan $ "Integer literal " ++ show literalValue ++ " is out of range for type '" ++ show targetType ++ "'."
    FloatLiteralOutOfRange rawLiteralText targetType sourceSpan =>
      at sourceSpan $ "Float literal " ++ rawLiteralText ++ " is out of range for type '" ++ show targetType ++ "'."
    InvalidCast sourceType targetType sourceSpan =>
      at sourceSpan $ "Cannot cast type '" ++ show sourceType ++ "' to '" ++ show targetType ++ "'."
    InvalidQuantumQualifier qualifierName annotatedType sourceSpan =>
      at sourceSpan $ "Quantum qualifier '" ++ qualifierName ++ "' is not valid for type '" ++ show annotatedType ++ "'."
    InvalidQbitReference sourceSpan =>
      at sourceSpan "Qbit references are mutable by default; omit 'mut' from the reference."
    InvalidConditionType constructName conditionType sourceSpan =>
      at sourceSpan $ "Type '" ++ show conditionType ++ "' is not a valid condition type for '" ++ constructName ++ "'."
    QuantumWidthMismatch widthContext expectedWidth actualWidth sourceSpan =>
      at sourceSpan $ "Quantum width mismatch in " ++ widthContext ++ ": expected " ++ show expectedWidth ++ ", but found " ++ show actualWidth ++ "."
    EffectViolation enclosingEffect operationEffect sourceSpan =>
      at sourceSpan $ "An operation with effect '" ++ show operationEffect ++ "' is not permitted in a function with effect '" ++ show enclosingEffect ++ "'."
    MissingCapability capabilityName sourceSpan =>
      at sourceSpan $ "The callable does not have established support for '" ++ capabilityName ++ "'."
    InvalidQuantumPattern explanation sourceSpan =>
      at sourceSpan $ "Invalid quantum pattern: " ++ explanation
    CyclicDeclaration cycleSymbolNames sourceSpan =>
      at sourceSpan $ "Cyclic declaration dependency involving symbols " ++ (joinBy ", " $ map (\symbolName => "'" ++ symbolName ++ "'") cycleSymbolNames) ++ "."
    NotAConstantExpression sourceSpan =>
      at sourceSpan "This expression cannot be evaluated at compile time."
    IncorrectArrayLengthType lengthType sourceSpan =>
      at sourceSpan $ "An array length, repeat count or qubit count must have type 'usize', but has type '" ++ show lengthType ++ "'."
    ArithmeticOverflow operationType sourceSpan =>
      at sourceSpan $ "Arithmetic overflow in an operation on type '" ++ show operationType ++ "'."
    DivisionByZeroInConstant sourceSpan =>
      at sourceSpan "Division by zero."
    TurnsDenominatorOutOfRange denominator sourceSpan =>
      at sourceSpan $ "The denominator of 'turns' must be between 1 and 2^62, but is " ++ show denominator ++ "."
    ConstEvaluationLimitExceeded sourceSpan =>
      at sourceSpan "Constant evaluation exceeded its step limit."
    InvalidConstantControlFlow jumpKeyword sourceSpan =>
      at sourceSpan $ "'" ++ jumpKeyword ++ "' cannot leave a constant expression."
    UnknownMember memberName sourceSpan =>
      at sourceSpan $ "No member '" ++ memberName ++ "' exists on this value."
    InvalidBuiltinContext builtinName sourceSpan =>
      at sourceSpan $ "The builtin '" ++ builtinName ++ "' cannot be used here."
    UnsupportedFeature featureName sourceSpan =>
      at sourceSpan $ "'" ++ featureName ++ "' is not supported."
    ParamNameNotStringLiteral sourceSpan =>
      at sourceSpan "Param takes the parameter's name as a string literal, as in Param(\"theta\")."
    IndexOutOfBounds index valueLength sourceSpan =>
      at sourceSpan $ "Index " ++ show index ++ " is out of bounds for length " ++ show valueLength ++ "."
    UnsizedValue unsizedType sourceSpan =>
      at sourceSpan $ "A value of unsized type '" ++ show unsizedType ++ "' must be used through a reference."
    RepeatedElementNotCopyable elementType sourceSpan =>
      at sourceSpan $ "A value of type '" ++ show elementType ++ "' cannot be copied into each element of a repeat expression."
    NotARange operandType sourceSpan =>
      at sourceSpan $ "Expected a range, but found a value of type '" ++ show operandType ++ "'."
    NotAnArrayOrSlice operandType sourceSpan =>
      at sourceSpan $ "Expected an array or a slice, but found a value of type '" ++ show operandType ++ "'."
    InvalidMathArgument functionName argumentType sourceSpan =>
      at sourceSpan $ "The function '" ++ functionName ++ "' cannot be applied to a value of type '" ++ show argumentType ++ "'."
    MissingRangeEndpoint constructName sourceSpan =>
      at sourceSpan $ "The range is missing an endpoint that '" ++ constructName ++ "' needs."
    BackwardsRange rangeStart rangeOperator rangeEnd sourceSpan =>
      at sourceSpan $ "The range " ++ show rangeStart ++ show rangeOperator ++ show rangeEnd ++ " runs backwards."
    WrongPatternArity valueElementCount patternElementCount sourceSpan =>
      at sourceSpan $ "The value has " ++ show valueElementCount ++ " element(s), but the pattern has " ++ show patternElementCount ++ "."
    PatternShapeMismatch patternKind valueType sourceSpan =>
      let indefiniteArticle = if patternKind == "array" then "an" else "a"
      in at sourceSpan $ "Cannot match a value of type '" ++ show valueType ++ "' with " ++ indefiniteArticle ++ " " ++ patternKind ++ " pattern."
    RefutableBindingPattern sourceSpan =>
      at sourceSpan "This pattern does not match every value; a binding needs an irrefutable pattern."
    QuantumUsageMismatch requiredUsage actualUsage sourceSpan =>
      at sourceSpan $ "Expected a '" ++ show requiredUsage ++ "' qbit, but found a '" ++ show actualUsage ++ "' qbit; use weaken to make a linear qbit affine."
    BreakValueInUnitLoop sourceSpan =>
      at sourceSpan "A 'while' or 'for' loop cannot break with a value."
    AssignmentThroughSharedReference sourceSpan =>
      at sourceSpan "Cannot assign through a shared reference."
    MutableBorrowThroughSharedReference sourceSpan =>
      at sourceSpan "Cannot borrow mutably through a shared reference."
    InvalidAssignmentTarget symbolKindDescription symbolName sourceSpan =>
      at sourceSpan $ "Cannot assign to the " ++ symbolKindDescription ++ " '" ++ symbolName ++ "'; only a local variable or a parameter can be assigned."
    AssignmentThroughQbitReference sourceSpan =>
      at sourceSpan "Nothing behind a qbit reference can be assigned; apply quantum operations through the reference, or take the value owned and return it instead."
    DereferenceOfQbitReference sourceSpan =>
      at sourceSpan "A qbit reference cannot be dereferenced; apply the operation to the reference directly, as in H(q)."
    InvalidAttributeEffect attributeName functionEffect sourceSpan =>
      at sourceSpan $ "The attribute '" ++ attributeName ++ "' is not allowed on a function with effect '" ++ show functionEffect ++ "'."
    JumpOutOfQuantumBlock jumpKeyword sourceSpan =>
      at sourceSpan $ "'" ++ jumpKeyword ++ "' cannot leave a ctrl or adjoint block."
    LinearQbitNotConsumed sourceSpan =>
      at sourceSpan "A linear qbit is never consumed; measure, discard or return it."
    UseAfterMove localName sourceSpan =>
      at sourceSpan $ "Use of '" ++ localName ++ "' after it was moved."
    UntrackedElementMove sourceSpan =>
      at sourceSpan "Cannot move an array element out through a dynamic index."
    MoveOutOfBorrow sourceSpan =>
      at sourceSpan "Cannot move a qbit out through a reference."
    OverlappingBorrow sourceSpan =>
      at sourceSpan "This access conflicts with a live exclusive borrow."
    MutableBorrowOfImmutable localName sourceSpan =>
      at sourceSpan $ "Cannot borrow '" ++ localName ++ "' mutably; declare it with 'mut'."
    ImmutableAssignment localName sourceSpan =>
      at sourceSpan $ "Cannot assign twice to immutable '" ++ localName ++ "'; declare it with 'mut'."
    UninitializedPlace localName sourceSpan =>
      at sourceSpan $ "'" ++ localName ++ "' is used before it is initialized."
    EscapingReference sourceSpan =>
      at sourceSpan "This reference outlives the value it refers to."
    AmbiguousReturnedReference sourceSpan =>
      at sourceSpan "A result that holds a reference must borrow from the only reference in the function parameter types, but in this case the parameters hold more than one reference (lifetime elision check)."
    UnprovableCleanup sourceSpan =>
      at sourceSpan "Cannot prove that these qubits can be uncomputed and released."
    UnprovableTransformation transformationName sourceSpan =>
      at sourceSpan $ "Cannot construct the '" ++ transformationName ++ "' transformation of this code."
  where
    at : SourceSpan -> String -> String
    at sourceSpan message = "Type error at \{sourceSpan}: \{message}"

public export
implementation Show TypeError where
  show = showTypeError
