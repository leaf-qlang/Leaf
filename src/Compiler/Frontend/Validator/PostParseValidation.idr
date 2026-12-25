module Compiler.Frontend.Validator.PostParseValidation

import Data.List
import Data.List1
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Attribute
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Syntax.Type

%default total

--------------------------------------------------------------------------------
-- Post-parse syntactic validation
--------------------------------------------------------------------------------
-- The pass that owns every check which is (a) NOT enforced by the AST's
-- shape, (b) NOT a parser rejection, and (c) decidable on the SURFACE TREE
-- ALONE -- no name resolution, no types. It runs immediately after parsing
-- and reports against the spans the AST preserved for exactly this purpose.
--
-- CHECKS OWNED HERE:
--   * unknown attribute names: only `qasm_gate` and `qasm_def` are
--       recognized
--   * duplicate attributes on one item: a repeated name is rejected at its
--       second occurrence
--   * conflicting attributes on one item: `qasm_gate` and `qasm_def` are
--       mutually exclusive and are rejected when applied together
--   * the signature of a `#[qasm_gate]` function, as written: the return
--       type is unit (written `()` or omitted); every parameter is `angle32`,
--       `angle64`, `qbit` or `&qbit`, where a `qbit` may carry a `linear` or
--       `affine` qualifier (no arrays, slices, tuples or receivers);
--       at least one parameter is `qbit` or `&qbit` (reported only when no
--       parameter is invalid, since an invalid one may be the intended
--       qubit); and the angle parameters, if any, are all `angle32` or all
--       `angle64`. Which
--       function effects accept `#[qasm_gate]` depends on the desugared
--       effect, so the type checker checks it (InvalidAttributeEffect in
--       Compiler.Frontend.TypeChecker.Data)
--   * the signature of a `#[qasm_def]` function, as written: every parameter
--       type and the single return type is unit (an omitted return type is
--       unit), a scalar type from `qasmDefScalarTypes` (a `qbit` may carry a
--       `linear` or `affine` qualifier), an array of such a scalar type, or a
--       reference to a `qbit` or to an array of `qbit`s (no slices, tuples,
--       nested arrays, other references or receivers)
--   * `&mut` on a type holding qbits, i.e. one with an owned position
--       (`&mut qbit`, `&mut [qbit]`, `&mut [qbit; 2]`, `&mut (qbit, i32)`,
--       through parens/qualifiers), wherever a type occurs;
--   * `break` outside a loop, while still walking and validating its optional
--       value expression
--   * `continue` outside a loop
--   * `return` outside a function body (for example in a const initializer),
--       while still walking and validating its optional value expression
--   * `break`, `continue` or `return` jumping out of an array length or a
--       repeat count, which is a constant expression: neither an enclosing
--       loop nor the enclosing function body counts inside it
--   * a quantum usage qualifier written both on a `let` and inside its type
--       annotation (`let linear q: affine qbit = ...`); reported at every
--       qualifier at an owned position of the annotation (see "Owned
--       positions" in Compiler.Frontend.Syntax.Type), so qualifiers inside function
--       types are not repeats
--   * a quantum usage qualifier behind a reference, nested in its referent
--       (`&[linear qbit]`, `&(i32, affine qbit)`): a reference borrows its
--       referent without owning it; the parser already rejects one directly
--       after `&` (`&affine qbit`)
--   * an array length written as a (possibly parenthesized) integer literal
--       with a suffix other than usize (`[qbit; 3i8]`, `[0; (3u64)]`) or
--       a suffixed usize value that exceeds the target range: an array length
--       has type usize, so only a usize suffix or none is accepted
--
-- Duplicate bindings are checked by name resolution: an immutable bare
-- pattern name may denote a constant rather than introduce a binding.
-- This applies to function parameters as well as let and for patterns.
--
-- Shape of the pass: a plain structural walk accumulating a List of errors
-- (empty list = valid). No early exit -- diagnostics improve when the user
-- sees every independent problem at once. Where independent checks cover the
-- same source -- a function signature (attributes, qasm_gate and qasm_def
-- rules, parameter and return types), a `let` annotation, a reference type --
-- their errors are sorted into source order.
--
-- TOTALITY DISCIPLINE:
-- Idris 2's size-change checker credits CONSTRUCTOR PATTERNS ONLY. A record
-- dot-projection feeding a recursive argument (`validateBlock context
-- functionDeclaration.functionBody`) is size-unknown, and one unknown edge poisons the whole
-- SCC -- and the walk over blocks, statements, expressions and types is ONE
-- SCC, because they are mutual (casts contain types; array sizes contain
-- expressions). So: destructure
-- every record in the pattern head or in a constructor pattern; never
-- project in a recursive position. Projections remain fine on non-recursive
-- data (ValidationContext, SourceSpan).
--------------------------------------------------------------------------------

--------------------------------------------------------------------------------
-- Validation errors
--------------------------------------------------------------------------------

public export
data ValidationError : Type where

  UnknownAttribute :
       (errorSpan : SourceSpan)
    -> (attributeNameText : String)
    -> ValidationError

  -- Same attribute name written twice on one item, e.g.
  -- `#[qasm_gate] #[qasm_gate] fn f() {}`. `errorSpan` points at the
  -- repeated (second) occurrence.
  DuplicateAttribute :
       (errorSpan : SourceSpan)
    -> (attributeNameText : String)
    -> ValidationError

  -- Two distinct KNOWN attributes on one item, e.g.
  -- `#[qasm_gate] #[qasm_def] fn f() {}`. Today's only known attributes,
  -- qasm_gate and qasm_def, name mutually exclusive compilation targets, so
  -- any two distinct known attributes together are a conflict; `errorSpan`
  -- points at the second one.
  ConflictingAttributes :
       (errorSpan : SourceSpan)
    -> (attributeNameText : String)
    -> ValidationError

  -- A `#[qasm_gate]` function whose written return type is not unit, e.g.
  -- `#[qasm_gate] fn g(q: qbit) -> qbit`. `errorSpan` points at the return type.
  QasmGateNonUnitReturnType :
       (errorSpan : SourceSpan)
    -> ValidationError

  -- A `#[qasm_gate]` function parameter that is not `angle32`, `angle64`,
  -- `qbit` or `&qbit`, e.g. `qs: [qbit; 2]` or `self`. `errorSpan` points at
  -- the parameter type, or at the whole receiver parameter.
  QasmGateInvalidParameterType :
       (errorSpan : SourceSpan)
    -> ValidationError

  -- A `#[qasm_gate]` function without a `qbit` or `&qbit` parameter, e.g.
  -- `#[qasm_gate] fn g(theta: angle32)`, and without an invalid parameter
  -- that may be the intended qubit. `errorSpan` points at the function name.
  QasmGateWithoutQbitParameter :
       (errorSpan : SourceSpan)
    -> ValidationError

  -- A `#[qasm_gate]` function mixing `angle32` and `angle64` parameters.
  -- `errorSpan` points at each angle parameter type whose width differs from
  -- that of the first angle parameter.
  QasmGateMixedAngleWidths :
       (errorSpan : SourceSpan)
    -> (firstAngleType : TypPrimName)
    -> (mismatchedAngleType : TypPrimName)
    -> ValidationError

  -- A `#[qasm_def]` function parameter of a type `isQasmDefType` rejects, e.g.
  -- `x: &bit` or `self`. `errorSpan` points at the parameter type, or at the
  -- whole receiver parameter.
  QasmDefInvalidParameterType :
       (errorSpan : SourceSpan)
    -> ValidationError

  -- A `#[qasm_def]` function whose written return type `isQasmDefType`
  -- rejects, e.g. `-> (bit, bit)`. `errorSpan` points at the return type.
  QasmDefInvalidReturnType :
       (errorSpan : SourceSpan)
    -> ValidationError

  -- `&mut` on a type that syntactically holds qbits, directly or behind
  -- references, e.g. `&mut qbit`, `&mut [qbit]`, `&mut (qbit, i32)`,
  -- `&mut &qbit` or `&mut [&qbit]`. A reference to a qbit reference is a
  -- qbit reference, so it is mutable by default too.
  -- `errorSpan` points at the `&mut`.
  MutableBorrowOfQbit :
       (errorSpan : SourceSpan)
    -> ValidationError

  -- `break`, `continue` or `return` leaving an array length or a repeat count,
  -- e.g. `[0; return 1]`. Such an expression is constant, so no enclosing
  -- loop or function body can be jumped to. `errorSpan` points at the jump.
  JumpOutOfArrayLength :
       (errorSpan : SourceSpan)
    -> (jumpKeyword : String)
    -> ValidationError

  BreakOutsideLoop :
       (errorSpan : SourceSpan)
    -> ValidationError

  ContinueOutsideLoop :
       (errorSpan : SourceSpan)
    -> ValidationError

  ReturnOutsideFunction :
       (errorSpan : SourceSpan)
    -> ValidationError

  ControlBasisLengthMismatch :
       (errorSpan : SourceSpan)
    -> (controlCount : Nat)
    -> (basisLength : Nat)
    -> ValidationError

  -- A quantum usage qualifier written both on a `let` and inside its type
  -- annotation, e.g. `let linear q: affine qbit = qalloc();`. `errorSpan`
  -- points at the qualifier inside the annotation.
  QuantumUsageQualifierInLetAndType :
       (errorSpan : SourceSpan)
    -> (letQualifier : QuantumUsageQualifier)
    -> (typeQualifier : QuantumUsageQualifier)
    -> ValidationError

  -- A quantum usage qualifier at an owned position of a reference's referent,
  -- e.g. `&[linear qbit]`. `errorSpan` points at the qualifier.
  QuantumUsageQualifierBehindReference :
       (errorSpan : SourceSpan)
    -> (qualifier : QuantumUsageQualifier)
    -> ValidationError

  -- An array length written as an integer literal with a non-usize type
  -- suffix, e.g. `[qbit; 3u64]`. `errorSpan` points at the literal.
  NonUsizeArrayLength :
       (errorSpan : SourceSpan)
    -> (suffixType : TypPrimName)
    -> ValidationError

  -- An array length written as an integer literal whose value does not fit
  -- usize, e.g. `[qbit; 18446744073709551616usize]`. `errorSpan` points at the literal.
  ArrayLengthOutOfRange :
       (errorSpan : SourceSpan)
    -> (literalText : String)
    -> (suffixType : TypPrimName)
    -> (suffixMaximum : Nat)
    -> ValidationError

-- The span a renderer should point at.
public export
validationErrorSpan : ValidationError -> SourceSpan
validationErrorSpan validationError =
  case validationError of
    UnknownAttribute errorSpan _                    => errorSpan
    DuplicateAttribute errorSpan _                  => errorSpan
    ConflictingAttributes errorSpan _               => errorSpan
    QasmGateNonUnitReturnType errorSpan             => errorSpan
    QasmGateInvalidParameterType errorSpan          => errorSpan
    QasmGateWithoutQbitParameter errorSpan          => errorSpan
    QasmGateMixedAngleWidths errorSpan _ _          => errorSpan
    QasmDefInvalidParameterType errorSpan           => errorSpan
    QasmDefInvalidReturnType errorSpan              => errorSpan
    MutableBorrowOfQbit errorSpan                   => errorSpan
    JumpOutOfArrayLength errorSpan _                => errorSpan
    BreakOutsideLoop errorSpan                      => errorSpan
    ContinueOutsideLoop errorSpan                   => errorSpan
    ReturnOutsideFunction errorSpan                 => errorSpan
    ControlBasisLengthMismatch errorSpan _ _        => errorSpan
    QuantumUsageQualifierInLetAndType errorSpan _ _ => errorSpan
    QuantumUsageQualifierBehindReference errorSpan _ => errorSpan
    NonUsizeArrayLength errorSpan _                 => errorSpan
    ArrayLengthOutOfRange errorSpan _ _ _           => errorSpan

-- Sorts errors of one source file by the position where each error starts.
-- The sort is stable, so errors starting at the same position keep their
-- relative order.
errorsInSourceOrder : List ValidationError -> List ValidationError
errorsInSourceOrder =
  sortBy (\firstError, secondError =>
            compare (errorStartPosition firstError) (errorStartPosition secondError))
  where
    errorStartPosition : ValidationError -> (Nat, Nat)
    errorStartPosition validationError =
      let errorStart = (validationErrorSpan validationError).start
      in (errorStart.line, errorStart.column)

-- The scalar types a `#[qasm_def]` signature may use, alone or as array
-- elements. They are defined next to the error messages that name them.
qasmDefScalarTypes : List TypPrimName
qasmDefScalarTypes =
  [ TypPrimBit, TypPrimQbit, TypPrimBool
  , TypPrimI8, TypPrimI16, TypPrimI32, TypPrimI64, TypPrimI128
  , TypPrimU8, TypPrimU16, TypPrimU32, TypPrimU64, TypPrimU128
  , TypPrimF32, TypPrimF64, TypPrimAngle32, TypPrimAngle64 ]

qasmDefAllowedTypesDescription : String
qasmDefAllowedTypesDescription =
  let quotedScalarTypes = map (\scalarType => "`" ++ show scalarType ++ "`") qasmDefScalarTypes
  in "`()`, one of " ++ concat (intersperse ", " quotedScalarTypes) ++
     ", an array of one of those, or a reference to a `qbit` or to an array of `qbit`s"

public export
Interpolation ValidationError where
  interpolate validationError =
    "\{validationErrorSpan validationError}: " ++
      case validationError of
        UnknownAttribute _ attributeNameText =>
          "unknown attribute `" ++ attributeNameText ++
          "` (supported: qasm_gate, qasm_def)"
        DuplicateAttribute _ attributeNameText =>
          "attribute `" ++ attributeNameText ++
          "` is already applied to this item"
        ConflictingAttributes _ attributeNameText =>
          "attribute `" ++ attributeNameText ++
          "` conflicts with another attribute already applied to this item " ++
          "(qasm_gate and qasm_def are mutually exclusive)"
        QasmGateNonUnitReturnType _ =>
          "a `qasm_gate` function must return the unit type `()`"
        QasmGateInvalidParameterType _ =>
          "a `qasm_gate` function parameter must have type `angle32`, `angle64`, `qbit` or `&qbit`"
        QasmGateWithoutQbitParameter _ =>
          "a `qasm_gate` function must have at least one `qbit` or `&qbit` parameter"
        QasmGateMixedAngleWidths _ firstAngleType mismatchedAngleType =>
          "this `" ++ show mismatchedAngleType ++ "` parameter mixes angle widths: the first " ++
          "angle parameter is `" ++ show firstAngleType ++ "`, and the angle parameters of a " ++
          "`qasm_gate` function must be all `angle32` or all `angle64`"
        QasmDefInvalidParameterType _ =>
          "a `qasm_def` function parameter must have type " ++ qasmDefAllowedTypesDescription
        QasmDefInvalidReturnType _ =>
          "a `qasm_def` function must return a single value of type " ++ qasmDefAllowedTypesDescription
        MutableBorrowOfQbit _ =>
          "`mut` should never be written on a qbit reference; qbit references are mutable by default"
        JumpOutOfArrayLength _ jumpKeyword =>
          "`" ++ jumpKeyword ++ "` cannot jump out of an array length or a repeat count, " ++
          "which is a constant expression"
        BreakOutsideLoop _ =>
          "`break` found outside of a loop"
        ContinueOutsideLoop _ =>
          "`continue` found outside of a loop"
        ReturnOutsideFunction _ =>
          "`return` found outside of a function body"
        ControlBasisLengthMismatch _ controlCount basisLength =>
          "control basis contains " ++ show basisLength ++
          " states, but the control expression has " ++ show controlCount ++
          " control qbits"
        QuantumUsageQualifierInLetAndType _ letQualifier typeQualifier =>
          "`" ++ show typeQualifier ++ "` cannot be written in the type " ++
          "annotation because the `let` already has the `" ++ show letQualifier ++
          "` qualifier; write the quantum usage qualifier in one place only"
        QuantumUsageQualifierBehindReference _ qualifier =>
          "the `" ++ show qualifier ++ "` qualifier cannot be written behind a reference: " ++
          "a reference borrows its referent without owning it, so remove the qualifier"
        NonUsizeArrayLength _ suffixType =>
          "an array length must have type `usize`, but the suffix gives it type `" ++
          show suffixType ++ "`; write a `usize` suffix, or none"
        ArrayLengthOutOfRange _ literalText suffixType suffixMaximum =>
          "the array length `" ++ literalText ++ "` does not fit in `" ++
          show suffixType ++ "`, whose largest value is " ++ show suffixMaximum

--------------------------------------------------------------------------------
-- Validation context
--------------------------------------------------------------------------------
-- The little positional state the walk threads. Note the Rust rules encoded
-- at the while/for sites below: the CONDITION of a while is validated with
-- insideLoop = False -- a break there may target no loop, not even one
-- around the while. The ITERATOR expression of a for runs before the loop, so
-- a break there targets a loop around the for. Types carry no context: the
-- only expressions inside them, array lengths, always start from
-- arrayLengthContext.
--------------------------------------------------------------------------------

record ValidationContext where
  constructor MkValidationContext
  insideLoop         : Bool
  insideFunctionBody : Bool
  insideArrayLength  : Bool

-- Top level / const initializers.
topLevelContext : ValidationContext
topLevelContext = MkValidationContext False False False

-- Entering a function body.
functionBodyContext : ValidationContext
functionBodyContext = MkValidationContext False True False

-- Entering an array length or a repeat count. It is a constant expression, so
-- no enclosing loop or function body counts inside it; a loop written inside
-- it may still be left with `break`.
arrayLengthContext : ValidationContext
arrayLengthContext = MkValidationContext False False True

--------------------------------------------------------------------------------
-- Leaf checks (no traversal needed)
--------------------------------------------------------------------------------

-- Do two known attribute kinds conflict when both are written on one item?
-- The only known kinds today, qasm_gate and qasm_def, name mutually
-- exclusive OpenQASM compilation targets and the spec never shows more than
-- one of them on the same function -- so any two DISTINCT known kinds
-- conflict.
knownAttributeKindsConflict : KnownAttributeKind -> KnownAttributeKind -> Bool
knownAttributeKindsConflict KnownQasmGate KnownQasmGate = False
knownAttributeKindsConflict KnownQasmDef  KnownQasmDef  = False
knownAttributeKindsConflict _             _             = True

-- Known attributes: unknown names are errors for now. Argument shape is not
-- checked here: `parseAttribute` already accepts nothing but `#[name]` or
-- `#[name("string")]`, so every attribute reaching this pass is already
-- well-shaped.
--
-- Walks the list left-to-right threading the (name, known-kind) pairs
-- already seen on THIS item, so a name repeated verbatim is
-- DuplicateAttribute and two distinct known kinds together (currently just
-- qasm_gate + qasm_def) is ConflictingAttributes.
validateAttributesAfterEarlierOnes :
     (earlierAttributes : List (String, Maybe KnownAttributeKind))
  -> List SurfaceAttribute
  -> List ValidationError
validateAttributesAfterEarlierOnes _ [] = []
validateAttributesAfterEarlierOnes earlierAttributes (MkAstNode attributeInfo _ (MkAttributeNode attributeNameNode _) :: remainingAttributes) =
  let MkAstNode _ _ (MkNameNode attributeNameText) = attributeNameNode
      attributeKind = recognizeKnownAttribute attributeNameText
      unknownError =
        case attributeKind of
          Nothing => [UnknownAttribute attributeInfo.span attributeNameText]
          Just _  => []
      duplicateError =
        if any (\earlierAttribute => fst earlierAttribute == attributeNameText) earlierAttributes
          then [DuplicateAttribute attributeInfo.span attributeNameText]
          else []
      conflictError =
        case attributeKind of
          Nothing => []
          Just knownKind =>
            if any (\earlierAttribute => maybe False (knownAttributeKindsConflict knownKind) (snd earlierAttribute)) earlierAttributes
              then [ConflictingAttributes attributeInfo.span attributeNameText]
              else []
  in unknownError ++ duplicateError ++ conflictError
       ++ validateAttributesAfterEarlierOnes ((attributeNameText, attributeKind) :: earlierAttributes) remainingAttributes

validateAttributeList : List SurfaceAttribute -> List ValidationError
validateAttributeList = validateAttributesAfterEarlierOnes []

-- Quantum usage qualifiers written at the owned positions of a type.
ownedPositionQualifiers : SurfaceTy -> List (SurfaceAstNode QuantumUsageQualifier)
ownedPositionQualifiers = mapMaybe positionQualifier . ownedPositions

-- A `let` carrying `linear` or `affine` must not repeat a quantum usage qualifier
-- inside its type annotation. `scratch` on the `let` is unaffected.
letQuantumUsageConflicts :
     List (AstNode SurfaceAstPhase QuantumStorageQualifier)
  -> Maybe SurfaceTy
  -> List ValidationError
letQuantumUsageConflicts _ Nothing = []
letQuantumUsageConflicts letQualifiers (Just typeAnnotation) =
  case mapMaybe (storageQuantumUsage . (.nodeValue)) letQualifiers of
    [] => []
    letQualifier :: _ =>
      map (\(MkAstNode qualifierInfo _ typeQualifier) =>
             QuantumUsageQualifierInLetAndType qualifierInfo.span letQualifier typeQualifier)
          (ownedPositionQualifiers typeAnnotation)

-- A reference's referent holds no quantum usage qualifier at an owned position.
-- Qualifiers behind a nested reference are reported when the walk reaches
-- that reference, since owned positions do not enter references.
qualifiersBehindReference : (referentOwnedPositions : List SurfaceTy) -> List ValidationError
qualifiersBehindReference referentOwnedPositions =
  map (\(MkAstNode qualifierInfo _ qualifier) =>
         QuantumUsageQualifierBehindReference qualifierInfo.span qualifier)
      (mapMaybe positionQualifier referentOwnedPositions)

-- Whether a written type holds a qbit, directly or behind references: the
-- referents on which `&mut` may not be written. Unlike owned positions, this
-- enters references, so `&qbit` and `[&qbit; 2]` hold a qbit; it does not
-- enter function types, whose parameters and result belong to their calls.
writtenTypeHoldsQbitEvenBehindReferences : SurfaceTy -> Bool
writtenTypeHoldsQbitEvenBehindReferences typeAstNode@(MkAstNode _ _ typeNode) =
  case typeNode of
    TyPrimitive TypPrimQbit => True
    TyQualified _ _ => True
    TyParenthesized innerType => recur innerType
    TyTuple elementTypes => any recur (forget elementTypes)
    TyArray elementType _ => recur elementType
    TySlice elementType => recur elementType
    TyReference _ referencedType => recur referencedType
    _ => False
  where
    recur : SurfaceTy -> Bool
    recur nestedType = writtenTypeHoldsQbitEvenBehindReferences (assert_smaller typeAstNode nestedType)

-- An array length literal may carry only a usize suffix, and its value
-- must fit that type. Parentheses are looked
-- through because desugaring removes them, leaving the bare literal for
-- typing. Lengths computed by other expressions are left to typing.
arrayLengthErrors : SurfaceExpr -> List ValidationError
arrayLengthErrors (MkAstNode _ _ (ExprParenthesized innerLength)) =
  arrayLengthErrors innerLength
arrayLengthErrors
    (MkAstNode lengthInfo _ (ExprLiteral (MkAstNode _ _ (LiteralIntegerRaw rawLiteralText)))) =
  case arrayLengthProblem rawLiteralText of
    Just (NonUsizeLengthSuffix suffixType) =>
      [NonUsizeArrayLength lengthInfo.span suffixType]
    Just (LengthExceedsSuffixType suffixType suffixMaximum) =>
      [ArrayLengthOutOfRange lengthInfo.span rawLiteralText suffixType suffixMaximum]
    Nothing => []
arrayLengthErrors _ = []

-- A `#[qasm_gate]` function parameter, classified by its written type. Angle
-- and invalid parameters keep the span of their type, the place their errors
-- point at; a qubit parameter is never the subject of an error.
data QasmGateParameter
  = QasmGateQbitParameter                               -- qbit, linear qbit, affine qbit or &qbit
  | QasmGateAngleParameter SourceSpan TypPrimName       -- angle32 or angle64
  | QasmGateInvalidParameter SourceSpan                 -- any other type, or a receiver

hasKnownAttribute : KnownAttributeKind -> List SurfaceAttribute -> Bool
hasKnownAttribute attributeKind =
  any (\(MkAstNode _ _ (MkAttributeNode attributeName _)) =>
         attributeName.nodeValue.nameNodeText == showKnownAttributeLeaf attributeKind)

-- Only `TyParenthesized` is unwrapped: `(qbit,)` is a one-element tuple, not
-- a parenthesized type.
typeWithoutParentheses : SurfaceTy -> TyNode SurfaceAstPhase SurfaceExpr
typeWithoutParentheses (MkAstNode _ _ (TyParenthesized innerType)) = typeWithoutParentheses innerType
typeWithoutParentheses (MkAstNode _ _ typeNode) = typeNode

isQbitTypeWithoutParentheses : SurfaceTy -> Bool
isQbitTypeWithoutParentheses writtenType =
  case typeWithoutParentheses writtenType of
    TyPrimitive TypPrimQbit => True
    _                       => False

-- `qbit`, `linear qbit` or `affine qbit`, behind any parentheses.
isQbitOrQualifiedQbitType : SurfaceTy -> Bool
isQbitOrQualifiedQbitType writtenType =
  case typeWithoutParentheses writtenType of
    TyPrimitive TypPrimQbit     => True
    TyQualified _ qualifiedType => isQbitTypeWithoutParentheses qualifiedType
    _                           => False

-- A qubit parameter is a `qbit`, possibly qualified, or a reference to one.
-- What the reference adds is not checked here: the general reference checks
-- report `&mut qbit` at the borrow and a qualifier behind a reference at the
-- qualifier, so the parameter is not reported a second time.
classifyQasmGateParameterType : SurfaceTy -> QasmGateParameter
classifyQasmGateParameterType parameterType =
  case typeWithoutParentheses parameterType of
    TyPrimitive TypPrimAngle32   => QasmGateAngleParameter parameterTypeSpan TypPrimAngle32
    TyPrimitive TypPrimAngle64   => QasmGateAngleParameter parameterTypeSpan TypPrimAngle64
    TyReference _ referencedType => qbitParameterOrInvalid referencedType
    _                            => qbitParameterOrInvalid parameterType
  where
    parameterTypeSpan : SourceSpan
    parameterTypeSpan = parameterType.astInfo.span

    qbitParameterOrInvalid : SurfaceTy -> QasmGateParameter
    qbitParameterOrInvalid possibleQbitType =
      if isQbitOrQualifiedQbitType possibleQbitType
        then QasmGateQbitParameter
        else QasmGateInvalidParameter parameterTypeSpan

-- A receiver (`self`, `&self`) is never a gate parameter; its error points at
-- the whole receiver, which has no separate type.
classifyQasmGateParameter : SurfaceFunctionParameter -> QasmGateParameter
classifyQasmGateParameter (MkAstNode parameterInfo _ parameterNode) =
  case parameterNode of
    NormalParameter _ _ _ parameterType => classifyQasmGateParameterType parameterType
    ReceiverParameter _ _               => QasmGateInvalidParameter parameterInfo.span

-- The signature rules of a `#[qasm_gate]` function, each reported on its own:
-- a unit return type, only angle and qubit parameters, at least one qubit
-- parameter, and angle parameters of a single width. A missing qubit is
-- reported only when no parameter is invalid: an invalid parameter, such as
-- `qs: &[qbit]`, may be the intended qubit, and its own error says enough.
-- Errors come in source order: the function name, then each parameter, then
-- the return type.
qasmGateSignatureErrors :
     (functionNameSpan : SourceSpan)
  -> List SurfaceFunctionParameter
  -> Maybe SurfaceTy
  -> List ValidationError
qasmGateSignatureErrors functionNameSpan functionParameters returnType =
  let classifiedParameters = map classifyQasmGateParameter functionParameters
      hasQbitParameter = any isQbitParameter classifiedParameters
      hasInvalidParameter = any isInvalidParameter classifiedParameters
  in (if hasQbitParameter || hasInvalidParameter
        then []
        else [QasmGateWithoutQbitParameter functionNameSpan])
      ++ qasmGateParameterErrors Nothing classifiedParameters
      ++ nonUnitReturnTypeErrors returnType
  where
    isQbitParameter : QasmGateParameter -> Bool
    isQbitParameter QasmGateQbitParameter = True
    isQbitParameter _                     = False

    isInvalidParameter : QasmGateParameter -> Bool
    isInvalidParameter (QasmGateInvalidParameter _) = True
    isInvalidParameter _                            = False

    -- Walks the parameters in order. The first angle parameter sets the angle
    -- width, and every later angle parameter of the other width is reported.
    qasmGateParameterErrors :
         (firstAngleType : Maybe TypPrimName)
      -> List QasmGateParameter
      -> List ValidationError
    qasmGateParameterErrors _ [] = []
    qasmGateParameterErrors firstAngleType (QasmGateQbitParameter :: remainingParameters) =
      qasmGateParameterErrors firstAngleType remainingParameters
    qasmGateParameterErrors firstAngleType (QasmGateInvalidParameter parameterSpan :: remainingParameters) =
      QasmGateInvalidParameterType parameterSpan :: qasmGateParameterErrors firstAngleType remainingParameters
    qasmGateParameterErrors Nothing (QasmGateAngleParameter _ angleType :: remainingParameters) =
      qasmGateParameterErrors (Just angleType) remainingParameters
    qasmGateParameterErrors (Just firstAngleType) (QasmGateAngleParameter parameterSpan angleType :: remainingParameters) =
      let mixedWidthErrors =
            if angleType == firstAngleType
              then []
              else [QasmGateMixedAngleWidths parameterSpan firstAngleType angleType]
      in mixedWidthErrors ++ qasmGateParameterErrors (Just firstAngleType) remainingParameters

    nonUnitReturnTypeErrors : Maybe SurfaceTy -> List ValidationError
    nonUnitReturnTypeErrors Nothing = []
    nonUnitReturnTypeErrors (Just writtenType) =
      case typeWithoutParentheses writtenType of
        TyUnit => []
        _      => [QasmGateNonUnitReturnType writtenType.astInfo.span]

-- A scalar `#[qasm_def]` type: one of `qasmDefScalarTypes`, or a `qbit` with a
-- `linear` or `affine` qualifier.
isQasmDefScalarType : SurfaceTy -> Bool
isQasmDefScalarType writtenType =
  case typeWithoutParentheses writtenType of
    TyPrimitive primitiveName => primitiveName `elem` qasmDefScalarTypes
    _                         => isQbitOrQualifiedQbitType writtenType

-- A type a `#[qasm_def]` function may take or return: unit, a scalar type, an
-- array of a scalar type, or a reference to a `qbit` or to an array of
-- `qbit`s. What the reference adds is not checked here: the general reference
-- checks report `&mut` on a qbit type at the borrow and a qualifier behind a
-- reference at the qualifier, so the type is not reported a second time.
isQasmDefType : SurfaceTy -> Bool
isQasmDefType writtenType =
  case typeWithoutParentheses writtenType of
    TyUnit                       => True
    TyArray elementType _        => isQasmDefScalarType elementType
    TyReference _ referencedType => isQbitOrQbitArrayType referencedType
    _                            => isQasmDefScalarType writtenType
  where
    isQbitOrQbitArrayType : SurfaceTy -> Bool
    isQbitOrQbitArrayType referencedType =
      case typeWithoutParentheses referencedType of
        TyArray elementType _ => isQbitOrQualifiedQbitType elementType
        _                     => isQbitOrQualifiedQbitType referencedType

-- The signature rules of a `#[qasm_def]` function: every parameter type and
-- the return type satisfy `isQasmDefType`; an omitted return type is unit.
-- Errors come in source order: each parameter, then the return type.
qasmDefSignatureErrors : List SurfaceFunctionParameter -> Maybe SurfaceTy -> List ValidationError
qasmDefSignatureErrors functionParameters returnType =
  mapMaybe invalidParameterTypeError functionParameters ++ invalidReturnTypeErrors returnType
  where
    -- A receiver error points at the whole receiver, which has no separate type.
    invalidParameterTypeError : SurfaceFunctionParameter -> Maybe ValidationError
    invalidParameterTypeError (MkAstNode parameterInfo _ parameterNode) =
      case parameterNode of
        NormalParameter _ _ _ parameterType =>
          if isQasmDefType parameterType
            then Nothing
            else Just (QasmDefInvalidParameterType parameterType.astInfo.span)
        ReceiverParameter _ _ => Just (QasmDefInvalidParameterType parameterInfo.span)

    invalidReturnTypeErrors : Maybe SurfaceTy -> List ValidationError
    invalidReturnTypeErrors Nothing = []
    invalidReturnTypeErrors (Just writtenType) =
      if isQasmDefType writtenType then [] else [QasmDefInvalidReturnType writtenType.astInfo.span]

--------------------------------------------------------------------------------
-- The traversal
--------------------------------------------------------------------------------
-- Every function here destructures records with constructor patterns, per
-- the totality discipline in the header. Unused fields are wildcards; the
-- field ORDER in each pattern must track the record declarations in AST.idr.
--
-- Blocks, statements, expressions and types form one mutual group: casts
-- contain types, array lengths contain expressions, and blocks contain both.
-- No expression or type contains an item, so the item validators follow that
-- group, and only items and inline modules, which contain each other, need a
-- mutual group of their own.
--------------------------------------------------------------------------------

-- `rawBasis` is the selector as written, `bs"…"`: four characters are the
-- `bs` prefix and the quotes, the rest are one state per control.
validateControlBasis :
    List1 SurfaceExpr -> Maybe (SurfaceAstNode String) -> List ValidationError
validateControlBasis _ Nothing = []
validateControlBasis controlQbits
    (Just (MkAstNode basisInfo _ rawBasis)) =
  let controlCount = length controlQbits
      basisLength = length (unpack rawBasis) `minus` 4
  in if controlCount == basisLength
      then []
      else [ControlBasisLengthMismatch basisInfo.span controlCount basisLength]

mutual

  ------------------------------------------------------------------
  -- Blocks and statements
  ------------------------------------------------------------------

  validateBlock : ValidationContext -> SurfaceBlock -> List ValidationError
  validateBlock context (MkAstNode _ _ (MkBlockNode _ blockStatements finalExpression)) =
       validateStatementList context blockStatements
    ++ validateOptionalExpression context finalExpression

  validateStatementList : ValidationContext -> List SurfaceStatement -> List ValidationError
  validateStatementList context [] = []
  validateStatementList context (statement :: remainingStatements) =
    validateStatement context statement ++ validateStatementList context remainingStatements

  validateStatement : ValidationContext -> SurfaceStatement -> List ValidationError
  validateStatement context (MkAstNode _ _ statementNode) =
    case statementNode of
      StatementLet (MkLetBindingNode letQualifiers _ typeAnnotation letInitializer) =>
           errorsInSourceOrder
             (   letQuantumUsageConflicts letQualifiers typeAnnotation
              ++ validateOptionalType typeAnnotation)
        ++ (case letInitializer of
              Nothing => []
              Just (MkLetInitializerNode _ initializerValue) =>
                validateExpression context initializerValue)
      StatementAssignment (MkAssignmentNode assignmentTarget _ assignmentValue) =>
           validateAssignmentTarget context assignmentTarget
        ++ validateExpression context assignmentValue
      StatementSemiExpression statementExpression => validateExpression context statementExpression
      StatementExpression statementExpression     => validateExpression context statementExpression

  validateAssignmentTarget : ValidationContext -> SurfaceAssignmentTarget -> List ValidationError
  validateAssignmentTarget context (MkAstNode _ _ targetNode) =
    case targetNode of
      AssignTargetName _                          => []
      AssignTargetIndex targetObject index        =>
        validateExpression context targetObject ++ validateExpression context index
      AssignTargetField targetObject _            => validateExpression context targetObject
      AssignTargetTupleIndex targetObject _       => validateExpression context targetObject
      AssignTargetDereference targetReference     => validateExpression context targetReference

  ------------------------------------------------------------------
  -- Expressions
  ------------------------------------------------------------------

  validateExpressionList :
       ValidationContext -> List SurfaceExpr -> List ValidationError
  validateExpressionList context [] = []
  validateExpressionList context (expression :: remainingExpressions) =
    validateExpression context expression ++ validateExpressionList context remainingExpressions

  validateExpressionList1 :
       ValidationContext -> List1 SurfaceExpr -> List ValidationError
  validateExpressionList1 context (firstExpression ::: remainingExpressions) =
    validateExpression context firstExpression ++ validateExpressionList context remainingExpressions

  validateOptionalExpression :
       ValidationContext -> Maybe SurfaceExpr -> List ValidationError
  validateOptionalExpression context Nothing           = []
  validateOptionalExpression context (Just expression) = validateExpression context expression

  validateExpression : ValidationContext -> SurfaceExpr -> List ValidationError
  validateExpression context (MkAstNode expressionInfo _ expressionNode) =
    case expressionNode of
      ExprLiteral _  => []
      ExprName _     => []
      ExprBuiltin _  => []

      ExprParenthesized innerExpression => validateExpression context innerExpression
      ExprTuple elementExpressions      => validateExpressionList1 context elementExpressions
      ExprArray elementExpressions      => validateExpressionList context elementExpressions
      ExprRepeatedArray repeatedElement repeatCount =>
           validateExpression context repeatedElement
        ++ arrayLengthErrors repeatCount
        ++ validateExpression arrayLengthContext repeatCount

      ExprCall callee arguments =>
        validateExpression context callee ++ validateExpressionList context arguments
      ExprMethodCall receiver _ arguments =>
        validateExpression context receiver ++ validateExpressionList context arguments
      ExprField accessedObject _          => validateExpression context accessedObject
      ExprTupleIndex indexedTuple _       => validateExpression context indexedTuple
      ExprIndex indexedObject index       => validateExpression context indexedObject ++ validateExpression context index

      ExprUnary _ operand                 => validateExpression context operand
      ExprBinary _ leftOperand rightOperand =>
        validateExpression context leftOperand ++ validateExpression context rightOperand
      ExprRange rangeStart _ rangeEnd     =>
        validateOptionalExpression context rangeStart ++ validateOptionalExpression context rangeEnd
      ExprCast castOperand castTargetType =>
        validateExpression context castOperand ++ validateType castTargetType

      ExprBlock block                     => validateBlock context block

      ExprIf ifNode                       => validateClassicalIf context ifNode

      -- Loop bodies set insideLoop. A while condition counts as inside no
      -- loop, and a for iterator expression as where the for stands.
      ExprLoop loopBody =>
        validateBlock ({ insideLoop := True } context) loopBody
      ExprWhile loopCondition loopBody =>
           validateExpression ({ insideLoop := False } context) loopCondition
        ++ validateBlock ({ insideLoop := True } context) loopBody
      ExprFor _ iterable loopBody =>
           validateExpression context iterable
        ++ validateBlock ({ insideLoop := True } context) loopBody

      -- A loop written inside an array length may be left with `break` or
      -- `continue`; the array length itself can never be left with a jump.
      ExprBreak breakValue =>
        (if context.insideLoop then []
         else if context.insideArrayLength then [JumpOutOfArrayLength expressionInfo.span "break"]
         else [BreakOutsideLoop expressionInfo.span])
          ++ validateOptionalExpression context breakValue
      ExprContinue =>
        if context.insideLoop then []
        else if context.insideArrayLength then [JumpOutOfArrayLength expressionInfo.span "continue"]
        else [ContinueOutsideLoop expressionInfo.span]
      ExprReturn returnValue =>
        (if context.insideArrayLength then [JumpOutOfArrayLength expressionInfo.span "return"]
         else if context.insideFunctionBody then []
         else [ReturnOutsideFunction expressionInfo.span])
          ++ validateOptionalExpression context returnValue

      ExprCtrl controlExpression     => validateControlExpression context controlExpression
      ExprAdjoint adjointExpression  => validateAdjointExpression context adjointExpression

      ExprStructLiteral _ fieldInitializers => validateFieldInitializerList context fieldInitializers

      ExprQIf (MkQuantumIfNode qifCondition thenBranch elseBranch) =>
           validateExpression context qifCondition
        ++ validateQuantumBranch context thenBranch
        ++ (case elseBranch of
              Nothing => []
              Just quantumElseBranch => validateQuantumBranch context quantumElseBranch)
      ExprSIf (MkStateIfNode sifCondition thenExpression elseExpression) =>
           validateExpression context sifCondition
        ++ validateExpression context thenExpression
        ++ validateExpression context elseExpression

      ExprMatch (MkClassicalMatchNode scrutinee matchArms) =>
           validateExpression context scrutinee
        ++ validateClassicalArmList context matchArms
      ExprQMatch (MkQuantumMatchNode scrutinee matchArms) =>
           validateExpression context scrutinee
        ++ validateQuantumArmBodies context matchArms
      ExprSMatch (MkStateMatchNode scrutinee matchArms) =>
           validateExpression context scrutinee
        ++ validateQuantumArmBodies context matchArms

      -- ExprPath/ExprSelf carry no sub-expressions to walk. All eight forms
      -- above are also rejected as unsupported by the current parser, so a
      -- parsed source file cannot contain them yet -- but walking them now
      -- costs nothing and means nothing needs revisiting once the parser
      -- catches up. Their own semantic checks (qmatch/smatch pattern
      -- homogeneity, contract ordering, duplicate supports) stay out until
      -- that syntax exists to check.
      ExprPath _ => []
      ExprSelf _ => []

  validateFieldInitializerList :
       ValidationContext
    -> List (AstNode SurfaceAstPhase (FieldInitializerNode SurfaceAstPhase))
    -> List ValidationError
  validateFieldInitializerList context [] = []
  validateFieldInitializerList context (MkAstNode _ _ fieldInitializer :: remainingInitializers) =
    (case fieldInitializer of
       FieldInitShorthand _            => []
       FieldInitExplicit _ fieldValue  => validateExpression context fieldValue)
      ++ validateFieldInitializerList context remainingInitializers

  validateClassicalIf :
       ValidationContext -> ClassicalIfNode SurfaceAstPhase -> List ValidationError
  validateClassicalIf context (MkClassicalIfNode ifCondition thenBlock elseBranch) =
       validateExpression context ifCondition
    ++ validateBlock context thenBlock
    ++ (case elseBranch of
          Nothing                     => []
          Just (ElseBlock elseBlock)  => validateBlock context elseBlock
          Just (ElseChainedIf (MkAstNode _ _ chainedIfNode)) =>
            validateClassicalIf context chainedIfNode)

  validateQuantumBranch :
       ValidationContext -> QuantumBranchNode SurfaceAstPhase -> List ValidationError
  validateQuantumBranch context quantumBranch =
    case quantumBranch of
      QuantumBranchBlock branchBlock           => validateBlock context branchBlock
      QuantumBranchExpression branchExpression => validateExpression context branchExpression

  validateClassicalArmList :
       ValidationContext
    -> List SurfaceClassicalMatchArm
    -> List ValidationError
  validateClassicalArmList context [] = []
  validateClassicalArmList context
    (MkAstNode _ _ (MkClassicalMatchArmNode _ armGuard armBody) :: remainingArms) =
       validateOptionalExpression context armGuard
    ++ validateExpression context armBody
    ++ validateClassicalArmList context remainingArms

  validateQuantumArmBodies :
       ValidationContext
    -> List SurfaceQuantumMatchArm
    -> List ValidationError
  validateQuantumArmBodies context [] = []
  validateQuantumArmBodies context
    (MkAstNode _ _ (MkQuantumMatchArmNode _ armBody) :: remainingArms) =
    validateExpression context armBody ++ validateQuantumArmBodies context remainingArms

  validateControlExpression :
       ValidationContext -> ControlExpressionNode SurfaceAstPhase -> List ValidationError
  validateControlExpression context controlExpression =
    case controlExpression of
      ControlledCallable controlQbits onBasisRaw controlledCallable =>
          validateControlBasis controlQbits onBasisRaw
        ++ validateExpressionList1 context controlQbits
        ++ validateExpression context controlledCallable

      ControlledBlock controlQbits onBasisRaw controlledBlock =>
          validateControlBasis controlQbits onBasisRaw
        ++ validateExpressionList1 context controlQbits
        ++ validateBlock context controlledBlock

  validateAdjointExpression :
       ValidationContext -> AdjointExpressionNode SurfaceAstPhase -> List ValidationError
  validateAdjointExpression context adjointExpression =
    case adjointExpression of
      AdjointOfCallable adjointedCallable => validateExpression context adjointedCallable
      AdjointBlock adjointedBlock         => validateBlock context adjointedBlock

  ------------------------------------------------------------------
  -- Types: the &mut-qbit check, the qualifier-behind-reference check, the
  -- array-length literal check, and recursion into array-size expressions
  -- (which are full surface expressions, validated in arrayLengthContext
  -- wherever the type is written).
  ------------------------------------------------------------------

  validateTypeList : List SurfaceTy -> List ValidationError
  validateTypeList [] = []
  validateTypeList (writtenType :: remainingTypes) =
    validateType writtenType ++ validateTypeList remainingTypes

  validateTypeList1 : List1 SurfaceTy -> List ValidationError
  validateTypeList1 (firstType ::: remainingTypes) =
    validateType firstType ++ validateTypeList remainingTypes

  validateOptionalType : Maybe SurfaceTy -> List ValidationError
  validateOptionalType Nothing            = []
  validateOptionalType (Just writtenType) = validateType writtenType

  validateType : SurfaceTy -> List ValidationError
  validateType (MkAstNode _ _ typeNode) =
    case typeNode of
      TyPrimitive _                    => []
      TyPath _                         => []
      TyUnit                           => []
      TyParenthesized innerType        => validateType innerType
      TyTuple elementTypes             => validateTypeList1 elementTypes
      TyArray elementType sizeExpression =>
           validateType elementType
        ++ arrayLengthErrors sizeExpression
        ++ validateExpression arrayLengthContext sizeExpression
      TySlice elementType              => validateType elementType
      -- `&mut` is rejected on a type holding qbits, directly or behind
      -- references (writtenTypeHoldsQbitEvenBehindReferences). The qualifier
      -- check uses the referent's owned positions (see "Owned positions" in
      -- Compiler.Frontend.Syntax.Type). That check collects every qualifier
      -- behind this reference before the walk reaches a nested reference, so
      -- the errors are sorted.
      TyReference (MkAstNode borrowInfo _ borrowKind) referencedType =>
        let referentOwnedPositions = ownedPositions referencedType
        in errorsInSourceOrder
             (   (case borrowKind of
                    MutableBorrow =>
                      if writtenTypeHoldsQbitEvenBehindReferences referencedType
                        then [MutableBorrowOfQbit borrowInfo.span]
                        else []
                    SharedBorrow  => [])
              ++ qualifiersBehindReference referentOwnedPositions
              ++ validateType referencedType)
      TyQualified _ qualifiedType => validateType qualifiedType
      TyFunction _ functionParameters returnType =>
        validateFunctionTypeParameterList functionParameters
          ++ validateOptionalType returnType

  validateFunctionTypeParameterList :
       List (AstNode SurfaceAstPhase (FunctionTypeParameterNode SurfaceAstPhase SurfaceExpr))
    -> List ValidationError
  validateFunctionTypeParameterList [] = []
  validateFunctionTypeParameterList
    (MkAstNode _ _ (MkFunctionTypeParameterNode _ parameterType) :: remainingParameters) =
    validateType parameterType ++ validateFunctionTypeParameterList remainingParameters

--------------------------------------------------------------------------------
-- Items and declarations
--------------------------------------------------------------------------------

-- Parameter names require resolution, but every type still needs the
-- syntactic and contextual checks performed by this pass.
validateParameterList : List SurfaceFunctionParameter -> List ValidationError
validateParameterList [] = []
validateParameterList (MkAstNode _ _ parameterNode :: remainingParameters) =
  case parameterNode of
    NormalParameter _ _ _ parameterType =>
      validateType parameterType ++ validateParameterList remainingParameters
    ReceiverParameter _ _ =>
      validateParameterList remainingParameters

-- Fields (in declaration order): docs, attributes, visibility, constness,
-- effect, name, parameters, returnType, supports, contracts, body.
-- `supports` and `contracts` are not walked here: the parser rejects
-- `supports` and `requires`/`ensures` outright, so those fields are
-- always empty by construction.
validateFunctionDeclaration : FunctionDeclarationNode SurfaceAstPhase -> List ValidationError
validateFunctionDeclaration
  (MkFunctionDeclarationNode _ functionAttributes _ _ _ (MkAstNode functionNameInfo _ _)
                             functionParameters returnType _ _ functionBody) =
     errorsInSourceOrder
       (   validateAttributeList functionAttributes
        ++ (if hasKnownAttribute KnownQasmGate functionAttributes
              then qasmGateSignatureErrors functionNameInfo.span functionParameters returnType
              else [])
        ++ (if hasKnownAttribute KnownQasmDef functionAttributes
              then qasmDefSignatureErrors functionParameters returnType
              else [])
        ++ validateParameterList functionParameters
        ++ validateOptionalType returnType)
  ++ validateBlock functionBodyContext functionBody

validateStructFieldList :
     List (AstNode SurfaceAstPhase (StructFieldNode SurfaceAstPhase))
  -> List ValidationError
validateStructFieldList [] = []
validateStructFieldList
  (MkAstNode _ _ (MkStructFieldNode _ _ fieldType) :: remainingFields) =
  validateType fieldType ++ validateStructFieldList remainingFields

validateStructDeclaration : StructDeclarationNode SurfaceAstPhase -> List ValidationError
validateStructDeclaration (MkStructDeclarationNode _ structAttributes _ _ structFields) =
     validateAttributeList structAttributes
  ++ validateStructFieldList structFields

validateEnumVariantList :
     List (AstNode SurfaceAstPhase (EnumVariantNode SurfaceAstPhase))
  -> List ValidationError
validateEnumVariantList [] = []
validateEnumVariantList
  (MkAstNode _ _ (MkEnumVariantNode _ _ variantBody) :: remainingVariants) =
  (case variantBody of
     VariantUnit                => []
     VariantTuple payloadTypes  => validateTypeList1 payloadTypes
     VariantStruct payloadFields => validateStructFieldList payloadFields)
    ++ validateEnumVariantList remainingVariants

validateEnumDeclaration : EnumDeclarationNode SurfaceAstPhase -> List ValidationError
validateEnumDeclaration (MkEnumDeclarationNode _ enumAttributes _ _ enumVariants) =
     validateAttributeList enumAttributes
  ++ validateEnumVariantList enumVariants

validateQEnumVariantList :
     List (AstNode SurfaceAstPhase (QEnumVariantNode SurfaceAstPhase))
  -> List ValidationError
validateQEnumVariantList [] = []
validateQEnumVariantList
  (MkAstNode _ _ (MkQEnumVariantNode _ _ payloadTypes) :: remainingVariants) =
  validateTypeList1 payloadTypes
    ++ validateQEnumVariantList remainingVariants

validateQEnumDeclaration : QEnumDeclarationNode SurfaceAstPhase -> List ValidationError
validateQEnumDeclaration (MkQEnumDeclarationNode _ qenumAttributes _ _ qenumVariants) =
     validateAttributeList qenumAttributes
  ++ validateQEnumVariantList qenumVariants

validateImplFunctionList :
     List SurfaceFunctionDeclaration
  -> List ValidationError
validateImplFunctionList [] = []
validateImplFunctionList (MkAstNode _ _ functionDeclaration :: remainingFunctions) =
  validateFunctionDeclaration functionDeclaration ++ validateImplFunctionList remainingFunctions

validateImplDeclaration : ImplDeclarationNode SurfaceAstPhase -> List ValidationError
validateImplDeclaration (MkImplDeclarationNode _ _ implFunctions) =
  validateImplFunctionList implFunctions

-- Const initializers are NOT function bodies: `return` inside one is an
-- error, which topLevelContext encodes.
validateConstDeclaration : ConstDeclarationNode SurfaceAstPhase -> List ValidationError
validateConstDeclaration (MkConstDeclarationNode _ _ _ constType constValue) =
     validateType constType
  ++ validateExpression topLevelContext constValue

mutual

  validateItemList : List SurfaceItem -> List ValidationError
  validateItemList [] = []
  validateItemList (item :: remainingItems) = validateItem item ++ validateItemList remainingItems

  validateItem : SurfaceItem -> List ValidationError
  validateItem (MkAstNode _ _ itemNode) =
    case itemNode of
      ItemFunction functionDeclaration => validateFunctionDeclaration functionDeclaration
      ItemStruct structDeclaration     => validateStructDeclaration structDeclaration
      ItemEnum enumDeclaration         => validateEnumDeclaration enumDeclaration
      ItemQEnum qenumDeclaration       => validateQEnumDeclaration qenumDeclaration
      ItemImpl implDeclaration         => validateImplDeclaration implDeclaration
      ItemConst constDeclaration       => validateConstDeclaration constDeclaration
      -- `use` has no attributes, types, or expressions to walk.
      ItemUse _                        => []
      ItemModule moduleDeclaration     => validateModuleDeclaration moduleDeclaration

  validateModuleDeclaration : ModuleDeclarationNode SurfaceAstPhase -> List ValidationError
  validateModuleDeclaration (MkModuleDeclarationNode _ _ _ moduleBody) =
    case moduleBody of
      ModuleInline _ moduleItems => validateItemList moduleItems
      ModuleExternal             => []

-- Entry point: validate one parsed source file.
public export
validateSourceFile : SurfaceSourceFile -> List ValidationError
validateSourceFile (MkAstNode _ _ (MkSourceFileNode _ sourceFileItems)) =
  validateItemList sourceFileItems
