module Compiler.Frontend.TypeChecker.TcType

import Compiler.Helper
import Data.List
import Data.List1
import Data.String

import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator

%default total

--------------------------------------------------------------------------------
-- Checker-internal types
--------------------------------------------------------------------------------
-- TcType mirrors LeafType constructor for constructor, but may still contain
-- unknowns while a function body or const initializer is still being checked:
-- an unknown type (TcVariable), such as the type of an unsuffixed literal, of the
-- elements of an empty array, of an unannotated local without a value or with one
-- that never finishes, of an operation that waits for an operand type
-- (PendingOperation), or of a part that a pattern takes from a value whose type is
-- still open; and the quantum usage of an owned qbit (UnknownQuantumUsage) whose type
-- was fixed from a referenced type, or that an index or a tuple index reads through a
-- reference, since a referenced type states no quantum usage, or that a gate, a
-- builtin or a control takes or `qalloc` allocates, since it may be linear or affine.
--------------------------------------------------------------------------------

public export
data TcQuantumUsage
  = KnownQuantumUsage QuantumUsageQualifier
  | UnknownQuantumUsage Nat                  -- Nat identifies an entry in InferenceState.inferenceVariables.

-- The set of types that an unknown type (TcVariable) may still turn out to be.
public export
data TypeVariableDomain
  = IntegerLiteralDomain                     -- any integer type or bit, defaults to i32
  | FloatLiteralDomain                       -- f32, f64, angle32 or angle64, defaults to f64
  | GeneralTypeDomain                        -- any type, such as that of an empty array's elements or of an unannotated, uninitialized local; has no default,
                                             -- except that one given to a value of type `!` defaults to `!` (GeneralTypeVariableInfo.defaultsToNever)

public export
data TcType
  = TcPrimitiveType TypPrimName
  | TcNamedType SymbolId
  | TcUnitType
  | TcTupleType (List1 TcType)
  | TcArrayType TcType Nat
  | TcSliceType TcType
  | TcRangeType RangeShape TcType
  | TcReferenceType BorrowKind TcType
  | TcFunctionType FunctionEffect (List SupportKind) (List TcType) TcType
  | TcGateType Nat Nat FunctionEffect        -- a prelude gate: its angle count, qbit count and effect
  | TcQuantumQualifiedType TcQuantumUsage TcType
  | TcNeverType
  | TcStringLiteralType
  | TcVariable TypeVariableDomain Nat        -- an unknown type, with the types it may still turn out to be; Nat identifies an entry in InferenceState.inferenceVariables

||| What the code around an expression expects its type to be. As in Rust, this only guides
||| how the expression is typed: the expression keeps its own type, and the code around it
||| decides whether that type must fit.
|||
||| TupleExpected, ArrayExpected and SliceElementsExpected stand for a type that is expected only
||| in part. Each part of which nothing is expected is a hole, a NoTypeExpected. Such a type
||| reaches the parts of a value that builds a tuple or an array, and each part of which a type is
||| expected must fit it. The value as a whole is not compared with such a type: the code around
||| the value checks its type, which is made of the types of its parts. A value whose type is open
||| as a whole takes the tuple or array type that is made of the expected parts, as
||| decideOpenPartsOfExpectedType says.
|||
||| A part that is still open is either an OpenTypeExpected or a TypeExpected. The value's part
||| decides both, but a function, a gate or an owned qubit there decides only a TypeExpected, as
||| partLeavesExpectedTypeOpen says:
|||   - An OpenTypeExpected is used where the code around several joined values, or around a borrow,
|||     expects a type of them, also for a part that a later value takes from the first one. The
|||     functions there are joined: with `k: classical fn()`, `h: fn()` and a `y` whose type is open,
|||     after `let mut t = (y, 1);`, `t = if c { (k, 1) } else { (h, 1) };` is accepted.
|||   - A TypeExpected is any other open part, such as one that a later value takes from the first
|||     one where the code around them expects nothing. As in Rust, each part with that type must fit
|||     what the part before decided: after `(h, y, y)`, the array element `(h, h, k)` is accepted
|||     and `(h, k, h)` is a TypeMismatch.
||| An OpenTypeExpected is only ever expected of a part. The expression that is the part is itself
||| given a TypeExpected.
|||
||| SliceElementsExpected is what a borrow expects of its operand where a slice reference is
||| expected. As in Rust, it reaches an array literal, also through a block and an `if`, but no
||| repetition and no `loop`, while ArrayExpected reaches these too: `&{ [&[1]; 2] }` is a
||| TypeMismatch where `&[&[i32]]` is expected, and accepted where `&[&[i32]; 2]` is.
public export
data TypeExpectation
  = NoTypeExpected                           -- the expression is typed by itself
  | TypeExpected TcType                      -- each part of the value must fit its own part of this type, which may be or hold an open variable
  | OpenTypeExpected TcType                  -- a part that was still open when it was looked up; the value's part decides it, unless it is a function, a gate or an owned qubit
  | ConditionExpected                        -- the value of a condition: a `bool` or a `bit`; an open type becomes `bool`
  | TupleExpected (List1 TypeExpectation)    -- a tuple, by what is expected of the component at each position
  | ArrayExpected TypeExpectation Nat        -- an array, by what is expected of each element, and its length, which only a value whose type is open as a whole takes
  | SliceElementsExpected TypeExpectation    -- an array literal where a slice is expected, by what is expected of each element of the slice

||| What is known about a general type variable, one with the GeneralTypeDomain, while it is open.
public export
record GeneralTypeVariableInfo where
  constructor MkGeneralTypeVariableInfo
  creatingNodeSpan : SourceSpan              -- the node that created the variable
  defaultsToNever  : Bool                    -- whether it was given to a value of type `!`: writeback fixes it to `!` when it is still open
  mayBecomeSlice   : Bool                    -- whether it may turn out to be a slice, as a type made by freshTypeVariableThatMayBecomeSlice may.
                                             -- Any other variable stands for the type of a value that is held by value, which is no slice

-- An inference variable is a placeholder for something the type checker may not know yet.
-- A variable is open until it is fixed. Merging two open variables, which records that
-- they stand for the same unknown, fixes one of them to the other. A general type variable
-- is fixed to the literal variable it meets, never the other way round, so the domain in a
-- TcVariable never changes.
public export
data InferenceVariableState
  = OpenGeneralTypeVariable GeneralTypeVariableInfo    -- unknown type, of a TcVariable with the GeneralTypeDomain
  | OpenIntegerLiteralVariable                         -- unknown type, of a TcVariable with the IntegerLiteralDomain
  | OpenFloatLiteralVariable                           -- unknown type, of a TcVariable with the FloatLiteralDomain
  | FixedTypeVariable TcType                           -- stores the inferred type, which may be or hold other variables
  | OpenQuantumUsage                                   -- unknown linear/affine qualifier
  | FixedQuantumUsage TcQuantumUsage                   -- stores the inferred linear/affine qualifier, or the unknown one it was merged with

--------------------------------------------------------------------------------
-- Functions over resolved checker-internal types
--------------------------------------------------------------------------------
-- Pure functions over a TcType already resolved with
-- resolveTcTypeThroughFixedVariables. removeQuantumUsageFromResolvedType and
-- resolvedTypeHoldsOwnedQbit are the TcType counterparts of removeQuantumUsage and
-- hasOwnedQbit in Compiler.Frontend.TypeChecker.Type.
--------------------------------------------------------------------------------

export
removeQuantumUsageFromResolvedType : (resolvedType : TcType) -> TcType
removeQuantumUsageFromResolvedType resolvedType =
  case resolvedType of
    TcQuantumQualifiedType _ qualifiedType => qualifiedType
    TcTupleType componentTypes => TcTupleType (map recur componentTypes)
    TcArrayType elementType arrayLength => TcArrayType (recur elementType) arrayLength
    TcSliceType elementType => TcSliceType (recur elementType)
    TcRangeType rangeShape elementType => TcRangeType rangeShape (recur elementType)
    _ => resolvedType
  where
    recur : TcType -> TcType
    recur componentType = removeQuantumUsageFromResolvedType (assert_smaller resolvedType componentType)

||| The types of the parts that a value of a resolved type holds itself, not behind a
||| reference. A function type has none: its parameter and result types describe its calls,
||| not a value it holds. A gate type has none either.
export
partsHeldByValue : (resolvedType : TcType) -> List TcType
partsHeldByValue resolvedType =
  case resolvedType of
    TcPrimitiveType _ => []
    TcNamedType _ => notImplemented __FILE__ {function = "partsHeldByValue"} {feature = "the fields of a named type"}
    TcUnitType => []
    TcTupleType componentTypes => forget componentTypes
    TcArrayType elementType _ => [elementType]
    TcSliceType elementType => [elementType]
    TcRangeType _ elementType => [elementType]
    TcReferenceType _ _ => []
    TcFunctionType _ _ _ _ => []
    TcGateType _ _ _ => []
    TcQuantumQualifiedType _ qualifiedType => [qualifiedType]
    TcNeverType => []
    TcStringLiteralType => []
    TcVariable _ _ => []

||| Whether a resolved type holds an owned qubit, one that is not behind a reference.
export
resolvedTypeHoldsOwnedQbit : (resolvedType : TcType) -> Bool
resolvedTypeHoldsOwnedQbit resolvedType =
  case resolvedType of
    TcPrimitiveType TypPrimQbit => True
    _ => any recur (partsHeldByValue resolvedType)
  where
    recur : TcType -> Bool
    recur componentType = resolvedTypeHoldsOwnedQbit (assert_smaller resolvedType componentType)

||| Whether a resolved type holds a qubit anywhere, behind references too. A function type
||| holds none: its parameter and result types describe its calls, not a value it holds.
export
resolvedTypeHoldsQbitEvenBehindReferences : (resolvedType : TcType) -> Bool
resolvedTypeHoldsQbitEvenBehindReferences resolvedType =
  case resolvedType of
    TcPrimitiveType TypPrimQbit => True
    TcReferenceType _ referencedType => recur referencedType
    _ => any recur (partsHeldByValue resolvedType)
  where
    recur : TcType -> Bool
    recur componentType = resolvedTypeHoldsQbitEvenBehindReferences (assert_smaller resolvedType componentType)

||| Whether a resolved type holds a function value or a gate, one that is not behind a reference.
export
resolvedTypeHoldsFunctionValue : (resolvedType : TcType) -> Bool
resolvedTypeHoldsFunctionValue resolvedType =
  case resolvedType of
    TcFunctionType _ _ _ _ => True
    TcGateType _ _ _ => True
    _ => any recur (partsHeldByValue resolvedType)
  where
    recur : TcType -> Bool
    recur componentType = resolvedTypeHoldsFunctionValue (assert_smaller resolvedType componentType)

||| Whether a resolved type holds an exclusive reference, one that is not behind another
||| reference. A `&mut T` is exclusive, and so is a qbit reference, a `&T` whose referent
||| holds a qubit, as Leaf's `&qbit` is. The qubit may be behind other references: a
||| reference to a qbit reference is treated as a qbit reference, so
||| `& &qbit` and `&[&qbit]` are exclusive. A shared reference that reaches no qubit is not
||| exclusive, as in Rust: `& &mut i32` is an ordinary shared reference.
export
resolvedTypeHoldsExclusiveReference : (resolvedType : TcType) -> Bool
resolvedTypeHoldsExclusiveReference resolvedType =
  case resolvedType of
    TcReferenceType MutableBorrow _ => True
    TcReferenceType SharedBorrow referencedType => resolvedTypeHoldsQbitEvenBehindReferences referencedType
    _ => any recur (partsHeldByValue resolvedType)
  where
    recur : TcType -> Bool
    recur componentType = resolvedTypeHoldsExclusiveReference (assert_smaller resolvedType componentType)

||| The first slice type that a resolved type is or holds by value, that is, not behind a
||| reference, or Nothing when there is none.
export
firstSliceTypeHeldByValue : (resolvedType : TcType) -> Maybe TcType
firstSliceTypeHeldByValue resolvedType =
  case resolvedType of
    TcSliceType _ => Just resolvedType
    _ => choiceMap recur (partsHeldByValue resolvedType)
  where
    recur : TcType -> Maybe TcType
    recur componentType = firstSliceTypeHeldByValue (assert_smaller resolvedType componentType)

export
typeBehindAllReferences : (resolvedType : TcType) -> TcType
typeBehindAllReferences (TcReferenceType _ referencedType) = typeBehindAllReferences referencedType
typeBehindAllReferences resolvedType = resolvedType

export
isSharedReference : (resolvedReferenceType : TcType) -> Bool
isSharedReference resolvedReferenceType =
  case resolvedReferenceType of
    TcReferenceType SharedBorrow _ => True
    _ => False

||| Each reference around a resolved type, outermost first: `&&mut [i32]` gives `&&mut [i32]`
||| and `&mut [i32]`.
export
referenceTypesAround : (resolvedType : TcType) -> List TcType
referenceTypesAround resolvedType =
  case resolvedType of
    TcReferenceType _ referencedType => resolvedType :: referenceTypesAround referencedType
    _ => []

||| Whether a resolved type holds an open general variable anywhere, so that a part of it is
||| unknown. An open {integer} or {float} variable has a default, so it counts as known.
export
resolvedTypeHoldsOpenGeneralVariable : (resolvedType : TcType) -> Bool
resolvedTypeHoldsOpenGeneralVariable resolvedType =
  case resolvedType of
    TcPrimitiveType _ => False
    TcNamedType _ => False
    TcUnitType => False
    TcTupleType componentTypes => any recur (forget componentTypes)
    TcArrayType elementType _ => recur elementType
    TcSliceType elementType => recur elementType
    TcRangeType _ elementType => recur elementType
    TcReferenceType _ referencedType => recur referencedType
    TcFunctionType _ _ parameterTypes resultType => any recur parameterTypes || recur resultType
    TcGateType _ _ _ => False
    TcQuantumQualifiedType _ qualifiedType => recur qualifiedType
    TcNeverType => False
    TcStringLiteralType => False
    TcVariable GeneralTypeDomain _ => True
    TcVariable IntegerLiteralDomain _ => False
    TcVariable FloatLiteralDomain _ => False
  where
    recur : TcType -> Bool
    recur componentType = resolvedTypeHoldsOpenGeneralVariable (assert_smaller resolvedType componentType)

||| What is expected of a value where `resolvedType` is expected of it except for some parts,
||| which become holes: a part that `typeNeedsHole` holds for is one, unless it is a tuple or an
||| array, whose own parts are then looked at. A reference type is always expected whole, as in
||| Rust: after `let mut y = &[[]][0..1];`, `y = if c { &[[1; 0]] } else { &[[1; 0], [1; 0]] };`
||| is accepted, since each branch is checked against the slice reference and they are not joined.
export
typeExpectationWithHoles : (typeNeedsHole : TcType -> Bool) -> (resolvedType : TcType) -> TypeExpectation
typeExpectationWithHoles typeNeedsHole resolvedType =
  case resolvedType of
    TcReferenceType _ _ => TypeExpected resolvedType
    _ =>
      if typeNeedsHole resolvedType
        then case resolvedType of
          TcTupleType componentTypes => TupleExpected (map recur componentTypes)
          TcArrayType elementType arrayLength => ArrayExpected (recur elementType) arrayLength
          _ => NoTypeExpected
        else TypeExpected resolvedType
  where
    recur : TcType -> TypeExpectation
    recur partType = typeExpectationWithHoles typeNeedsHole (assert_smaller resolvedType partType)

||| What is expected of a value that may decide the open parts of `resolvedType`, such as the first
||| branch of an `if` or the operand of a borrow: as typeExpectationWithHoles says, but a part that
||| is still open is an OpenTypeExpected. As in Rust, the value's own part decides it while
||| the rest of the value is checked: with `b: [&[i32]; 1]`, `i: usize` and a `k` whose type is open,
||| after `let mut t = (k, b[k]);`, the first `i` in `t = if c { (i, &[1]) } else { (i, &[1, 2]) };`
||| decides the type of `k`, and so the one expected of `&[1]`.
export
typeExpectationWithOpenParts : (typeNeedsHole : TcType -> Bool) -> (resolvedType : TcType) -> TypeExpectation
typeExpectationWithOpenParts typeNeedsHole resolvedType =
  case resolvedType of
    TcReferenceType _ _ => TypeExpected resolvedType
    TcVariable GeneralTypeDomain _ => OpenTypeExpected resolvedType
    _ =>
      if typeNeedsHole resolvedType || resolvedTypeHoldsOpenGeneralVariable resolvedType
        then case resolvedType of
          TcTupleType componentTypes => TupleExpected (map recur componentTypes)
          TcArrayType elementType arrayLength => ArrayExpected (recur elementType) arrayLength
          _ => if typeNeedsHole resolvedType then NoTypeExpected else TypeExpected resolvedType
        else TypeExpected resolvedType
  where
    recur : TcType -> TypeExpectation
    recur partType = typeExpectationWithOpenParts typeNeedsHole (assert_smaller resolvedType partType)

||| What is expected of a value that is joined with the values before it, where a type is expected
||| of all of them only in part. As in Rust, each hole takes the type that the first value has
||| there: after `let mut y = (v[i], r);`, where the type of `v[i]` is open, `y = if c { (s, r) }
||| else { (&[1], r) };` with `s: &[i32]` is accepted. A function in that type stays a hole, since
||| functions are joined. So does a part that is `!`, which tells nothing: a first value that never
||| finishes, such as `{ return }`, leaves `expected` as it is.
|||
||| A part of the first value that is still open fills its hole with that open type, as an
||| OpenTypeExpected, so that a part of a later value may decide it: with `b: [&[i32]; 1]`, `i:
||| usize` and a `k` whose type is open, after `let mut t = (k, b[k]);`, the `i` in `t = loop { if c
||| { break (k, b[k]); } break (i, &[1]); };` decides the type of `k`, and so the one expected of
||| `&[1]`.
export
fillHolesWithTypeOfFirstValue : (expected : TypeExpectation) -> (resolvedTypeOfFirstValue : TcType) -> TypeExpectation
fillHolesWithTypeOfFirstValue expected resolvedTypeOfFirstValue =
  case (expected, resolvedTypeOfFirstValue) of
    (NoTypeExpected, TcNeverType) => NoTypeExpected
    (NoTypeExpected, _) => typeExpectationWithOpenParts resolvedTypeHoldsFunctionValue resolvedTypeOfFirstValue
    (TupleExpected expectedOfComponents, TcTupleType componentTypes) =>
      if length expectedOfComponents == length componentTypes
        then TupleExpected (zipWith recur expectedOfComponents componentTypes)
        else expected
    (ArrayExpected expectedOfElements arrayLength, TcArrayType elementType _) => ArrayExpected (recur expectedOfElements elementType) arrayLength
    (SliceElementsExpected expectedOfElements, TcArrayType elementType _) => SliceElementsExpected (recur expectedOfElements elementType)
    _ => expected
  where
    recur : TypeExpectation -> TcType -> TypeExpectation
    recur expectedOfPart partType = fillHolesWithTypeOfFirstValue expectedOfPart (assert_smaller resolvedTypeOfFirstValue partType)

--------------------------------------------------------------------------------
-- The function types of a gate
--------------------------------------------------------------------------------
-- No single function type describes a gate, so a gate has a type of its own: `H` takes a
-- `qbit` and gives it back in `let q = H(q);`, and takes a `&qbit` in `H(&q);`. Each of
-- these forms is a function type.
--------------------------------------------------------------------------------

||| The result type of a gate that takes qbits of the given types, which are either all
||| owned or all borrowed. A gate gives back the owned qbits it takes, in order: one is given
||| back itself, and several as a tuple. A borrowed qbit stays in its place, so the borrowed
||| form gives `()`, as `GPHASE` does, which takes no qbit.
export
gateResultType : (qbitParameterTypes : List TcType) -> TcType
gateResultType qbitParameterTypes =
  case qbitParameterTypes of
    [] => TcUnitType
    TcReferenceType _ _ :: _ => TcUnitType
    [ownedQbitType] => ownedQbitType
    firstOwnedQbitType :: laterOwnedQbitTypes => TcTupleType (firstOwnedQbitType ::: laterOwnedQbitTypes)

||| The function type of a gate that takes angles and qbits of the given types, where the
||| qbits are either all owned or all borrowed.
export
gateFunctionType : (gateEffect : FunctionEffect) -> (angleParameterTypes : List TcType) -> (qbitParameterTypes : List TcType) -> TcType
gateFunctionType gateEffect angleParameterTypes qbitParameterTypes =
  TcFunctionType gateEffect [SupportAdjoint, SupportCtrl] (angleParameterTypes ++ qbitParameterTypes) (gateResultType qbitParameterTypes)

||| The type that a gate takes where a function type is expected of it, or where it joins a
||| function: the function type of its form with the same parameters. The qbits are all owned
||| or all borrowed, and each angle is the `angle32`, `angle64` or `param` that its parameter
||| states. A gate that has no such form keeps its gate type, which matches no function type.
||| The value's type is also returned as it is when it is no gate type, or when the other
||| type is no function type.
export
gateTypeInFormOfFunctionType : (resolvedFunctionType : TcType) -> (resolvedValueType : TcType) -> TcType
gateTypeInFormOfFunctionType resolvedFunctionType resolvedValueType =
  case (resolvedValueType, resolvedFunctionType) of
    (TcGateType angleCount qbitCount gateEffect, TcFunctionType _ _ parameterTypes _) =>
      let (angleParameterTypes, qbitParameterTypes) = splitAt angleCount parameterTypes
          gateTakesTheAngles = length angleParameterTypes == angleCount && all isAngleType angleParameterTypes
          gateTakesTheQbits = length qbitParameterTypes == qbitCount && (all isOwnedQbitType qbitParameterTypes || all isBorrowedQbitType qbitParameterTypes)
      in if gateTakesTheAngles && gateTakesTheQbits
           then gateFunctionType gateEffect angleParameterTypes qbitParameterTypes
           else resolvedValueType
    _ => resolvedValueType
  where
    isAngleType : (parameterType : TcType) -> Bool
    isAngleType parameterType =
      case parameterType of
        TcPrimitiveType primitiveName => primitiveName `elem` [TypPrimAngle32, TypPrimAngle64, TypPrimParam]
        _ => False

    isOwnedQbitType : (parameterType : TcType) -> Bool
    isOwnedQbitType parameterType =
      case parameterType of
        TcQuantumQualifiedType _ (TcPrimitiveType TypPrimQbit) => True
        _ => False

    isBorrowedQbitType : (parameterType : TcType) -> Bool
    isBorrowedQbitType parameterType =
      case parameterType of
        TcReferenceType SharedBorrow (TcPrimitiveType TypPrimQbit) => True
        _ => False

--------------------------------------------------------------------------------
-- Checker-internal types and LeafTypes
--------------------------------------------------------------------------------

export
leafTypeToTcType : LeafType -> TcType
leafTypeToTcType leafType =
  case leafType of
    LeafPrimitiveType primitiveName => TcPrimitiveType primitiveName
    LeafNamedType symbolId => TcNamedType symbolId
    LeafUnitType => TcUnitType
    LeafTupleType elementTypes => TcTupleType (map recur elementTypes)
    LeafArrayType elementType arrayLength => TcArrayType (recur elementType) arrayLength
    LeafSliceType elementType => TcSliceType (recur elementType)
    LeafRangeType rangeShape elementType => TcRangeType rangeShape (recur elementType)
    LeafReferenceType borrowKind referencedType => TcReferenceType borrowKind (recur referencedType)
    LeafFunctionType functionEffect supportKinds parameterTypes resultType =>
      TcFunctionType functionEffect supportKinds (map recur parameterTypes) (recur resultType)
    LeafGateType angleCount qbitCount gateEffect => TcGateType angleCount qbitCount gateEffect
    LeafQuantumQualifiedType quantumUsageQualifier qualifiedType =>
      TcQuantumQualifiedType (KnownQuantumUsage quantumUsageQualifier) (recur qualifiedType)
    LeafStringLiteralType => TcStringLiteralType
    LeafNeverType => TcNeverType
  where
    recur : LeafType -> TcType
    recur componentType = leafTypeToTcType (assert_smaller leafType componentType)

--------------------------------------------------------------------------------
-- Showing checker-internal types
--------------------------------------------------------------------------------

||| Shows a type as showLeafType shows a LeafType, with `_` for a part that is not known. A
||| linear qbit is shown as `qbit` and an affine one as `affine qbit`. Like a LeafType, a
||| reference states no quantum usage for what it refers to, although the variable of a part
||| that was open at the borrow may since have been fixed to a qualified qbit. A function
||| type's parameter and result types state their own.
showTcType : (behindReference : Bool) -> TcType -> String
showTcType behindReference tcType =
  case tcType of
    TcPrimitiveType primitiveName => show primitiveName
    TcNamedType (MkSymbolId symbolNumber) => "type#" ++ show symbolNumber
    TcUnitType => "()"
    TcTupleType (onlyElementType ::: []) => "(" ++ recur behindReference onlyElementType ++ ",)"
    TcTupleType elementTypes => "(" ++ joinBy ", " (map (recur behindReference) (forget elementTypes)) ++ ")"
    TcArrayType elementType arrayLength => "[" ++ recur behindReference elementType ++ "; " ++ show arrayLength ++ "]"
    TcSliceType elementType => "[" ++ recur behindReference elementType ++ "]"
    TcRangeType rangeShape elementType => "Range<" ++ showRangeShape rangeShape ++ ", " ++ recur behindReference elementType ++ ">"
    TcReferenceType SharedBorrow referencedType =>
      (case referencedType of
         TcReferenceType _ _ => "& "
         _ => "&") ++ recur True referencedType
    TcReferenceType MutableBorrow referencedType => "&mut " ++ recur True referencedType
    TcFunctionType functionEffect supportKinds parameterTypes resultType =>
      show functionEffect ++ " fn(" ++ joinBy ", " (map (recur False) parameterTypes) ++ ") -> " ++ recur False resultType ++
        (case supportKinds of
           [] => ""
           declaredSupportKinds => " supports " ++ joinBy ", " (map show declaredSupportKinds))
    TcGateType angleCount qbitCount gateEffect => showGateType angleCount qbitCount gateEffect
    TcQuantumQualifiedType quantumUsage qualifiedType =>
      (case (behindReference, quantumUsage) of
         (False, KnownQuantumUsage QuantumUsageAffine) => "affine "
         _ => "") ++ recur behindReference qualifiedType
    TcNeverType => "!"
    TcStringLiteralType => "string literal"
    TcVariable GeneralTypeDomain _ => "_"
    TcVariable IntegerLiteralDomain _ => "{integer}"
    TcVariable FloatLiteralDomain _ => "{float}"
  where
    recur : (nestedTypeIsBehindReference : Bool) -> TcType -> String
    recur nestedTypeIsBehindReference nestedType = showTcType nestedTypeIsBehindReference (assert_smaller tcType nestedType)

public export
implementation Show TcType where
  show = showTcType False
