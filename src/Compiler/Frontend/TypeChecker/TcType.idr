module Compiler.Frontend.TypeChecker.TcType

import Data.List1

import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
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
-- still open; and the quantum usage of an owned qbit whose type was fixed from a
-- referenced type, which states no quantum usage (UnknownQuantumUsage).
--------------------------------------------------------------------------------

public export
data TcQuantumUsage
  = KnownQuantumUsage QuantumUsageQualifier
  | UnknownQuantumUsage Nat                  -- Nat identifies an entry in InferenceState.inferenceVariables.

-- The set of types that an unknown type (TcVariable) may still turn out to be.
public export
data TypeVariableDomain
  = AnyTypeDomain                            -- any type, such as that of an empty array's elements or of an unannotated, uninitialized local; has no default,
                                             -- except that one given to a value of type `!` defaults to `!` (InferenceState.variablesDefaultingToNever)
  | IntegerLiteralDomain                     -- any integer type or bit, defaults to i32
  | FloatLiteralDomain                       -- f32, f64, angle32 or angle64, defaults to f64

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
  | TcQuantumQualifiedType TcQuantumUsage TcType
  | TcNeverType
  | TcStringLiteralType
  | TcVariable TypeVariableDomain Nat        -- an unknown type, with the types it may still turn out to be; Nat identifies an entry in InferenceState.inferenceVariables

-- An inference variable is a placeholder for something the type checker may not know yet.
-- A variable is open until it is fixed. Merging two open variables, which records that
-- they stand for the same unknown, fixes one of them to the other. A general type variable
-- is fixed to the literal variable it meets, never the other way round, so the domain in a
-- TcVariable never changes.
public export
data InferenceVariableState
  = OpenTypeVariable TypeVariableDomain             -- unknown type; the same domain as in the variable's TcVariable
  | FixedTypeVariable TcType                        -- stores the inferred type, which may be or hold other variables
  | OpenQuantumUsage                                -- unknown linear/affine qualifier
  | FixedQuantumUsage TcQuantumUsage                -- stores the inferred linear/affine qualifier, or the unknown one it was merged with

--------------------------------------------------------------------------------
-- Functions over resolved checker-internal types
--------------------------------------------------------------------------------
-- Pure functions over a TcType already resolved with
-- resolveTcTypeThroughFixedVariables. removeQuantumUsageFromResolvedType and
-- resolvedTypeHoldsOwnedQbit are the TcType counterparts of removeQuantumUsage and
-- hasOwnedQbit in Compiler.Frontend.TypeChecker.Type. resolvedTcTypeToDiagnosticLeafType
-- gives the LeafType a diagnostic shows: an open {integer} variable shows as i32, an open
-- {float} one as f64 and an unknown quantum usage as linear, and a type holding an open
-- general variable has none. leafTypeToShowInError in
-- Compiler.Frontend.TypeChecker.InferenceVariables adds that an open general variable that
-- defaults to `!` shows as `!`.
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

||| Whether a resolved type holds an owned qubit, one that is not behind a reference.
export
resolvedTypeHoldsOwnedQbit : (resolvedType : TcType) -> Bool
resolvedTypeHoldsOwnedQbit resolvedType =
  case resolvedType of
    TcPrimitiveType TypPrimQbit => True
    TcTupleType componentTypes => any recur (forget componentTypes)
    TcArrayType elementType _ => recur elementType
    TcSliceType elementType => recur elementType
    TcRangeType _ elementType => recur elementType
    TcQuantumQualifiedType _ qualifiedType => recur qualifiedType
    _ => False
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
    TcTupleType componentTypes => any recur (forget componentTypes)
    TcArrayType elementType _ => recur elementType
    TcSliceType elementType => recur elementType
    TcRangeType _ elementType => recur elementType
    TcReferenceType _ referencedType => recur referencedType
    TcQuantumQualifiedType _ qualifiedType => recur qualifiedType
    _ => False
  where
    recur : TcType -> Bool
    recur componentType = resolvedTypeHoldsQbitEvenBehindReferences (assert_smaller resolvedType componentType)

||| Whether a resolved type holds a reference: it is one, or a value of it has one as a part.
export
resolvedTypeHoldsReference : (resolvedType : TcType) -> Bool
resolvedTypeHoldsReference resolvedType =
  case resolvedType of
    TcReferenceType _ _ => True
    TcTupleType componentTypes => any recur (forget componentTypes)
    TcArrayType elementType _ => recur elementType
    TcSliceType elementType => recur elementType
    TcRangeType _ elementType => recur elementType
    TcQuantumQualifiedType _ qualifiedType => recur qualifiedType
    _ => False
  where
    recur : TcType -> Bool
    recur componentType = resolvedTypeHoldsReference (assert_smaller resolvedType componentType)

||| Whether a resolved type holds a function value, one that is not behind a reference.
export
resolvedTypeHoldsFunctionValue : (resolvedType : TcType) -> Bool
resolvedTypeHoldsFunctionValue resolvedType =
  case resolvedType of
    TcFunctionType _ _ _ _ => True
    TcTupleType componentTypes => any recur (forget componentTypes)
    TcArrayType elementType _ => recur elementType
    TcSliceType elementType => recur elementType
    TcRangeType _ elementType => recur elementType
    TcQuantumQualifiedType _ qualifiedType => recur qualifiedType
    _ => False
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
    TcTupleType componentTypes => any recur (forget componentTypes)
    TcArrayType elementType _ => recur elementType
    TcSliceType elementType => recur elementType
    TcRangeType _ elementType => recur elementType
    TcQuantumQualifiedType _ qualifiedType => recur qualifiedType
    _ => False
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
    TcTupleType componentTypes => choiceMap recur (forget componentTypes)
    TcArrayType elementType _ => recur elementType
    TcRangeType _ elementType => recur elementType
    TcQuantumQualifiedType _ qualifiedType => recur qualifiedType
    _ => Nothing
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

export
resolvedTcTypeToDiagnosticLeafType : TcType -> Maybe LeafType
resolvedTcTypeToDiagnosticLeafType tcType =
  case tcType of
    TcPrimitiveType primitiveName => Just (LeafPrimitiveType primitiveName)
    TcNamedType symbolId => Just (LeafNamedType symbolId)
    TcUnitType => Just LeafUnitType
    TcTupleType elementTypes => LeafTupleType <$> traverse recur elementTypes
    TcArrayType elementType arrayLength => (\elementLeafType => LeafArrayType elementLeafType arrayLength) <$> recur elementType
    TcSliceType elementType => LeafSliceType <$> recur elementType
    TcRangeType rangeShape elementType => LeafRangeType rangeShape <$> recur elementType
    TcReferenceType borrowKind referencedType => quantumUsageFreeReference borrowKind <$> recur referencedType
    TcFunctionType functionEffect supportKinds parameterTypes resultType =>
      LeafFunctionType functionEffect supportKinds <$> traverse recur parameterTypes <*> recur resultType
    TcQuantumQualifiedType (KnownQuantumUsage quantumUsageQualifier) qualifiedType =>
      LeafQuantumQualifiedType quantumUsageQualifier <$> recur qualifiedType
    TcQuantumQualifiedType (UnknownQuantumUsage _) qualifiedType =>
      LeafQuantumQualifiedType QuantumUsageLinear <$> recur qualifiedType
    TcNeverType => Just LeafNeverType
    TcStringLiteralType => Just LeafStringLiteralType
    TcVariable IntegerLiteralDomain _ => Just (LeafPrimitiveType TypPrimI32)
    TcVariable FloatLiteralDomain _ => Just (LeafPrimitiveType TypPrimF64)
    TcVariable AnyTypeDomain _ => Nothing
  where
    recur : TcType -> Maybe LeafType
    recur componentType = resolvedTcTypeToDiagnosticLeafType (assert_smaller tcType componentType)
