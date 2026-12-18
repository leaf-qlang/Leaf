module Compiler.Frontend.TypeChecker.TcType

import Compiler.Helper
import Data.List1
import Data.SortedMap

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
-- an unknown type (TcVariable), such as the type of an unsuffixed literal,
-- of the elements of an empty array, or of an unannotated, uninitialized local;
-- and the quantum usage of a `qalloc` qbit (UnknownQuantumUsage).
--------------------------------------------------------------------------------

public export
data TcQuantumUsage
  = KnownQuantumUsage QuantumUsageQualifier
  | UnknownQuantumUsage Nat                  -- Nat identifies an entry in InferenceState.inferenceVariables.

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
  | TcVariable Nat                           -- an unknown type; Nat identifies an entry in InferenceState.inferenceVariables

-- The set of types that an unknown type (TcVariable) may still turn out to be.
public export
data TypeVariableDomain
  = AnyTypeDomain                            -- any type: type of the elements of an empty array or of an unannotated, uninitialized local; has no default
  | IntegerLiteralDomain                     -- any integer type or bit, defaults to i32
  | FloatLiteralDomain                       -- f32, f64, angle32 or angle64, defaults to f64

-- Merged variables form union-find trees: each non-root variable stores its
-- parent's ID, and the root holds the shared inference state. An open root's
-- rank is an upper bound on its tree's height. Merging two roots puts the
-- lower-ranked one under the other, which keeps trees shallow; equal ranks
-- allow either root to survive and raise its rank by one.
public export
data InferenceVariableState                         -- An inference variable is a placeholder for something the type checker may not know yet. 
  = OpenTypeVariable TypeVariableDomain Nat         -- unknown type; stores allowed types and tree rank
  | FixedTypeVariable TcType                        -- stores the inferred type
  | OpenQuantumUsage Nat                            -- unknown linear/affine qualifier; Nat is the tree rank
  | FixedQuantumUsage QuantumUsageQualifier         -- stores the inferred linear/affine qualifier
  | ParentReference Nat                             -- parent variable ID; follow it to the shared inference state
                                                    -- Both variables represent types, or both quantum usage qualifiers.

--------------------------------------------------------------------------------
-- Functions over resolved checker-internal types
--------------------------------------------------------------------------------
-- Pure functions over a TcType already resolved with
-- resolveTcTypeThroughParentReferences. removeQuantumUsageFromResolvedType and
-- resolvedTypeHoldsOwnedQbit are the TcType counterparts of removeQuantumUsage and
-- hasOwnedQbit in Compiler.Frontend.TypeChecker.Type. resolvedTcTypeToDiagnosticLeafType
-- gives the LeafType a diagnostic shows: an open {integer} variable shows as i32 and an
-- open {float} one as f64, and a type holding an open general variable has none.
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

||| Whether a resolved type holds an exclusive reference, one that is not behind another
||| reference. A `&mut T` is exclusive, and so is a qbit reference, a `&T` whose referent
||| holds a qubit, as Leaf's `&qbit` is. The qubit may be behind other references: a
||| reference to a qbit reference is treated as a qbit reference (decided 2026-12-18), so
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

||| Held by value means the resolved type is not behind a reference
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

||| Each reference around a resolved type, outermost first: `&&mut [i32]` gives `&&mut [i32]`
||| and `&mut [i32]`.
export
referenceTypesAround : (resolvedType : TcType) -> List TcType
referenceTypesAround resolvedType =
  case resolvedType of
    TcReferenceType _ referencedType => resolvedType :: referenceTypesAround referencedType
    _ => []

export
resolvedTcTypeToDiagnosticLeafType : SortedMap Nat InferenceVariableState -> TcType -> Maybe LeafType
resolvedTcTypeToDiagnosticLeafType inferenceVariables tcType =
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
    TcVariable rootId =>
      case lookup rootId inferenceVariables of
        Just (OpenTypeVariable IntegerLiteralDomain _) => Just (LeafPrimitiveType TypPrimI32)
        Just (OpenTypeVariable FloatLiteralDomain _) => Just (LeafPrimitiveType TypPrimF64)
        Just (OpenTypeVariable AnyTypeDomain _) => Nothing
        _ =>
          unreachable __FILE__
            {function = "resolvedTcTypeToDiagnosticLeafType"}
            {reason = "type variable " ++ show rootId ++ " is not an open root after resolution"}
  where
    recur : TcType -> Maybe LeafType
    recur componentType = resolvedTcTypeToDiagnosticLeafType inferenceVariables (assert_smaller tcType componentType)
