module Compiler.Frontend.TypeChecker.Phases.ConstEval.Memory

import Compiler.Helper
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap

import Compiler.Frontend.TypeChecker.ArrayValue
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Syntax.Pattern
import Compiler.Frontend.TypeChecker.Phases.ConstEval.Values
import Compiler.Frontend.TypeChecker.TypeError

%default total

--------------------------------------------------------------------------------
-- Constant evaluation: storage
--------------------------------------------------------------------------------
-- The environment and the store of ConstEval's machine, and all that is done to
-- them: resolving, reading, writing and borrowing places, and binding and
-- releasing locals. ConstEval.Interpreter decides what is evaluated, and when.
--------------------------------------------------------------------------------

||| The locals of the running block or function: where each visible name is
||| stored, and which locations end with the scope.
public export
record MachineScope where
  constructor MkMachineScope
  localStorageLocations : SortedMap SymbolId Nat                                   -- the storage location of each local the running code can name
  ownedStorageLocations : List Nat                                                 -- only locations allocated directly in this block or function

||| Everything the running evaluation has stored. All calls share the values,
||| and only the current scope's names can be used.
public export
record MachineMemory where
  constructor MkMachineMemory
  currentScope            : MachineScope
  valuesByStorageLocation : SortedMap Nat MachineValue                             -- the value held at each storage location
  nextFreeStorageLocation : Nat                                                    -- the storage location the next binding gets

--------------------------------------------------------------------------------
-- Places
--------------------------------------------------------------------------------

||| The part of a value that the projections select, applied in order. Pass B
||| checked each tuple index and the machine each array index.
projectedValue : MachineValue -> List MachinePlaceProjection -> MachineValue
projectedValue value [] = value
projectedValue value (projection :: laterProjections) =
  case (projection, value) of
    (TupleElementProjection elementIndex, MachineTuple elementValues) =>
      case getAt elementIndex (forget elementValues) of
        Just elementValue => projectedValue elementValue laterProjections
        Nothing => unreachable __FILE__ {function = "projectedValue"} {reason = "pass B rejects a tuple index past the tuple's last element"}
    (ArrayElementProjection elementIndex, MachineArray elementValues) =>
      case arrayValueElementAt elementIndex elementValues of
        Just elementValue => projectedValue elementValue laterProjections
        Nothing => unreachable __FILE__ {function = "projectedValue"} {reason = "an array index is checked against the array's length when it is evaluated"}
    _ => unreachable __FILE__ {function = "projectedValue"} {reason = "a tuple index projects a tuple and an array index an array"}

||| A list with the element at an index updated; the index is within the list.
listWithElementUpdated : (elementIndex : Nat) -> (updateElement : a -> a) -> List a -> List a
listWithElementUpdated _ _ [] = []
listWithElementUpdated Z updateElement (firstElement :: laterElements) = updateElement firstElement :: laterElements
listWithElementUpdated (S elementIndex) updateElement (firstElement :: laterElements) =
  firstElement :: listWithElementUpdated elementIndex updateElement laterElements

||| A value with the part that the projections select replaced by a new part. Each
||| index lies within its tuple or array, as in `projectedValue`.
valueWithProjectedPartReplaced : MachineValue -> List MachinePlaceProjection -> (newPart : MachineValue) -> MachineValue
valueWithProjectedPartReplaced _ [] newPart = newPart
valueWithProjectedPartReplaced value (projection :: laterProjections) newPart =
  case (projection, value) of
    (TupleElementProjection Z, MachineTuple (firstElement ::: laterElements)) =>
      MachineTuple (valueWithProjectedPartReplaced firstElement laterProjections newPart ::: laterElements)
    (TupleElementProjection (S laterElementIndex), MachineTuple (firstElement ::: laterElements)) =>
      MachineTuple (firstElement ::: listWithElementUpdated laterElementIndex (\element => valueWithProjectedPartReplaced element laterProjections newPart) laterElements)
    (ArrayElementProjection elementIndex, MachineArray elementValues) =>
      MachineArray (arrayValueWithElementUpdated elementIndex (\element => valueWithProjectedPartReplaced element laterProjections newPart) elementValues)
    _ => unreachable __FILE__ {function = "valueWithProjectedPartReplaced"} {reason = "a tuple index projects a tuple and an array index an array"}

||| The place of a local: its storage location, with no projection.
export
localPlace : (nameSpan : SourceSpan) -> ResolvedNameNode -> MachineMemory -> MachineResolvedPlace
localPlace nameSpan localName memory =
  case lookup localName.nameNodeSymbolId memory.currentScope.localStorageLocations of
    Just storageLocation => MkMachineResolvedPlace (LocalStorage storageLocation localName.nameNodeText nameSpan) [] Nothing
    Nothing => unreachable __FILE__ {function = "localPlace"} {reason = "every local or parameter has a location in the running frame"}

||| The value at a place; at a slice place, an array of the slice's elements alone,
||| which only publishing a slice reference reads. A local that holds no value yet
||| is UninitializedPlace at the name that reaches it, and storage released before
||| it is read through a reference is EscapingReference at the borrow of it.
export
readPlace : MachineResolvedPlace -> MachineMemory -> Either TypeError MachineValue
readPlace (MkMachineResolvedPlace placeRoot placeProjections placeSliceExtent) memory = do
  rootValue <-
    case placeRoot of
      LocalStorage storageLocation localName nameSpan =>
        maybe (Left (UninitializedPlace localName nameSpan)) Right (lookup storageLocation memory.valuesByStorageLocation)
      BorrowedStorage storageLocation borrowSpan =>
        maybe (Left (EscapingReference borrowSpan)) Right (lookup storageLocation memory.valuesByStorageLocation)
      ValueOutsideStorage value => Right value
  let valueAtPlace = projectedValue rootValue placeProjections
  case (placeSliceExtent, valueAtPlace) of
    (Nothing, _) => Right valueAtPlace
    (Just (MkMachineSliceExtent sliceStart sliceLength), MachineArray elementValues) =>
      case arrayValueSlice sliceStart sliceLength elementValues of
        Just sliceValues => Right (MachineArray sliceValues)
        Nothing => unreachable __FILE__ {function = "readPlace"} {reason = "a range is checked against the length of the array or slice it selects from"}
    (Just _, _) => unreachable __FILE__ {function = "readPlace"} {reason = "a slice covers elements of an array"}

||| The number of elements of the array or the slice at a place. An array is read
||| for it, so a local that holds no value yet, or released storage, is an error
||| here as in any other use.
export
lengthOfPlace : MachineResolvedPlace -> MachineMemory -> Either TypeError Nat
lengthOfPlace measuredPlace memory =
  case measuredPlace.placeSliceExtent of
    Just sliceExtent => Right sliceExtent.sliceLength
    Nothing => do
      arrayAtPlace <- readPlace measuredPlace memory
      case arrayAtPlace of
        MachineArray elementValues => Right (arrayValueLength elementValues)
        _ => unreachable __FILE__ {function = "lengthOfPlace"} {reason = "pass B indexes only arrays and slices, and takes the length of nothing else"}

||| The place of an array's or a slice's element, at an index already checked
||| against its length. An element of a slice is the element of the array that
||| the slice starts in, counted from the slice's start.
export
elementPlaceOfIndexedPlace : (elementIndex : Nat) -> MachineResolvedPlace -> MachineResolvedPlace
elementPlaceOfIndexedPlace elementIndex indexedPlace =
  case indexedPlace.placeSliceExtent of
    Just sliceExtent =>
      { placeProjections $= (++ [ArrayElementProjection (sliceExtent.sliceStart + elementIndex)]), placeSliceExtent := Nothing } indexedPlace
    Nothing => { placeProjections $= (++ [ArrayElementProjection elementIndex]) } indexedPlace

||| The place reached by taking a place's steps in order, so that each
||| dereference reads the reference it reaches now. Reading a reference held by
||| a local that holds no value, or in released storage, fails as reading any
||| place does.
export
resolvePlace : MachinePlace -> MachineMemory -> Either TypeError MachineResolvedPlace
resolvePlace place memory =
  foldlM takeStep place.startingPlace place.placeSteps
  where
    takeStep : (reachedPlace : MachineResolvedPlace) -> MachinePlaceStep -> Either TypeError MachineResolvedPlace
    takeStep reachedPlace placeStep =
      case placeStep of
        DereferenceStep => do
          referenceValue <- readPlace reachedPlace memory
          case referenceValue of
            MachineReference _ referencedPlace => Right referencedPlace
            _ => unreachable __FILE__ {function = "resolvePlace"} {reason = "a value of a reference type is a MachineReference"}
        ProjectionStep (ArrayElementProjection elementIndex) => Right (elementPlaceOfIndexedPlace elementIndex reachedPlace)
        ProjectionStep tupleElementProjection => Right ({ placeProjections $= (++ [tupleElementProjection]) } reachedPlace)

||| Writes a value to a place. A whole local takes the value even when it holds
||| none yet, while a part of a local that holds no value is UninitializedPlace
||| at the name that reaches it. Storage released before it is written through a
||| reference is EscapingReference at the borrow of it. A write to a temporary is
||| lost with it.
export
writePlace : MachineResolvedPlace -> MachineValue -> MachineMemory -> Either TypeError MachineMemory
writePlace (MkMachineResolvedPlace placeRoot placeProjections placeSliceExtent) newValue memory =
  case (placeSliceExtent, placeRoot) of
    (Just _, _) => unreachable __FILE__ {function = "writePlace"} {reason = "pass B rejects an assignment to an unsized slice as UnsizedValue"}
    (Nothing, ValueOutsideStorage _) => Right memory
    (Nothing, LocalStorage storageLocation localName nameSpan) =>
      case (placeProjections, lookup storageLocation memory.valuesByStorageLocation) of
        ([], _) => Right ({ valuesByStorageLocation $= insert storageLocation newValue } memory)
        (_, Just storedValue) => Right ({ valuesByStorageLocation $= insert storageLocation (valueWithProjectedPartReplaced storedValue placeProjections newValue) } memory)
        (_, Nothing) => Left (UninitializedPlace localName nameSpan)
    (Nothing, BorrowedStorage storageLocation borrowSpan) =>
      case lookup storageLocation memory.valuesByStorageLocation of
        Just storedValue => Right ({ valuesByStorageLocation $= insert storageLocation (valueWithProjectedPartReplaced storedValue placeProjections newValue) } memory)
        Nothing => Left (EscapingReference borrowSpan)

||| A reference to a place, and the memory after the borrow. A place in a local's
||| storage, or reached through a reference, keeps its storage, so writes through
||| the new reference reach it. A reference made through another reference keeps
||| the span of the storage's first borrow, for EscapingReference, while a mutable
||| one also holds the span of its own borrow. A temporary behind a shared
||| reference, as in `&5`, is never written and needs no storage. Behind a mutable
||| one, as in `&mut [5]`, it gets a storage location of its own that no scope
||| releases: whether a reference to it may outlive the expression is pass C's
||| check, as for every borrow. Borrowing a local that holds no value is
||| UninitializedPlace at its name, as rustc rejects it, so a reference always
||| reaches storage that held a value, and storage it reaches that holds none was
||| released. A borrow through a reference to released storage reads and writes
||| none of it, so, like a copy, a move or an implicit reborrow of such a
||| reference, it is left to pass C, as rustc rejects them all; only reading or
||| writing released storage is EscapingReference.
export
borrowPlace : BorrowKind -> (borrowSpan : SourceSpan) -> MachineResolvedPlace -> MachineMemory -> Either TypeError (MachineValue, MachineMemory)
borrowPlace borrowKind borrowSpan borrowedPlace memory =
  case (borrowedPlace.placeRoot, borrowKind) of
    (LocalStorage storageLocation localName nameSpan, _) =>
      if isJust (lookup storageLocation memory.valuesByStorageLocation)
        then Right (referenceTo ({ placeRoot := BorrowedStorage storageLocation borrowSpan } borrowedPlace), memory)
        else Left (UninitializedPlace localName nameSpan)
    (ValueOutsideStorage temporaryValue, MutableBorrow) =>
      let temporaryLocation = memory.nextFreeStorageLocation
          memoryWithTemporary : MachineMemory
          memoryWithTemporary =
            { valuesByStorageLocation $= insert temporaryLocation temporaryValue
            , nextFreeStorageLocation := S temporaryLocation
            } memory
      in Right (referenceTo ({ placeRoot := BorrowedStorage temporaryLocation borrowSpan } borrowedPlace), memoryWithTemporary)
    _ => Right (referenceTo borrowedPlace, memory)
  where
    referenceTo : MachineResolvedPlace -> MachineValue
    referenceTo =
      case borrowKind of
        SharedBorrow => MachineReference SharedReference
        MutableBorrow => MachineReference (MutableReference borrowSpan)

||| The slice place a range selects from an array or a slice place. A slice of
||| a slice starts where the outer slice does, plus the range's start.
export
slicePlaceOfIndexedPlace : MachineSliceExtent -> MachineResolvedPlace -> MachineResolvedPlace
slicePlaceOfIndexedPlace selectedExtent indexedPlace =
  case indexedPlace.placeSliceExtent of
    Just outerExtent =>
      { placeSliceExtent := Just (MkMachineSliceExtent (outerExtent.sliceStart + selectedExtent.sliceStart) selectedExtent.sliceLength) } indexedPlace
    Nothing => { placeSliceExtent := Just selectedExtent } indexedPlace

||| An operand as an operator uses it. Pass B lets an operator read through one
||| reference to a primitive, as Rust's operators on references do: `r + 1` with
||| `r: &i32` adds two `i32`s, and `a == b` with `a, b: &i32` compares two `i32`s.
||| The referent is read when the operator applies, after both operands are
||| evaluated. Any other operand is used as it is.
export
operandReadThroughReference : MachineValue -> MachineMemory -> Either TypeError MachineValue
operandReadThroughReference operandValue memory =
  case operandValue of
    MachineReference _ referencedPlace => readPlace referencedPlace memory
    _ => Right operandValue

--------------------------------------------------------------------------------
-- Locals and scopes
--------------------------------------------------------------------------------

||| A parameter or a let binding gets a fresh location, even when the same
||| declaration already has a location in a caller's frame.
export
bindLocal : SymbolId -> Maybe MachineValue -> MachineMemory -> MachineMemory
bindLocal symbolId initialValue memory =
  let location = memory.nextFreeStorageLocation
      storage : SortedMap Nat MachineValue
      storage = case initialValue of
                  Just value => insert location value memory.valuesByStorageLocation
                  Nothing => memory.valuesByStorageLocation
  in { currentScope.localStorageLocations $= insert symbolId location
     , currentScope.ownedStorageLocations $= (location ::)
     , valuesByStorageLocation := storage
     , nextFreeStorageLocation := S location
     } memory

||| The place that a tuple or an array pattern matches when its value is a
||| reference: the one behind every reference around it, with the kind of
||| reference its names bind, shared once any reference on the way is shared, as
||| pass B typed them. Reading a reference in released storage is
||| EscapingReference at the borrow of it.
placeBehindMatchedReferences : MachineReferenceKind -> (referencedPlace : MachineResolvedPlace) -> MachineMemory -> Either TypeError (MachineReferenceKind, MachineResolvedPlace)
placeBehindMatchedReferences referenceKind referencedPlace memory = do
  referencedValue <- readPlace referencedPlace memory
  -- The recursion ends, though Idris cannot see it: each step removes one of the
  -- references around the matched value's type, and a type holds finitely many.
  case (referencedValue, referenceKind) of
    (MachineReference _ innerPlace, SharedReference) => assert_total (placeBehindMatchedReferences SharedReference innerPlace memory)
    (MachineReference innerReferenceKind innerPlace, MutableReference _) => assert_total (placeBehindMatchedReferences innerReferenceKind innerPlace memory)
    _ => Right (referenceKind, referencedPlace)

||| Binds the names of a let's pattern to the parts of the value it matches: a
||| name, `mut` or not, gets a new storage location holding its part, and `_`,
||| `()` and a unit constant bind nothing and take no storage. A tuple or an
||| array pattern binds each element pattern, left to right, to its element, or,
||| when its value is a reference, to a reference to the element's place, so that
||| a write through a name reaches the matched value. Without a value, each
||| name's new location holds no value until an assignment writes one.
export
bindPatternNames : ResolvedPattern -> (matchedValue : Maybe MachineValue) -> MachineMemory -> Either TypeError MachineMemory
bindPatternNames (MkAstNode _ _ patternNode) matchedValue memory =
  case patternNode of
    PatternName _ (MkAstNode _ _ binderName) =>
      Right (bindLocal binderName.nameNodeSymbolId matchedValue memory)
    PatternWildcard => Right memory
    -- Pass B accepts a constant pattern in a let only for a constant of type
    -- (), which matches the one value of that type, so the constant is not read.
    PatternPath _ => Right memory
    PatternLiteral (MkAstNode _ _ LiteralUnit) => Right memory
    PatternLiteral _ => unreachable __FILE__ {function = "bindPatternNames"} {reason = "pass B rejects a literal let pattern other than () as RefutableBindingPattern"}
    PatternParenthesized _ => unreachable __FILE__ {function = "bindPatternNames"} {reason = "parenthesized patterns should have been removed during the desugaring phase"}
    PatternTuple elementPatterns =>
      case matchedValue of
        Just (MachineTuple elementValues) => bindElementPatterns (forget elementPatterns) (map Just (forget elementValues)) memory
        Just (MachineReference referenceKind referencedPlace) => do
          (elementReferenceKind, tuplePlace) <- placeBehindMatchedReferences referenceKind referencedPlace memory
          let referenceToElement : Nat -> MachineValue
              referenceToElement elementIndex = MachineReference elementReferenceKind ({ placeProjections $= (++ [TupleElementProjection elementIndex]) } tuplePlace)
          bindElementPatterns (forget elementPatterns) (map (Just . referenceToElement) (indicesOfElements (length elementPatterns))) memory
        Just _ => unreachable __FILE__ {function = "bindPatternNames"} {reason = "pass B matches a tuple pattern only with a tuple or a reference to one"}
        Nothing => bindElementPatterns (forget elementPatterns) (replicate (length elementPatterns) Nothing) memory
    PatternArray elementPatterns =>
      case matchedValue of
        Just (MachineArray elementValues) => bindElementPatterns elementPatterns (map Just (arrayValueElementsInOrder elementValues)) memory
        Just (MachineReference referenceKind referencedPlace) => do
          (elementReferenceKind, arrayPlace) <- placeBehindMatchedReferences referenceKind referencedPlace memory
          let referenceToElement : Nat -> MachineValue
              referenceToElement elementIndex = MachineReference elementReferenceKind (elementPlaceOfIndexedPlace elementIndex arrayPlace)
          bindElementPatterns elementPatterns (map (Just . referenceToElement) (indicesOfElements (length elementPatterns))) memory
        Just _ => unreachable __FILE__ {function = "bindPatternNames"} {reason = "pass B matches an array pattern only with an array or a reference to one"}
        Nothing => bindElementPatterns elementPatterns (replicate (length elementPatterns) Nothing) memory
    PatternStruct _ _ => notImplemented __FILE__ {function = "bindPatternNames"} {feature = "struct patterns"}
    PatternEnumTuple _ _ => notImplemented __FILE__ {function = "bindPatternNames"} {feature = "enum tuple patterns"}
  where
    -- Pass B checked that a tuple or an array pattern has one element pattern
    -- per element.
    bindElementPatterns : List ResolvedPattern -> List (Maybe MachineValue) -> MachineMemory -> Either TypeError MachineMemory
    bindElementPatterns (elementPattern :: laterElementPatterns) (elementValue :: laterElementValues) memoryBeforeElement = do
      memoryAfterElement <- bindPatternNames (assert_smaller patternNode elementPattern) elementValue memoryBeforeElement
      bindElementPatterns laterElementPatterns laterElementValues memoryAfterElement
    bindElementPatterns _ _ memoryAfterElements = Right memoryAfterElements

    -- 0, 1, ... up to the last of the given number of elements.
    indicesOfElements : (elementCount : Nat) -> List Nat
    indicesOfElements elementCount = iterateN elementCount S Z

||| A block or function releases only its own bindings. Nested scopes have
||| already released theirs, so returning through many recursive calls never
||| scans the same locations again. Location numbers are never reused.
export
releaseScopeStorage : (outerScope : MachineScope) -> MachineMemory -> MachineMemory
releaseScopeStorage outerScope memory =
  { valuesByStorageLocation := foldl (flip delete) memory.valuesByStorageLocation memory.currentScope.ownedStorageLocations
  , currentScope := outerScope
  } memory
