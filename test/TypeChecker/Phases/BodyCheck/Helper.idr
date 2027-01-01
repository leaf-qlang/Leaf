module TypeChecker.Phases.BodyCheck.Helper

import Data.SortedMap
import Data.String

import Compiler.Frontend.ASTData
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.TypeError
import TypeChecker.Helper

%default total

--------------------------------------------------------------------------------
-- Pass B: bodies and inference
--------------------------------------------------------------------------------
-- Pass B gives every expression, pattern and local a type. Every
-- test runs only phases A and B, without translation, effect or ownership
-- checking; a rejected program reports its first signature or body error,
-- compared through `show`. A type error points at the expression with the
-- wrong type; an operator, cast or call error at the start of that
-- expression; a pattern error at the pattern; a qualifier error at the
-- qualifier. An unsuffixed literal whose type is still open when an error is
-- reported is shown with its default type (i32 or f64).
--------------------------------------------------------------------------------

||| The call resolutions recorded for a program, in node order and described in words, so
||| that a test can compare them: the called function's name, or the form of a builtin's call,
||| and how each argument is passed.
export
describeCallResolutions : TypeTables -> List String
describeCallResolutions typeTables = map describeCallResolution (values typeTables.calls)
  where
    describeArgumentPassing : ArgumentPassing -> String
    describeArgumentPassing ByValue = "by value"
    describeArgumentPassing Threaded = "threaded"

    describeCallee : Callee -> String
    describeCallee (FunctionCall symbolId) =
      "function " ++ maybe "with an unknown symbol" (.declaredName) (lookup symbolId typeTables.symbols)
    describeCallee (MethodCall _) = "method"
    describeCallee ValueCall = "function value"
    describeCallee (BuiltinCall _ SingleQbit) = "builtin on one qubit"
    describeCallee (BuiltinCall _ (SelectedQbits qbitCount)) = "builtin on " ++ show qbitCount ++ " selected qubits"
    describeCallee (BuiltinCall _ (QbitArray arrayLength)) = "builtin on an array of " ++ show arrayLength ++ " qubits"
    describeCallee (BuiltinCall _ QbitSlice) = "builtin on a slice of qubits"
    describeCallee (BuiltinCall _ NoOverload) = "builtin without overloads"

    describeCallResolution : CallResolution -> String
    describeCallResolution (MkCallResolution callee argumentPassing) =
      describeCallee callee ++ ", arguments " ++ show (map describeArgumentPassing argumentPassing)

||| The type of an expression, followed by the names of its coercions when it is coerced:
||| `"&[i32; 2] (ArrayToSlice 2)"`.
describeTypeAndCoercions : TypeTables -> (NodeId, LeafType) -> String
describeTypeAndCoercions typeTables (nodeId, expressionType) =
  case lookup nodeId typeTables.coercions of
    Nothing => show expressionType
    Just coercions => show expressionType ++ " (" ++ joinBy ", " (map describeCoercion coercions) ++ ")"
  where
    describeCoercion : Coercion -> String
    describeCoercion (ArrayToSlice arrayLength) = "ArrayToSlice " ++ show arrayLength
    describeCoercion MutableToSharedReference = "MutableToSharedReference"
    describeCoercion ReferenceToInnerReference = "ReferenceToInnerReference"
    describeCoercion BitToBool = "BitToBool"
    describeCoercion Reborrow = "Reborrow"

||| The type recorded for each expression of a body, in node order, so that a test can compare
||| every type and coercion at once. An expression comes before its parts, but after its first
||| part when it starts with that part, as an operation, a cast, a range and a place in a
||| tuple or an array do. An array length is an expression too, also in an annotation. Each
||| expression is described by describeTypeAndCoercions. The program is one function whose body
||| has no final expression, so desugaring appends a `return ();` to it. The nodes of that
||| `return` come before those of the body, and are left out.
describeTypesAndCoercionsInBody : TypeTables -> List String
describeTypesAndCoercionsInBody typeTables =
  map (describeTypeAndCoercions typeTables) (drop 1 (dropWhile (\(_, expressionType) => expressionType /= unit) (Data.SortedMap.toList typeTables.expressionTypes)))

export
typesAndCoercionsInBody : String -> Either String (List String)
typesAndCoercionsInBody program = bimap show describeTypesAndCoercionsInBody (signaturesAndBodiesTables program)

||| The expressions that are coerced, in the order of the program, each described by
||| describeTypeAndCoercions.
export
describeCoercedExpressions : String -> Either String (List String)
describeCoercedExpressions program = bimap show describeExpressionsWithCoercions (signaturesAndBodiesTables program)
  where
    describeExpressionsWithCoercions : TypeTables -> List String
    describeExpressionsWithCoercions typeTables =
      map (describeTypeAndCoercions typeTables) (filter (\(nodeId, _) => nodeId `elem` keys typeTables.coercions) (Data.SortedMap.toList typeTables.expressionTypes))

export
recordedCoercionsAreOneBitToBool : TypeTables -> Bool
recordedCoercionsAreOneBitToBool typeTables =
  case values typeTables.coercions of
    [[BitToBool]] => True
    _ => False

||| The number of `Reborrow` coercions recorded, those of places without a name included.
export
numberOfReborrows : TypeTables -> Nat
numberOfReborrows typeTables = length (filter isReborrow (concat (values typeTables.coercions)))
  where
    isReborrow : Coercion -> Bool
    isReborrow Reborrow = True
    isReborrow _ = False

||| The types recorded for the expressions that are a function, a gate or a reference to one,
||| in node order. The type of a call's callee is among them.
export
callableTypesOfExpressions : TypeTables -> List LeafType
callableTypesOfExpressions typeTables = filter isCallable (values typeTables.expressionTypes)
  where
    isCallable : LeafType -> Bool
    isCallable expressionType =
      case expressionType of
        LeafFunctionType _ _ _ _ => True
        LeafGateType _ _ _ => True
        LeafReferenceType _ referencedType => isCallable referencedType
        _ => False
