module TypeChecker.TcTypeTest

import Data.List1
import Data.Maybe
import TestFramework

import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator
import TypeChecker.Helper

%default total

-- TcType has no Eq implementation, so tests compare types through `show`. A test of a
-- question over a list of types compares the types that answer it wrongly with [], so a
-- failure names them.

||| Every way in which a value can hold a value of the given type itself.
typesThatHoldByValue : TcType -> List TcType
typesThatHoldByValue heldType =
  [ tuple [heldType]
  , tuple [bool, i32, heldType]
  , array heldType 2
  , slice heldType
  , range (BoundedRange RangeExclusive) heldType
  , TcQuantumQualifiedType (KnownQuantumUsage QuantumUsageLinear) heldType
  , TcQuantumQualifiedType (UnknownQuantumUsage 0) heldType
  , tuple [bool, array (tuple [slice heldType, i32]) 2] ]

||| Types whose values only refer to a value of the given type.
typesThatHoldBehindReference : TcType -> List TcType
typesThatHoldBehindReference referencedType =
  [ref referencedType, refMut referencedType, ref (refMut referencedType), tuple [bool, array (ref referencedType) 2]]

||| Types whose values can only be called with, or give, a value of the given type.
typesOfFunctionsOver : TcType -> List TcType
typesOfFunctionsOver parameterOrResultType =
  [ fnType EffectClassical [parameterOrResultType] unit
  , fnType EffectClassical [] parameterOrResultType
  , tuple [bool, fnType EffectClassical [parameterOrResultType] parameterOrResultType] ]

||| Types that hold neither a qubit, nor a reference, nor a function, nor a slice.
plainTypes : List TcType
plainTypes = [i32, bool, param, unit, never, TcStringLiteralType, unknown, tuple [i32, f64], array u8 2, range FullRange usize]

openIntegerLiteral : TcType
openIntegerLiteral = TcVariable IntegerLiteralDomain 0

openFloatLiteral : TcType
openFloatLiteral = TcVariable FloatLiteralDomain 0

typesWithWrongAnswer : (question : TcType -> Bool) -> (expectedAnswer : Bool) -> List TcType -> List String
typesWithWrongAnswer question expectedAnswer types = map show (filter (\type => question type /= expectedAnswer) types)

export
runTcTypeTests : IO Bool
runTcTypeTests = runTests $ Test.do

  test "a value holds each component of its tuple type and the element type of its array, slice or range type" $
    map (map show . partsHeldByValue) [tuple [i32, ref bool, i32], array u8 3, slice u8, range FullRange usize, affineQbit]
      `shouldBe` [map show (the (List TcType) [i32, ref bool, i32]), [show (the TcType u8)], [show (the TcType u8)], [show (the TcType usize)], [show (the TcType bareQbit)]]

  -- Owned qubits

  test "a type holds an owned qubit that a value of it holds itself" $
    typesWithWrongAnswer resolvedTypeHoldsOwnedQbit True (bareQbit :: linearQbit :: affineQbit :: typesThatHoldByValue bareQbit)
      `shouldBe` []

  test "a type holds no owned qubit behind a reference, in a function's signature or in a plain type" $
    typesWithWrongAnswer resolvedTypeHoldsOwnedQbit False (typesThatHoldBehindReference bareQbit ++ typesOfFunctionsOver linearQbit ++ plainTypes)
      `shouldBe` []

  test "a type holds a qubit behind references too, but not in a function's signature" $
    ( typesWithWrongAnswer resolvedTypeHoldsQbitEvenBehindReferences True
        (bareQbit :: typesThatHoldByValue bareQbit ++ typesThatHoldBehindReference bareQbit ++ typesThatHoldBehindReference (tuple [i32, linearQbit]))
    , typesWithWrongAnswer resolvedTypeHoldsQbitEvenBehindReferences False (typesOfFunctionsOver linearQbit ++ typesThatHoldBehindReference i32 ++ plainTypes) )
      `shouldBe` ([], [])

  -- References

  test "a type holds a reference that it is or that a value of it holds" $
    typesWithWrongAnswer resolvedTypeHoldsReference True (ref i32 :: refMut i32 :: typesThatHoldByValue (ref i32) ++ typesThatHoldByValue (refMut i32))
      `shouldBe` []

  test "a type holds no reference in a function's signature or in a plain type" $
    typesWithWrongAnswer resolvedTypeHoldsReference False (typesOfFunctionsOver (ref i32) ++ plainTypes) `shouldBe` []

  test "a `&mut` and a shared reference that reaches a qubit are exclusive, wherever a value holds them" $
    typesWithWrongAnswer resolvedTypeHoldsExclusiveReference True
      (refMut i32 :: qbitRef :: ref qbitRef :: ref (slice qbitRef) :: ref (tuple [i32, linearQbit]) :: typesThatHoldByValue (refMut i32) ++ typesThatHoldByValue qbitRef)
      `shouldBe` []

  test "a shared reference that reaches no qubit is not exclusive, even around a `&mut`" $
    typesWithWrongAnswer resolvedTypeHoldsExclusiveReference False
      (ref i32 :: ref (refMut i32) :: ref (tuple [bool, refMut i32]) :: bareQbit :: typesThatHoldByValue (ref i32) ++ typesOfFunctionsOver (refMut i32) ++ plainTypes)
      `shouldBe` []

  -- Function values

  test "a type holds a function value that it is or that a value of it holds" $
    typesWithWrongAnswer resolvedTypeHoldsFunctionValue True (fnType EffectClassical [] unit :: typesThatHoldByValue (fnType EffectClassical [i32] bool))
      `shouldBe` []

  test "a type holds no function value behind a reference or in a plain type" $
    typesWithWrongAnswer resolvedTypeHoldsFunctionValue False (typesThatHoldBehindReference (fnType EffectClassical [i32] bool) ++ plainTypes)
      `shouldBe` []

  test "a gate counts as a function value and contains no other value" $
    ( map show (partsHeldByValue (gateType 1 2 EffectUnitary))
    , typesWithWrongAnswer resolvedTypeHoldsFunctionValue True (gateType 1 2 EffectUnitary :: typesThatHoldByValue (gateType 1 2 EffectUnitary))
    , map (\question => question (gateType 1 2 EffectUnitary))
        [ resolvedTypeHoldsOwnedQbit, resolvedTypeHoldsQbitEvenBehindReferences, resolvedTypeHoldsReference
        , resolvedTypeHoldsExclusiveReference, isJust . firstSliceTypeHeldByValue ] )
      `shouldBe` ([], [], [False, False, False, False, False])

  -- Slices

  test "the first slice held by value is the outermost one of the first part that has one" $
    map (map show . firstSliceTypeHeldByValue)
      [ slice i32, slice (slice i32), tuple [bool, ref (slice u8), array (slice i32) 2, slice bool]
      , range FullRange (slice i32), TcQuantumQualifiedType (KnownQuantumUsage QuantumUsageAffine) (slice bareQbit) ]
      `shouldBe` map (Just . show) (the (List TcType) [slice i32, slice (slice i32), slice i32, slice i32, slice bareQbit])

  test "a slice behind a reference or in a function's signature is not held by value" $
    typesWithWrongAnswer (isJust . firstSliceTypeHeldByValue) False (typesThatHoldBehindReference (slice i32) ++ typesOfFunctionsOver (ref (slice i32)) ++ plainTypes)
      `shouldBe` []

  -- Open general variables

  test "a type holds an open general variable anywhere in it, also behind a reference and in a function's signature" $
    typesWithWrongAnswer resolvedTypeHoldsOpenGeneralVariable True
      (unknown :: typesThatHoldByValue unknown ++ typesThatHoldBehindReference unknown ++ typesOfFunctionsOver unknown)
      `shouldBe` []

  test "the open type of an unsuffixed literal is no open general variable" $
    typesWithWrongAnswer resolvedTypeHoldsOpenGeneralVariable False
      (openIntegerLiteral :: openFloatLiteral :: typesThatHoldByValue openIntegerLiteral ++ typesThatHoldBehindReference i32 ++ typesOfFunctionsOver i32)
      `shouldBe` []

  test "a gate type has no unknown types in it" $
    resolvedTypeHoldsOpenGeneralVariable (gateType 1 2 EffectUnitary) `shouldBe` False

  -- How an error shows a type

  test "a type is shown as it is written, with `_`, `{integer}` and `{float}` for its open parts" $
    map show
      [ tuple [i32], tuple [i32, bool], array u8 3, slice u8, unknown, tuple [openIntegerLiteral, openFloatLiteral], never, unit
      , fnTypeSupporting EffectUnitary [SupportAdjoint, SupportCtrl] [i32, bool] unit ]
      `shouldBe`
      [ "(i32,)", "(i32, bool)", "[u8; 3]", "[u8]", "_", "({integer}, {float})", "!", "()"
      , "unitary fn(i32, bool) -> () supports adjoint, ctrl" ]

  test "a gate type is shown with the angles and qubits that a call takes, before and after writeback" $
    ( map show (the (List TcType) [gateType 0 1 EffectUnitary, gateType 1 2 EffectUnitary, gateType 0 2 EffectUncompsafe, gateType 1 0 EffectUnitary])
    , map show (the (List LeafType) [gateType 0 1 EffectUnitary, gateType 1 2 EffectUnitary, gateType 0 2 EffectUncompsafe, gateType 1 0 EffectUnitary]) )
      `shouldBe`
      ( ["unitary gate(qbit)", "unitary gate(angle, qbit, qbit)", "uncompsafe gate(qbit, qbit)", "unitary gate(angle)"]
      , ["unitary gate(qbit)", "unitary gate(angle, qbit, qbit)", "uncompsafe gate(qbit, qbit)", "unitary gate(angle)"] )

  -- The function types of a gate

  test "a gate that owns its qubits gives them back, and one that borrows them gives unit" $
    map show
      [ gateFunctionType EffectUnitary [param] [], gateFunctionType EffectUnitary [] [linearQbit], gateFunctionType EffectUnitary [angle32] [affineQbit, linearQbit]
      , gateFunctionType EffectUncompsafe [] [qbitRef, qbitRef] ]
      `shouldBe`
      [ "unitary fn(param) -> () supports adjoint, ctrl", "unitary fn(qbit) -> qbit supports adjoint, ctrl"
      , "unitary fn(angle32, affine qbit, qbit) -> (affine qbit, qbit) supports adjoint, ctrl", "uncompsafe fn(&qbit, &qbit) -> () supports adjoint, ctrl" ]

  test "a gate takes each qubit with the quantum usage that the function type states" $
    map (\qbitTypes => show (gateTypeInFormOfFunctionType (fnType EffectGeneral qbitTypes unit) (TcGateType 0 2 EffectUnitary)))
      [ [affineQbit, linearQbit], [qbitRef, linearQbit] ]
      `shouldBe` ["unitary fn(affine qbit, qbit) -> (affine qbit, qbit) supports adjoint, ctrl", "unitary gate(qbit, qbit)"]

  test "a reference to a shared reference is shown with a space, since `&&` is an operator" $
    map show (the (List TcType) [ref i32, ref (ref i32), ref (refMut i32), refMut i32, refMut (ref i32)])
      `shouldBe` ["&i32", "& &i32", "& &mut i32", "&mut i32", "&mut &i32"]

  test "a linear qubit is shown as `qbit`, and an affine one as `affine qbit` when it is owned or in a function's signature, but not behind a reference" $
    map show
      [ linearQbit, affineQbit, tuple [linearQbit, i32], TcQuantumQualifiedType (UnknownQuantumUsage 0) bareQbit
      , ref affineQbit, refMut (tuple [affineQbit, i32]), ref (array linearQbit 2)
      , ref (fnType EffectUnitary [linearQbit] affineQbit) ]
      `shouldBe`
      [ "qbit", "affine qbit", "(qbit, i32)", "qbit"
      , "&qbit", "&mut (qbit, i32)", "&[qbit; 2]"
      , "&unitary fn(qbit) -> affine qbit" ]
