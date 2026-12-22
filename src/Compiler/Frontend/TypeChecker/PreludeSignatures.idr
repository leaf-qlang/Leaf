module Compiler.Frontend.TypeChecker.PreludeSignatures

import Compiler.Helper
import Data.List
import Data.List1
import Derive.Prelude

import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Token

%default total
%language ElabReflection

-------------------------------------------------------------------------------------
-- Numeric overload classes
-------------------------------------------------------------------------------------
public export
data NumericClass
  = NumericI8   | NumericI16  | NumericI32  | NumericI64  | NumericI128
  | NumericU8   | NumericU16  | NumericU32  | NumericU64  | NumericU128 | NumericUsize
  | NumericF32  | NumericF64

%runElab derive "NumericClass" [Eq]

export
numericClassPrimitive : NumericClass -> TypPrimName
numericClassPrimitive numericClass =
  case numericClass of
    NumericI8    => TypPrimI8
    NumericI16   => TypPrimI16
    NumericI32   => TypPrimI32
    NumericI64   => TypPrimI64
    NumericI128  => TypPrimI128
    NumericU8    => TypPrimU8
    NumericU16   => TypPrimU16
    NumericU32   => TypPrimU32
    NumericU64   => TypPrimU64
    NumericU128  => TypPrimU128
    NumericUsize => TypPrimUsize
    NumericF32   => TypPrimF32
    NumericF64   => TypPrimF64

export
signedNumericClasses : List NumericClass
signedNumericClasses =
  [ NumericI8, NumericI16, NumericI32, NumericI64, NumericI128
  , NumericF32, NumericF64
  ]

export
floatNumericClasses : List NumericClass
floatNumericClasses = [NumericF32, NumericF64]

export
integerNumericClasses : List NumericClass
integerNumericClasses =
  [ NumericI8, NumericI16, NumericI32, NumericI64, NumericI128
  , NumericU8, NumericU16, NumericU32, NumericU64, NumericU128, NumericUsize
  ]

export
everyNumericClass : List NumericClass
everyNumericClass =
  [ NumericI8, NumericI16, NumericI32, NumericI64, NumericI128
  , NumericU8, NumericU16, NumericU32, NumericU64, NumericU128, NumericUsize
  , NumericF32, NumericF64
  ]

--------------------------------------------------------------------------------
-- The prelude signature table
--------------------------------------------------------------------------------

public export
data PreludeSignature
  = GateSignature Nat Nat                        -- angle arguments, then qbit arguments
  | MathSignature (List NumericClass) LeafType   -- abs: signed integers/floats; min/max: all numeric; the rest: f32 and f64
  | TurnsSignature (List NumericClass)           -- turns(1, 7): integers n and d; angle32 or angle64 from context, angle32 by default
  | ParamSignature                               -- Param("theta") : param, a direct call with one string literal

export
preludeSignature : String -> Maybe PreludeSignature
preludeSignature preludeName =
  case preludeName of
    -- 0 angle arguments, 1 qbit argument
    "I"    => Just (GateSignature 0 1)
    "X"    => Just (GateSignature 0 1)
    "Y"    => Just (GateSignature 0 1)
    "Z"    => Just (GateSignature 0 1)
    "H"    => Just (GateSignature 0 1)
    "S"    => Just (GateSignature 0 1)
    "SDG"  => Just (GateSignature 0 1)
    "T"    => Just (GateSignature 0 1)
    "TDG"  => Just (GateSignature 0 1)
    "SX"   => Just (GateSignature 0 1)
    "SXDG" => Just (GateSignature 0 1)
    -- 1 angle argument, 1 qbit argument
    "RX"   => Just (GateSignature 1 1)
    "RY"   => Just (GateSignature 1 1)
    "RZ"   => Just (GateSignature 1 1)
    "U1"   => Just (GateSignature 1 1)
    "P"    => Just (GateSignature 1 1)
    -- 2 and 3 angle arguments, 1 qbit argument
    "U2"   => Just (GateSignature 2 1)
    "U3"   => Just (GateSignature 3 1)
    "U"    => Just (GateSignature 3 1)
    -- 0 angle arguments, 2 qbit arguments
    "CNOT"  => Just (GateSignature 0 2)
    "CX"    => Just (GateSignature 0 2)
    "CY"    => Just (GateSignature 0 2)
    "CZ"    => Just (GateSignature 0 2)
    "CH"    => Just (GateSignature 0 2)
    "CS"    => Just (GateSignature 0 2)
    "CSDG"  => Just (GateSignature 0 2)
    "CT"    => Just (GateSignature 0 2)
    "CTDG"  => Just (GateSignature 0 2)
    "CSX"   => Just (GateSignature 0 2)
    "CSXDG" => Just (GateSignature 0 2)
    "SWAP"  => Just (GateSignature 0 2)
    -- 1 angle argument, 2 qbit arguments
    "CRX" => Just (GateSignature 1 2)
    "CRY" => Just (GateSignature 1 2)
    "CRZ" => Just (GateSignature 1 2)
    "CU1" => Just (GateSignature 1 2)
    "CP"  => Just (GateSignature 1 2)
    "RXX" => Just (GateSignature 1 2)
    "RYY" => Just (GateSignature 1 2)
    "RZZ" => Just (GateSignature 1 2)
    "RZX" => Just (GateSignature 1 2)
    -- 2 and 3 angle arguments, 2 qbit arguments
    "CU2" => Just (GateSignature 2 2)
    "CU3" => Just (GateSignature 3 2)
    -- 4 angle arguments, 2 qbit arguments
    "CU"  => Just (GateSignature 4 2)
    -- 0 angle arguments, 3 qbit arguments
    "CCX"   => Just (GateSignature 0 3)
    "CSWAP" => Just (GateSignature 0 3)
    -- 1 angle argument, 0 qbit arguments
    "GPHASE" => Just (GateSignature 1 0)
    -- math: abs accepts signed integers and floats; min/max accept every
    -- numeric primitive; every other math function accepts f32 and f64
    "abs" => Just (MathSignature signedNumericClasses (LeafPrimitiveType TypPrimF64))
    "min" => Just (MathSignature everyNumericClass (LeafPrimitiveType TypPrimF64))
    "max" => Just (MathSignature everyNumericClass (LeafPrimitiveType TypPrimF64))
    "acos"  => Just (MathSignature floatNumericClasses (LeafPrimitiveType TypPrimF64))
    "asin"  => Just (MathSignature floatNumericClasses (LeafPrimitiveType TypPrimF64))
    "atan"  => Just (MathSignature floatNumericClasses (LeafPrimitiveType TypPrimF64))
    "ceil"  => Just (MathSignature floatNumericClasses (LeafPrimitiveType TypPrimF64))
    "cos"   => Just (MathSignature floatNumericClasses (LeafPrimitiveType TypPrimF64))
    "exp"   => Just (MathSignature floatNumericClasses (LeafPrimitiveType TypPrimF64))
    "floor" => Just (MathSignature floatNumericClasses (LeafPrimitiveType TypPrimF64))
    "ln"    => Just (MathSignature floatNumericClasses (LeafPrimitiveType TypPrimF64))
    "log2"  => Just (MathSignature floatNumericClasses (LeafPrimitiveType TypPrimF64))
    "log10" => Just (MathSignature floatNumericClasses (LeafPrimitiveType TypPrimF64))
    "round" => Just (MathSignature floatNumericClasses (LeafPrimitiveType TypPrimF64))
    "sin"   => Just (MathSignature floatNumericClasses (LeafPrimitiveType TypPrimF64))
    "sqrt"  => Just (MathSignature floatNumericClasses (LeafPrimitiveType TypPrimF64))
    "tan"   => Just (MathSignature floatNumericClasses (LeafPrimitiveType TypPrimF64))
    "turns" => Just (TurnsSignature integerNumericClasses)
    "Param" => Just ParamSignature
    _ => Nothing

export
lowestGateEffect : String -> FunctionEffect
lowestGateEffect gateName =
  if gateName `elem` the (List String) ["I", "X", "CX", "CNOT", "CCX", "SWAP", "CSWAP"]
    then EffectUncompsafe
    else EffectUnitary

--------------------------------------------------------------------------------
-- Compile-time operations of prelude functions and builtins
--------------------------------------------------------------------------------
-- A prelude function or builtin that may be called in a constant expression has a
-- ConstOperation for each of its const overloads. ConstEligibility accepts exactly the
-- calls that have one, and the ConstEval interpreter dispatches on it, so neither
-- decides const-callability from a function's spelling or from the shape of its
-- signature. As in Rust, abs, min, max, floor, ceil and round are const, and sin, cos,
-- sqrt, ln and the other transcendental functions are not. Of Leaf's own helpers,
-- turns and len are const intrinsics; rev, Param and the gates are not (decided).
--------------------------------------------------------------------------------

public export
data ConstOperation
  = ConstOperationAbs      -- abs(x): the magnitude of a signed integer or a float
  | ConstOperationMin      -- min(a, b): the smaller operand
  | ConstOperationMax      -- max(a, b): the larger operand
  | ConstOperationFloor    -- floor(x): the largest integral float not above x
  | ConstOperationCeil     -- ceil(x): the smallest integral float not below x
  | ConstOperationRound    -- round(x): the nearest integral float, halfway cases away from zero
  | ConstOperationTurns    -- turns(n, d): the angle 2n/d of pi, kept exact
  | ConstOperationLen      -- len(a): the element count of an array or a slice

%runElab derive "ConstOperation" [Show, Eq]

||| The compile-time operation of a prelude function's overload, selected by the numeric
||| classes of its arguments, one per argument in order: Nothing when that overload is
||| not const or does not exist, a wrong argument count included. Each const entry lists
||| the same overloads as its signature in preludeSignature: min and max have one overload
||| per numeric class, both arguments of that class, while turns takes a numerator and a
||| denominator of any two integer classes. The gates and Param have no numeric overloads
||| and are never const.
export
constOperationOfPreludeFunCall : (preludeName : String) -> (argumentClasses : List NumericClass) -> Maybe ConstOperation
constOperationOfPreludeFunCall preludeName argumentClasses =
  case (preludeName, argumentClasses) of
    ("abs", [argumentClass]) =>
      if argumentClass `elem` signedNumericClasses then Just ConstOperationAbs else Nothing
    ("min", [leftClass, rightClass]) =>
      if leftClass == rightClass then Just ConstOperationMin else Nothing
    ("max", [leftClass, rightClass]) =>
      if leftClass == rightClass then Just ConstOperationMax else Nothing
    ("floor", [argumentClass]) =>
      if argumentClass `elem` floatNumericClasses then Just ConstOperationFloor else Nothing
    ("ceil", [argumentClass]) =>
      if argumentClass `elem` floatNumericClasses then Just ConstOperationCeil else Nothing
    ("round", [argumentClass]) =>
      if argumentClass `elem` floatNumericClasses then Just ConstOperationRound else Nothing
    ("turns", [numeratorClass, denominatorClass]) =>
      if (numeratorClass `elem` integerNumericClasses) && (denominatorClass `elem` integerNumericClasses)
        then Just ConstOperationTurns
        else Nothing
    _ => Nothing

||| The compile-time operation of a builtin's overload, or Nothing when it is not const.
||| Only `len` is: `rev` and the quantum builtins run only in a program.
export
constOperationOfBuiltinCall : Builtin -> BuiltinForm -> Maybe ConstOperation
constOperationOfBuiltinCall builtin builtinForm =
  case (builtin, builtinForm) of
    (BuiltinLen, NoOverload) => Just ConstOperationLen
    _ => Nothing

--------------------------------------------------------------------------------
-- The value type a prelude name has when used as a value
--------------------------------------------------------------------------------

mathArity : String -> Nat
mathArity "min" = 2
mathArity "max" = 2
mathArity _     = 1

-- A Leaf gate hands back the qbits it takes, in order: none gives unit (GPHASE takes
-- none), one gives the qbit itself, and several give a tuple of them.
returnTypeOfHandedBackQbits : (qbitParameterTypes : List LeafType) -> LeafType
returnTypeOfHandedBackQbits [] = LeafUnitType
returnTypeOfHandedBackQbits [qbitParameterType] = qbitParameterType
returnTypeOfHandedBackQbits (firstQbitParameterType :: remainingQbitParameterTypes) =
  LeafTupleType (firstQbitParameterType ::: remainingQbitParameterTypes)

-- builds the function type of a prelude gate
gateFunctionType : (gateName : String) -> (angleArgumentCount : Nat) -> (qbitArgumentCount : Nat) -> LeafType
gateFunctionType gateName angleArgumentCount qbitArgumentCount =
  let angleParameterTypes = replicate angleArgumentCount (LeafPrimitiveType TypPrimAngle64)
      qbitParameterTypes  = replicate qbitArgumentCount (LeafQuantumQualifiedType QuantumUsageLinear (LeafPrimitiveType TypPrimQbit))
  in LeafFunctionType (lowestGateEffect gateName) [SupportAdjoint, SupportCtrl]
       (angleParameterTypes ++ qbitParameterTypes)
       (returnTypeOfHandedBackQbits qbitParameterTypes)

public export
preludeValueType : String -> InferredType
preludeValueType "Param" = NoValueType
preludeValueType "phase" = NoValueType
preludeValueType preludeName =
  case preludeSignature preludeName of
    Just (GateSignature angleArgumentCount qbitArgumentCount) =>
      ResolvedType (gateFunctionType preludeName angleArgumentCount qbitArgumentCount)
    Just (MathSignature _ resultType) =>
      ResolvedType (LeafFunctionType EffectClassical [] (replicate (mathArity preludeName) resultType) resultType)
    -- The default types; a call takes the angle width from its expected type.
    Just (TurnsSignature _) =>
      ResolvedType (LeafFunctionType EffectClassical [] [LeafPrimitiveType TypPrimI64, LeafPrimitiveType TypPrimI64] (LeafPrimitiveType TypPrimAngle32))
    Just ParamSignature =>
      unreachable __FILE__ {function = "preludeValueType"} {reason = "Param is handled above, as it has no value type"}
    Nothing =>
      unreachable __FILE__ {function = "preludeValueType"} {reason = "\{preludeName} is not a prelude symbol"}
