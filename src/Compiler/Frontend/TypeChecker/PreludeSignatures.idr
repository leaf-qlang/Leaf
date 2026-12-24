module Compiler.Frontend.TypeChecker.PreludeSignatures

import Data.List
import Data.List1
import Derive.Prelude

import Compiler.Frontend.Prelude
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
  = GateSignature Nat Nat FunctionEffect             -- angle arguments, qbit arguments, then the lowest effect a function may have and still call the gate
  | MathSignature Nat (List NumericClass) LeafType   -- arguments, all of one class, then the classes they may have (abs: signed integers/floats; min/max: all numeric;
                                                     -- the rest: f32 and f64), then the type of each argument and of the result when the function is used as a value
  | TurnsSignature (List NumericClass)               -- turns(1, 7): integers n and d; angle32 or angle64 from context, angle32 by default
  | ParamSignature                                   -- Param("theta") : param, a direct call with one string literal

||| The signature of a prelude function, or Nothing for `phase`, which is not supported.
export
preludeSignature : PreludeFunction -> Maybe PreludeSignature
preludeSignature preludeFunction =
  case preludeFunction of
    -- 0 angle arguments, 1 qbit argument
    PreludeGateI    => Just (GateSignature 0 1 EffectUncompsafe)
    PreludeGateX    => Just (GateSignature 0 1 EffectUncompsafe)
    PreludeGateY    => Just (GateSignature 0 1 EffectUnitary)
    PreludeGateZ    => Just (GateSignature 0 1 EffectUnitary)
    PreludeGateH    => Just (GateSignature 0 1 EffectUnitary)
    PreludeGateS    => Just (GateSignature 0 1 EffectUnitary)
    PreludeGateSDG  => Just (GateSignature 0 1 EffectUnitary)
    PreludeGateT    => Just (GateSignature 0 1 EffectUnitary)
    PreludeGateTDG  => Just (GateSignature 0 1 EffectUnitary)
    PreludeGateSX   => Just (GateSignature 0 1 EffectUnitary)
    PreludeGateSXDG => Just (GateSignature 0 1 EffectUnitary)
    -- 1 angle argument, 1 qbit argument
    PreludeGateRX => Just (GateSignature 1 1 EffectUnitary)
    PreludeGateRY => Just (GateSignature 1 1 EffectUnitary)
    PreludeGateRZ => Just (GateSignature 1 1 EffectUnitary)
    PreludeGateU1 => Just (GateSignature 1 1 EffectUnitary)
    PreludeGateP  => Just (GateSignature 1 1 EffectUnitary)
    -- 2 and 3 angle arguments, 1 qbit argument
    PreludeGateU2 => Just (GateSignature 2 1 EffectUnitary)
    PreludeGateU3 => Just (GateSignature 3 1 EffectUnitary)
    PreludeGateU  => Just (GateSignature 3 1 EffectUnitary)
    -- 0 angle arguments, 2 qbit arguments
    PreludeGateCNOT  => Just (GateSignature 0 2 EffectUncompsafe)
    PreludeGateCX    => Just (GateSignature 0 2 EffectUncompsafe)
    PreludeGateCY    => Just (GateSignature 0 2 EffectUnitary)
    PreludeGateCZ    => Just (GateSignature 0 2 EffectUnitary)
    PreludeGateCH    => Just (GateSignature 0 2 EffectUnitary)
    PreludeGateCS    => Just (GateSignature 0 2 EffectUnitary)
    PreludeGateCSDG  => Just (GateSignature 0 2 EffectUnitary)
    PreludeGateCT    => Just (GateSignature 0 2 EffectUnitary)
    PreludeGateCTDG  => Just (GateSignature 0 2 EffectUnitary)
    PreludeGateCSX   => Just (GateSignature 0 2 EffectUnitary)
    PreludeGateCSXDG => Just (GateSignature 0 2 EffectUnitary)
    PreludeGateSWAP  => Just (GateSignature 0 2 EffectUncompsafe)
    -- 1 angle argument, 2 qbit arguments
    PreludeGateCRX => Just (GateSignature 1 2 EffectUnitary)
    PreludeGateCRY => Just (GateSignature 1 2 EffectUnitary)
    PreludeGateCRZ => Just (GateSignature 1 2 EffectUnitary)
    PreludeGateCU1 => Just (GateSignature 1 2 EffectUnitary)
    PreludeGateCP  => Just (GateSignature 1 2 EffectUnitary)
    PreludeGateRXX => Just (GateSignature 1 2 EffectUnitary)
    PreludeGateRYY => Just (GateSignature 1 2 EffectUnitary)
    PreludeGateRZZ => Just (GateSignature 1 2 EffectUnitary)
    PreludeGateRZX => Just (GateSignature 1 2 EffectUnitary)
    -- 2 and 3 angle arguments, 2 qbit arguments
    PreludeGateCU2 => Just (GateSignature 2 2 EffectUnitary)
    PreludeGateCU3 => Just (GateSignature 3 2 EffectUnitary)
    -- 4 angle arguments, 2 qbit arguments
    PreludeGateCU => Just (GateSignature 4 2 EffectUnitary)
    -- 0 angle arguments, 3 qbit arguments
    PreludeGateCCX   => Just (GateSignature 0 3 EffectUncompsafe)
    PreludeGateCSWAP => Just (GateSignature 0 3 EffectUncompsafe)
    -- 1 angle argument, 0 qbit arguments
    PreludeGateGPHASE => Just (GateSignature 1 0 EffectUnitary)
    -- math: abs accepts signed integers and floats; min/max accept every
    -- numeric primitive; every other math function accepts f32 and f64
    PreludeAbs   => Just (MathSignature 1 signedNumericClasses (LeafPrimitiveType TypPrimF64))
    PreludeMin   => Just (MathSignature 2 everyNumericClass (LeafPrimitiveType TypPrimF64))
    PreludeMax   => Just (MathSignature 2 everyNumericClass (LeafPrimitiveType TypPrimF64))
    PreludeAcos  => Just (MathSignature 1 floatNumericClasses (LeafPrimitiveType TypPrimF64))
    PreludeAsin  => Just (MathSignature 1 floatNumericClasses (LeafPrimitiveType TypPrimF64))
    PreludeAtan  => Just (MathSignature 1 floatNumericClasses (LeafPrimitiveType TypPrimF64))
    PreludeCeil  => Just (MathSignature 1 floatNumericClasses (LeafPrimitiveType TypPrimF64))
    PreludeCos   => Just (MathSignature 1 floatNumericClasses (LeafPrimitiveType TypPrimF64))
    PreludeExp   => Just (MathSignature 1 floatNumericClasses (LeafPrimitiveType TypPrimF64))
    PreludeFloor => Just (MathSignature 1 floatNumericClasses (LeafPrimitiveType TypPrimF64))
    PreludeLn    => Just (MathSignature 1 floatNumericClasses (LeafPrimitiveType TypPrimF64))
    PreludeLog2  => Just (MathSignature 1 floatNumericClasses (LeafPrimitiveType TypPrimF64))
    PreludeLog10 => Just (MathSignature 1 floatNumericClasses (LeafPrimitiveType TypPrimF64))
    PreludeRound => Just (MathSignature 1 floatNumericClasses (LeafPrimitiveType TypPrimF64))
    PreludeSin   => Just (MathSignature 1 floatNumericClasses (LeafPrimitiveType TypPrimF64))
    PreludeSqrt  => Just (MathSignature 1 floatNumericClasses (LeafPrimitiveType TypPrimF64))
    PreludeTan   => Just (MathSignature 1 floatNumericClasses (LeafPrimitiveType TypPrimF64))
    PreludeTurns => Just (TurnsSignature integerNumericClasses)
    PreludeParam => Just ParamSignature
    PreludePhase => Nothing

--------------------------------------------------------------------------------
-- Compile-time operations of prelude functions and builtins
--------------------------------------------------------------------------------
-- A prelude function or builtin that may be called in a constant expression has a
-- ConstOperation for each of its const overloads. Of the calls to them, ConstEligibility
-- accepts exactly those that have one, and the ConstEval interpreter dispatches on it, so
-- neither decides const-callability from a function's spelling or from the shape of its
-- signature. As in Rust, abs, floor, ceil, round and the min and max of floats are const,
-- and sqrt, exp, the logarithms and the trigonometric functions are not. The min and max of
-- integers are const too, which stable Rust does not allow. Of Leaf's own helpers, turns
-- and len are const intrinsics; rev, Param and the gates are not.
--------------------------------------------------------------------------------

public export
data ConstOperation
  = ConstOperationAbs      -- abs(x): the magnitude of a signed integer or a float
  | ConstOperationMin      -- min(a, b): the smaller operand
  | ConstOperationMax      -- max(a, b): the larger operand
  | ConstOperationFloor    -- floor(x): the largest integral float not above x
  | ConstOperationCeil     -- ceil(x): the smallest integral float not below x
  | ConstOperationRound    -- round(x): the nearest integral float, halfway cases away from zero
  | ConstOperationTurns    -- turns(n, d): the angle 2n/d times pi, kept exact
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
constOperationOfPreludeFunCall : PreludeFunction -> (argumentClasses : List NumericClass) -> Maybe ConstOperation
constOperationOfPreludeFunCall preludeFunction argumentClasses =
  case (preludeFunction, argumentClasses) of
    (PreludeAbs, [argumentClass]) =>
      if argumentClass `elem` signedNumericClasses then Just ConstOperationAbs else Nothing
    (PreludeMin, [leftClass, rightClass]) =>
      if leftClass == rightClass then Just ConstOperationMin else Nothing
    (PreludeMax, [leftClass, rightClass]) =>
      if leftClass == rightClass then Just ConstOperationMax else Nothing
    (PreludeFloor, [argumentClass]) =>
      if argumentClass `elem` floatNumericClasses then Just ConstOperationFloor else Nothing
    (PreludeCeil, [argumentClass]) =>
      if argumentClass `elem` floatNumericClasses then Just ConstOperationCeil else Nothing
    (PreludeRound, [argumentClass]) =>
      if argumentClass `elem` floatNumericClasses then Just ConstOperationRound else Nothing
    (PreludeTurns, [numeratorClass, denominatorClass]) =>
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
-- The value type a prelude function has when used as a value
--------------------------------------------------------------------------------

-- A Leaf gate hands back the qbits it takes, in order: none gives unit (GPHASE takes
-- none), one gives the qbit itself, and several give a tuple of them.
returnTypeOfHandedBackQbits : (qbitParameterTypes : List LeafType) -> LeafType
returnTypeOfHandedBackQbits [] = LeafUnitType
returnTypeOfHandedBackQbits [qbitParameterType] = qbitParameterType
returnTypeOfHandedBackQbits (firstQbitParameterType :: remainingQbitParameterTypes) =
  LeafTupleType (firstQbitParameterType ::: remainingQbitParameterTypes)

-- builds the function type of a prelude gate
gateFunctionType : (angleArgumentCount : Nat) -> (qbitArgumentCount : Nat) -> (lowestCallerEffect : FunctionEffect) -> LeafType
gateFunctionType angleArgumentCount qbitArgumentCount lowestCallerEffect =
  let angleParameterTypes = replicate angleArgumentCount (LeafPrimitiveType TypPrimAngle64)
      qbitParameterTypes  = replicate qbitArgumentCount (LeafQuantumQualifiedType QuantumUsageLinear (LeafPrimitiveType TypPrimQbit))
  in LeafFunctionType lowestCallerEffect [SupportAdjoint, SupportCtrl]
       (angleParameterTypes ++ qbitParameterTypes)
       (returnTypeOfHandedBackQbits qbitParameterTypes)

public export
preludeValueType : PreludeFunction -> InferredType
preludeValueType preludeFunction =
  case preludeSignature preludeFunction of
    Just (GateSignature angleArgumentCount qbitArgumentCount lowestCallerEffect) =>
      ResolvedType (gateFunctionType angleArgumentCount qbitArgumentCount lowestCallerEffect)
    Just (MathSignature argumentCount _ resultType) =>
      ResolvedType (LeafFunctionType EffectClassical [] (replicate argumentCount resultType) resultType)
    -- The default types; a call takes the angle width from its expected type.
    Just (TurnsSignature _) =>
      ResolvedType (LeafFunctionType EffectClassical [] [LeafPrimitiveType TypPrimI64, LeafPrimitiveType TypPrimI64] (LeafPrimitiveType TypPrimAngle32))
    -- Param is valid only as a direct callee.
    Just ParamSignature => NoValueType
    -- phase is not supported.
    Nothing => NoValueType
