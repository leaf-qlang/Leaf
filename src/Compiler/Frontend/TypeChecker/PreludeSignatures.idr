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

--------------------------------------------------------------------------------
-- The numeric types that the overloads of a prelude function accept
--------------------------------------------------------------------------------

signedNumericPrimitives : List TypPrimName
signedNumericPrimitives =
  [ TypPrimI8, TypPrimI16, TypPrimI32, TypPrimI64, TypPrimI128
  , TypPrimF32, TypPrimF64
  ]

floatPrimitives : List TypPrimName
floatPrimitives = [TypPrimF32, TypPrimF64]

integerPrimitives : List TypPrimName
integerPrimitives =
  [ TypPrimI8, TypPrimI16, TypPrimI32, TypPrimI64, TypPrimI128
  , TypPrimU8, TypPrimU16, TypPrimU32, TypPrimU64, TypPrimU128, TypPrimUsize
  ]

everyNumericPrimitive : List TypPrimName
everyNumericPrimitive =
  [ TypPrimI8, TypPrimI16, TypPrimI32, TypPrimI64, TypPrimI128
  , TypPrimU8, TypPrimU16, TypPrimU32, TypPrimU64, TypPrimU128, TypPrimUsize
  , TypPrimF32, TypPrimF64
  ]

--------------------------------------------------------------------------------
-- The prelude signature table
--------------------------------------------------------------------------------

public export
data PreludeSignature
  = GateSignature Nat Nat FunctionEffect   -- angle arguments, qbit arguments, then the lowest effect a function may have and still call the gate
  | MathSignature Nat (List TypPrimName)   -- arguments, all of one type, then the types they may have (abs: signed integers/floats; min/max: all numeric;
                                           -- the rest: f32 and f64)
  | TurnsSignature (List TypPrimName)      -- turns(1, 7): integers n and d, then the types each of them may have; angle32 or angle64 from context, angle32 by default
  | ParamSignature                         -- Param("theta") : param, a direct call with one string literal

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
    PreludeAbs   => Just (MathSignature 1 signedNumericPrimitives)
    PreludeMin   => Just (MathSignature 2 everyNumericPrimitive)
    PreludeMax   => Just (MathSignature 2 everyNumericPrimitive)
    PreludeAcos  => Just (MathSignature 1 floatPrimitives)
    PreludeAsin  => Just (MathSignature 1 floatPrimitives)
    PreludeAtan  => Just (MathSignature 1 floatPrimitives)
    PreludeCeil  => Just (MathSignature 1 floatPrimitives)
    PreludeCos   => Just (MathSignature 1 floatPrimitives)
    PreludeExp   => Just (MathSignature 1 floatPrimitives)
    PreludeFloor => Just (MathSignature 1 floatPrimitives)
    PreludeLn    => Just (MathSignature 1 floatPrimitives)
    PreludeLog2  => Just (MathSignature 1 floatPrimitives)
    PreludeLog10 => Just (MathSignature 1 floatPrimitives)
    PreludeRound => Just (MathSignature 1 floatPrimitives)
    PreludeSin   => Just (MathSignature 1 floatPrimitives)
    PreludeSqrt  => Just (MathSignature 1 floatPrimitives)
    PreludeTan   => Just (MathSignature 1 floatPrimitives)
    PreludeTurns => Just (TurnsSignature integerPrimitives)
    PreludeParam => Just ParamSignature
    PreludePhase => Nothing

--------------------------------------------------------------------------------
-- The builtin signature table
--------------------------------------------------------------------------------
-- No function type describes a builtin that can be called: it takes a varying number of
-- arguments, or its result depends on the value or the shape of its argument. Its
-- signature says which arguments it takes and what it returns.
--
-- measr, reset, discard and barrier take their qbits in one of three shapes: one qbit, an
-- array of qbits, or several single qbits, each its own argument. Borrowed qbits may
-- also be a slice. One call takes its qbits either all owned or all borrowed.
--------------------------------------------------------------------------------

public export
data QbitOperationResult
  = BitsReturned     -- one bit per qbit, in the shape the qbits were given: bit, [bit; 3] or (bit, bit)
  | QbitsReturned    -- the owned qbits themselves, in the shape they were given
  | UnitReturned     -- ()

public export
data ResultByQbitOwnership : Type where
  OwnedOnly       : (resultForOwned : QbitOperationResult) -> ResultByQbitOwnership       -- discard(q)
  BorrowedOnly    : (resultForBorrowed : QbitOperationResult) -> ResultByQbitOwnership    -- barrier(&q)
  OwnedOrBorrowed : (resultForOwned : QbitOperationResult) ->
                    (resultForBorrowed : QbitOperationResult) -> ResultByQbitOwnership    -- reset(q) returns the qbit, reset(&q) returns ()

public export
data BuiltinSignature : Type where
  QbitAllocationSignature : (lowestCallerEffect : FunctionEffect) -> BuiltinSignature    -- qalloc(), qalloc(3): an optional constant count; returns owned qbits
  QbitOperationSignature  : (minimumArgumentCount : Nat) ->
                            (resultByQbitOwnership : ResultByQbitOwnership) ->
                            (lowestCallerEffect : FunctionEffect) -> BuiltinSignature    -- measr(q), reset(q1, q2), discard(qs), barrier()
  LengthSignature         : (lowestCallerEffect : FunctionEffect) -> BuiltinSignature    -- len(a): an array or a slice, behind any number of references; returns usize
  RangeReversalSignature  : (lowestCallerEffect : FunctionEffect) -> BuiltinSignature    -- rev(0..n): a range with both endpoints; returns it with the opposite direction

||| The signature of a builtin that a plain call, `name(...)`, may have as its callee, or
||| Nothing for any other builtin. `qalloc` may be called in every function that is not
||| classical.
export
builtinSignature : Builtin -> Maybe BuiltinSignature
builtinSignature builtin =
  case builtin of
    BuiltinQAlloc     => Just (QbitAllocationSignature EffectUncompsafe)
    BuiltinMeasr      => Just (QbitOperationSignature 1 (OwnedOrBorrowed BitsReturned BitsReturned) EffectGeneral)
    BuiltinReset      => Just (QbitOperationSignature 1 (OwnedOrBorrowed QbitsReturned UnitReturned) EffectGeneral)
    BuiltinDiscard    => Just (QbitOperationSignature 1 (OwnedOnly UnitReturned) EffectGeneral)
    BuiltinBarrier    => Just (QbitOperationSignature 0 (BorrowedOnly UnitReturned) EffectClassical)
    BuiltinLen        => Just (LengthSignature EffectClassical)
    BuiltinRev        => Just (RangeReversalSignature EffectClassical)
    BuiltinTensor     => Nothing
    BuiltinWeaken     => Nothing
    BuiltinUncompute  => Nothing
    BuiltinBasis      => Nothing
    BuiltinClean      => Nothing
    BuiltinIsolated   => Nothing
    BuiltinProduct    => Nothing
    BuiltinSeparable  => Nothing
    BuiltinStabilized => Nothing
    BuiltinCtrl       => Nothing
    BuiltinOn         => Nothing
    BuiltinApply      => Nothing

--------------------------------------------------------------------------------
-- Compile-time operations of prelude functions and builtins
--------------------------------------------------------------------------------
-- A prelude function or builtin that may be called in a constant expression has a
-- ConstOperation, the same for all its overloads. Of the calls to them, ConstEligibility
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

||| The compile-time operation of a prelude function, or Nothing when a call to it is not
||| const. The function alone decides: every overload of a const function is const, and pass
||| B has already checked that the arguments of the call select one.
export
constOperationOfPreludeFunCall : PreludeFunction -> Maybe ConstOperation
constOperationOfPreludeFunCall preludeFunction =
  case preludeFunction of
    PreludeAbs   => Just ConstOperationAbs
    PreludeMin   => Just ConstOperationMin
    PreludeMax   => Just ConstOperationMax
    PreludeFloor => Just ConstOperationFloor
    PreludeCeil  => Just ConstOperationCeil
    PreludeRound => Just ConstOperationRound
    PreludeTurns => Just ConstOperationTurns
    _ => Nothing

||| The compile-time operation of a builtin, or Nothing when a call to it is not const. Only
||| `len` is: `rev` and the quantum builtins run only in a program.
export
constOperationOfBuiltinCall : Builtin -> Maybe ConstOperation
constOperationOfBuiltinCall builtin =
  case builtin of
    BuiltinLen => Just ConstOperationLen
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
    -- As a value, a math function has the type of its f64 overload, which each of them has.
    Just (MathSignature argumentCount _) =>
      ResolvedType (LeafFunctionType EffectClassical [] (replicate argumentCount (LeafPrimitiveType TypPrimF64)) (LeafPrimitiveType TypPrimF64))
    -- The default types; a call takes the angle width from its expected type.
    Just (TurnsSignature _) =>
      ResolvedType (LeafFunctionType EffectClassical [] [LeafPrimitiveType TypPrimI64, LeafPrimitiveType TypPrimI64] (LeafPrimitiveType TypPrimAngle32))
    -- Param is valid only as a direct callee.
    Just ParamSignature => NoValueType
    -- phase is not supported.
    Nothing => NoValueType
