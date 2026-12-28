module Compiler.Frontend.TypeChecker.ConstEval.Values

import Compiler.Helper
import Data.List1

import Compiler.Frontend.TypeChecker.ArrayValue
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Numeric
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.ASTData
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.Literal
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token

%default total

--------------------------------------------------------------------------------
-- Constant evaluation: values and places
--------------------------------------------------------------------------------
-- What the machine of ConstEval computes with: its values, the references among
-- them, and the places an expression can name. A place says where a value is
-- held; ConstEval.Memory reads and writes it there.
--------------------------------------------------------------------------------

||| A step from a tuple or an array to one of its elements.
public export
data MachinePlaceProjection
  = TupleElementProjection Nat
  | ArrayElementProjection Nat                                                     -- an index already checked against the array's length

||| The elements of an array that a slice covers.
public export
record MachineSliceExtent where
  constructor MkMachineSliceExtent
  sliceStart  : Nat                                                                -- the index of the slice's first element in the array
  sliceLength : Nat

||| Whether a reference is shared or mutable. A mutable one keeps the borrow
||| that created it, a reborrow included, which is where it is reported when a
||| constant's value holds it.
public export
data MachineReferenceKind
  = SharedReference
  | MutableReference SourceSpan

mutual
  ||| A value the machine computes. A number holds its type, which gives an integer
  ||| its width and a float or an angle its precision, so an operation needs only its
  ||| operands. An integer is its mathematical value, and a float of either type is a
  ||| Double, which holds an `f32` value exactly. A tuple or an array holds its
  ||| elements' values, so a copy of it, made by reading it, changes independently of
  ||| the original. An array is held compactly, so a repeat expression takes the same
  ||| memory for any length. A range holds its endpoints' values and its operator, as
  ||| written: `..` has neither endpoint.
  public export
  data MachineValue
    = MachineInteger TypPrimName Integer                                           -- an integer type or bit
    | MachineFloat TypPrimName Double
    | MachineAngle TypPrimName (Integer, Integer)                                  -- numerator and denominator of a multiple of pi, as ConstAngle holds them
    | MachineBool Bool
    | MachineUnit
    | MachineTuple (List1 MachineValue)
    | MachineArray (ArrayValue MachineValue)
    | MachineRange (Maybe MachineValue) RangeOperator (Maybe MachineValue)         -- start, operator, end
    | MachineReference MachineReferenceKind MachineResolvedPlace                   -- the place it reaches; a copy of a reference reaches the same place,
                                                                                   -- so a write through one is seen through the other
    | MachineFunction SymbolId                                                     -- the function a function value names

  ||| Where a place's value is held. Storage that holds no value is reported by the
  ||| way the place reaches it: a local has none yet, while storage reached through a
  ||| reference held a value once and was released.
  public export
  data MachinePlaceRoot
    = LocalStorage Nat String SourceSpan                                           -- storage location, the local's name and the span naming it, for UninitializedPlace
    | BorrowedStorage Nat SourceSpan                                               -- storage location and the borrow of it, for EscapingReference
    | ValueOutsideStorage MachineValue                                             -- a temporary, such as the array in `[1, 2][i]`, whose writes are lost with it, or what a constant's reference reaches, which is never written

  ||| A place whose value can be read or written: its root, then the projections
  ||| that reach the place from the root's value. A slice place, such as `a[1..3]`
  ||| or `*s` for a slice reference `s`, is the part of the array reached that its
  ||| extent covers.
  public export
  record MachineResolvedPlace where
    constructor MkMachineResolvedPlace
    placeRoot        : MachinePlaceRoot
    placeProjections : List MachinePlaceProjection                                 -- applied in order, starting from the root's value
    placeSliceExtent : Maybe MachineSliceExtent                                    -- Nothing for a place that is not a slice

||| A step from a place to the next one on an expression's path.
public export
data MachinePlaceStep
  = DereferenceStep                                                                -- read the reference at the place reached so far, and go on from its place
  | ProjectionStep MachinePlaceProjection

||| A place an expression names. Its steps are taken when the place is used, not
||| when it is evaluated, because a reference on the path is read only then, as
||| in Rust: `r[{ r = &b; 0 }]` reads `b[0]`.
public export
record MachinePlace where
  constructor MkMachinePlace
  startingPlace : MachineResolvedPlace
  placeSteps    : List MachinePlaceStep                                            -- taken in order

--------------------------------------------------------------------------------
-- Conversions
--------------------------------------------------------------------------------

||| The value of an integer literal, given the type pass B recorded for it.
export
machineValueOfIntegerLiteral : (literalType : LeafType) -> (rawLiteralText : String) -> MachineValue
machineValueOfIntegerLiteral literalType rawLiteralText =
  case (literalType, integerLiteralValue rawLiteralText) of
    (LeafPrimitiveType integerOrBitType, Just literalValue) => MachineInteger integerOrBitType (cast literalValue)
    (_, Just _) => unreachable __FILE__ {function = "machineValueOfIntegerLiteral"} {reason = "pass B gives an integer literal an integer type or bit"}
    (_, Nothing) => unreachable __FILE__ {function = "machineValueOfIntegerLiteral"} {reason = "the lexer accepted a malformed integer literal: " ++ rawLiteralText}

||| The value of a float literal, given the type pass B recorded for it. An `f64`
||| literal is the nearest `f64`; an `f32` literal is rounded once from its exact
||| decimal value, since rounding through `f64` first is wrong in rare cases. An
||| angle literal is a number of radians, rounded once from its exact decimal
||| value too; one of 10^309 or more is NotAConstantExpression, as casting an
||| infinity to an angle is.
export
machineValueOfFloatLiteral : (literalSpan : SourceSpan) -> (literalType : LeafType) -> (rawLiteralText : String) -> Either TypeError MachineValue
machineValueOfFloatLiteral literalSpan literalType rawLiteralText =
  case literalType of
    LeafPrimitiveType TypPrimF64 =>
      case floatLiteralValue rawLiteralText of
        Just literalValue => Right (MachineFloat TypPrimF64 literalValue)
        Nothing => unreachable __FILE__ {function = "machineValueOfFloatLiteral"} {reason = "the lexer accepted a malformed float literal: " ++ rawLiteralText}
    LeafPrimitiveType TypPrimF32 =>
      case floatLiteralExactValue rawLiteralText of
        Just (significand, decimalExponent) => Right (MachineFloat TypPrimF32 (roundDecimalToFloat32 significand decimalExponent))
        Nothing => unreachable __FILE__ {function = "machineValueOfFloatLiteral"} {reason = "the lexer accepted a malformed float literal: " ++ rawLiteralText}
    LeafPrimitiveType TypPrimAngle32 => angleLiteral TypPrimAngle32
    LeafPrimitiveType TypPrimAngle64 => angleLiteral TypPrimAngle64
    _ => unreachable __FILE__ {function = "machineValueOfFloatLiteral"} {reason = "pass B gives a float literal the type f32, f64, angle32 or angle64"}
  where
    angleLiteral : (angleType : TypPrimName) -> Either TypeError MachineValue
    angleLiteral angleType =
      case floatLiteralExactValue rawLiteralText of
        Nothing => unreachable __FILE__ {function = "machineValueOfFloatLiteral"} {reason = "the lexer accepted a malformed float literal: " ++ rawLiteralText}
        Just (significand, decimalExponent) =>
          case roundDecimalToAngle angleType significand decimalExponent of
            Just angle => Right (MachineAngle angleType angle)
            Nothing => Left (NotAConstantExpression literalSpan)

||| A constant's published value as the machine computes with it, given the
||| constant's type. A reference reaches its referent, which has no storage
||| location, and a slice reference covers every element of its referent.
export
machineValueOfConstant : (constantType : LeafType) -> ConstValue -> MachineValue
machineValueOfConstant (LeafPrimitiveType integerType) (ConstInteger value) = MachineInteger integerType value
machineValueOfConstant (LeafPrimitiveType floatType) (ConstFloat value) = MachineFloat floatType value
machineValueOfConstant (LeafPrimitiveType angleType) (ConstAngle numerator denominator) = MachineAngle angleType (numerator, denominator)
machineValueOfConstant _ (ConstBool value) = MachineBool value
machineValueOfConstant _ ConstUnit = MachineUnit
machineValueOfConstant _ (ConstFunction functionSymbolId) = MachineFunction functionSymbolId
machineValueOfConstant (LeafTupleType elementTypes) constant@(ConstTuple elementValues) =
  MachineTuple (zipWith (\elementType, elementValue => machineValueOfConstant elementType (assert_smaller constant elementValue)) elementTypes elementValues)
machineValueOfConstant (LeafArrayType elementType _) constant@(ConstArray elementValues) =
  MachineArray (map (\elementValue => machineValueOfConstant elementType (assert_smaller constant elementValue)) elementValues)
machineValueOfConstant (LeafReferenceType _ (LeafSliceType elementType)) constant@(ConstReference (ConstArray elementValues)) =
  let sliceElements = MachineArray (map (\elementValue => machineValueOfConstant elementType (assert_smaller constant elementValue)) elementValues)
      wholeSliceExtent = MkMachineSliceExtent 0 (arrayValueLength elementValues)
  in MachineReference SharedReference (MkMachineResolvedPlace (ValueOutsideStorage sliceElements) [] (Just wholeSliceExtent))
machineValueOfConstant (LeafReferenceType _ referentType) (ConstReference referent) =
  MachineReference SharedReference (MkMachineResolvedPlace (ValueOutsideStorage (machineValueOfConstant referentType referent)) [] Nothing)
machineValueOfConstant _ _ = unreachable __FILE__ {function = "machineValueOfConstant"} {reason = "a constant's value has the constant's type"}

export
booleanOfMachineValue : MachineValue -> Bool
booleanOfMachineValue machineValue =
  case machineValue of
    MachineBool booleanValue => booleanValue
    _ => unreachable __FILE__ {function = "booleanOfMachineValue"} {reason = "a value of type bool is a MachineBool"}

export
integerOfMachineValue : MachineValue -> Integer
integerOfMachineValue machineValue =
  case machineValue of
    MachineInteger _ integerValue => integerValue
    _ => unreachable __FILE__ {function = "integerOfMachineValue"} {reason = "a value of an integer type or of type bit is a MachineInteger"}
