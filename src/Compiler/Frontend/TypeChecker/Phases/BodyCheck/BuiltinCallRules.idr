module Compiler.Frontend.TypeChecker.Phases.BodyCheck.BuiltinCallRules

import Compiler.Helper

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.PreludeSignatures
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Token
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.CallRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.QbitArgumentRules
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.Unification

%default total

--------------------------------------------------------------------------------
-- Pass B: builtins
--------------------------------------------------------------------------------

||| A builtin in a position other than a call's callee, such as `let m = measr;`. No
||| function type describes a builtin, so a builtin is never a value: it is
||| InvalidBuiltinContext, with the builtin's name. `tensor`, `weaken` and `uncompute`
||| are not supported yet, so they are UnsupportedFeature wherever they occur.
export
reportBuiltinOutsideCalleePosition : (builtinSpan : SourceSpan) -> Builtin -> StateT TypeCheckerState (Either CheckFailure) a
reportBuiltinOutsideCalleePosition builtinSpan builtin =
  case builtin of
    BuiltinTensor     => liftTypeError (UnsupportedFeature "tensor" builtinSpan)
    BuiltinWeaken     => liftTypeError (UnsupportedFeature "weaken" builtinSpan)
    BuiltinUncompute  => liftTypeError (UnsupportedFeature "uncompute" builtinSpan)
    BuiltinBarrier    => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinCtrl       => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinOn         => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinApply      => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinBasis      => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinClean      => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinDiscard    => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinIsolated   => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinLen        => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinMeasr      => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinProduct    => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinQAlloc     => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinReset      => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinRev        => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinSeparable  => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinStabilized => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)

||| Whether a builtin can be the callee of a plain call, `name(...)`; a builtin that
||| cannot is rejected whatever its arguments, before they are checked. A contract
||| predicate (`basis`, `clean`, `isolated`, `product`, `separable`, `stabilized`)
||| belongs in a contract clause, not in an ordinary expression, and `on` and `apply`
||| only in a control form, so a plain call of any of them is InvalidBuiltinContext.
||| The `.on(...)` and `.apply(...)` of `ctrl(a).on(bs"0").apply(H)(b)` never reach this
||| check: the parser makes them part of the control expression, which is the callee.
||| `tensor`, `weaken` and `uncompute` are UnsupportedFeature. The other builtins can be
||| called directly, and checkBuiltinCall checks their calls.
export
checkBuiltinCanBeCalledDirectly : (builtinSpan : SourceSpan) -> Builtin -> StateT TypeCheckerState (Either CheckFailure) ()
checkBuiltinCanBeCalledDirectly builtinSpan builtin =
  case builtin of
    BuiltinTensor     => liftTypeError (UnsupportedFeature "tensor" builtinSpan)
    BuiltinWeaken     => liftTypeError (UnsupportedFeature "weaken" builtinSpan)
    BuiltinUncompute  => liftTypeError (UnsupportedFeature "uncompute" builtinSpan)
    BuiltinBasis      => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinClean      => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinIsolated   => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinProduct    => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinSeparable  => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinStabilized => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinOn         => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinApply      => liftTypeError (InvalidBuiltinContext (showBuiltinLeaf builtin) builtinSpan)
    BuiltinCtrl       => unreachable __FILE__ {function = "checkBuiltinCanBeCalledDirectly"} {reason = "the parser reads ctrl(...) as a control expression, never as a call"}
    BuiltinQAlloc     => pure ()
    BuiltinMeasr      => pure ()
    BuiltinReset      => pure ()
    BuiltinDiscard    => pure ()
    BuiltinBarrier    => pure ()
    BuiltinLen        => pure ()
    BuiltinRev        => pure ()

--------------------------------------------------------------------------------
-- Pass B: calls of builtins
--------------------------------------------------------------------------------

||| A call with more or fewer arguments than its builtin takes is WrongArgumentCount at the
||| call, with the nearest count that the builtin does take. As for a user function, the
||| count is checked before the arguments are typed.
export
checkBuiltinArgumentCount : (callSpan : SourceSpan) ->
                            Builtin ->
                            (argumentCount : Nat) ->
                            StateT TypeCheckerState (Either CheckFailure) ()
checkBuiltinArgumentCount callSpan builtin argumentCount =
  case builtinSignature builtin of
    Just (QbitAllocationSignature _) =>
      when (argumentCount > 1) $ liftTypeError (WrongArgumentCount 1 argumentCount callSpan)
    Just (QbitOperationSignature minimumArgumentCount _ _) =>
      when (argumentCount < minimumArgumentCount) $ liftTypeError (WrongArgumentCount minimumArgumentCount argumentCount callSpan)
    Just (LengthSignature _) => checkArgumentCount callSpan 1 argumentCount
    Just (RangeReversalSignature _) => checkArgumentCount callSpan 1 argumentCount
    Nothing => unreachable __FILE__ {function = "checkBuiltinArgumentCount"} {reason = "checkBuiltinCanBeCalledDirectly rejects a builtin without a signature"}

||| `qalloc()` returns one qbit and `qalloc(n)` an array of n. Nothing about the call says
||| whether they are linear or affine, so their quantum usage is unknown, and writeback
||| makes it `linear` unless something else fixes it.
typeQbitAllocation : FunctionEffect -> (evaluatedQbitCount : Maybe Nat) -> StateT TypeCheckerState (Either CheckFailure) (BuiltinForm, List ArgumentPassing, TcType)
typeQbitAllocation builtinEffect evaluatedQbitCount = do
  allocatedQbitType <- ownedQbitOfUnknownUsage
  case evaluatedQbitCount of
    Nothing => pure (SingleQbit, [], TcFunctionType builtinEffect [] [] allocatedQbitType)
    Just qbitCount =>
      pure (QbitArray qbitCount, [ByValue], TcFunctionType builtinEffect [] [TcPrimitiveType TypPrimUsize] (TcArrayType allocatedQbitType qbitCount))

||| The type of one argument of an operation on qbits, or of the bits measured from it, for the
||| type of one qbit or one bit. In the form SelectedQbits each argument is a single qbit.
typeOfQbitArgumentInForm : BuiltinForm -> (elementType : TcType) -> TcType
typeOfQbitArgumentInForm builtinForm elementType =
  case builtinForm of
    SingleQbit => elementType
    SelectedQbits _ => elementType
    QbitArray arrayLength => TcArrayType elementType arrayLength
    QbitSlice => TcSliceType elementType
    NoOverload => unreachable __FILE__ {function = "typeOfQbitArgumentInForm"} {reason = "an operation on qbits always has a qbit form"}

||| The type of a call of `measr`, `reset`, `discard` or `barrier` whose arguments, all passed
||| as `qbitPassing` says, fit `parameterTypes`. Measuring a slice would return a `[bit]`,
||| which is an UnsizedValue at the call.
typeQbitOperation : (callSpan : SourceSpan) ->
                    ResultByQbitOwnership ->
                    FunctionEffect ->
                    BuiltinForm ->
                    (qbitPassing : ArgumentPassing) ->
                    (parameterTypes : List TcType) ->
                    StateT TypeCheckerState (Either CheckFailure) (BuiltinForm, List ArgumentPassing, TcType)
typeQbitOperation callSpan resultByQbitOwnership builtinEffect builtinForm qbitPassing parameterTypes = do
  let operationResult =
        case (resultByQbitOwnership, qbitPassing) of
          (OwnedOnly resultForOwnedQbits, _) => resultForOwnedQbits
          (BorrowedOnly resultForBorrowedQbits, _) => resultForBorrowedQbits
          (OwnedOrBorrowed resultForOwnedQbits _, ByValue) => resultForOwnedQbits
          (OwnedOrBorrowed _ resultForBorrowedQbits, Threaded) => resultForBorrowedQbits
  let resultType =
        case operationResult of
          BitsReturned => typeOfReturnedValues (map (\_ => typeOfQbitArgumentInForm builtinForm (TcPrimitiveType TypPrimBit)) parameterTypes)
          QbitsReturned => typeOfReturnedValues parameterTypes
          UnitReturned => TcUnitType
  ignore (typeValueHeldByValue callSpan resultType)
  pure (builtinForm, map (\_ => qbitPassing) parameterTypes, TcFunctionType builtinEffect [] parameterTypes resultType)

||| A call of `measr`, `reset`, `discard` or `barrier` with one argument, which may be one
||| qbit, an array of qbits or a borrowed slice of them. Its type must be known, since it
||| decides which: while the type, or what a reference refers to, is still open, the call is
||| CannotInferType. For a builtin that takes both owned and borrowed qbits,
||| qbitPassingSelectedByArguments selects which of the two this call takes. The argument is
||| then checked against the type it must have when passed that way.
typeQbitOperationOnOneArgument : (callSpan : SourceSpan) ->
                                 ResultByQbitOwnership ->
                                 FunctionEffect ->
                                 (argument : ResolvedExpr) ->
                                 (argumentType : TcType) ->
                                 StateT TypeCheckerState (Either CheckFailure) (BuiltinForm, List ArgumentPassing, TcType)
typeQbitOperationOnOneArgument callSpan resultByQbitOwnership builtinEffect argument argumentType = do
  qbitPassing <-
    case resultByQbitOwnership of
      OwnedOnly _ => pure ByValue
      BorrowedOnly _ => pure Threaded
      OwnedOrBorrowed _ _ => qbitPassingSelectedByArguments [argumentType]
  builtinForm <- formOfArgument qbitPassing
  parameterType <- parameterTypeInForm builtinForm qbitPassing
  checkTypedQbitArgument parameterType argument argumentType
  typeQbitOperation callSpan resultByQbitOwnership builtinEffect builtinForm qbitPassing [parameterType]
  where
    -- An argument passed the wrong way, such as an owned array given to barrier, still has
    -- the form of its shape, so that the mismatch shows `&[qbit; 3]` and `[qbit; 3]`.
    formOfArgument : ArgumentPassing -> StateT TypeCheckerState (Either CheckFailure) BuiltinForm
    formOfArgument qbitPassing = do
      resolvedArgumentType <- resolveTcTypeThroughFixedVariables argumentType
      case (qbitPassing, typeBehindAllReferences resolvedArgumentType) of
        (_, TcArrayType _ arrayLength) => pure (QbitArray arrayLength)
        (Threaded, TcSliceType _) => pure QbitSlice
        (_, TcVariable GeneralTypeDomain variableId) => reportCouldNotInferOperandType variableId
        _ => pure SingleQbit

    parameterTypeInForm : BuiltinForm -> ArgumentPassing -> StateT TypeCheckerState (Either CheckFailure) TcType
    parameterTypeInForm builtinForm ByValue = typeOfQbitArgumentInForm builtinForm <$> ownedQbitOfUnknownUsage
    parameterTypeInForm builtinForm Threaded =
      pure (TcReferenceType SharedBorrow (typeOfQbitArgumentInForm builtinForm (TcPrimitiveType TypPrimQbit)))

||| `len(a)` is the number of elements of an array or a slice, behind any number of
||| references. A bare slice, as in `len(a[1..3])`, is accepted too: `len` measures its
||| operand and does not hold it. Any other operand, one of type `!` included, is
||| NotAnArrayOrSlice at the operand. `len` only reads its operand, so the operand is never
||| Threaded, not even an exclusive reference.
typeLength : FunctionEffect ->
             (measuredOperand : ResolvedExpr) ->
             (operandType : TcType) ->
             StateT TypeCheckerState (Either CheckFailure) (BuiltinForm, List ArgumentPassing, TcType)
typeLength builtinEffect measuredOperand operandType = do
  resolvedOperandType <- resolveTcTypeThroughFixedVariables operandType
  case typeBehindAllReferences resolvedOperandType of
    TcArrayType _ _ => pure ()
    TcSliceType _ => pure ()
    TcVariable GeneralTypeDomain variableId => reportCouldNotInferOperandType variableId
    _ => do
      shownOperandType <- typeToShowInError resolvedOperandType
      liftTypeError (NotAnArrayOrSlice shownOperandType measuredOperand.astInfo.span)
  pure (NoOverload, [ByValue], TcFunctionType builtinEffect [] [operandType] (TcPrimitiveType TypPrimUsize))

||| `rev(a..b)` is the range `a..b` run from its end to its start, with the same element
||| type, and reversing it again gives back `a..b`. A range without a start or an end is
||| MissingRangeEndpoint "rev", and any other operand, one of type `!` included, is
||| NotARange, both at the operand. An array is no range whatever its elements are, so `rev(a)`
||| after `let a = [];` is NotARange too, while an operand whose whole type is still open is
||| CannotInferType at that variable's report span.
typeRangeReversal : FunctionEffect ->
                    (rangeOperand : ResolvedExpr) ->
                    (operandType : TcType) ->
                    StateT TypeCheckerState (Either CheckFailure) (BuiltinForm, List ArgumentPassing, TcType)
typeRangeReversal builtinEffect rangeOperand operandType = do
  resolvedOperandType <- resolveTcTypeThroughFixedVariables operandType
  case resolvedOperandType of
    TcRangeType (BoundedRange rangeOperator) elementType => pure (reversalWithResult (TcRangeType (ReversedRange rangeOperator) elementType))
    TcRangeType (ReversedRange rangeOperator) elementType => pure (reversalWithResult (TcRangeType (BoundedRange rangeOperator) elementType))
    TcRangeType FromRange _ => liftTypeError (MissingRangeEndpoint "rev" rangeOperand.astInfo.span)
    TcRangeType (ToRange _) _ => liftTypeError (MissingRangeEndpoint "rev" rangeOperand.astInfo.span)
    TcRangeType FullRange _ => liftTypeError (MissingRangeEndpoint "rev" rangeOperand.astInfo.span)
    TcVariable GeneralTypeDomain variableId => reportCouldNotInferOperandType variableId
    _ => do
      shownOperandType <- typeToShowInError resolvedOperandType
      liftTypeError (NotARange shownOperandType rangeOperand.astInfo.span)
  where
    reversalWithResult : (reversedRangeType : TcType) -> (BuiltinForm, List ArgumentPassing, TcType)
    reversalWithResult reversedRangeType =
      (NoOverload, [ByValue], TcFunctionType builtinEffect [] [operandType] reversedRangeType)

||| The arguments of a builtin's call, as far as the traversal has checked them before
||| checkBuiltinCall applies the builtin's signature. A rule module cannot evaluate the count
||| of `qalloc(n)`. Several arguments are one qbit each, so each is checked against a type that
||| may be known before the argument is typed, as an argument of a gate is. One argument may be
||| a qbit, an array, a slice or a range, so it is only typed.
public export
data BuiltinCallArguments : Type where
  NoArgument           : BuiltinCallArguments                                                                        -- qalloc(), barrier()
  EvaluatedQbitCount   : (qbitCount : Nat) -> BuiltinCallArguments                                                   -- qalloc(3)
  OneTypedArgument     : (argument : ResolvedExpr) -> (argumentType : TcType) -> BuiltinCallArguments                -- measr(q), len(a), rev(0..n)
  CheckedQbitArguments : (qbitPassing : ArgumentPassing) -> (parameterTypes : List TcType) -> BuiltinCallArguments   -- measr(q1, q2), barrier(&q1, &q2, &q3)

||| Checks a builtin's call by the builtin's signature. It gives the form that the arguments
||| select, how each argument is passed, and the function type of this one call, such as
||| `general fn(&qbit) -> bit` for `measr(&q)`. checkBuiltinArgumentCount has accepted the
||| number of the arguments.
export
checkBuiltinCall : (callSpan : SourceSpan) ->
                   Builtin ->
                   BuiltinCallArguments ->
                   StateT TypeCheckerState (Either CheckFailure) (BuiltinForm, List ArgumentPassing, TcType)
checkBuiltinCall callSpan builtin builtinCallArguments =
  case (builtinSignature builtin, builtinCallArguments) of
    (Just (QbitAllocationSignature builtinEffect), NoArgument) => typeQbitAllocation builtinEffect Nothing
    (Just (QbitAllocationSignature builtinEffect), EvaluatedQbitCount qbitCount) => typeQbitAllocation builtinEffect (Just qbitCount)
    (Just (QbitAllocationSignature _), _) => unreachable __FILE__ {function = "checkBuiltinCall"} {reason = "the traversal evaluates the count of qalloc"}
    -- Only `barrier()`, a barrier on every qubit, has no argument. Its form is SingleQbit.
    (Just (QbitOperationSignature _ resultByQbitOwnership builtinEffect), NoArgument) =>
      typeQbitOperation callSpan resultByQbitOwnership builtinEffect SingleQbit Threaded []
    (Just (QbitOperationSignature _ resultByQbitOwnership builtinEffect), OneTypedArgument argument argumentType) =>
      typeQbitOperationOnOneArgument callSpan resultByQbitOwnership builtinEffect argument argumentType
    (Just (QbitOperationSignature _ resultByQbitOwnership builtinEffect), CheckedQbitArguments qbitPassing parameterTypes) =>
      typeQbitOperation callSpan resultByQbitOwnership builtinEffect (SelectedQbits (length parameterTypes)) qbitPassing parameterTypes
    (Just (QbitOperationSignature _ _ _), EvaluatedQbitCount _) => unreachable __FILE__ {function = "checkBuiltinCall"} {reason = "only qalloc takes a qubit count"}
    (Just (LengthSignature builtinEffect), OneTypedArgument measuredOperand operandType) => typeLength builtinEffect measuredOperand operandType
    (Just (LengthSignature _), _) => unreachable __FILE__ {function = "checkBuiltinCall"} {reason = "len has one argument, which the traversal types"}
    (Just (RangeReversalSignature builtinEffect), OneTypedArgument rangeOperand operandType) => typeRangeReversal builtinEffect rangeOperand operandType
    (Just (RangeReversalSignature _), _) => unreachable __FILE__ {function = "checkBuiltinCall"} {reason = "rev has one argument, which the traversal types"}
    (Nothing, _) => unreachable __FILE__ {function = "checkBuiltinCall"} {reason = "checkBuiltinCanBeCalledDirectly rejects a builtin without a signature"}
