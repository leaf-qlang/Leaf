module Compiler.Frontend.TypeChecker.Phases.BodyCheck.BuiltinCallRules

import Compiler.Helper
import Control.Monad.State
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Source
import Compiler.Frontend.Token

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
||| called directly; the rules that check their calls are not implemented yet.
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
