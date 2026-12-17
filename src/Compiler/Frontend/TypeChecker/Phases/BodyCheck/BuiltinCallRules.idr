module Compiler.Frontend.TypeChecker.Phases.BodyCheck.BuiltinCallRules

import Control.Monad.State
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.State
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
