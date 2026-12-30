module Compiler.Frontend.TypeChecker.Phases.EffectsCheck

import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Syntax.AST

%default total

||| Pass E, which is to check effects, capabilities and attributes. It is a stub for now: it
||| accepts every program.
export
checkEffects : TypeTables -> TypedSourceFile -> Either TypeError ()
checkEffects typeTables typedSourceFile = pure ()

