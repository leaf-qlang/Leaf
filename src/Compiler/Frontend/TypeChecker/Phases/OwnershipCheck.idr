module Compiler.Frontend.TypeChecker.Phases.OwnershipCheck

import Data.SortedMap

import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.ASTData
import Compiler.Frontend.Syntax.AST

%default total

||| Pass C, which is to check ownership, initialization, borrows and cleanup. It is a stub for
||| now: it accepts every program and leaves every table empty.
export
checkOwnership : TypeTables -> TypedSourceFile -> Either TypeError OwnershipTables
checkOwnership typeTables typedAst = pure $ MkOwnershipTables empty empty empty empty
