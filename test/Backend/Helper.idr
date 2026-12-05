module Backend.Helper

-- Expected OpenQASM 3 programs shared by the program tests in test/Backend.

import Data.String
import DSL.Angle

%default total

-- The first section of every program: the header and the standard gate library.
programHeader : List String
programHeader = ["OPENQASM 3.0;", "include \"stdgates.inc\";"]

||| The program of a one-statement circuit on a register q of the given size,
||| when the statement uses only gates that stdgates.inc defines.
export
programWithoutGateDefinitions : (registerSize : Nat) -> (gateStatement : String) -> String
programWithoutGateDefinitions registerSize gateStatement =
  unlines (programHeader ++ ["", "qubit[\{show registerSize}] q;", "", gateStatement])

||| The program of a one-statement circuit on a register q of the given size,
||| when the statement uses a gate that the program has to define.
export
programWithGateDefinition :
  (gateDefinition : String) -> (registerSize : Nat) -> (gateStatement : String) -> String
programWithGateDefinition gateDefinition registerSize gateStatement =
  unlines (programHeader ++ ["", gateDefinition, "", "qubit[\{show registerSize}] q;", "", gateStatement])

||| The 32-bit angle of the given number of quarters of π: 1 gives π/4.
export
quartersOfPiAngle32 : (quarters : Integer) -> Angle32
quartersOfPiAngle32 quarters = angleFromRawAngle ((quarters * rawAngle (the Angle32 piAngle)) `div` 4)
