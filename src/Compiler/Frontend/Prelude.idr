module Compiler.Frontend.Prelude

import Derive.Finite

%default total
%language ElabReflection

||| A function that every Leaf program may call without declaring it. A user declaration
||| or a local of the same name shadows it, unlike a builtin's name, which is reserved.
public export
data PreludeFunction
  -- Classical functions
  = PreludeAbs
  | PreludeAcos
  | PreludeAsin
  | PreludeAtan
  | PreludeCeil
  | PreludeCos
  | PreludeExp
  | PreludeFloor
  | PreludeLn
  | PreludeLog2
  | PreludeLog10
  | PreludeMax
  | PreludeMin
  | PreludeParam
  | PreludePhase
  | PreludeRound
  | PreludeSin
  | PreludeSqrt
  | PreludeTan
  | PreludeTurns
  -- Quantum gates
  | PreludeGateI
  | PreludeGateX
  | PreludeGateY
  | PreludeGateZ
  | PreludeGateH
  | PreludeGateS
  | PreludeGateSDG
  | PreludeGateT
  | PreludeGateTDG
  | PreludeGateSX
  | PreludeGateSXDG
  | PreludeGateRX
  | PreludeGateRY
  | PreludeGateRZ
  | PreludeGateU
  | PreludeGateU1
  | PreludeGateU2
  | PreludeGateU3
  | PreludeGateCNOT
  | PreludeGateCX
  | PreludeGateCY
  | PreludeGateCZ
  | PreludeGateCH
  | PreludeGateCS
  | PreludeGateCSDG
  | PreludeGateCT
  | PreludeGateCTDG
  | PreludeGateCSX
  | PreludeGateCSXDG
  | PreludeGateCRX
  | PreludeGateCRY
  | PreludeGateCRZ
  | PreludeGateCU
  | PreludeGateCU1
  | PreludeGateCU2
  | PreludeGateCU3
  | PreludeGateSWAP
  | PreludeGateRXX
  | PreludeGateRYY
  | PreludeGateRZZ
  | PreludeGateRZX
  | PreludeGateCCX
  | PreludeGateCSWAP
  | PreludeGateGPHASE
  | PreludeGateP
  | PreludeGateCP

%runElab derive "PreludeFunction" [Finite]

||| Every prelude function, in the order in which PreludeFunction declares them.
export
everyPreludeFunction : List PreludeFunction
everyPreludeFunction = values

||| The name by which a program calls a prelude function.
export
preludeFunctionName : PreludeFunction -> String
preludeFunctionName preludeFunction =
  case preludeFunction of
    -- Classical functions
    PreludeAbs   => "abs"
    PreludeAcos  => "acos"
    PreludeAsin  => "asin"
    PreludeAtan  => "atan"
    PreludeCeil  => "ceil"
    PreludeCos   => "cos"
    PreludeExp   => "exp"
    PreludeFloor => "floor"
    PreludeLn    => "ln"
    PreludeLog2  => "log2"
    PreludeLog10 => "log10"
    PreludeMax   => "max"
    PreludeMin   => "min"
    PreludeParam => "Param"
    PreludePhase => "phase"
    PreludeRound => "round"
    PreludeSin   => "sin"
    PreludeSqrt  => "sqrt"
    PreludeTan   => "tan"
    PreludeTurns => "turns"
    -- Quantum gates
    PreludeGateI      => "I"
    PreludeGateX      => "X"
    PreludeGateY      => "Y"
    PreludeGateZ      => "Z"
    PreludeGateH      => "H"
    PreludeGateS      => "S"
    PreludeGateSDG    => "SDG"
    PreludeGateT      => "T"
    PreludeGateTDG    => "TDG"
    PreludeGateSX     => "SX"
    PreludeGateSXDG   => "SXDG"
    PreludeGateRX     => "RX"
    PreludeGateRY     => "RY"
    PreludeGateRZ     => "RZ"
    PreludeGateU      => "U"
    PreludeGateU1     => "U1"
    PreludeGateU2     => "U2"
    PreludeGateU3     => "U3"
    PreludeGateCNOT   => "CNOT"
    PreludeGateCX     => "CX"
    PreludeGateCY     => "CY"
    PreludeGateCZ     => "CZ"
    PreludeGateCH     => "CH"
    PreludeGateCS     => "CS"
    PreludeGateCSDG   => "CSDG"
    PreludeGateCT     => "CT"
    PreludeGateCTDG   => "CTDG"
    PreludeGateCSX    => "CSX"
    PreludeGateCSXDG  => "CSXDG"
    PreludeGateCRX    => "CRX"
    PreludeGateCRY    => "CRY"
    PreludeGateCRZ    => "CRZ"
    PreludeGateCU     => "CU"
    PreludeGateCU1    => "CU1"
    PreludeGateCU2    => "CU2"
    PreludeGateCU3    => "CU3"
    PreludeGateSWAP   => "SWAP"
    PreludeGateRXX    => "RXX"
    PreludeGateRYY    => "RYY"
    PreludeGateRZZ    => "RZZ"
    PreludeGateRZX    => "RZX"
    PreludeGateCCX    => "CCX"
    PreludeGateCSWAP  => "CSWAP"
    PreludeGateGPHASE => "GPHASE"
    PreludeGateP      => "P"
    PreludeGateCP     => "CP"
