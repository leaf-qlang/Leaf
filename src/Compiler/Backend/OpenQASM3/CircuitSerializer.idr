module Compiler.Backend.OpenQASM3.CircuitSerializer

import Control.Monad.State
import Data.Fin
import Data.String
import Data.Vect
import Compiler.Backend.OpenQASM3.UnitaryGateSerializer
import DSL.Circuit -- Circuit, ClassicalType, etc.
import DSL.Core    -- QState
import DSL.WireDeletion -- deleteAtDistinctWires

%default total

--------------------------------------------------------------------------------
-- Circuit -> OpenQASM 3 program
--
-- The program has four sections, separated by blank lines:
--   1. the OPENQASM 3.0 header and the stdgates.inc include;
--   2. the definitions of the gates the circuit uses that stdgates.inc does not
--      define, in the order of their first use;
--   3. the qubit register and, unless the result is unit, the output variable
--      that returns the circuit's result;
--   4. the circuit's statements.
--
-- Circuit wires are slots that shift as qubits are allocated, discarded or
-- placed side by side, so each wire is mapped to a qubit of the register. The
-- input wires are the register's qubits 0 to n-1. Each allocated qubit takes
-- the next unused index, and the index of a discarded qubit is never reused.
--------------------------------------------------------------------------------

-- The OpenQASM 3 variable that holds a classical result: a bit, or a bit array
-- for an array of bits. A unit result has no variable.
OpenQasmVariableFor : ClassicalType -> Type
OpenQasmVariableFor UnitTy     = ()
OpenQasmVariableFor BitTy      = String
OpenQasmVariableFor (BitsTy _) = String
OpenQasmVariableFor (AngleTy _) = String -- TODO: return an angle result

-- The OpenQASM 3 variables of the classical variables in scope, innermost first.
data OpenQasmVariablesInScope : ClassicalContext -> Type where
  Nil  : OpenQasmVariablesInScope []
  (::) : OpenQasmVariableFor t -> OpenQasmVariablesInScope ctx -> OpenQasmVariablesInScope (t :: ctx)

openQasmVariableOf : Elem t ctx -> OpenQasmVariablesInScope ctx -> OpenQasmVariableFor t
openQasmVariableOf Here (variable :: _) = variable
openQasmVariableOf (There outerVariable) (_ :: variables) = openQasmVariableOf outerVariable variables

-- A qubit of the program's qubit register, given by its index in the register.
record RegisterQubit where
  constructor MkRegisterQubit
  registerIndex : Nat

record CircuitSerializationState where
  constructor MkCircuitSerializationState
  -- The statements emitted so far, in order.
  emittedStatements : SnocList String
  -- The size of the qubit register so far; the next allocated qubit takes this index.
  qubitCount : Nat
  -- The number of bit variables declared so far; the next one is named c<count>.
  bitVariableCount : Nat
  -- The definitions that the gates used so far need, in the order of first use.
  requiredGateDefinitions : SnocList String

openQasm3ProgramHeader : List String
openQasm3ProgramHeader = ["OPENQASM 3.0;", "include \"stdgates.inc\";"]

-- The OpenQASM 3 type of an array of the given number of bits.
bitArrayType : (bitCount : Nat) -> String
bitArrayType bitCount = "bit[\{show bitCount}]"

-- The operand of the register qubit that a circuit wire holds.
wireOperand : (qubitRegisterName : String) -> (wireQubits : Vect n RegisterQubit) -> Fin n -> String
wireOperand qubitRegisterName wireQubits wire =
  qasmQubit qubitRegisterName (registerIndex (index wire wireQubits))

emitStatements : List String -> State CircuitSerializationState ()
emitStatements statements = modify { emittedStatements $= (<>< statements) }

-- Records the definition that a gate needs, unless an earlier gate needed it.
recordGateDefinition : Maybe String -> State CircuitSerializationState ()
recordGateDefinition Nothing = pure ()
recordGateDefinition (Just gateDefinition) = do
  state <- get
  unless (gateDefinition `elem` requiredGateDefinitions state) $
    put ({ requiredGateDefinitions $= (:< gateDefinition) } state)

allocateRegisterQubit : State CircuitSerializationState RegisterQubit
allocateRegisterQubit = do
  state <- get
  put ({ qubitCount $= S } state)
  pure (MkRegisterQubit (qubitCount state))

newBitVariableName : State CircuitSerializationState String
newBitVariableName = do
  state <- get
  put ({ bitVariableCount $= S } state)
  pure "c\{show (bitVariableCount state)}"

-- The gates that take |0> to the given state.
statePreparationGates : QState -> List String
statePreparationGates Zero   = []
statePreparationGates One    = ["x"]
statePreparationGates Plus   = ["h"]
statePreparationGates Minus  = ["x", "h"]
statePreparationGates PlusI  = ["h", "s"]
statePreparationGates MinusI = ["x", "h", "s"]

-- Gives each state a new register qubit. OpenQASM 3 leaves the initial state of
-- a qubit undefined, so each new qubit is reset to |0> and then prepared.
allocateRegisterQubitsInStates :
  (qubitRegisterName : String) ->
  (states : List QState) ->
  State CircuitSerializationState (Vect (length states) RegisterQubit)
allocateRegisterQubitsInStates _ [] = pure []
allocateRegisterQubitsInStates qubitRegisterName (state :: remainingStates) = do
  qubit <- allocateRegisterQubit
  let operand = qasmQubit qubitRegisterName (registerIndex qubit)
  emitStatements ["reset \{operand};"]
  emitStatements (map (\gateName => "\{gateName} \{operand};") (statePreparationGates state))
  remainingQubits <- allocateRegisterQubitsInStates qubitRegisterName remainingStates
  pure (qubit :: remainingQubits)

-- Declares a new bit array and sets its elements, in order, to the given
-- expressions. Returns the name of the array.
declareBitArray : {k : Nat} -> Vect k String -> State CircuitSerializationState String
declareBitArray {k} elementValues = do
  arrayName <- newBitVariableName
  let elementAssignments =
        zipWith (\position, value => "\{arrayName}[\{show (finToNat position)}] = \{value};")
                (allFins k) elementValues
  emitStatements ("\{bitArrayType k} \{arrayName};" :: toList elementAssignments)
  pure arrayName

-- Declares a new bit array that holds the given bit variables, in order.
-- Returns the name of the array.
copyBitVariablesIntoNewArray :
  {k : Nat} ->
  Vect k (Elem BitTy ctx) ->
  OpenQasmVariablesInScope ctx ->
  State CircuitSerializationState String
copyBitVariablesIntoNewArray bitVariables variables =
  declareBitArray (map (\bitVariable => openQasmVariableOf bitVariable variables) bitVariables)

-- TODO: the result of a subroutine call, until subroutine calls are written:
-- no variable for a unit result, and a variable that no statement declares
-- otherwise.
todoCallSubroutineResultFor : (t : ClassicalType) -> OpenQasmVariableFor t
todoCallSubroutineResultFor UnitTy      = ()
todoCallSubroutineResultFor BitTy       = "TODO_CallSubroutine_result"
todoCallSubroutineResultFor (BitsTy _)  = "TODO_CallSubroutine_result"
todoCallSubroutineResultFor (AngleTy _) = "TODO_CallSubroutine_result"

-- Emits the statements of a circuit whose input wires hold the given register
-- qubits. Returns the register qubits of the output wires and the variable that
-- holds the circuit's result.
serializeCircuit :
  {t : ClassicalType} ->
  (qubitRegisterName : String) ->
  Circuit effect ctx n m t ->
  (wireQubits : Vect n RegisterQubit) ->
  OpenQasmVariablesInScope ctx ->
  State CircuitSerializationState (Vect m RegisterQubit, OpenQasmVariableFor t)

serializeCircuit _ EmptyCircuit wireQubits _ = pure (wireQubits, ())

serializeCircuit qubitRegisterName (SingleGate gate) wireQubits _ = do
  let gateCall = unitaryToOpenQasmGateCall gate
  recordGateDefinition (gateDefinitionRequiredBy gateCall)
  emitStatements (gateCallStatements (wireOperand qubitRegisterName wireQubits) gateCall)
  pure (wireQubits, ())

serializeCircuit qubitRegisterName (Sequence first second) wireQubits variables = do
  (middleQubits, _) <- serializeCircuit qubitRegisterName first wireQubits variables
  serializeCircuit qubitRegisterName second middleQubits variables

serializeCircuit qubitRegisterName (Parallel {n1} left right) wireQubits variables = do
  let (leftQubits, rightQubits) = splitAt n1 wireQubits
  (leftOutputQubits, _) <- serializeCircuit qubitRegisterName left leftQubits variables
  (rightOutputQubits, _) <- serializeCircuit qubitRegisterName right rightQubits variables
  pure (leftOutputQubits ++ rightOutputQubits, ())

serializeCircuit qubitRegisterName (Allocate states) wireQubits _ = do
  newQubits <- allocateRegisterQubitsInStates qubitRegisterName states
  pure (wireQubits ++ newQubits, ())

serializeCircuit _ (Discard wires {distinct}) wireQubits _ =
  pure (deleteAtDistinctWires wires distinct wireQubits, ())

serializeCircuit qubitRegisterName (Reset wires) wireQubits _ = do
  emitStatements (toList (map (\wire => "reset \{wireOperand qubitRegisterName wireQubits wire};") wires))
  pure (wireQubits, ())

serializeCircuit qubitRegisterName (Measure wire) wireQubits _ = do
  bitName <- newBitVariableName
  emitStatements ["bit \{bitName} = measure \{wireOperand qubitRegisterName wireQubits wire};"]
  pure (wireQubits, bitName)

serializeCircuit qubitRegisterName (MeasureMany wires) wireQubits _ = do
  let measurements = map (\wire => "measure \{wireOperand qubitRegisterName wireQubits wire}") wires
  arrayName <- declareBitArray measurements
  pure (wireQubits, arrayName)

serializeCircuit qubitRegisterName (Bind first rest) wireQubits variables = do
  (middleQubits, firstResult) <- serializeCircuit qubitRegisterName first wireQubits variables
  serializeCircuit qubitRegisterName rest middleQubits (firstResult :: variables)

serializeCircuit _ (Return variable) wireQubits variables =
  pure (wireQubits, openQasmVariableOf variable variables)

serializeCircuit _ (ReturnBits bitVariables) wireQubits variables = do
  arrayName <- copyBitVariablesIntoNewArray bitVariables variables
  pure (wireQubits, arrayName)

-- TODO: write the def of the subroutine, once per definition, and a call of it
-- with its arguments on the given wires, whose result goes into a new variable.
serializeCircuit {t} qubitRegisterName (CallSubroutine definition arguments wires) wireQubits _ = do
  let operands = toList (map (wireOperand qubitRegisterName wireQubits) wires)
  emitStatements ["TODO_CallSubroutine \{joinBy ", " operands};"]
  -- The definition guarantees that every operand keeps its register qubit.
  pure (wireQubits, todoCallSubroutineResultFor t)

-- TODO: write the def of the subroutine, once per definition, and a call of it
-- with its arguments on the given wires. A gate modifier applies only to a
-- gate, so an inverted call needs a def of its own, whose body is the inverse
-- of the subroutine body.
serializeCircuit qubitRegisterName (CallUnitarySubroutine definition inverted arguments wires) wireQubits _ = do
  let operands = toList (map (wireOperand qubitRegisterName wireQubits) wires)
  emitStatements ["TODO_CallUnitarySubroutine \{joinBy ", " operands};"]
  -- The definition guarantees that every operand keeps its register qubit.
  pure (wireQubits, ())

-- The declaration of the output variable that returns a circuit's result. A
-- unit result is not returned.
outputDeclaration : ClassicalType -> List String
outputDeclaration UnitTy     = []
outputDeclaration BitTy      = ["output bit result;"]
outputDeclaration (BitsTy k) = ["output \{bitArrayType k} result;"]
outputDeclaration (AngleTy w) = [] -- TODO: return an angle result

-- The assignment of a circuit's result to the output variable, at the end of
-- the program.
outputAssignment : (t : ClassicalType) -> OpenQasmVariableFor t -> List String
outputAssignment UnitTy     _        = []
outputAssignment BitTy      variable = ["result = \{variable};"]
outputAssignment (BitsTy _) variable = ["result = \{variable};"]
outputAssignment (AngleTy _) variable = [] -- TODO: return an angle result

-- Puts the four sections of the program together, from the final serialization
-- state and the variable that holds the circuit's result.
assembleOpenQasm3Program :
  (qubitRegisterName : String) ->
  (t : ClassicalType) ->
  CircuitSerializationState ->
  OpenQasmVariableFor t ->
  String
assembleOpenQasm3Program qubitRegisterName t finalState result =
  let
    qubitDeclaration : List String
    qubitDeclaration =
      if qubitCount finalState == 0
        then []
        else ["qubit[\{show (qubitCount finalState)}] \{qubitRegisterName};"]

    sections : List (List String)
    sections =
      [ openQasm3ProgramHeader
      , toList (requiredGateDefinitions finalState)
      , qubitDeclaration ++ outputDeclaration t
      , toList (emittedStatements finalState) ++ outputAssignment t result
      ]
  in
    joinBy "\n\n" (map (joinBy "\n") (filter (not . null) sections)) ++ "\n"

--------------------------------------------------------------------------------
-- Public entry: Circuit -> OpenQASM 3 program
--------------------------------------------------------------------------------

-- The input wires are the register's qubits 0 to n-1, so the register starts
-- with n qubits.
public export
circuitToOpenQasm3 :
  {n : Nat} ->
  {t : ClassicalType} ->
  (qubitRegisterName : String) ->
  Circuit effect [] n m t ->
  String
circuitToOpenQasm3 {n} {t} qubitRegisterName circuit =
  let
    initialState : CircuitSerializationState
    initialState = MkCircuitSerializationState [<] n 0 [<]

    inputWireQubits : Vect n RegisterQubit
    inputWireQubits = map (MkRegisterQubit . finToNat) (allFins n)
  in
    case runState initialState (serializeCircuit qubitRegisterName circuit inputWireQubits []) of
      (finalState, (_, result)) => assembleOpenQasm3Program qubitRegisterName t finalState result
