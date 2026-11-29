module DSL.CircuitRenaming

import Data.Vect
import public DSL.Circuit
import DSL.Core
import DSL.Gates

%default total

public export
0 VariableRenaming : ClassicalContext -> ClassicalContext -> Type
VariableRenaming source target = {0 t : ClassicalType} -> Elem t source -> Elem t target

||| The variable introduced by Bind remains at Here in both contexts.
public export
liftVariableRenaming : VariableRenaming source target -> VariableRenaming (bound :: source) (bound :: target)
liftVariableRenaming rename Here = Here
liftVariableRenaming rename (There variable) = There (rename variable)

public export
renameCircuitVariables : VariableRenaming source target -> Circuit source n m t -> Circuit target n m t
renameCircuitVariables rename EmptyCircuit = EmptyCircuit
renameCircuitVariables rename (SingleGate gate) = SingleGate gate
renameCircuitVariables rename (Sequence first second) =
  Sequence (renameCircuitVariables rename first) (renameCircuitVariables rename second)
renameCircuitVariables rename (Parallel left right) =
  Parallel (renameCircuitVariables rename left) (renameCircuitVariables rename right)
renameCircuitVariables rename (AllocateQubits states) = AllocateQubits states
renameCircuitVariables rename (DiscardQubit wire) = DiscardQubit wire
renameCircuitVariables rename (Reset wire) = Reset wire
renameCircuitVariables rename (Measure wire) = Measure wire
renameCircuitVariables rename (MeasureArray wires) = MeasureArray wires
renameCircuitVariables rename (Bind value body) =
  Bind (renameCircuitVariables rename value) (renameCircuitVariables (liftVariableRenaming rename) body)
renameCircuitVariables rename (Return variable) = Return (rename variable)
renameCircuitVariables rename (ReturnBitTuple bits) = ReturnBitTuple (map rename bits)
renameCircuitVariables rename (ReturnBitArray bits) = ReturnBitArray (map rename bits)

||| Embed a previously built circuit in a context with additional outer bindings.
public export
weakenCircuit : ContextExtension source extended -> Circuit source n m t -> Circuit extended n m t
weakenCircuit extension = renameCircuitVariables (variableInExtendedContext extension)

-- State the induction hypotheses pointwise so they can be lifted under Bind.
0 liftPreservesIdentity : (rename : VariableRenaming ctx ctx) ->
  ({0 t : ClassicalType} -> (v : Elem t ctx) -> rename v = v) ->
  (v : Elem t (bound :: ctx)) -> liftVariableRenaming rename v = v
liftPreservesIdentity rename fixes Here = Refl
liftPreservesIdentity rename fixes (There v) = cong There (fixes v)

0 mapFixesEachElement : (rename : a -> a) -> ((v : a) -> rename v = v) ->
                        (values : Vect n a) -> map rename values = values
mapFixesEachElement rename fixes [] = Refl
mapFixesEachElement rename fixes (v :: rest) = cong2 (::) (fixes v) (mapFixesEachElement rename fixes rest)

0 renamingThatFixesVariablesFixesCircuit : (rename : VariableRenaming ctx ctx) ->
  ({0 t : ClassicalType} -> (v : Elem t ctx) -> rename v = v) ->
  (circuit : Circuit ctx n m t) -> renameCircuitVariables rename circuit = circuit
renamingThatFixesVariablesFixesCircuit rename fixes EmptyCircuit = Refl
renamingThatFixesVariablesFixesCircuit rename fixes (SingleGate _) = Refl
renamingThatFixesVariablesFixesCircuit rename fixes (Sequence first second) =
  cong2 Sequence (renamingThatFixesVariablesFixesCircuit rename fixes first)
                 (renamingThatFixesVariablesFixesCircuit rename fixes second)
renamingThatFixesVariablesFixesCircuit rename fixes (Parallel left right) =
  cong2 Parallel (renamingThatFixesVariablesFixesCircuit rename fixes left)
                 (renamingThatFixesVariablesFixesCircuit rename fixes right)
renamingThatFixesVariablesFixesCircuit rename fixes (AllocateQubits _) = Refl
renamingThatFixesVariablesFixesCircuit rename fixes (DiscardQubit _) = Refl
renamingThatFixesVariablesFixesCircuit rename fixes (Reset _) = Refl
renamingThatFixesVariablesFixesCircuit rename fixes (Measure _) = Refl
renamingThatFixesVariablesFixesCircuit rename fixes (MeasureArray _) = Refl
renamingThatFixesVariablesFixesCircuit rename fixes (Bind value body) =
  cong2 Bind (renamingThatFixesVariablesFixesCircuit rename fixes value)
             (renamingThatFixesVariablesFixesCircuit (liftVariableRenaming rename) (liftPreservesIdentity rename fixes) body)
renamingThatFixesVariablesFixesCircuit rename fixes (Return v) = cong Return (fixes v)
renamingThatFixesVariablesFixesCircuit rename fixes (ReturnBitTuple bits) =
  cong ReturnBitTuple (mapFixesEachElement rename fixes bits)
renamingThatFixesVariablesFixesCircuit rename fixes (ReturnBitArray bits) =
  cong ReturnBitArray (mapFixesEachElement rename fixes bits)

export
0 renameCircuitIdentity : (circuit : Circuit ctx n m t) -> renameCircuitVariables Prelude.id circuit = circuit
renameCircuitIdentity = renamingThatFixesVariablesFixesCircuit id (\v => Refl)

0 liftPreservesComposition : (first : VariableRenaming source middle) ->
  (second : VariableRenaming middle target) -> (combined : VariableRenaming source target) ->
  ({0 t : ClassicalType} -> (v : Elem t source) -> combined v = second (first v)) ->
  (v : Elem t (bound :: source)) ->
  liftVariableRenaming combined v = liftVariableRenaming second (liftVariableRenaming first v)
liftPreservesComposition first second combined agrees Here = Refl
liftPreservesComposition first second combined agrees (There v) = cong There (agrees v)

0 mapInTwoSteps : (first : a -> b) -> (second : b -> c) -> (combined : a -> c) ->
  ((v : a) -> combined v = second (first v)) -> (values : Vect n a) ->
  map combined values = map second (map first values)
mapInTwoSteps first second combined agrees [] = Refl
mapInTwoSteps first second combined agrees (v :: rest) =
  cong2 (::) (agrees v) (mapInTwoSteps first second combined agrees rest)

0 renameCircuitInTwoSteps : (first : VariableRenaming source middle) ->
  (second : VariableRenaming middle target) -> (combined : VariableRenaming source target) ->
  ({0 t : ClassicalType} -> (v : Elem t source) -> combined v = second (first v)) ->
  (circuit : Circuit source n m t) -> renameCircuitVariables combined circuit =
    renameCircuitVariables second (renameCircuitVariables first circuit)
renameCircuitInTwoSteps first second combined agrees EmptyCircuit = Refl
renameCircuitInTwoSteps first second combined agrees (SingleGate _) = Refl
renameCircuitInTwoSteps first second combined agrees (Sequence before after) =
  cong2 Sequence (renameCircuitInTwoSteps first second combined agrees before)
                 (renameCircuitInTwoSteps first second combined agrees after)
renameCircuitInTwoSteps first second combined agrees (Parallel left right) =
  cong2 Parallel (renameCircuitInTwoSteps first second combined agrees left)
                 (renameCircuitInTwoSteps first second combined agrees right)
renameCircuitInTwoSteps first second combined agrees (AllocateQubits _) = Refl
renameCircuitInTwoSteps first second combined agrees (DiscardQubit _) = Refl
renameCircuitInTwoSteps first second combined agrees (Reset _) = Refl
renameCircuitInTwoSteps first second combined agrees (Measure _) = Refl
renameCircuitInTwoSteps first second combined agrees (MeasureArray _) = Refl
renameCircuitInTwoSteps first second combined agrees (Bind value body) =
  cong2 Bind (renameCircuitInTwoSteps first second combined agrees value)
             (renameCircuitInTwoSteps (liftVariableRenaming first) (liftVariableRenaming second)
                (liftVariableRenaming combined) (liftPreservesComposition first second combined agrees) body)
renameCircuitInTwoSteps first second combined agrees (Return v) = cong Return (agrees v)
renameCircuitInTwoSteps first second combined agrees (ReturnBitTuple bits) =
  cong ReturnBitTuple (mapInTwoSteps first second combined agrees bits)
renameCircuitInTwoSteps first second combined agrees (ReturnBitArray bits) =
  cong ReturnBitArray (mapInTwoSteps first second combined agrees bits)

export
0 renameCircuitComposition : (first : VariableRenaming source middle) ->
  (second : VariableRenaming middle target) -> (circuit : Circuit source n m t) ->
  renameCircuitVariables (second . first) circuit = renameCircuitVariables second (renameCircuitVariables first circuit)
renameCircuitComposition first second = renameCircuitInTwoSteps first second (second . first) (\v => Refl)

export
0 weakenCircuitIdentity : (circuit : Circuit ctx n m t) -> weakenCircuit ExtendedByNothing circuit = circuit
weakenCircuitIdentity = renamingThatFixesVariablesFixesCircuit (variableInExtendedContext ExtendedByNothing) (\v => Refl)

export
0 weakenCircuitComposition : (first : ContextExtension source middle) ->
  (second : ContextExtension middle target) -> (circuit : Circuit source n m t) ->
  weakenCircuit (composeContextExtensions first second) circuit = weakenCircuit second (weakenCircuit first circuit)
weakenCircuitComposition first second =
  renameCircuitInTwoSteps (variableInExtendedContext first) (variableInExtendedContext second)
    (variableInExtendedContext (composeContextExtensions first second)) (variableExtensionRespectsComposition first second)
