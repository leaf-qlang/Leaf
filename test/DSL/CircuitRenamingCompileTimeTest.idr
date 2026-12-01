module DSL.CircuitRenamingCompileTimeTest

-- Compile-time checks for DSL.CircuitRenaming and DSL.Classical: a bound variable
-- keeps its position under context extension, renaming and weakening leave the
-- circuit's own bindings in place, and a context extension is fixed by its two
-- contexts. A broken check stops the test package from compiling; nothing runs at
-- test time.

import Data.Fin
import Data.Vect
import DSL.CircuitMonadicStyle
import DSL.CircuitRenaming
import DSL.Core
import DSL.Gates

%default total

-- Two occurrences of BitType retain distinct positions after an arbitrary extension.
0 extensionKeepsEqualTypedBitsApart : (extension : ContextExtension [BitType, BitType] extended) ->
  Not (variableInExtendedContext extension Here = variableInExtendedContext extension (There Here))
extensionKeepsEqualTypedBitsApart extension samePosition =
  absurd (variableExtensionIsInjective extension Here (There Here) samePosition)

-- An older bit shifts once for each new binding, regardless of the types pushed above it.
0 olderBitShiftsByTwo :
  elemToNat (variableInExtendedContext
    (the (ContextExtension [BitType, BitType] [BitArrayType 2, UnitType, BitType, BitType])
      (ExtendedByOneMoreVariable (ExtendedByOneMoreVariable ExtendedByNothing))) (There Here)) = 3
olderBitShiftsByTwo = variablePositionAfterExtension
  (the (ContextExtension [BitType, BitType] [BitArrayType 2, UnitType, BitType, BitType])
    (ExtendedByOneMoreVariable (ExtendedByOneMoreVariable ExtendedByNothing))) (There Here)

-- Swapping two equal-typed positions supplies a renaming that is more general than an extension.
swapBitPositions : VariableRenaming [BitType, BitType] [BitType, BitType]
swapBitPositions Here = There Here
swapBitPositions (There Here) = Here
swapBitPositions (There (There absent)) = absurd absent

-- Under Bind the locally measured bit stays at Here, while the two outer references swap.
swapUnderMeasurement :
  renameCircuitVariables CircuitRenamingCompileTimeTest.swapBitPositions
    (Bind (Measure {n = 1} 0) (ReturnBitTuple [Here, There Here, There (There Here)])) =
  Bind (Measure 0) (ReturnBitTuple [Here, There (There Here), There Here])
swapUnderMeasurement = Refl

-- Two nested measurements keep their own positions. Weakening shifts only the free bit in the returned array.
weakenUnderNestedMeasurements :
  weakenCircuit (the (ContextExtension [BitType] [UnitType, BitType]) (ExtendedByOneMoreVariable ExtendedByNothing))
    (Bind (Measure {n = 1} 0) (Bind (Measure 0) (ReturnBitArray [Here, There Here, There (There Here)]))) =
  Bind (Measure 0) (Bind (Measure 0) (ReturnBitArray [Here, There Here, There (There (There Here))]))
weakenUnderNestedMeasurements = Refl

-- A closed, width-changing circuit can be reused after a measurement when explicitly weakened.
reuseClosedCircuitAfterBinding : Circuit [] 1 2 BitType
reuseClosedCircuitAfterBinding = do
  saved <- measure 0
  let allocateAndFlip : Circuit [] 1 2 UnitType
      allocateAndFlip = Sequence (AllocateQubits [Zero]) (SingleGate (X 1))
  weakenCircuit (ExtendedByOneMoreVariable ExtendedByNothing) allocateAndFlip
  Return saved

-- Rejects a local closed block that uses the enclosing measurement's handle, even
-- when its own measurement has the same result type and context depth. The accepted
-- counterpart is outerMeasurementKeepsItsBinding below.
failing "ContextExtension"
  capturedByIndependentMeasurement : (outerWire, innerWire : Fin n) -> Circuit [] n n BitType
  capturedByIndependentMeasurement outerWire innerWire = do
    outer <- measure outerWire
    let closed : Circuit [] n n BitType
        closed = do
          inner <- measure innerWire
          Return outer
    weakenCircuit (ExtendedByOneMoreVariable ExtendedByNothing) closed

-- In an actual lexical descendant, the same outer name reaches across a
-- second bit binding and refers to the first measurement.
0 outerMeasurementKeepsItsBinding : (outerWire, innerWire : Fin n) ->
  the (Circuit [] n n BitType) (do outer <- measure outerWire; inner <- measure innerWire; Return outer) =
    Bind (Measure outerWire) (Bind (Measure innerWire) (Return (There Here)))
outerMeasurementKeepsItsBinding outerWire innerWire = Refl

-- Identity renaming recovers an arbitrary circuit, including its result.
0 identityRenamingRecoversCircuit : (circuit : Circuit ctx n m resultType) ->
  renameCircuitVariables Prelude.id circuit = circuit
identityRenamingRecoversCircuit circuit = renameCircuitIdentity circuit

-- Composing two arbitrary renamings before traversing the circuit agrees with traversing it twice.
0 successiveRenamings : (first : VariableRenaming a b) -> (second : VariableRenaming b c) ->
  (circuit : Circuit a n m resultType) ->
  renameCircuitVariables second (renameCircuitVariables first circuit) = renameCircuitVariables (second . first) circuit
successiveRenamings first second circuit = sym (renameCircuitComposition first second circuit)

-- The two contexts determine the extension, so automatic search cannot pick a
-- wrong one. Only one value fits these contexts, even though BitType repeats.
0 onlyExtensionBetweenContexts : (extension : ContextExtension [BitType] [BitType, BitType]) ->
  extension = ExtendedByOneMoreVariable ExtendedByNothing
onlyExtensionBetweenContexts (ExtendedByOneMoreVariable ExtendedByNothing) = Refl

-- Rejects an extension with more layers than the two contexts differ in length. Its
-- counterpart is onlyExtensionBetweenContexts.
failing "Mismatch between"
  extensionWithTooManyLayers : ContextExtension [BitType] [UnitType, BitType]
  extensionWithTooManyLayers = ExtendedByOneMoreVariable (ExtendedByOneMoreVariable ExtendedByNothing)

-- An empty extension leaves every variable where it is, by evaluation alone.
emptyExtensionKeepsVariable : (variable : Elem t ctx) -> variableInExtendedContext ExtendedByNothing variable = variable
emptyExtensionKeepsVariable variable = Refl
