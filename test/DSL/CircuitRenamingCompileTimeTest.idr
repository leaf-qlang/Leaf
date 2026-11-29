module DSL.CircuitRenamingCompileTimeTest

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

-- A local closed block cannot use the enclosing measurement's handle, even
-- when its own measurement has the same result type and context depth.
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

-- Identity renaming and empty weakening both recover an arbitrary circuit, including its result.
0 circuitIdentityLaws : (circuit : Circuit ctx n m resultType) ->
  (renameCircuitVariables Prelude.id circuit = circuit, weakenCircuit ExtendedByNothing circuit = circuit)
circuitIdentityLaws circuit = (renameCircuitIdentity circuit, weakenCircuitIdentity circuit)

-- Composing two arbitrary renamings before traversing the circuit agrees with traversing it twice.
0 successiveRenamings : (first : VariableRenaming a b) -> (second : VariableRenaming b c) ->
  (circuit : Circuit a n m resultType) ->
  renameCircuitVariables second (renameCircuitVariables first circuit) = renameCircuitVariables (second . first) circuit
successiveRenamings first second circuit = sym (renameCircuitComposition first second circuit)

-- Combining extension proofs before weakening agrees with applying the two extensions in turn.
0 successiveWeakenings : (first : ContextExtension a b) -> (second : ContextExtension b c) ->
  (circuit : Circuit a n m resultType) ->
  weakenCircuit second (weakenCircuit first circuit) = weakenCircuit (composeContextExtensions first second) circuit
successiveWeakenings first second circuit = sym (weakenCircuitComposition first second circuit)
