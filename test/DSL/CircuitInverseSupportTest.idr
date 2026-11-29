module DSL.CircuitInverseSupportTest

-- Compile-time checks of inversion facts that the types in DSL.Circuit and
-- DSL.CircuitInverse already enforce, so no proof in src/DSL states them. A
-- broken check stops the test package from compiling; nothing runs at test time.

import Data.Fin
import Data.Vect
import DSL.CircuitInverse
import DSL.Core
import DSL.Gates

%default total

-- Positive repetition requires a supported body. A positive power unfolds to a
-- Sequence, whose only evidence of support carries the evidence for the body.
0 supportedPositivePowerHasSupportedBody : (count : Nat) -> (body : Circuit ctx n n UnitType) ->
  SupportsInverse (pow (S count) body) -> SupportsInverse body
supportedPositivePowerHasSupportedBody count body (InvertSequence bodySupported _) = bodySupported

-- A measurement has a result, so the type of a circuit without a result admits
-- a measurement only inside a Bind. Rejects a measurement as the first circuit
-- of a Sequence.
failing "Mismatch between: BitType and UnitType"
  measurementBeforeGateWithoutBind : Circuit [] 1 1 UnitType
  measurementBeforeGateWithoutBind = Sequence (Measure 0) (SingleGate (X 0))

-- Rejects a measurement as a branch of a Parallel composition.
failing "Mismatch between: BitType and UnitType"
  measurementBesideBranchWithoutBind : Circuit [] 2 2 UnitType
  measurementBesideBranchWithoutBind = Parallel (SingleGate (X {n = 1} 0)) (Measure {n = 1} 0)

-- Rejects an array measurement as a branch of a Parallel composition.
failing "Mismatch between: BitArrayType"
  arrayMeasurementBesideBranchWithoutBind : Circuit [] 2 2 UnitType
  arrayMeasurementBesideBranchWithoutBind = Parallel (MeasureArray {n = 1} [0]) (SingleGate (X {n = 1} 0))
