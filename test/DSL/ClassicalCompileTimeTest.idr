module DSL.ClassicalCompileTimeTest

-- Compile-time checks for DSL.Classical: a bound variable keeps its position
-- under context extension, and a context extension is fixed by its two
-- contexts. A broken check stops the test package from compiling; nothing runs
-- at test time.

import DSL.Classical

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
