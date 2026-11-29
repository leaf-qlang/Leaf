module DSL.CircuitRenamingTest

-- Compile-time checks of context-extension facts that the ContextExtension type
-- and the definition of variableInExtendedContext in DSL.Classical already
-- enforce, so no proof in src/DSL states them. A broken check stops the test
-- package from compiling; nothing runs at test time.

import DSL.Classical

%default total

-- The two contexts determine the extension, so automatic search cannot pick a
-- wrong one. Only one value fits these contexts, even though BitType repeats.
0 onlyExtensionBetweenContexts : (extension : ContextExtension [BitType] [BitType, BitType]) ->
  extension = ExtendedByOneMoreVariable ExtendedByNothing
onlyExtensionBetweenContexts (ExtendedByOneMoreVariable ExtendedByNothing) = Refl

-- Rejects an extension with more layers than the two contexts differ in length.
failing "Mismatch between"
  extensionWithTooManyLayers : ContextExtension [BitType] [UnitType, BitType]
  extensionWithTooManyLayers = ExtendedByOneMoreVariable (ExtendedByOneMoreVariable ExtendedByNothing)

-- An empty extension leaves every variable where it is, by evaluation alone.
emptyExtensionKeepsVariable : (variable : Elem t ctx) -> variableInExtendedContext ExtendedByNothing variable = variable
emptyExtensionKeepsVariable variable = Refl
