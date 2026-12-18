module DSL.ClassicalCompileTimeTest

-- Compile-time checks for DSL.Classical: a bound variable keeps its position
-- under context extension, and a context extension is fixed by its two
-- contexts. A broken check stops the test package from compiling; nothing runs
-- at test time.

import DSL.Classical
import DSL.Proofs.Classical

%default total

-- Two occurrences of BitTy retain distinct positions after an arbitrary extension.
0 extensionKeepsEqualTypedBitsApart : (extension : ContextExtension [BitTy, BitTy] extended) ->
  Not (variableInExtendedContext extension Here = variableInExtendedContext extension (There Here))
extensionKeepsEqualTypedBitsApart extension samePosition =
  absurd (variableExtensionIsInjective extension Here (There Here) samePosition)

-- An older bit shifts once for each new binding, regardless of the types pushed above it.
0 olderBitShiftsByTwo :
  elemToNat (variableInExtendedContext
    (the (ContextExtension [BitTy, BitTy] [BitsTy 2, UnitTy, BitTy, BitTy])
      (ExtendedByOneMoreVariable (ExtendedByOneMoreVariable ExtendedByNothing))) (There Here)) = 3
olderBitShiftsByTwo = variablePositionAfterExtension
  (the (ContextExtension [BitTy, BitTy] [BitsTy 2, UnitTy, BitTy, BitTy])
    (ExtendedByOneMoreVariable (ExtendedByOneMoreVariable ExtendedByNothing))) (There Here)

-- The two contexts determine the extension, so automatic search cannot pick a
-- wrong one. Only one value fits these contexts, even though BitTy repeats.
0 onlyExtensionBetweenContexts : (extension : ContextExtension [BitTy] [BitTy, BitTy]) ->
  extension = ExtendedByOneMoreVariable ExtendedByNothing
onlyExtensionBetweenContexts (ExtendedByOneMoreVariable ExtendedByNothing) = Refl

-- Rejects an extension with more layers than the two contexts differ in length. Its
-- counterpart is onlyExtensionBetweenContexts.
failing "Mismatch between"
  extensionWithTooManyLayers : ContextExtension [BitTy] [UnitTy, BitTy]
  extensionWithTooManyLayers = ExtendedByOneMoreVariable (ExtendedByOneMoreVariable ExtendedByNothing)

-- An empty extension leaves every variable where it is, by evaluation alone.
emptyExtensionKeepsVariable : (variable : Elem t ctx) -> variableInExtendedContext ExtendedByNothing variable = variable
emptyExtensionKeepsVariable variable = Refl
