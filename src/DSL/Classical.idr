module DSL.Classical

import Control.Function
import public Data.List.Elem

%default total

public export
data ClassicalType = UnitType | BitType | BitTupleType Nat | BitArrayType Nat

public export
ClassicalContext : Type
ClassicalContext = List ClassicalType

-- `ContextExtension ctx extended` proves that `extended` is `ctx` with zero or
-- more variables bound after it, innermost first. For given contexts there is
-- at most one proof, so automatic search cannot pick a wrong one.
public export
data ContextExtension : (ctx : ClassicalContext) -> (extended : ClassicalContext) -> Type where
  ExtendedByNothing : ContextExtension ctx ctx
  ExtendedByOneMoreVariable : ContextExtension ctx extended -> ContextExtension ctx (newType :: extended)

-- A variable keeps pointing at the same value in every extension of the
-- context it was bound in: each later binding moves it out by one.
public export
variableInExtendedContext : ContextExtension ctx extended -> Elem t ctx -> Elem t extended
variableInExtendedContext ExtendedByNothing variable = variable
variableInExtendedContext (ExtendedByOneMoreVariable extension) variable =
  There (variableInExtendedContext extension variable)

public export
contextExtensionDepth : ContextExtension original extended -> Nat
contextExtensionDepth ExtendedByNothing = 0
contextExtensionDepth (ExtendedByOneMoreVariable extension) = S (contextExtensionDepth extension)

public export
composeContextExtensions : ContextExtension original middle -> ContextExtension middle extended ->
                           ContextExtension original extended
composeContextExtensions earlier ExtendedByNothing = earlier
composeContextExtensions earlier (ExtendedByOneMoreVariable later) =
  ExtendedByOneMoreVariable (composeContextExtensions earlier later)

export
0 variableExtensionRespectsComposition : (earlier : ContextExtension original middle) ->
  (later : ContextExtension middle extended) -> (variable : Elem t original) ->
  variableInExtendedContext (composeContextExtensions earlier later) variable =
    variableInExtendedContext later (variableInExtendedContext earlier variable)
variableExtensionRespectsComposition earlier ExtendedByNothing variable = Refl
variableExtensionRespectsComposition earlier (ExtendedByOneMoreVariable later) variable =
  cong There (variableExtensionRespectsComposition earlier later variable)

export
0 variableExtensionIsInjective : (extension : ContextExtension original extended) ->
  (left, right : Elem t original) ->
  variableInExtendedContext extension left = variableInExtendedContext extension right -> left = right
variableExtensionIsInjective ExtendedByNothing left right equalPositions = equalPositions
variableExtensionIsInjective (ExtendedByOneMoreVariable extension) left right equalPositions =
  variableExtensionIsInjective extension left right (injective equalPositions)

export
0 variablePositionAfterExtension : (extension : ContextExtension original extended) ->
  (variable : Elem t original) -> elemToNat (variableInExtendedContext extension variable) =
                                  contextExtensionDepth extension + elemToNat variable
variablePositionAfterExtension ExtendedByNothing variable = Refl
variablePositionAfterExtension (ExtendedByOneMoreVariable extension) variable =
  cong S (variablePositionAfterExtension extension variable)
