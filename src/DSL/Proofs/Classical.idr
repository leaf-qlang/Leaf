module DSL.Proofs.Classical

import Data.List.Elem

import Control.Function
import DSL.Classical

%default total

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
