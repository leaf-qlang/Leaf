module Compiler.Frontend.TypeChecker.Helper

import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.Operator

%default total

||| Check the known slice endpoints in order, then check for a backwards
||| range. Return the exclusive end when known, keeping the written end for
||| diagnostics. Pass B supplies only literal endpoints. During evaluation
||| every written endpoint is known, so only an omitted end needs a default.
export
checkSliceRangeBounds : (indexingSpan : SourceSpan) -> (rangeSpan : SourceSpan) -> (indexedLength : Nat) ->
                        (knownStart : Maybe Nat) -> RangeOperator -> (knownEnd : Maybe Nat) -> Either TypeError (Maybe Nat)
checkSliceRangeBounds indexingSpan rangeSpan indexedLength knownStart rangeOperator knownEnd = do
  for_ knownStart $ \startValue =>
    when (startValue > indexedLength) $
      Left (IndexOutOfBounds (cast startValue) indexedLength indexingSpan)
  case knownEnd of
    Nothing => Right Nothing
    Just endValue => do
      let exclusiveEnd = if rangeOperator == RangeInclusive then S endValue else endValue
      when (exclusiveEnd > indexedLength) $
        Left (IndexOutOfBounds (cast endValue) indexedLength indexingSpan)
      for_ knownStart $ \startValue =>
        when (startValue > exclusiveEnd) $
          Left (BackwardsRange (cast startValue) rangeOperator (cast endValue) rangeSpan)
      Right (Just exclusiveEnd)
