module Compiler.Frontend.TypeChecker.Helper

import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.Operator

%default total

||| Checks the known slice endpoints in order, then checks for a backwards
||| range. Returns the exclusive end, or Nothing when the end is omitted or
||| unknown; a diagnostic shows the end as written. Pass B knows only the
||| endpoints written as literals. Constant evaluation knows every written
||| endpoint, so there Nothing means that the slice runs to the last element.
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
