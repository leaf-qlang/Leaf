||| Leaf programs with labels on names, for tests about particular occurrences
||| of names.
|||
||| A label is `@` followed by a letter and then letters, digits or
||| underscores, written right after a name or path: `x@old`,
||| `my_module::Config@path`. It labels the name or path that ends right before
||| the `@`. `@` is not a Leaf token, so a label cannot be mistaken for code.
|||
||| Labels are read only in code. Comments, strings and character literals are
||| copied unchanged, `@` included, following the lexer's rules: line comments
||| end with their line, block comments nest and may span lines, strings and
||| character literals take backslash escapes, and basis strings (`bs"..."`)
||| take none.
|||
||| The labels are removed before the program is compiled. Each label records
||| where its name or path is in the program without labels, so it can be
||| compared with the spans the compiler reports; `writtenPositionText` maps a
||| position back to the program as written, labels included, for messages.
module ScopeAndNameResolution.LabelledSource

import Compiler.Frontend.Source

import Data.List
import Data.List1
import Data.String

%default total

||| One labelled name or path. Its columns are those of the program without
||| labels, as the compiler sees it.
public export
record SourceLabel where
  constructor MkSourceLabel
  labelName    : String
  labelledText : String  -- the name or path before the `@`
  line         : Nat     -- 1-based
  startColumn  : Nat     -- 1-based column of the first character
  endColumn    : Nat     -- column after the last character

public export
Eq SourceLabel where
  firstLabel == secondLabel =
    firstLabel.labelName == secondLabel.labelName &&
    firstLabel.labelledText == secondLabel.labelledText &&
    firstLabel.line == secondLabel.line &&
    firstLabel.startColumn == secondLabel.startColumn &&
    firstLabel.endColumn == secondLabel.endColumn

public export
Show SourceLabel where
  show sourceLabel =
    "MkSourceLabel \{show sourceLabel.labelName} \{show sourceLabel.labelledText} " ++
    "\{show sourceLabel.line} \{show sourceLabel.startColumn} \{show sourceLabel.endColumn}"

public export
record LabelledSource where
  constructor MkLabelledSource
  plainSource  : String           -- the program without labels
  sourceLabels : List SourceLabel -- in source order

isNameCharacter : Char -> Bool
isNameCharacter character = isAlphaNum character || character == '_'

-- The name or path at the end of the text before a label, read backwards
-- from the `@`: name characters, and `::` between path segments.
labelledTextReversed : (textBeforeLabelReversed : List Char) -> List Char
labelledTextReversed (':' :: ':' :: earlierCharacters) = ':' :: ':' :: labelledTextReversed earlierCharacters
labelledTextReversed (character :: earlierCharacters) =
  if isNameCharacter character then character :: labelledTextReversed earlierCharacters else []
labelledTextReversed [] = []

-- What the scanner is reading. Only in code does `@` start a label.
data LexicalContext
  = InCode
  | InLineComment
  | InBlockComment Nat                            -- with the number of block comments open around this one
  | InString                                      -- `"..."` or `b"..."`, with backslash escapes
  | InBasisString                                 -- `bs"..."`, without escapes
  | InCharacterLiteral                            -- `'...'` or `b'...'`, with backslash escapes

-- Whether the code before a `"` ends with the prefix `bs` of a basis string,
-- rather than with a longer name such as `abs`.
endsWithBasisStringPrefix : (lineWithoutLabelsReversed : List Char) -> Bool
endsWithBasisStringPrefix ('s' :: 'b' :: []) = True
endsWithBasisStringPrefix ('s' :: 'b' :: characterBeforePrefix :: _) = not (isNameCharacter characterBeforePrefix)
endsWithBasisStringPrefix _ = False

-- The label whose name was just read, or why it is malformed.
completedLabel : (lineNumber : Nat) -> (lineWithoutLabelsReversed : List Char) -> (labelCharacters : List Char) -> Either String SourceLabel
completedLabel lineNumber lineWithoutLabelsReversed labelCharacters =
  let labelledCharacters = reverse (labelledTextReversed lineWithoutLabelsReversed)
      labelText = "@" ++ pack labelCharacters
      endColumn = S (length lineWithoutLabelsReversed)
  in case (labelCharacters, labelledCharacters) of
       ([], _) =>
         Left "line \{show lineNumber}: `@` must be followed by a label name"
       (_ :: _, []) =>
         Left "line \{show lineNumber}: label \{labelText} does not follow a name"
       (firstLabelCharacter :: _, _ :: _) =>
         if isAlpha firstLabelCharacter
           then Right (MkSourceLabel (pack labelCharacters) (pack labelledCharacters)
                         lineNumber (minus endColumn (length labelledCharacters)) endColumn)
           else Left "line \{show lineNumber}: label \{labelText} must start with a letter"

mutual
  -- Removes the labels from the rest of one line, starting in `context`.
  -- `lineWithoutLabelsReversed` is the line so far without labels, last
  -- character first. Returns the line without labels, its labels, and the
  -- context the next line starts in.
  removeLabelsFromLine : (lineNumber : Nat) -> LexicalContext -> (lineWithoutLabelsReversed : List Char) ->
                         (labelsReversed : List SourceLabel) -> List Char ->
                         Either String (String, List SourceLabel, LexicalContext)
  removeLabelsFromLine _ context lineWithoutLabelsReversed labelsReversed [] =
    -- Only a block comment continues on the next line.
    let nextLineContext = case context of
          InBlockComment enclosingCommentCount => InBlockComment enclosingCommentCount
          _ => InCode
    in Right (pack (reverse lineWithoutLabelsReversed), reverse labelsReversed, nextLineContext)
  removeLabelsFromLine lineNumber InCode lineWithoutLabelsReversed labelsReversed ('@' :: afterAt) =
    readLabelName lineNumber lineWithoutLabelsReversed labelsReversed [] afterAt
  removeLabelsFromLine lineNumber InCode lineWithoutLabelsReversed labelsReversed ('/' :: '/' :: rest) =
    removeLabelsFromLine lineNumber InLineComment ('/' :: '/' :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber InCode lineWithoutLabelsReversed labelsReversed ('/' :: '*' :: rest) =
    removeLabelsFromLine lineNumber (InBlockComment 0) ('*' :: '/' :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber InCode lineWithoutLabelsReversed labelsReversed ('"' :: rest) =
    let stringContext = if endsWithBasisStringPrefix lineWithoutLabelsReversed then InBasisString else InString
    in removeLabelsFromLine lineNumber stringContext ('"' :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber InCode lineWithoutLabelsReversed labelsReversed ('\'' :: rest) =
    removeLabelsFromLine lineNumber InCharacterLiteral ('\'' :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber InCode lineWithoutLabelsReversed labelsReversed (character :: rest) =
    removeLabelsFromLine lineNumber InCode (character :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber InLineComment lineWithoutLabelsReversed labelsReversed (character :: rest) =
    removeLabelsFromLine lineNumber InLineComment (character :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber (InBlockComment Z) lineWithoutLabelsReversed labelsReversed ('*' :: '/' :: rest) =
    removeLabelsFromLine lineNumber InCode ('/' :: '*' :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber (InBlockComment (S enclosingCommentCount)) lineWithoutLabelsReversed labelsReversed ('*' :: '/' :: rest) =
    removeLabelsFromLine lineNumber (InBlockComment enclosingCommentCount) ('/' :: '*' :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber (InBlockComment enclosingCommentCount) lineWithoutLabelsReversed labelsReversed ('/' :: '*' :: rest) =
    removeLabelsFromLine lineNumber (InBlockComment (S enclosingCommentCount)) ('*' :: '/' :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber (InBlockComment enclosingCommentCount) lineWithoutLabelsReversed labelsReversed (character :: rest) =
    removeLabelsFromLine lineNumber (InBlockComment enclosingCommentCount) (character :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber InString lineWithoutLabelsReversed labelsReversed ('\\' :: escapedCharacter :: rest) =
    removeLabelsFromLine lineNumber InString (escapedCharacter :: '\\' :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber InString lineWithoutLabelsReversed labelsReversed ('"' :: rest) =
    removeLabelsFromLine lineNumber InCode ('"' :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber InString lineWithoutLabelsReversed labelsReversed (character :: rest) =
    removeLabelsFromLine lineNumber InString (character :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber InBasisString lineWithoutLabelsReversed labelsReversed ('"' :: rest) =
    removeLabelsFromLine lineNumber InCode ('"' :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber InBasisString lineWithoutLabelsReversed labelsReversed (character :: rest) =
    removeLabelsFromLine lineNumber InBasisString (character :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber InCharacterLiteral lineWithoutLabelsReversed labelsReversed ('\\' :: escapedCharacter :: rest) =
    removeLabelsFromLine lineNumber InCharacterLiteral (escapedCharacter :: '\\' :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber InCharacterLiteral lineWithoutLabelsReversed labelsReversed ('\'' :: rest) =
    removeLabelsFromLine lineNumber InCode ('\'' :: lineWithoutLabelsReversed) labelsReversed rest
  removeLabelsFromLine lineNumber InCharacterLiteral lineWithoutLabelsReversed labelsReversed (character :: rest) =
    removeLabelsFromLine lineNumber InCharacterLiteral (character :: lineWithoutLabelsReversed) labelsReversed rest

  -- Reads the name of a label after its `@`, then goes on reading code.
  readLabelName : (lineNumber : Nat) -> (lineWithoutLabelsReversed : List Char) -> (labelsReversed : List SourceLabel) ->
                  (labelNameReversed : List Char) -> List Char ->
                  Either String (String, List SourceLabel, LexicalContext)
  readLabelName lineNumber lineWithoutLabelsReversed labelsReversed labelNameReversed (character :: rest) =
    if isNameCharacter character
      then readLabelName lineNumber lineWithoutLabelsReversed labelsReversed (character :: labelNameReversed) rest
      else do
        sourceLabel <- completedLabel lineNumber lineWithoutLabelsReversed (reverse labelNameReversed)
        removeLabelsFromLine lineNumber InCode lineWithoutLabelsReversed (sourceLabel :: labelsReversed) (character :: rest)
  readLabelName lineNumber lineWithoutLabelsReversed labelsReversed labelNameReversed [] = do
    sourceLabel <- completedLabel lineNumber lineWithoutLabelsReversed (reverse labelNameReversed)
    removeLabelsFromLine lineNumber InCode lineWithoutLabelsReversed (sourceLabel :: labelsReversed) []

||| Removes the labels from a labelled program, or says why a label is malformed.
export
parseLabelledSource : String -> Either String LabelledSource
parseLabelledSource labelledProgram = do
  (linesWithoutLabels, sourceLabels) <- removeLabelsFromLines 1 InCode (forget (Data.String.split (== '\n') labelledProgram))
  pure (MkLabelledSource (joinBy "\n" linesWithoutLabels) sourceLabels)
  where
    removeLabelsFromLines : (lineNumber : Nat) -> LexicalContext -> List String -> Either String (List String, List SourceLabel)
    removeLabelsFromLines _ _ [] = Right ([], [])
    removeLabelsFromLines lineNumber context (lineText :: laterLines) = do
      (lineWithoutLabels, lineLabels, nextLineContext) <- removeLabelsFromLine lineNumber context [] [] (unpack lineText)
      (laterLinesWithoutLabels, laterLabels) <- removeLabelsFromLines (S lineNumber) nextLineContext laterLines
      pure (lineWithoutLabels :: laterLinesWithoutLabels, lineLabels ++ laterLabels)

||| Whether the label's name or path has exactly this span.
export
labelCoversSpan : SourceLabel -> SourceSpan -> Bool
labelCoversSpan sourceLabel sourceSpan =
  sourceLabel.line == sourceSpan.start.line && sourceLabel.line == sourceSpan.end.line &&
  sourceLabel.startColumn == sourceSpan.start.column && sourceLabel.endColumn == sourceSpan.end.column

||| The label whose name or path has exactly this span, if any.
export
labelCovering : LabelledSource -> SourceSpan -> Maybe SourceLabel
labelCovering labelledSource sourceSpan = find (\sourceLabel => labelCoversSpan sourceLabel sourceSpan) labelledSource.sourceLabels

||| `line:column` in the program as written, labels included, of a position in
||| the program without labels. A label removed from the same line before the
||| position moves it right by the label's length.
export
writtenPositionText : LabelledSource -> SourcePos -> String
writtenPositionText labelledSource position =
  let lengthOfLabelsBefore = sum (map (\sourceLabel => S (length sourceLabel.labelName)) (filter isBefore labelledSource.sourceLabels))
  in "\{show position.line}:\{show (position.column + lengthOfLabelsBefore)}"
  where
    isBefore : SourceLabel -> Bool
    isBefore sourceLabel = sourceLabel.line == position.line && sourceLabel.endColumn <= position.column
