||| Helpers for the scope and name resolution tests.
|||
||| A test program is Leaf with labels on the names the test is about, such as
||| `x@old` (see LabelledSource). The entry points resolve the program and
||| report each problem as a sentence that names the labels:
|||
||| - `resolutionProblems`: the problems of a program that should resolve;
|||   `[]` when it resolves and every check below passes.
||| - `scopeTreeOf`: the scopes, declarations and references of a program
|||   that resolves, as indented text, below its problems.
||| - `resolutionErrorOf`: the error of a program that should not resolve,
|||   with each position given as a label.
|||
||| For a program that resolves, every entry point runs
||| `validateResolvedModule`, the consistency check and the label rules.
|||
||| The consistency check compares the resolver's tables with the resolved AST:
|||
||| - C1. Every resolved name has exactly one reference entry. The entry
|||   targets the symbol the AST names, has the name's span and text, and
|||   has the role and context node that the name's position implies.
||| - C2. Every reference entry belongs to a resolved name of the AST.
||| - C3. Every symbol declared in the source has exactly one declaring name
|||   in the AST, and its symbol entry, scope binding and local variable
|||   metadata agree with that name. The symbol entry and the binding have
|||   the visibility the declaration gives: public with `pub` and module-wide
|||   without it for a function or constant, lexical for a parameter or local.
|||   The binding is a declared binding, unless a later declaration of the
|||   same name in the same scope has taken it. A scope binds only names it
|||   declares, so a constant pattern binds nothing.
||| - C4. Every node of the kinds that resolution visits has a scope.
||| - C5. A node's scope is its parent node's scope or nested in it.
||| - C6. Every block has a block scope of its own, and every scope created
|||   for source code originates from a distinct node of the AST.
|||
||| The label rules:
|||
||| 1. All names with the same label resolve to the same symbol.
||| 2. Names with different labels resolve to different symbols.
||| 3. A labelled name is a resolved name.
||| 4. `@none` marks a name that must not resolve, such as a field or method
|||    name, and `@prelude` a name that resolves to the prelude symbol
|||    registered under its written name. Rules 1 and 2 do not apply to them.
|||
||| In a program that does not resolve, labels only name positions, so each
||| label marks one name.
module ScopeAndNameResolution.ResolveTestHelper

import Compiler.Frontend.Resolver.Data
import Compiler.Frontend.Resolver.ResolveScopesAndNames
import Compiler.Frontend.Resolver.Validate
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Contract
import Compiler.Frontend.Syntax.Doc
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Syntax.Pattern
import ScopeAndNameResolution.Helper
import ScopeAndNameResolution.LabelledSource
import ScopeAndNameResolution.ResolvedAstWalk

import Data.List
import Data.List1
import Data.Maybe
import Data.SnocList
import Data.SortedMap
import Data.String

%default total

--------------------------------------------------------------------------------
-- Resolution errors with labels
--------------------------------------------------------------------------------

||| A resolution error with each position given as the label of the name the
||| resolver pointed at. A position that is not exactly a labelled name with
||| the reported text is written as the reported name and its position in the
||| program as written, for example "n at 1:22". A span in another file never
||| matches a label and includes that filename in the description.
public export
data LabelledResolutionError
  = UnresolvedNameAt String
  | UnresolvedTypePathAt String
  | DuplicateDeclarationAt String String      -- the duplicate, the earlier declaration
  | InaccessibleSymbolAt String
  | BindingShadowsConstantAt String String    -- the mutable binder, the constant
  | LocalValueUsedAsConstantAt String String  -- the use, the local's declaration

public export
Eq LabelledResolutionError where
  UnresolvedNameAt firstName == UnresolvedNameAt secondName = firstName == secondName
  UnresolvedTypePathAt firstPath == UnresolvedTypePathAt secondPath = firstPath == secondPath
  DuplicateDeclarationAt firstDuplicate firstEarlier == DuplicateDeclarationAt secondDuplicate secondEarlier =
    firstDuplicate == secondDuplicate && firstEarlier == secondEarlier
  InaccessibleSymbolAt firstName == InaccessibleSymbolAt secondName = firstName == secondName
  BindingShadowsConstantAt firstBinder firstConstant == BindingShadowsConstantAt secondBinder secondConstant =
    firstBinder == secondBinder && firstConstant == secondConstant
  LocalValueUsedAsConstantAt firstUse firstLocal == LocalValueUsedAsConstantAt secondUse secondLocal =
    firstUse == secondUse && firstLocal == secondLocal
  _ == _ = False

public export
Show LabelledResolutionError where
  show (UnresolvedNameAt nameLabel) = "UnresolvedNameAt \{show nameLabel}"
  show (UnresolvedTypePathAt pathLabel) = "UnresolvedTypePathAt \{show pathLabel}"
  show (DuplicateDeclarationAt duplicateLabel earlierLabel) = "DuplicateDeclarationAt \{show duplicateLabel} \{show earlierLabel}"
  show (InaccessibleSymbolAt nameLabel) = "InaccessibleSymbolAt \{show nameLabel}"
  show (BindingShadowsConstantAt binderLabel constantLabel) = "BindingShadowsConstantAt \{show binderLabel} \{show constantLabel}"
  show (LocalValueUsedAsConstantAt useLabel localLabel) = "LocalValueUsedAsConstantAt \{show useLabel} \{show localLabel}"

-- The label of the name the resolver reported at this span. The fixture's
-- labels do not shift a position in another file.
reportedPositionLabel : LabelledSource -> (reportedName : String) -> SourceSpan -> String
reportedPositionLabel labelledSource reportedName reportedSpan =
  if reportedSpan.file /= resolutionFixtureFileName
    then "\{reportedName} at \{reportedSpan.file}:\{show reportedSpan.start.line}:\{show reportedSpan.start.column}"
    else case labelCovering labelledSource reportedSpan of
      Just sourceLabel =>
        if sourceLabel.labelledText == reportedName then sourceLabel.labelName else unlabelledPosition
      Nothing => unlabelledPosition
  where
    unlabelledPosition : String
    unlabelledPosition = "\{reportedName} at \{writtenPositionText labelledSource reportedSpan.start}"

-- Symbol IDs are left out: after a failed resolution there is no module to
-- name them from.
export
labelResolutionError : LabelledSource -> ResolutionError -> LabelledResolutionError
labelResolutionError labelledSource (UnresolvedName reportedName nameSpan) =
  UnresolvedNameAt (reportedPositionLabel labelledSource reportedName nameSpan)
labelResolutionError labelledSource (UnresolvedTypePath reportedPath pathSpan) =
  UnresolvedTypePathAt (reportedPositionLabel labelledSource reportedPath pathSpan)
labelResolutionError labelledSource (DuplicateDeclaration reportedName _ duplicateSpan earlierSpan) =
  DuplicateDeclarationAt (reportedPositionLabel labelledSource reportedName duplicateSpan)
                         (reportedPositionLabel labelledSource reportedName earlierSpan)
labelResolutionError labelledSource (InaccessibleSymbol reportedName _ nameSpan) =
  InaccessibleSymbolAt (reportedPositionLabel labelledSource reportedName nameSpan)
labelResolutionError labelledSource (BindingShadowsConstant reportedName _ binderSpan constantSpan) =
  BindingShadowsConstantAt (reportedPositionLabel labelledSource reportedName binderSpan)
                           (reportedPositionLabel labelledSource reportedName constantSpan)
labelResolutionError labelledSource (LocalValueUsedAsConstant reportedName _ useSpan localSpan) =
  LocalValueUsedAsConstantAt (reportedPositionLabel labelledSource reportedName useSpan)
                             (reportedPositionLabel labelledSource reportedName localSpan)

--------------------------------------------------------------------------------
-- Resolving labelled programs
--------------------------------------------------------------------------------

-- Lexes, parses, validates and desugars the program without labels, applies
-- `adjustSyntax`, and resolves the result.
resolveLabelledProgram : (adjustSyntax : CanonicalSourceFile -> Either String CanonicalSourceFile) -> LabelledSource ->
                         Either String (Either ResolutionError ResolvedModule)
resolveLabelledProgram adjustSyntax labelledSource = do
  canonicalSourceFile <- mapFst (\fixtureError => "the program does not compile: \{show fixtureError}")
                                (canonicalSource labelledSource.plainSource)
  adjustedSourceFile <- adjustSyntax canonicalSourceFile
  pure (resolveCanonicalSyntax adjustedSourceFile)

-- A program that resolved, with everything the checks and the scope tree read.
record ResolvedProgram where
  constructor MkResolvedProgram
  labelledSource : LabelledSource
  resolvedModule : ResolvedModule
  astContents    : ResolvedAstContents

-- Resolves a labelled program for the checks, or says why it cannot be checked.
resolvedProgramOf : (adjustSyntax : CanonicalSourceFile -> Either String CanonicalSourceFile) -> String ->
                    Either String ResolvedProgram
resolvedProgramOf adjustSyntax labelledProgram = do
  labelledSource <- parseLabelledSource labelledProgram
  resolutionResult <- resolveLabelledProgram adjustSyntax labelledSource
  case resolutionResult of
    Left resolutionError =>
      Left "the program does not resolve: \{show (labelResolutionError labelledSource resolutionError)}"
    Right resolvedModule =>
      Right (MkResolvedProgram labelledSource resolvedModule (resolvedAstContents resolvedModule.ast))

--------------------------------------------------------------------------------
-- Describing names, symbols and scopes in messages
--------------------------------------------------------------------------------

sameSpan : SourceSpan -> SourceSpan -> Bool
sameSpan firstSpan secondSpan = spanKey firstSpan == spanKey secondSpan

nodeIdText : NodeId -> String
nodeIdText nodeId = "#\{show nodeId.surfaceId}.\{show nodeId.desugarId}"

symbolKindText : SymbolKind -> String
symbolKindText SymbolLocalBinding = "local"
symbolKindText SymbolFunctionParameter = "parameter"
symbolKindText SymbolSelfReceiverParameter = "self parameter"
symbolKindText SymbolConstant = "constant"
symbolKindText SymbolFunction = "function"
symbolKindText SymbolAssociatedFunction = "associated function"
symbolKindText SymbolMethod = "method"
symbolKindText SymbolModule = "module"
symbolKindText SymbolStruct = "struct"
symbolKindText SymbolField = "field"
symbolKindText SymbolEnum = "enum"
symbolKindText SymbolEnumVariant = "enum variant"
symbolKindText SymbolQEnum = "qenum"
symbolKindText SymbolQEnumVariant = "qenum variant"

-- The words the scope tree uses for each role.
referenceRoleText : ReferenceRole -> String
referenceRoleText ValueReference = "read"
referenceRoleText AssignmentTarget = "assign"
referenceRoleText DeclarationReference = "declare"
referenceRoleText TypeReference = "type"
referenceRoleText QualifierReference = "qualifier"
referenceRoleText ImportReference = "import"
referenceRoleText ConstructorReference = "construct"
referenceRoleText PatternReference = "match"
referenceRoleText FieldReference = "field"
referenceRoleText MethodReference = "method"

scopeKindText : ScopeKind -> String
scopeKindText ModuleScope = "module"
scopeKindText FunctionScope = "function"
scopeKindText BlockScope = "block"
scopeKindText ForScope = "for"
scopeKindText MatchArmScope = "match arm"
scopeKindText ImplScope = "impl"
scopeKindText MemberScope = "member"

visibilityText : SymbolVisibility -> String
visibilityText PublicVisibility = "public"
visibilityText ModuleVisibility = "module"
visibilityText LexicalVisibility = "lexical"

bindingKindText : BindingKind -> String
bindingKindText DeclaredBinding = "declared"
bindingKindText ImportedBinding = "imported"
bindingKindText PreludeBinding = "prelude"

isDeclarationRole : ReferenceRole -> Bool
isDeclarationRole DeclarationReference = True
isDeclarationRole _ = False

originNodeId : SymbolOrigin -> Maybe NodeId
originNodeId (SourceSymbol originInfo) = Just originInfo.nodeId
originNodeId PreludeModuleSymbol = Nothing
originNodeId (PreludeSymbol _) = Nothing
originNodeId (GeneratedSymbol originInfo) = Just originInfo.nodeId

scopeOriginNodeId : ScopeOrigin -> Maybe NodeId
scopeOriginNodeId (SourceScope originInfo) = Just originInfo.nodeId
scopeOriginNodeId PreludeScope = Nothing
scopeOriginNodeId ExternalModuleScope = Nothing

-- "x@old at 1:20", or "x at 1:20" for a name without a label. Positions are
-- those of the program as written in the test.
nameDescription : LabelledSource -> String -> SourceSpan -> String
nameDescription labelledSource nameText nameSpan =
  let labelSuffix = maybe "" (\sourceLabel => "@" ++ sourceLabel.labelName) (labelCovering labelledSource nameSpan)
  in "\{nameText}\{labelSuffix} at \{writtenPositionText labelledSource nameSpan.start}"

occurrenceDescription : ResolvedProgram -> ResolvedNameOccurrence -> String
occurrenceDescription program occurrence = nameDescription program.labelledSource occurrence.nameText occurrence.nameInfo.span

scopeDescription : ResolvedProgram -> ScopeId -> String
scopeDescription program scopeId = case lookup scopeId program.resolvedModule.scopeTables.scopes of
  Just scopeInfo => "the \{scopeKindText scopeInfo.kind} scope #\{show scopeId.id}"
  Nothing => "scope #\{show scopeId.id}, which has no scope entry"

isConstantSymbol : ResolvedProgram -> SymbolId -> Bool
isConstantSymbol program symbolId = case map (.symbolKind) (lookup symbolId program.resolvedModule.scopeTables.symbols) of
  Just SymbolConstant => True
  _ => False

isPreludeSymbol : ResolvedProgram -> SymbolId -> Bool
isPreludeSymbol program symbolId = case map (.origin) (lookup symbolId program.resolvedModule.scopeTables.symbols) of
  Just (PreludeSymbol _) => True
  _ => False

-- Whether the name declares its target. A parameter name that resolves to a
-- constant is a constant pattern instead.
isDeclaringName : ResolvedProgram -> ResolvedNameOccurrence -> Bool
isDeclaringName program occurrence = case occurrence.namePosition of
  FunctionNamePosition _ => True
  ConstantNamePosition _ => True
  ParameterNamePosition _ => not (isConstantSymbol program occurrence.targetSymbol)
  BinderNamePosition _ => True
  ConstantPatternPosition => False
  ValuePosition => False
  AssignedNamePosition => False

declaringOccurrence : ResolvedProgram -> SymbolId -> Maybe ResolvedNameOccurrence
declaringOccurrence program symbolId =
  find (\occurrence => occurrence.targetSymbol == symbolId && isDeclaringName program occurrence) program.astContents.resolvedNames

--------------------------------------------------------------------------------
-- Labels of resolved names
--------------------------------------------------------------------------------

isReservedLabel : String -> Bool
isReservedLabel labelName = labelName == "none" || labelName == "prelude"

-- The resolved name a label marks, if it marks one.
labelledOccurrence : ResolvedProgram -> SourceLabel -> Maybe ResolvedNameOccurrence
labelledOccurrence program sourceLabel =
  find (\occurrence => labelCoversSpan sourceLabel occurrence.nameInfo.span) program.astContents.resolvedNames

ordinaryLabelNames : ResolvedProgram -> List String
ordinaryLabelNames program = nub (filter (not . isReservedLabel) (map (.labelName) program.labelledSource.sourceLabels))

-- The symbol a label stands for: the target of its first declaring name, or
-- of its first resolved name if none of its names declares anything.
labelSymbol : ResolvedProgram -> String -> Maybe SymbolId
labelSymbol program labelName =
  let labelledOccurrences = mapMaybe (labelledOccurrence program)
                              (filter (\sourceLabel => sourceLabel.labelName == labelName) program.labelledSource.sourceLabels)
  in map (.targetSymbol) (find (isDeclaringName program) labelledOccurrences <|> head' labelledOccurrences)

symbolLabel : ResolvedProgram -> SymbolId -> Maybe String
symbolLabel program symbolId = find (\labelName => labelSymbol program labelName == Just symbolId) (ordinaryLabelNames program)

-- The symbol's name with its label, if it has one: "x@old".
labelledSymbolName : ResolvedProgram -> ResolvedSymbolInfo -> String
labelledSymbolName program symbolInfo = symbolInfo.declaredName ++ maybe "" ("@" ++) (symbolLabel program symbolInfo.symbolId)

-- "y@old (declared at 1:15)", "abs (prelude)", or "the source module", whose
-- symbol has no name.
symbolDescription : ResolvedProgram -> SymbolId -> String
symbolDescription program symbolId =
  if symbolId == program.resolvedModule.rootSymbolId then "the source module" else
  case lookup symbolId program.resolvedModule.scopeTables.symbols of
  Nothing => "symbol #\{show symbolId.id}, which has no symbol entry"
  Just symbolInfo => case symbolInfo.origin of
    PreludeSymbol _ => "\{symbolInfo.declaredName} (prelude)"
    _ => case declaringOccurrence program symbolId of
      Just declaration =>
        "\{labelledSymbolName program symbolInfo} (declared at \{writtenPositionText program.labelledSource declaration.nameInfo.span.start})"
      Nothing => labelledSymbolName program symbolInfo

labelRuleProblems : ResolvedProgram -> List String
labelRuleProblems program =
  concatMap labelledNameProblems program.labelledSource.sourceLabels ++
  concatMap sameLabelProblems (ordinaryLabelNames program) ++
  concatMap differentLabelProblem (pairsOfLabels labelSymbols)
  where
    labelledNameText : SourceLabel -> String
    labelledNameText sourceLabel =
      "label \{sourceLabel.labelName}: \{sourceLabel.labelledText} at " ++
      writtenPositionText program.labelledSource (MkSourcePos sourceLabel.line sourceLabel.startColumn)

    -- Rules 3 and 4.
    labelledNameProblems : SourceLabel -> List String
    labelledNameProblems sourceLabel = case (sourceLabel.labelName, labelledOccurrence program sourceLabel) of
      ("none", Nothing) => []
      ("none", Just occurrence) =>
        ["\{labelledNameText sourceLabel} resolves to \{symbolDescription program occurrence.targetSymbol}"]
      (_, Nothing) => ["\{labelledNameText sourceLabel} is not a resolved name"]
      -- A symbol outside the prelude is reported once: it cannot be the registered binding either.
      ("prelude", Just occurrence) =>
        if isPreludeSymbol program occurrence.targetSymbol
          then problemUnless (map (.target) (preludeBindingNamed sourceLabel.labelledText program.resolvedModule) == Just occurrence.targetSymbol)
                 "\{labelledNameText sourceLabel} does not resolve to the prelude binding registered as \{show sourceLabel.labelledText}"
          else ["\{labelledNameText sourceLabel} resolves to \{symbolDescription program occurrence.targetSymbol}, not to a prelude symbol"]
      (_, Just _) => []

    -- Rule 1.
    sameLabelProblems : String -> List String
    sameLabelProblems labelName = case labelSymbol program labelName of
      Nothing => []
      Just expectedSymbol => concatMap (labelledNameMismatch expectedSymbol)
                               (filter (\sourceLabel => sourceLabel.labelName == labelName) program.labelledSource.sourceLabels)
      where
        labelledNameMismatch : SymbolId -> SourceLabel -> List String
        labelledNameMismatch expectedSymbol sourceLabel = case labelledOccurrence program sourceLabel of
          Nothing => []
          Just occurrence =>
            problemUnless (occurrence.targetSymbol == expectedSymbol)
              ("\{labelledNameText sourceLabel} resolves to \{symbolDescription program occurrence.targetSymbol}, " ++
               "not to \{symbolDescription program expectedSymbol}")

    labelSymbols : List (String, SymbolId)
    labelSymbols = mapMaybe (\labelName => map (\symbolId => (labelName, symbolId)) (labelSymbol program labelName))
                            (ordinaryLabelNames program)

    pairsOfLabels : List (String, SymbolId) -> List ((String, SymbolId), (String, SymbolId))
    pairsOfLabels [] = []
    pairsOfLabels (firstLabel :: laterLabels) = map (\laterLabel => (firstLabel, laterLabel)) laterLabels ++ pairsOfLabels laterLabels

    -- Rule 2.
    differentLabelProblem : ((String, SymbolId), (String, SymbolId)) -> List String
    differentLabelProblem ((firstLabelName, firstSymbol), (secondLabelName, secondSymbol)) =
      problemUnless (firstSymbol /= secondSymbol)
        "labels \{firstLabelName} and \{secondLabelName} name the same symbol, \{symbolDescription program firstSymbol}"

--------------------------------------------------------------------------------
-- The consistency check
--------------------------------------------------------------------------------

uncoveredConstructProblems : ResolvedProgram -> List String
uncoveredConstructProblems program = map uncoveredConstructProblem program.astContents.uncoveredConstructs
  where
    uncoveredConstructProblem : (AstInfo, String) -> String
    uncoveredConstructProblem (constructInfo, constructDescription) =
      "the consistency check does not cover \{constructDescription} yet (at \{writtenPositionText program.labelledSource constructInfo.span.start})"

expectedReferenceRole : ResolvedProgram -> ResolvedNameOccurrence -> ReferenceRole
expectedReferenceRole program occurrence = case occurrence.namePosition of
  FunctionNamePosition _ => DeclarationReference
  ConstantNamePosition _ => DeclarationReference
  ParameterNamePosition _ => if isConstantSymbol program occurrence.targetSymbol then PatternReference else DeclarationReference
  BinderNamePosition _ => DeclarationReference
  ConstantPatternPosition => PatternReference
  ValuePosition => ValueReference
  AssignedNamePosition => AssignmentTarget

contextNodeDescription : NamePosition -> String
contextNodeDescription (FunctionNamePosition _) = "item"
contextNodeDescription (ConstantNamePosition _) = "item"
contextNodeDescription (ParameterNamePosition _) = "parameter"
contextNodeDescription (BinderNamePosition _) = "pattern"
contextNodeDescription ConstantPatternPosition = "pattern"
contextNodeDescription ValuePosition = "expression"
contextNodeDescription AssignedNamePosition = "assignment target"

-- C1.
referenceEntryProblems : ResolvedProgram -> List String
referenceEntryProblems program = concatMap occurrenceProblems program.astContents.resolvedNames
  where
    entryProblems : ResolvedNameOccurrence -> SymbolReference -> List String
    entryProblems occurrence reference =
      let describedName = occurrenceDescription program occurrence
          expectedRole = expectedReferenceRole program occurrence
      in problemUnless (reference.target == occurrence.targetSymbol)
           ("the reference entry of \{describedName} targets \{symbolDescription program reference.target}, " ++
            "but the AST names \{symbolDescription program occurrence.targetSymbol}") ++
         problemUnless (sameSpan reference.occurrence.span occurrence.nameInfo.span)
           "the reference entry of \{describedName} records the span of \{nameDescription program.labelledSource reference.writtenName reference.occurrence.span}" ++
         problemUnless (reference.writtenName == occurrence.nameText)
           "the reference entry of \{describedName} records the written name \{show reference.writtenName}" ++
         problemUnless (referenceRoleText reference.role == referenceRoleText expectedRole)
           "the reference entry of \{describedName} has the role \{referenceRoleText reference.role}; the name's position needs \{referenceRoleText expectedRole}" ++
         problemUnless (reference.contextNode == occurrence.contextInfo.nodeId)
           ("the reference entry of \{describedName} records the context node \{nodeIdText reference.contextNode}, " ++
            "not the \{contextNodeDescription occurrence.namePosition} \{nodeIdText occurrence.contextInfo.nodeId} that contains the name")

    occurrenceProblems : ResolvedNameOccurrence -> List String
    occurrenceProblems occurrence =
      case filter (\reference => reference.occurrence.nodeId == occurrence.nameInfo.nodeId) (allReferences program.resolvedModule) of
        [] => ["\{occurrenceDescription program occurrence} has no reference entry"]
        [reference] => entryProblems occurrence reference
        references => ["\{occurrenceDescription program occurrence} has \{show (length references)} reference entries"]

-- C2.
strayReferenceProblems : ResolvedProgram -> List String
strayReferenceProblems program = concatMap strayReferenceProblem (allReferences program.resolvedModule)
  where
    strayReferenceProblem : SymbolReference -> List String
    strayReferenceProblem reference =
      problemUnless (any (\occurrence => occurrence.nameInfo.nodeId == reference.occurrence.nodeId) program.astContents.resolvedNames)
        ("a reference entry (\{referenceRoleText reference.role}) for " ++
         "\{nameDescription program.labelledSource reference.writtenName reference.occurrence.span} belongs to no resolved name of the AST")

declaredSymbolKind : NamePosition -> Maybe SymbolKind
declaredSymbolKind (FunctionNamePosition _) = Just SymbolFunction
declaredSymbolKind (ConstantNamePosition _) = Just SymbolConstant
declaredSymbolKind (ParameterNamePosition _) = Just SymbolFunctionParameter
declaredSymbolKind (BinderNamePosition _) = Just SymbolLocalBinding
declaredSymbolKind ConstantPatternPosition = Nothing
declaredSymbolKind ValuePosition = Nothing
declaredSymbolKind AssignedNamePosition = Nothing

-- The visibility of a declaration's symbol entry and binding: public with
-- `pub` and module-wide without it for a function or constant, lexical for a
-- parameter or local.
declaredVisibility : NamePosition -> Maybe SymbolVisibility
declaredVisibility (FunctionNamePosition (Just VisibilityPublic)) = Just PublicVisibility
declaredVisibility (FunctionNamePosition Nothing) = Just ModuleVisibility
declaredVisibility (ConstantNamePosition (Just VisibilityPublic)) = Just PublicVisibility
declaredVisibility (ConstantNamePosition Nothing) = Just ModuleVisibility
declaredVisibility (ParameterNamePosition _) = Just LexicalVisibility
declaredVisibility (BinderNamePosition _) = Just LexicalVisibility
declaredVisibility ConstantPatternPosition = Nothing
declaredVisibility ValuePosition = Nothing
declaredVisibility AssignedNamePosition = Nothing

-- The `mut` written on a parameter or local; Nothing for other names.
writtenMutability : NamePosition -> Maybe (Maybe Mutability)
writtenMutability (ParameterNamePosition mutability) = Just mutability
writtenMutability (BinderNamePosition mutability) = Just mutability
writtenMutability _ = Nothing

-- The symbol entry of a function or constant records its item as origin; that
-- of a parameter or local records its name.
expectedOrigin : ResolvedNameOccurrence -> AstInfo
expectedOrigin occurrence = case occurrence.namePosition of
  FunctionNamePosition _ => occurrence.contextInfo
  ConstantNamePosition _ => occurrence.contextInfo
  _ => occurrence.nameInfo

-- C3.
declarationProblems : ResolvedProgram -> List String
declarationProblems program =
  concatMap declaringNameProblems declaringNames ++
  concatMap declarationCountProblems sourceSymbols ++
  concatMap scopeBindingProblems (SortedMap.toList scopeTables.scopes)
  where
    scopeTables : ScopeTables
    scopeTables = program.resolvedModule.scopeTables

    declaringNames : List ResolvedNameOccurrence
    declaringNames = filter (isDeclaringName program) program.astContents.resolvedNames

    sourceSymbols : List ResolvedSymbolInfo
    sourceSymbols = filter isDeclaredInSource (map snd (SortedMap.toList scopeTables.symbols))
      where
        isDeclaredInSource : ResolvedSymbolInfo -> Bool
        isDeclaredInSource symbolInfo = case symbolInfo.origin of
          SourceSymbol _ => symbolInfo.symbolId /= program.resolvedModule.rootSymbolId
          _ => False

    -- Whether `bindingTarget` is declared after `symbolInfo` in the scope that
    -- declares both: a later declaration of the same name took the binding.
    isLaterDeclarationInSameScope : ResolvedSymbolInfo -> SymbolId -> Bool
    isLaterDeclarationInSameScope symbolInfo bindingTarget =
      case lookup symbolInfo.declaringScope scopeTables.scopes of
        Nothing => False
        Just scopeInfo => case break (== symbolInfo.symbolId) (scopeInfo.declaredSymbolsInOrder <>> []) of
          (_, _ :: laterDeclaredSymbols) => elem bindingTarget laterDeclaredSymbols
          (_, []) => False

    bindingProblems : ResolvedNameOccurrence -> ResolvedSymbolInfo -> List String
    bindingProblems occurrence symbolInfo =
      case lookup symbolInfo.declaringScope scopeTables.scopes >>= \scopeInfo => lookup occurrence.nameText scopeInfo.valueBindings of
        Nothing => ["the declaring scope of \{occurrenceDescription program occurrence} has no binding for \{show occurrence.nameText}"]
        Just scopeBinding =>
          let describedName = occurrenceDescription program occurrence
              expectedVisibilityText = maybe "?" visibilityText (declaredVisibility occurrence.namePosition)
          in if scopeBinding.target /= occurrence.targetSymbol
               then problemUnless (isLaterDeclarationInSameScope symbolInfo scopeBinding.target)
                      ("the binding of \{describedName} names \{symbolDescription program scopeBinding.target}, " ++
                       "which is not a later declaration in the same scope")
               else problemUnless (map spanKey scopeBinding.introducedAt == Just (spanKey occurrence.nameInfo.span))
                      "the binding of \{describedName} does not record the name as where it was introduced" ++
                    problemUnless (scopeBinding.writtenName == occurrence.nameText)
                      "the binding of \{describedName} records the written name \{show scopeBinding.writtenName}" ++
                    problemUnless (case scopeBinding.bindingKind of DeclaredBinding => True; _ => False)
                      "the binding of \{describedName} is \{bindingKindText scopeBinding.bindingKind}; a declaration makes a declared binding" ++
                    problemUnless (visibilityText scopeBinding.bindingVisibility == expectedVisibilityText)
                      "the binding of \{describedName} has \{visibilityText scopeBinding.bindingVisibility} visibility; the declaration needs \{expectedVisibilityText}"

    localMetadataProblems : ResolvedNameOccurrence -> List String
    localMetadataProblems occurrence = case writtenMutability occurrence.namePosition of
      Nothing => []
      Just mutability => case lookup occurrence.targetSymbol scopeTables.localVarsMeta of
        Nothing => ["\{occurrenceDescription program occurrence} has no local variable metadata"]
        Just localQualifiers => case (mutability, localQualifiers.mutability) of
          (Nothing, ImmutableVariable) => []
          (Just Mutable, MutableVariable) => []
          (Nothing, MutableVariable) =>
            ["the local variable metadata of \{occurrenceDescription program occurrence} records a `mut` that the program does not write"]
          (Just Mutable, ImmutableVariable) =>
            ["the local variable metadata of \{occurrenceDescription program occurrence} does not record the written `mut`"]

    declaringNameProblems : ResolvedNameOccurrence -> List String
    declaringNameProblems occurrence = case lookup occurrence.targetSymbol scopeTables.symbols of
      Nothing => ["\{occurrenceDescription program occurrence} declares symbol #\{show occurrence.targetSymbol.id}, which has no symbol entry"]
      Just symbolInfo =>
        let describedName = occurrenceDescription program occurrence
            expectedKindText = maybe "?" symbolKindText (declaredSymbolKind occurrence.namePosition)
            expectedVisibilityText = maybe "?" visibilityText (declaredVisibility occurrence.namePosition)
        in problemUnless (symbolKindText symbolInfo.symbolKind == expectedKindText)
             "the symbol entry of \{describedName} has the kind \{symbolKindText symbolInfo.symbolKind}; the name declares a \{expectedKindText}" ++
           problemUnless (symbolInfo.declaredName == occurrence.nameText)
             "the symbol entry of \{describedName} records the name \{show symbolInfo.declaredName}" ++
           problemUnless (Just symbolInfo.declaringScope == lookup occurrence.nameInfo.nodeId scopeTables.nodeScopes)
             "the symbol entry of \{describedName} records \{scopeDescription program symbolInfo.declaringScope} as declaring scope, not the name's scope" ++
           problemUnless (symbolInfo.declaringModule == program.resolvedModule.rootSymbolId)
             "the symbol entry of \{describedName} records \{symbolDescription program symbolInfo.declaringModule} as declaring module, not the source module" ++
           problemUnless (visibilityText symbolInfo.visibility == expectedVisibilityText)
             "the symbol entry of \{describedName} has \{visibilityText symbolInfo.visibility} visibility; the declaration needs \{expectedVisibilityText}" ++
           problemUnless (isExpectedOrigin symbolInfo.origin)
             "the symbol entry of \{describedName} records the wrong origin" ++
           bindingProblems occurrence symbolInfo ++
           localMetadataProblems occurrence
      where
        isExpectedOrigin : SymbolOrigin -> Bool
        isExpectedOrigin (SourceSymbol originInfo) =
          originInfo.nodeId == (expectedOrigin occurrence).nodeId && sameSpan originInfo.span (expectedOrigin occurrence).span
        isExpectedOrigin PreludeModuleSymbol = False
        isExpectedOrigin (PreludeSymbol _) = False
        isExpectedOrigin (GeneratedSymbol _) = False

    -- A scope created for source code binds only names it declares: a
    -- constant pattern, for example, binds nothing.
    scopeBindingProblems : (ScopeId, ScopeInfo) -> List String
    scopeBindingProblems (scopeId, scopeInfo) = case scopeInfo.origin of
      SourceScope _ => concatMap bindingProblem (SortedMap.toList scopeInfo.valueBindings)
      PreludeScope => []
      ExternalModuleScope => []
      where
        bindingProblem : (String, ScopeBinding) -> List String
        bindingProblem (boundName, scopeBinding) =
          problemUnless (map (.declaringScope) (lookup scopeBinding.target scopeTables.symbols) == Just scopeId)
            "\{scopeDescription program scopeId} binds \{show boundName} to \{symbolDescription program scopeBinding.target}, which it does not declare"

    declarationCountProblems : ResolvedSymbolInfo -> List String
    declarationCountProblems symbolInfo =
      case length (filter (\occurrence => occurrence.targetSymbol == symbolInfo.symbolId) declaringNames) of
        1 => []
        0 => let originPosition = case symbolInfo.origin of
                   SourceSymbol originInfo => " (origin at \{writtenPositionText program.labelledSource originInfo.span.start})"
                   _ => ""
             in ["the \{symbolKindText symbolInfo.symbolKind} \{symbolInfo.declaredName}\{originPosition} has no declaring name in the AST"]
        declaringNameCount => ["\{symbolDescription program symbolInfo.symbolId} is declared by \{show declaringNameCount} names"]

-- Whether `scopeId` is `enclosingScopeId` or a scope nested in it. The walk up
-- the parent chain is bounded by the number of scopes, in case it has a cycle.
isSameOrNestedScope : ScopeTables -> (scopeId : ScopeId) -> (enclosingScopeId : ScopeId) -> Bool
isSameOrNestedScope scopeTables scopeId enclosingScopeId = climb (length (SortedMap.toList scopeTables.scopes)) scopeId
  where
    climb : Nat -> ScopeId -> Bool
    climb remainingSteps currentScopeId =
      if currentScopeId == enclosingScopeId then True else
        case remainingSteps of
          Z => False
          S stepsAfterThis => case lookup currentScopeId scopeTables.scopes >>= (.parent) of
            Nothing => False
            Just parentScopeId => climb stepsAfterThis parentScopeId

-- C4 and C5.
nodeScopeProblems : ResolvedProgram -> List String
nodeScopeProblems program = concatMap scopedNodeProblems program.astContents.scopedNodes
  where
    scopeTables : ScopeTables
    scopeTables = program.resolvedModule.scopeTables

    scopedNodeProblems : ScopedNode -> List String
    scopedNodeProblems scopedNode =
      let nodePosition = writtenPositionText program.labelledSource scopedNode.nodeInfo.span.start
      in case lookup scopedNode.nodeInfo.nodeId scopeTables.nodeScopes of
           Nothing => ["the \{scopedNode.nodeDescription} at \{nodePosition} has no scope"]
           Just nodeScope => case scopedNode.parentNodeId >>= \parentNodeId => lookup parentNodeId scopeTables.nodeScopes of
             -- The source file has no parent, and a parent without a scope is reported on its own.
             Nothing => []
             Just parentScope =>
               problemUnless (isSameOrNestedScope scopeTables nodeScope parentScope)
                 ("the \{scopedNode.nodeDescription} at \{nodePosition} is in \{scopeDescription program nodeScope}, " ++
                  "which is neither its parent's scope, \{scopeDescription program parentScope}, nor nested in it")

-- C6.
blockScopeProblems : ResolvedProgram -> List String
blockScopeProblems program =
  concatMap blockProblems program.astContents.blocks ++ concatMap originProblems sourceScopes
  where
    scopeTables : ScopeTables
    scopeTables = program.resolvedModule.scopeTables

    blockProblems : AstInfo -> List String
    blockProblems blockInfo = case lookup blockInfo.nodeId scopeTables.nodeScopes of
      -- C4 reports a block without a scope.
      Nothing => []
      Just blockScopeId =>
        let hasOwnBlockScope = case lookup blockScopeId scopeTables.scopes of
              Just scopeInfo => case scopeInfo.kind of
                BlockScope => scopeOriginNodeId scopeInfo.origin == Just blockInfo.nodeId
                _ => False
              Nothing => False
        in problemUnless hasOwnBlockScope
             "the block at \{writtenPositionText program.labelledSource blockInfo.span.start} is in \{scopeDescription program blockScopeId}, not in a block scope of its own"

    sourceScopes : List (ScopeId, NodeId)
    sourceScopes = mapMaybe (\(scopeId, scopeInfo) => map (\originId => (scopeId, originId)) (scopeOriginNodeId scopeInfo.origin))
                            (SortedMap.toList scopeTables.scopes)

    originProblems : (ScopeId, NodeId) -> List String
    originProblems (scopeId, originId) =
      problemUnless (any (\scopedNode => scopedNode.nodeInfo.nodeId == originId) program.astContents.scopedNodes)
        "\{scopeDescription program scopeId} originates from the node \{nodeIdText originId}, which is not in the AST" ++
      problemUnless (all (\(otherScopeId, otherOriginId) => otherScopeId == scopeId || otherOriginId /= originId) sourceScopes)
        "\{scopeDescription program scopeId} shares its origin node \{nodeIdText originId} with another scope"

consistencyProblems : ResolvedProgram -> List String
consistencyProblems program =
  uncoveredConstructProblems program ++
  referenceEntryProblems program ++
  strayReferenceProblems program ++
  declarationProblems program ++
  nodeScopeProblems program ++
  blockScopeProblems program

-- What validateResolvedModule reports, then the consistency check, then the label rules.
programProblems : ResolvedProgram -> List String
programProblems program =
  map (\invariantError => "the resolved module is invalid: \{show invariantError}") (validateResolvedModule program.resolvedModule) ++
  consistencyProblems program ++
  labelRuleProblems program

--------------------------------------------------------------------------------
-- The scope tree
--------------------------------------------------------------------------------

scopeHeader : ResolvedProgram -> ScopeInfo -> String
scopeHeader program scopeInfo = case scopeInfo.kind of
  ModuleScope => "[module]"
  FunctionScope => "[function \{functionName}]"
  BlockScope => "[block]"
  ForScope => "[for]"
  MatchArmScope => "[match arm]"
  ImplScope => "[impl]"
  MemberScope => "[member]"
  where
    -- The function whose symbol entry has the same origin node as the scope.
    functionName : String
    functionName =
      let originSymbols = filter (\symbolInfo => isJust (originNodeId symbolInfo.origin) && originNodeId symbolInfo.origin == scopeOriginNodeId scopeInfo.origin)
                                 (map snd (SortedMap.toList program.resolvedModule.scopeTables.symbols))
      in maybe "?" (.declaredName) (head' originSymbols)

-- "pub function f", "local mut x@x", "local y@first (shadowed)".
declarationLines : ResolvedProgram -> ScopeInfo -> List String
declarationLines program scopeInfo = mapMaybe declarationLine (scopeInfo.declaredSymbolsInOrder <>> [])
  where
    visibilityWords : ResolvedSymbolInfo -> List String
    visibilityWords symbolInfo = case symbolInfo.visibility of
      PublicVisibility => ["pub"]
      _ => []

    mutabilityWords : ResolvedSymbolInfo -> List String
    mutabilityWords symbolInfo = case map (.mutability) (lookup symbolInfo.symbolId program.resolvedModule.scopeTables.localVarsMeta) of
      Just MutableVariable => ["mut"]
      _ => []

    -- A later declaration in the same scope took the name.
    shadowedWords : ResolvedSymbolInfo -> List String
    shadowedWords symbolInfo = case lookup symbolInfo.declaredName scopeInfo.valueBindings of
      Just scopeBinding => if scopeBinding.target == symbolInfo.symbolId then [] else ["(shadowed)"]
      Nothing => []

    declarationLine : SymbolId -> Maybe String
    declarationLine symbolId = case lookup symbolId program.resolvedModule.scopeTables.symbols of
      Nothing => Just "symbol #\{show symbolId.id}, which has no symbol entry"
      Just symbolInfo => case symbolInfo.origin of
        PreludeModuleSymbol => Nothing
        PreludeSymbol _ => Nothing
        _ => Just (unwords (visibilityWords symbolInfo ++ [symbolKindText symbolInfo.symbolKind] ++ mutabilityWords symbolInfo ++
                            [labelledSymbolName program symbolInfo] ++ shadowedWords symbolInfo))

-- "read x@x", "assign x@x", "match U@const", "read abs (prelude)".
referenceLines : ResolvedProgram -> ScopeId -> List String
referenceLines program scopeId = map referenceLine (filter isMadeFromScope (allReferences program.resolvedModule))
  where
    isMadeFromScope : SymbolReference -> Bool
    isMadeFromScope reference = reference.enclosingScope == scopeId && not (isDeclarationRole reference.role)

    referenceLine : SymbolReference -> String
    referenceLine reference =
      let targetText = case lookup reference.target program.resolvedModule.scopeTables.symbols of
            Nothing => "symbol #\{show reference.target.id}"
            Just symbolInfo => case symbolInfo.origin of
              PreludeSymbol _ => "\{symbolInfo.declaredName} (prelude)"
              _ => labelledSymbolName program symbolInfo
      in "\{referenceRoleText reference.role} \{targetText}"

-- One header per scope; under it, indented, the symbols the scope declares in
-- declaration order, the references made from it in source order, and its
-- child scopes in source order. The prelude is left out.
scopeTreeLines : ResolvedProgram -> List String
scopeTreeLines program = scopeLines (length allScopes) 0 program.resolvedModule.rootScopeId
  where
    allScopes : List ScopeInfo
    allScopes = map snd (SortedMap.toList program.resolvedModule.scopeTables.scopes)

    indentation : Nat -> String
    indentation depth = Data.String.replicate (2 * depth) ' '

    sourceOrder : ScopeInfo -> (Nat, Nat, Nat)
    sourceOrder scopeInfo = case scopeInfo.origin of
      SourceScope originInfo => (originInfo.span.start.line, originInfo.span.start.column, scopeInfo.id.id)
      _ => (0, 0, scopeInfo.id.id)

    childScopes : ScopeId -> List ScopeInfo
    childScopes scopeId =
      sortBy (\firstScope, secondScope => compare (sourceOrder firstScope) (sourceOrder secondScope))
             (filter (\scopeInfo => scopeInfo.parent == Just scopeId) allScopes)

    -- `remainingDepth` bounds the depth by the number of scopes, in case the parent chain has a cycle.
    scopeLines : (remainingDepth : Nat) -> (depth : Nat) -> ScopeId -> List String
    scopeLines Z _ _ = []
    scopeLines (S remainingDepth) depth scopeId = case lookup scopeId program.resolvedModule.scopeTables.scopes of
      Nothing => []
      Just scopeInfo =>
        (indentation depth ++ scopeHeader program scopeInfo) ::
        map (indentation (S depth) ++) (declarationLines program scopeInfo ++ referenceLines program scopeId) ++
        concatMap (\childScope => scopeLines remainingDepth (S depth) childScope.id) (childScopes scopeId)

--------------------------------------------------------------------------------
-- Entry points
--------------------------------------------------------------------------------

export
resolutionProblemsWith : (adjustSyntax : CanonicalSourceFile -> Either String CanonicalSourceFile) -> String -> List String
resolutionProblemsWith adjustSyntax labelledProgram =
  either (\problem => [problem]) programProblems (resolvedProgramOf adjustSyntax labelledProgram)

export
scopeTreeOfWith : (adjustSyntax : CanonicalSourceFile -> Either String CanonicalSourceFile) -> String -> String
scopeTreeOfWith adjustSyntax labelledProgram = case resolvedProgramOf adjustSyntax labelledProgram of
  Left problem => problem
  Right program => joinBy "\n" (map ("problem: " ++) (programProblems program) ++ scopeTreeLines program)

export
resolutionErrorOfWith : (adjustSyntax : CanonicalSourceFile -> Either String CanonicalSourceFile) -> String ->
                        Either String LabelledResolutionError
resolutionErrorOfWith adjustSyntax labelledProgram = do
  labelledSource <- parseLabelledSource labelledProgram
  let labelNames = map (.labelName) labelledSource.sourceLabels
  case nub (filter (\labelName => count (== labelName) labelNames > 1) labelNames) of
    [] => Right ()
    repeatedLabelNames => Left "in a program that does not resolve, each label marks one name; repeated: \{joinBy ", " repeatedLabelNames}"
  resolutionResult <- resolveLabelledProgram adjustSyntax labelledSource
  case resolutionResult of
    Left resolutionError => Right (labelResolutionError labelledSource resolutionError)
    Right _ => Left "the program resolved"

||| The problems of a labelled program that should resolve: `[]` when it
||| resolves and passes validateResolvedModule, the consistency check and the
||| label rules.
export
resolutionProblems : String -> List String
resolutionProblems = resolutionProblemsWith Right

||| The scope tree of a labelled program that resolves, below a line for each
||| of its problems.
export
scopeTreeOf : String -> String
scopeTreeOf = scopeTreeOfWith Right

||| The resolution error of a labelled program that should not resolve, or why
||| there is none.
export
resolutionErrorOf : String -> Either String LabelledResolutionError
resolutionErrorOf = resolutionErrorOfWith Right

--------------------------------------------------------------------------------
-- `for` patterns the parser cannot read yet
--------------------------------------------------------------------------------

-- The parser currently accepts only a bare identifier after `for`. To test
-- richer `for` patterns, the first `let` of each function gives its already
-- parsed pattern to the `for` loop that follows it, and the `let` is removed.
-- The moved nodes keep their node IDs and spans, so labels still apply.
moveLetPatternToFor : CanonicalSourceFile -> Maybe CanonicalSourceFile
moveLetPatternToFor sourceFile = do
  let MkSourceFileNode fileDocs sourceFileItems = sourceFile.nodeValue
  adjustedItems <- traverse moveInFunction sourceFileItems
  pure ({ nodeValue := MkSourceFileNode fileDocs adjustedItems } sourceFile)
  where
    replaceLoopPattern : CanonicalPattern -> CanonicalExpr -> Maybe CanonicalExpr
    replaceLoopPattern pattern expression = case expression.nodeValue of
      ExprFor _ iterable loopBody => Just ({ nodeValue := ExprFor pattern iterable loopBody } expression)
      _ => Nothing

    -- A loop that ends the function body was desugared into its `return` statement.
    replaceExpression : CanonicalPattern -> CanonicalExpr -> Maybe CanonicalExpr
    replaceExpression pattern expression = case expression.nodeValue of
      ExprReturn (Just returnValue) => do
        returnValue <- replaceLoopPattern pattern returnValue
        pure ({ nodeValue := ExprReturn (Just returnValue) } expression)
      _ => replaceLoopPattern pattern expression

    replaceStatement : CanonicalPattern -> Statement CanonicalAstPhase -> Maybe (Statement CanonicalAstPhase)
    replaceStatement pattern statement = case statement.nodeValue of
      StatementExpression expression => do
        expression <- replaceExpression pattern expression
        pure ({ nodeValue := StatementExpression expression } statement)
      StatementSemiExpression expression => do
        expression <- replaceExpression pattern expression
        pure ({ nodeValue := StatementSemiExpression expression } statement)
      _ => Nothing

    moveInFunction : Item CanonicalAstPhase -> Maybe (Item CanonicalAstPhase)
    moveInFunction item = case item.nodeValue of
      ItemFunction functionDeclaration => do
        letStatement :: loopStatement :: remainingStatements <- pure functionDeclaration.functionBody.nodeValue.blockStatements | _ => Nothing
        StatementLet letBinding <- pure letStatement.nodeValue | _ => Nothing
        adjustedLoopStatement <- replaceStatement letBinding.letPattern loopStatement
        let adjustedFunctionBody : CanonicalBlock =
              { nodeValue := { blockStatements := adjustedLoopStatement :: remainingStatements } functionDeclaration.functionBody.nodeValue } functionDeclaration.functionBody
        pure ({ nodeValue := ItemFunction ({ functionBody := adjustedFunctionBody } functionDeclaration) } item)
      _ => Just item

moveLetPatternIntoForLoop : CanonicalSourceFile -> Either String CanonicalSourceFile
moveLetPatternIntoForLoop canonicalSourceFile = case moveLetPatternToFor canonicalSourceFile of
  Nothing => Left "each function must start with a `let` followed by a `for` loop"
  Just adjustedSourceFile => Right adjustedSourceFile

||| `resolutionProblems`, after the first `let` of each function gives its
||| pattern to the `for` loop that follows it.
export
resolutionProblemsAfterMovingLetPatternIntoFor : String -> List String
resolutionProblemsAfterMovingLetPatternIntoFor = resolutionProblemsWith moveLetPatternIntoForLoop

||| `scopeTreeOf`, after the first `let` of each function gives its pattern to
||| the `for` loop that follows it.
export
scopeTreeOfAfterMovingLetPatternIntoFor : String -> String
scopeTreeOfAfterMovingLetPatternIntoFor = scopeTreeOfWith moveLetPatternIntoForLoop

||| `resolutionErrorOf`, after the first `let` of each function gives its
||| pattern to the `for` loop that follows it.
export
resolutionErrorOfAfterMovingLetPatternIntoFor : String -> Either String LabelledResolutionError
resolutionErrorOfAfterMovingLetPatternIntoFor = resolutionErrorOfWith moveLetPatternIntoForLoop

--------------------------------------------------------------------------------
-- Contracts the parser cannot read yet
--------------------------------------------------------------------------------

-- The parser cannot read contract clauses yet. Contract fixtures start a
-- function body with calls such as `requires_clean(q);` or
-- `ensures_product(q, r);`. This transformation moves those calls into the
-- signature as real canonical contract nodes before resolution. Statement and
-- call nodes become clause and predicate nodes; argument nodes keep their IDs
-- and spans, so labels and the usual consistency checks still apply.
-- Pauli strings are written as names, and stabilizer terms as `X` or `-Z`.
-- The unsigned fixture spelling stands for an explicit positive stabilizer.
export
moveLeadingCallsIntoContracts : CanonicalSourceFile -> Either String CanonicalSourceFile
moveLeadingCallsIntoContracts sourceFile = do
  let MkSourceFileNode fileDocs items = sourceFile.nodeValue
  adjustedItems <- traverse moveFunctionContracts items
  if any hasContracts adjustedItems
    then Right ({ nodeValue := MkSourceFileNode fileDocs adjustedItems } sourceFile)
    else Left "the contract fixture has no leading requires_* or ensures_* calls"
  where
    pauliStringFromExpression : CanonicalExpr -> Either String (PauliString CanonicalAstPhase)
    pauliStringFromExpression (MkAstNode _ _ (ExprPlace (PlaceName (MkAstNode nameInfo metadata (MkNameNode nameText))))) = do
      firstCharacter :: remainingCharacters <- pure (unpack nameText)
        | [] => Left "the contract fixture has an empty Pauli string"
      Just pauliOperators <- pure (traverse pauliOperatorFromChar (firstCharacter ::: remainingCharacters))
        | Nothing => Left "the contract fixture Pauli string \{show nameText} must contain only I, X, Y and Z"
      pure (MkAstNode nameInfo metadata (MkPauliStringNode pauliOperators))
    pauliStringFromExpression _ = Left "the contract fixture must write a Pauli string as a name"

    stabilizerTermFromExpression : CanonicalExpr -> Either String (SignedPauliTerm CanonicalAstPhase)
    stabilizerTermFromExpression expression = do
      let (sign, pauliExpression) = case expression.nodeValue of
            ExprUnary (MkAstNode _ _ UnaryNegate) operand => (StabilizerMinus, operand)
            _ => (StabilizerPlus, expression)
      pauliString <- pauliStringFromExpression pauliExpression
      pure (MkAstNode expression.astInfo expression.metadata (MkSignedPauliTermNode sign pauliString))

    predicateFromArguments : String -> List CanonicalExpr -> Either String (ContractPredicateNode CanonicalAstPhase CanonicalExpr)
    predicateFromArguments "clean" [argument] = Right (ContractClean argument)
    predicateFromArguments "basis" [argument, pauliExpression] =
      map (ContractBasis argument) (pauliStringFromExpression pauliExpression)
    predicateFromArguments "separable" [argument] = Right (ContractSeparable argument)
    predicateFromArguments "isolated" [argument] = Right (ContractIsolated argument)
    predicateFromArguments "product" (firstArgument :: secondArgument :: remainingArguments) =
      Right (ContractProduct firstArgument (secondArgument ::: remainingArguments))
    predicateFromArguments "stabilized" [argument, MkAstNode _ _ (ExprArray (firstTerm :: remainingTerms))] =
      map (ContractStabilized argument) (traverse stabilizerTermFromExpression (firstTerm ::: remainingTerms))
    predicateFromArguments predicateName _ = Left "invalid contract fixture predicate or arguments: \{predicateName}"

    clauseFromStatement : CanonicalStatement -> Either String (Maybe CanonicalContractClause)
    clauseFromStatement (MkAstNode clauseInfo clauseMetadata
        (StatementSemiExpression (MkAstNode predicateInfo predicateMetadata
          (ExprCall (MkAstNode _ _ (ExprPlace (PlaceName (MkAstNode _ _ (MkNameNode callName))))) arguments)))) =
      case forget (split (== '_') callName) of
        [clauseName, predicateName] =>
          if clauseName == "requires" || clauseName == "ensures"
            then do
              predicateNode <- predicateFromArguments predicateName arguments
              let predicate = MkAstNode predicateInfo predicateMetadata predicateNode
              let clauseNode = if clauseName == "requires" then RequiresClause predicate else EnsuresClause predicate
              pure (Just (MkAstNode clauseInfo clauseMetadata clauseNode))
            else Right Nothing
        _ => Right Nothing
    clauseFromStatement _ = Right Nothing

    takeLeadingContracts : List CanonicalStatement -> Either String (List CanonicalContractClause, List CanonicalStatement)
    takeLeadingContracts [] = Right ([], [])
    takeLeadingContracts (statement :: statements) = do
      clause <- clauseFromStatement statement
      case clause of
        Nothing => Right ([], statement :: statements)
        Just contract => do
          (contracts, remainingStatements) <- takeLeadingContracts statements
          pure (contract :: contracts, remainingStatements)

    moveFunctionContracts : CanonicalItem -> Either String CanonicalItem
    moveFunctionContracts item = case item.nodeValue of
      ItemFunction functionDeclaration => do
        (contracts, bodyStatements) <- takeLeadingContracts functionDeclaration.functionBody.nodeValue.blockStatements
        let body : CanonicalBlock =
              { nodeValue := { blockStatements := bodyStatements } functionDeclaration.functionBody.nodeValue } functionDeclaration.functionBody
        pure ({ nodeValue := ItemFunction
          ({ contractClauses := contracts, functionBody := body } functionDeclaration) } item)
      _ => Right item

    hasContracts : CanonicalItem -> Bool
    hasContracts item = case item.nodeValue of
      ItemFunction functionDeclaration => not (null functionDeclaration.contractClauses)
      _ => False

--------------------------------------------------------------------------------
-- Details that labels do not show
--------------------------------------------------------------------------------

-- The numbers of the symbols that the resolution error of a program carries.
resolutionErrorSymbolNumbersOf : String -> Either String (List Nat)
resolutionErrorSymbolNumbersOf program = case resolveSource program of
  Left (ResolutionFailure resolutionError) => Right (map (.id) (errorSymbols resolutionError))
  Left otherFailure => Left (show otherFailure)
  Right _ => Left "the program resolved"
  where
    errorSymbols : ResolutionError -> List SymbolId
    errorSymbols (UnresolvedName _ _) = []
    errorSymbols (UnresolvedTypePath _ _) = []
    errorSymbols (DuplicateDeclaration _ conflictingSymbols _ _) = conflictingSymbols
    errorSymbols (InaccessibleSymbol _ inaccessibleSymbol _) = [inaccessibleSymbol]
    errorSymbols (BindingShadowsConstant _ constantSymbol _ _) = [constantSymbol]
    errorSymbols (LocalValueUsedAsConstant _ localSymbol _ _) = [localSymbol]

||| Checks the symbol carried by an error against a labelled declaration in a
||| successful fixture. Both fixtures must compile through their intended phases;
||| identical fixture failures never count as matching symbol IDs.
export
resolutionErrorSymbolProblems : (failingProgram : String) -> (expectedLabel : String) -> (resolvingProgram : String) -> List String
resolutionErrorSymbolProblems failingProgram expectedLabel resolvingProgram =
  either (\problem => [problem]) id $ do
    actualNumbers <- resolutionErrorSymbolNumbersOf failingProgram
    expectedProgram <- resolvedProgramOf Right resolvingProgram
    case programProblems expectedProgram of
      [] => pure ()
      problems => Left (joinBy "\n" problems)
    Just expectedSymbol <- pure (labelSymbol expectedProgram expectedLabel)
      | Nothing => Left "the successful fixture has no resolved name labelled \{show expectedLabel}"
    pure (problemUnless (actualNumbers == [expectedSymbol.id])
      "the error carries symbol numbers \{show actualNumbers}; label \{expectedLabel} identifies symbol #\{show expectedSymbol.id}")

||| The operators of the assignment statements in the body of each function.
export
assignmentOperatorsOf : String -> Either String (List AssignmentOperator)
assignmentOperatorsOf program = do
  resolvedModule <- mapFst show (resolveSource program)
  pure (concatMap functionAssignmentOperators resolvedModule.ast.nodeValue.sourceFileItems)
  where
    statementAssignmentOperator : ResolvedStatement -> List AssignmentOperator
    statementAssignmentOperator statement = case statement.nodeValue of
      StatementAssignment assignment => [assignment.assignmentOperator.nodeValue]
      _ => []

    functionAssignmentOperators : ResolvedItem -> List AssignmentOperator
    functionAssignmentOperators item = case item.nodeValue of
      ItemFunction functionDeclaration => concatMap statementAssignmentOperator functionDeclaration.functionBody.nodeValue.blockStatements
      _ => []
