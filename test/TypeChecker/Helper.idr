module TypeChecker.Helper

import Compiler.Helper
import Control.Monad.State
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.String
import Text.Bounds

import Compiler.Frontend.Desugarer.Desugar
import Compiler.Frontend.Resolver.Data
import Compiler.Frontend.Resolver.ResolveScopesAndNames
import Compiler.Frontend.Resolver.Validate
import Compiler.Frontend.TypeChecker.ArrayValue
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.InferenceVariables
import Compiler.Frontend.TypeChecker.Phases.BodyCheck
import Compiler.Frontend.TypeChecker.Phases.BodyCheck.MathCallRules
import Compiler.Frontend.TypeChecker.Phases.KnownValuesCheck
import Compiler.Frontend.TypeChecker.Phases.TypedAstTranslation
import Compiler.Frontend.TypeChecker.State
import public Compiler.Frontend.TypeChecker.TcType
import public Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.TypeChecker.TypeCheck
import Compiler.Frontend.TypeChecker.TypeError
import Compiler.Frontend.Validator.PostParseValidation
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Lexer.Error
import Compiler.Frontend.Lexer.Lexer
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Parser
import Compiler.Frontend.QuantumAnnotations
import Compiler.Frontend.Source
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Doc
import Compiler.Frontend.Syntax.Name
import Compiler.Frontend.Syntax.Operator
import Compiler.Frontend.Syntax.Pattern
import Compiler.Frontend.Token
import Compiler.Frontend.Tooling.ASTDebugPrinter
import Compiler.Frontend.Tooling.ASTPrettyPrinter

%default total

checkResolvedFixture : (ResolvedModule -> Either TypeError result) -> String -> String -> Either TypeError result
checkResolvedFixture checkResolvedModule fileName inputProgram =
  case lexFile inputProgram of
    Left lexerError => invalidFixture (renderLexerError lexerError)
    Right tokens => case parseFile fileName tokens of
      Left parseError => invalidFixture (showParseError parseError)
      Right surfaceSourceFile => case validateSourceFile surfaceSourceFile of
        errors@(_ :: _) =>
          invalidFixture ("Validation errors:\n" ++ joinBy "\n" (map interpolate errors))
        [] =>
          let canonicalSourceFile = desugarSurfaceSyntax surfaceSourceFile
          in case resolveCanonicalSyntax canonicalSourceFile of
            Left resolutionError => invalidFixture (show resolutionError)
            Right resolvedModule => case validateResolvedModule resolvedModule of
              errors@(_ :: _) =>
                invalidFixture ("Resolution invariant errors:\n" ++ joinBy "\n" (map show errors))
              [] => checkResolvedModule resolvedModule
  where
    invalidFixture : String -> Either TypeError result
    invalidFixture message =
      assert_total $ idris_crash $ "Invalid type-checking fixture (" ++ fileName ++ "):\n" ++ message

||| Run the complete type-checking pipeline, including translation, effects and ownership.
export
lexParseDesugarResolveAndTypeCheck : String -> String -> Either TypeError TypedSourceFile
lexParseDesugarResolveAndTypeCheck = checkResolvedFixture (map (.ast) . typeCheck)

||| The debug dump of the typed AST of the complete type-checking pipeline, with
||| the call resolutions and constant values the type checker recorded, or the
||| error reported instead, shown.
export
typedAstDebugDump : String -> Either String String
typedAstDebugDump inputProgram =
  mapFst show (checkResolvedFixture dumpTypedModule "test-fixture.rs" inputProgram)
  where
    dumpTypedModule : ResolvedModule -> Either TypeError String
    dumpTypedModule resolvedModule = do
      typedModule <- typeCheck resolvedModule
      pure (assert_total (showTypedAstDebug typedModule.typeTables typedModule.ast))

||| A published value compared by the test framework. Two NaNs match, but
||| the signs of zeros must agree, since a later division can observe them.
public export
data TestConstValue = MkTestConstValue ConstValue

sameConstValue : ConstValue -> ConstValue -> Bool
sameConstValue leftValue rightValue =
  case (leftValue, rightValue) of
    (ConstInteger left, ConstInteger right) => left == right
    (ConstFloat left, ConstFloat right) =>
      if left == 0.0 && right == 0.0
        then 1.0 / left == 1.0 / right
        else left == right || (left /= left && right /= right)
    (ConstBool left, ConstBool right) => left == right
    (ConstUnit, ConstUnit) => True
    (ConstTuple left, ConstTuple right) => left == right
    (ConstArray left, ConstArray right) => left == right
    (ConstAngle leftNumerator leftDenominator, ConstAngle rightNumerator rightDenominator) =>
      leftNumerator == rightNumerator && leftDenominator == rightDenominator
    (ConstReference leftReferent, ConstReference rightReferent) => sameElement leftReferent rightReferent
    (ConstFunction leftFunction, ConstFunction rightFunction) => leftFunction == rightFunction
    _ => False
  where
    -- Give List1 and ArrayValue the same comparison for their elements.
    sameElement : ConstValue -> ConstValue -> Bool
    sameElement left right = sameConstValue (assert_smaller leftValue left) (assert_smaller rightValue right)

    %hint
    elementEquality : Eq ConstValue
    elementEquality = MkEq sameElement (\left, right => not (sameElement left right))

export
Eq TestConstValue where
  MkTestConstValue left == MkTestConstValue right = sameConstValue left right

||| Each value consumes one step of the diagnostic's budget. Siblings share
||| the steps left after rendering the preceding elements, including all their
||| nested values. One extra element suffices to tell when to print "...".
renderConstValue : Nat -> ConstValue -> (Nat, String)
renderConstValue Z _ = (0, "...")
renderConstValue (S remaining) constValue =
  case constValue of
    ConstInteger integerValue => (remaining, "ConstInteger " ++ show integerValue)
    ConstFloat floatValue => (remaining, "ConstFloat " ++ show floatValue)
    ConstBool booleanValue => (remaining, "ConstBool " ++ show booleanValue)
    ConstUnit => (remaining, "ConstUnit")
    ConstTuple elements =>
      let (stepsLeft, rendered) = renderElements remaining (forget elements)
      in (stepsLeft, "ConstTuple [" ++ joinBy ", " rendered ++ "]")
    ConstArray elements =>
      let elementCount = arrayValueLength elements
          preview = if elementCount <= remaining
                      then arrayValueElementsInOrder elements
                      else mapMaybe (\index => arrayValueElementAt index elements) [0 .. remaining]
          (stepsLeft, rendered) = renderElements remaining preview
      in (stepsLeft, "ConstArray of length " ++ show elementCount ++ " [" ++ joinBy ", " rendered ++ "]")
    ConstAngle numerator denominator => (remaining, "ConstAngle " ++ show numerator ++ " " ++ show denominator)
    ConstReference referent =>
      let (stepsLeft, renderedReferent) = renderConstValue remaining (assert_smaller constValue referent)
      in (stepsLeft, "ConstReference (" ++ renderedReferent ++ ")")
    ConstFunction (MkSymbolId symbolNumber) => (remaining, "ConstFunction " ++ show symbolNumber)
  where
    renderElements : Nat -> List ConstValue -> (Nat, List String)
    renderElements steps [] = (steps, [])
    renderElements Z (_ :: _) = (0, ["..."])
    renderElements steps (element :: laterElements) =
      let (afterElement, renderedElement) = renderConstValue steps (assert_smaller constValue element)
          (stepsLeft, renderedRest) = renderElements afterElement laterElements
      in (stepsLeft, renderedElement :: renderedRest)

export
Show TestConstValue where
  show (MkTestConstValue constValue) = snd (renderConstValue 64 constValue)

export
expectedConstantValues : List (String, ConstValue) -> List (String, TestConstValue)
expectedConstantValues = map (mapSnd MkTestConstValue)

||| The value pass B recorded for every constant, in source order, or the error passes A
||| and B report instead, shown.
export
constantValuesOutcome : String -> Either String (List (String, TestConstValue))
constantValuesOutcome inputProgram =
  mapFst show (checkResolvedFixture constantValuesAfterBodies "test-fixture.rs" inputProgram)
  where
    recordedConstantValue : TypeTables -> ResolvedItem -> Maybe (String, TestConstValue)
    recordedConstantValue typeTables (MkAstNode _ _ (ItemConst declaration)) =
      let constName = declaration.constName.nodeValue
      in case lookup constName.nameNodeSymbolId typeTables.constValues of
           Just constValue => Just (constName.nameNodeText, MkTestConstValue constValue)
           Nothing => unreachable __FILE__ {function = "constantValuesOutcome"} {reason = "pass B records the value of every constant"}
    recordedConstantValue _ _ = Nothing

    constantValuesAfterBodies : ResolvedModule -> Either TypeError (List (String, TestConstValue))
    constantValuesAfterBodies resolvedModule = do
      typeTables <- typeCheckSignaturesAndBodies resolvedModule
      let MkAstNode _ _ (MkSourceFileNode _ resolvedItems) = resolvedModule.ast
      pure (mapMaybe (recordedConstantValue typeTables) resolvedItems)

||| Run passes A, B and T only: signatures and bodies, then the typed AST. Effects
||| and ownership are not checked.
export
translatedAst : String -> Either TypeError TypedSourceFile
translatedAst inputProgram = checkResolvedFixture translateChecked "test-fixture.rs" inputProgram
  where
    translateChecked : ResolvedModule -> Either TypeError TypedSourceFile
    translateChecked resolvedModule = do
      typeTables <- typeCheckSignaturesAndBodies resolvedModule
      pure (translateAst typeTables resolvedModule.ast)

||| Check only signatures and bodies; do not run phases T, E or C.
export
signaturesAndBodiesOutcome : String -> Either String ()
signaturesAndBodiesOutcome inputProgram =
  bimap show (const ())
    (checkResolvedFixture typeCheckSignaturesAndBodies "test-fixture.rs" inputProgram)

||| Run passes A, B, T and K only: signatures and bodies, the typed AST, and then the
||| operations that known values make fail. Effects and ownership are not checked.
export
knownValuesOutcome : String -> Either String ()
knownValuesOutcome inputProgram = mapFst show (checkResolvedFixture checkTranslated "test-fixture.rs" inputProgram)
  where
    checkTranslated : ResolvedModule -> Either TypeError ()
    checkTranslated resolvedModule = do
      typeTables <- typeCheckSignaturesAndBodies resolvedModule
      checkKnownValues typeTables (translateAst typeTables resolvedModule.ast)

||| Run passes A and B, and then the check of the constant denominators of `turns` on the
||| value of every `let denominator = value;` directly in a function's body, in source order.
||| The denominators stand in a `let`, not in a call of `turns`, so that the check is tested
||| apart from the typing of the call.
export
turnsDenominatorsOutcome : String -> Either String ()
turnsDenominatorsOutcome inputProgram = mapFst show (checkResolvedFixture checkDenominators "test-fixture.rs" inputProgram)
  where
    denominatorInLetStatement : ResolvedStatement -> Maybe ResolvedExpr
    denominatorInLetStatement (MkAstNode _ _ (StatementLet (MkLetBindingNode _ (MkAstNode _ _ (PatternName _ (MkAstNode _ _ localName))) _ (Just letInitializer)))) =
      if localName.nameNodeText == "denominator" then Just letInitializer.initializerValue else Nothing
    denominatorInLetStatement _ = Nothing

    denominatorsInItem : ResolvedItem -> List ResolvedExpr
    denominatorsInItem (MkAstNode _ _ (ItemFunction declaration)) =
      let MkAstNode _ _ (MkBlockNode _ blockStatements _) = declaration.functionBody
      in mapMaybe denominatorInLetStatement blockStatements
    denominatorsInItem _ = []

    checkDenominators : ResolvedModule -> Either TypeError ()
    checkDenominators resolvedModule = do
      let MkAstNode _ _ (MkSourceFileNode _ resolvedItems) = resolvedModule.ast
      checkedState <- inferAndCheckTypes resolvedModule
      case concatMap denominatorsInItem resolvedItems of
        [] => assert_total $ idris_crash "Invalid turns denominator fixture: it has no `let denominator = value;`"
        denominators =>
          case evalStateT checkedState (traverse_ recordTurnsDenominator denominators >> checkConstantTurnsDenominators) of
            Right () => Right ()
            Left (Failed typeError) => Left typeError
            Left (Blocked _) => unreachable __FILE__ {function = "turnsDenominatorsOutcome"} {reason = "passes A and B have finished every item a denominator can name"}

||| Check only signatures and bodies, and return the tables passes A and B built,
||| so a test can assert their contents.
export
signaturesAndBodiesTables : String -> Either TypeError TypeTables
signaturesAndBodiesTables = checkResolvedFixture typeCheckSignaturesAndBodies "test-fixture.rs"

||| The types writeback recorded for the local bindings named `bindingName`, in
||| declaration order. A binding whose type is not resolved is left out.
export
localBindingTypes : (bindingName : String) -> TypeTables -> List LeafType
localBindingTypes bindingName typeTables =
  mapMaybe recordedLocalBindingType (values typeTables.symbols)
  where
    recordedLocalBindingType : TypedSymbolInfo -> Maybe LeafType
    recordedLocalBindingType symbolInfo =
      case (symbolInfo.symbolKind, symbolInfo.symbolType) of
        (SymbolLocalBinding, ResolvedType leafType) =>
          if symbolInfo.declaredName == bindingName then Just leafType else Nothing
        _ => Nothing

||| The names of the locals and parameters whose reference is reborrowed, in the order in
||| which they are declared, one for each use that reborrows it.
export
namesOfReborrowedReferences : TypeTables -> List String
namesOfReborrowedReferences typeTables =
  concatMap (mapMaybe nameOfReborrowedReference . toList) (values typeTables.references)
  where
    nameOfReborrowedReference : SymbolReference -> Maybe String
    nameOfReborrowedReference symbolReference =
      case lookup symbolReference.contextNode typeTables.coercions of
        Just (Reborrow :: _) => Just symbolReference.writtenName
        _ => Nothing

mutual
  -- The count of every `qalloc(count);` statement, also inside a `loop`, which desugaring
  -- wraps in a `return` when it ends the function body.
  qallocCountsInBlock : Block ResolvedAstPhase -> List ResolvedExpr
  qallocCountsInBlock block@(MkAstNode _ _ (MkBlockNode _ blockStatements finalExpression)) =
    concatMap (\statement => qallocCountsInStatement (assert_smaller block statement)) blockStatements
      ++ maybe [] (\tailExpression => qallocCountsInExpression (assert_smaller block tailExpression)) finalExpression

  qallocCountsInStatement : Statement ResolvedAstPhase -> List ResolvedExpr
  qallocCountsInStatement (MkAstNode _ _ statementNode) =
    case statementNode of
      StatementSemiExpression expression => qallocCountsInExpression expression
      StatementExpression expression => qallocCountsInExpression expression
      _ => []

  qallocCountsInExpression : ResolvedExpr -> List ResolvedExpr
  qallocCountsInExpression (MkAstNode _ _ expressionNode) =
    case expressionNode of
      ExprCall (MkAstNode _ _ (ExprBuiltin BuiltinQAlloc)) [count] => [count]
      ExprLoop loopBody => qallocCountsInBlock loopBody
      ExprReturn (Just returnValue) => qallocCountsInExpression returnValue
      _ => []

qallocCountsInItem : ResolvedItem -> List ResolvedExpr
qallocCountsInItem (MkAstNode _ _ itemNode) =
  case itemNode of
    ItemFunction declaration => qallocCountsInBlock declaration.functionBody
    _ => []

||| Pass B in the middle of `fn f() -> i32 { let a = []; loop { return 1; ... } }`: inside a
||| loop and a function that returns i32, on a diverged path, with an open general variable.
enterLoopInFunctionBody : StateT TypeCheckerState (Either CheckFailure) ()
enterLoopInFunctionBody = do
  modify $ \currentState => { inferenceState.enclosingFunctionReturnType := Just (LeafPrimitiveType TypPrimI32) } currentState
  ignore (freshTypeVariable (MkSourceSpan "test-fixture.rs" (MkSourcePos 1 1) (MkSourcePos 1 1)) AnyTypeDomain)
  pushEnclosingLoop UnitLoop
  setCurrentPathDiverges True

||| Run `checkCount` on the count of the program's only `qalloc(count);`, from the state of
||| enterLoopInFunctionBody. Pass B cannot type a qalloc call yet, so the function that holds
||| it is left out of passes A and B. Use the state from checking the other items to run
||| `checkCount`, returning the count, the resulting state and the result.
runOnQallocCountInsideLoopInFunctionBody :
     (checkCount : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) result)
  -> String
  -> Either TypeError (ResolvedExpr, TypeCheckerState, result)
runOnQallocCountInsideLoopInFunctionBody checkCount = checkResolvedFixture checkCountAfterOtherItems "test-fixture.rs"
  where
    checkCountInsideLoop : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) result
    checkCountInsideLoop count = do
      enterLoopInFunctionBody
      checkCount count

    checkCountAfterOtherItems : ResolvedModule -> Either TypeError (ResolvedExpr, TypeCheckerState, result)
    checkCountAfterOtherItems resolvedModule = do
      let MkAstNode sourceFileInfo sourceFileMetadata (MkSourceFileNode sourceFileDocs resolvedItems) = resolvedModule.ast
      let itemsWithoutQalloc = filter (null . qallocCountsInItem) resolvedItems
      initialState <- inferAndCheckTypes
        ({ ast := MkAstNode sourceFileInfo sourceFileMetadata (MkSourceFileNode sourceFileDocs itemsWithoutQalloc) } resolvedModule)
      case concatMap qallocCountsInItem resolvedItems of
        [count] =>
          case runStateT initialState (checkCountInsideLoop count) of
            Right (finalState, checkResult) => Right (count, finalState, checkResult)
            Left (Failed typeError) => Left typeError
            Left (Blocked _) => unreachable __FILE__ {function = "runOnQallocCountInsideLoopInFunctionBody"} {reason = "passes A and B have finished every item the count can name"}
        counts => assert_total $ idris_crash $ "Invalid array length fixture: it has " ++ show (length counts) ++ " qalloc counts"

||| Check the count of the program's only `qalloc(count);` as an array length in an isolated
||| const context. Return the count and the state the check leaves.
checkQallocCountInsideLoopInFunctionBody : String -> Either TypeError (ResolvedExpr, TypeCheckerState)
checkQallocCountInsideLoopInFunctionBody inputProgram = do
  (count, finalState, ()) <- runOnQallocCountInsideLoopInFunctionBody (\count => checkInIsolatedConstContext (checkArrayLengthExpression count)) inputProgram
  Right (count, finalState)

||| Evaluate the count of the program's `qalloc(count);` as an array length, and return its
||| value with every length memoized by then, in node order. With a `memoizedCount`, the memo
||| table already holds that value for the count.
export
arrayLengthAndMemoizedLengths : (memoizedCount : Maybe Nat) -> String -> Either String (Nat, List Nat)
arrayLengthAndMemoizedLengths memoizedCount inputProgram = do
  (_, finalState, arrayLength) <- mapFst show (runOnQallocCountInsideLoopInFunctionBody evaluateCount inputProgram)
  Right (arrayLength, values finalState.constExprs)
  where
    evaluateCount : ResolvedExpr -> StateT TypeCheckerState (Either CheckFailure) Nat
    evaluateCount count = do
      for_ memoizedCount $ \memoizedLength =>
        modify $ \currentState => { constExprs := insert count.astInfo.nodeId memoizedLength currentState.constExprs } currentState
      evalConstExprNat count

||| `Right ()` when the count of the program's `qalloc(count);` checks as an array length,
||| otherwise the error it reports, shown.
export
arrayLengthOutcome : String -> Either String ()
arrayLengthOutcome inputProgram = bimap show (const ()) (checkQallocCountInsideLoopInFunctionBody inputProgram)

||| The type committed for the count of the program's `qalloc(count);`.
export
committedArrayLengthType : String -> Either String (Maybe LeafType)
committedArrayLengthType inputProgram = do
  (count, finalState) <- mapFst show (checkQallocCountInsideLoopInFunctionBody inputProgram)
  Right (lookup count.astInfo.nodeId finalState.typeTables.expressionTypes)

||| The tables after checking the count of the program's `qalloc(count);`.
export
arrayLengthTables : String -> Either TypeError TypeTables
arrayLengthTables inputProgram = map (\(_, finalState) => finalState.typeTables) (checkQallocCountInsideLoopInFunctionBody inputProgram)

||| What the check of the count leaves of the state that enterLoopInFunctionBody set up.
export
enclosingBodyStateAfterArrayLengthCheck : String -> Either String (List String)
enclosingBodyStateAfterArrayLengthCheck inputProgram = do
  (_, finalState) <- mapFst show (checkQallocCountInsideLoopInFunctionBody inputProgram)
  let inferenceState = finalState.inferenceState
  Right
    [ "return type " ++ maybe "none" show inferenceState.enclosingFunctionReturnType
    , "enclosing loops " ++ show (length inferenceState.enclosingLoops)
    , "path diverges " ++ show inferenceState.currentPathDiverges
    , "variables " ++ joinBy ", " (map describeVariable (SortedMap.toList inferenceState.inferenceVariables))
    ]
  where
    describeVariable : (Nat, InferenceVariableState) -> String
    describeVariable (variableId, OpenGeneralTypeVariable _) = show variableId ++ " open"
    describeVariable (variableId, _) = show variableId ++ " changed"

||| How writeback classified the storage of the local bindings named `bindingName`, in
||| declaration order, described in words so that a test can compare it.
export
localBindingStorageDescriptions : (bindingName : String) -> TypeTables -> List String
localBindingStorageDescriptions bindingName typeTables =
  mapMaybe storageDescriptionOfNamedLocalBinding (SortedMap.toList typeTables.symbols)
  where
    describeStorage : QbitStorageStatus -> String
    describeStorage storage =
      case storage of
        PendingQbitClassification => "pending classification"
        NotQbitLocal => "not a qubit local"
        AssignedQbitStorage (MkQuantumStorageProperties NoAutomaticCleanup) => "qubit storage without automatic cleanup"
        AssignedQbitStorage (MkQuantumStorageProperties ScratchCleanup) => "qubit storage with scratch cleanup"
        AssignedQbitStorage (MkQuantumStorageProperties UncomputeOnReturn) => "qubit storage uncomputed on return"

    storageDescriptionOfNamedLocalBinding : (SymbolId, TypedSymbolInfo) -> Maybe String
    storageDescriptionOfNamedLocalBinding (symbolId, symbolInfo) =
      case symbolInfo.symbolKind of
        SymbolLocalBinding =>
          if symbolInfo.declaredName == bindingName
            then map (\localVariableQualifiers => describeStorage localVariableQualifiers.quantumStorage) (lookup symbolId typeTables.localVarsMeta)
            else Nothing
        _ => Nothing

export
typeCheckAndPrettyPrint : String -> Either TypeError String
typeCheckAndPrettyPrint inputProgram =
  map showSourceFileStrict (lexParseDesugarResolveAndTypeCheck "test-fixture.rs" inputProgram)

--------------------------------------------------------------------------------
-- Expected outcomes
--------------------------------------------------------------------------------
-- A test compares `typeCheckOutcome program` with `accepted` or with
-- `rejectedWith expectedError`. Errors are compared through `show`, which renders a
-- span by its start only, so `spanAt line column` is all an expected error
-- needs to say where it is. Where a form must be rejected but no specific
-- diagnostic is defined for it, `rejected (typeCheckOutcome program)` is
-- compared with `True`.
--------------------------------------------------------------------------------

||| `Right ()` when the program type-checks, otherwise the error it reports, shown.
export
typeCheckOutcome : String -> Either String ()
typeCheckOutcome inputProgram = bimap show (const ()) (typeCheckAndPrettyPrint inputProgram)

||| The pretty-printed typed AST, or the error reported instead, shown.
export
printedTypedAst : String -> Either String String
printedTypedAst inputProgram = mapFst show (typeCheckAndPrettyPrint inputProgram)

||| The pretty-printed typed AST of `translatedAst`, or the error reported instead, shown.
export
printedTranslatedAst : String -> Either String String
printedTranslatedAst inputProgram = mapFst show (map showSourceFileStrict (translatedAst inputProgram))

export
accepted : Either String ()
accepted = Right ()

export
rejectedWith : TypeError -> Either String ()
rejectedWith expectedError = Left (show expectedError)

||| `True` when the program is rejected with any error. A fixture that fails
||| the frontend still crashes the helper rather than counting as rejected.
export
rejected : Either String () -> Bool
rejected (Left _) = True
rejected (Right ()) = False

||| A span of the test fixture starting at `line` and `column`, both 1-based.
export
spanAt : Nat -> Nat -> SourceSpan
spanAt line column =
  MkSourceSpan "test-fixture.rs" (MkSourcePos line column) (MkSourcePos line column)

--------------------------------------------------------------------------------
-- Types in expected results and errors
--------------------------------------------------------------------------------

||| The types that a test can expect, written the same way for both kinds. The type tables,
||| and an error that is reported only once every type is final, hold a LeafType. Any other
||| error holds a TcType, which may have an unknown part.
public export
interface ExpectedType expectedType where
  primitiveType : TypPrimName -> expectedType
  unit : expectedType
  nonEmptyTuple : List1 expectedType -> expectedType
  array : expectedType -> Nat -> expectedType
  slice : expectedType -> expectedType
  range : RangeShape -> expectedType -> expectedType
  reference : BorrowKind -> expectedType -> expectedType
  fnTypeSupporting : FunctionEffect -> List SupportKind -> List expectedType -> expectedType -> expectedType
  gateType : (angleCount : Nat) -> (qbitCount : Nat) -> FunctionEffect -> expectedType
  qualifiedQbit : QuantumUsageQualifier -> expectedType
  never : expectedType

public export
implementation ExpectedType LeafType where
  primitiveType = LeafPrimitiveType
  unit = LeafUnitType
  nonEmptyTuple = LeafTupleType
  array = LeafArrayType
  slice = LeafSliceType
  range = LeafRangeType
  reference = LeafReferenceType
  fnTypeSupporting = LeafFunctionType
  gateType = LeafGateType
  qualifiedQbit quantumUsageQualifier = LeafQuantumQualifiedType quantumUsageQualifier (LeafPrimitiveType TypPrimQbit)
  never = LeafNeverType

public export
implementation ExpectedType TcType where
  primitiveType = TcPrimitiveType
  unit = TcUnitType
  nonEmptyTuple = TcTupleType
  array = TcArrayType
  slice = TcSliceType
  range = TcRangeType
  reference = TcReferenceType
  fnTypeSupporting = TcFunctionType
  gateType = TcGateType
  qualifiedQbit quantumUsageQualifier = TcQuantumQualifiedType (KnownQuantumUsage quantumUsageQualifier) (TcPrimitiveType TypPrimQbit)
  never = TcNeverType

||| The part of a type that an error shows as `_`, because nothing has decided it.
export
unknown : TcType
unknown = TcVariable AnyTypeDomain 0

export
i8 : ExpectedType expectedType => expectedType
i8 = primitiveType TypPrimI8

export
i16 : ExpectedType expectedType => expectedType
i16 = primitiveType TypPrimI16

export
i32 : ExpectedType expectedType => expectedType
i32 = primitiveType TypPrimI32

export
i64 : ExpectedType expectedType => expectedType
i64 = primitiveType TypPrimI64

export
u8 : ExpectedType expectedType => expectedType
u8 = primitiveType TypPrimU8

export
u16 : ExpectedType expectedType => expectedType
u16 = primitiveType TypPrimU16

export
u32 : ExpectedType expectedType => expectedType
u32 = primitiveType TypPrimU32

export
u64 : ExpectedType expectedType => expectedType
u64 = primitiveType TypPrimU64

export
u128 : ExpectedType expectedType => expectedType
u128 = primitiveType TypPrimU128

export
usize : ExpectedType expectedType => expectedType
usize = primitiveType TypPrimUsize

export
f32 : ExpectedType expectedType => expectedType
f32 = primitiveType TypPrimF32

export
f64 : ExpectedType expectedType => expectedType
f64 = primitiveType TypPrimF64

export
bool : ExpectedType expectedType => expectedType
bool = primitiveType TypPrimBool

export
bit : ExpectedType expectedType => expectedType
bit = primitiveType TypPrimBit

export
angle32 : ExpectedType expectedType => expectedType
angle32 = primitiveType TypPrimAngle32

export
angle64 : ExpectedType expectedType => expectedType
angle64 = primitiveType TypPrimAngle64

export
param : ExpectedType expectedType => expectedType
param = primitiveType TypPrimParam

||| `qbit` without a quantum usage, as it stands behind a reference.
export
bareQbit : ExpectedType expectedType => expectedType
bareQbit = primitiveType TypPrimQbit

export
linearQbit : ExpectedType expectedType => expectedType
linearQbit = qualifiedQbit QuantumUsageLinear

export
affineQbit : ExpectedType expectedType => expectedType
affineQbit = qualifiedQbit QuantumUsageAffine

export
ref : ExpectedType expectedType => expectedType -> expectedType
ref = reference SharedBorrow

export
refMut : ExpectedType expectedType => expectedType -> expectedType
refMut = reference MutableBorrow

||| `&qbit`: a reference to a linear or an affine qbit.
export
qbitRef : ExpectedType expectedType => expectedType
qbitRef = ref bareQbit

||| The tuple of the given element types; the empty tuple is unit.
export
tuple : ExpectedType expectedType => List expectedType -> expectedType
tuple [] = unit
tuple (firstType :: remainingTypes) = nonEmptyTuple (firstType ::: remainingTypes)

||| A function type without declared capabilities, as every written function type is.
export
fnType : ExpectedType expectedType => FunctionEffect -> List expectedType -> expectedType -> expectedType
fnType effect parameterTypes resultType = fnTypeSupporting effect [] parameterTypes resultType
