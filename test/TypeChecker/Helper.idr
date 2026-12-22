module TypeChecker.Helper

import Compiler.Helper
import Control.Monad.State
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import Data.String
import Text.Bounds

import Compiler.Frontend.Desugarer.Desugar
import Compiler.Frontend.Resolver.Data
import Compiler.Frontend.Resolver.ResolveScopesAndNames
import Compiler.Frontend.Resolver.Validate
import Compiler.Frontend.TypeChecker.ArrayValue
import Compiler.Frontend.TypeChecker.ConstRules
import Compiler.Frontend.TypeChecker.Data
import Compiler.Frontend.TypeChecker.Phases.BodyCheck
import Compiler.Frontend.TypeChecker.Phases.ConstEval
import Compiler.Frontend.TypeChecker.Phases.TypedAstTranslation
import Compiler.Frontend.TypeChecker.State
import Compiler.Frontend.TypeChecker.TcType
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.TypeChecker.TypeCheck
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
||| the call resolutions the type checker recorded, or the error reported
||| instead, shown.
export
typedAstDebugDump : String -> Either String String
typedAstDebugDump inputProgram =
  mapFst show (checkResolvedFixture dumpTypedModule "test-fixture.rs" inputProgram)
  where
    dumpTypedModule : ResolvedModule -> Either TypeError String
    dumpTypedModule resolvedModule = do
      typedModule <- typeCheck resolvedModule
      pure (assert_total (showTypedAstDebug typedModule.typeTables typedModule.ast))

topLevelItemEntries : ResolvedItem -> List (SymbolId, ResolvedItem)
topLevelItemEntries resolvedItem@(MkAstNode _ _ itemNode) =
  case itemNode of
    ItemFunction declaration => [(declaration.functionName.nodeValue.nameNodeSymbolId, resolvedItem)]
    ItemConst declaration => [(declaration.constName.nodeValue.nameNodeSymbolId, resolvedItem)]
    _ => []

checkItemConstEligibility : TypeTables -> SortedMap SymbolId ResolvedItem -> ResolvedItem -> Either TypeError ()
checkItemConstEligibility typeTables topLevelItems (MkAstNode _ _ itemNode) =
  case itemNode of
    ItemConst declaration => checkConstEligibilityOfExpression typeTables topLevelItems declaration.constValue
    ItemFunction declaration =>
      if isJust declaration.functionConstness
        then checkConstEligibilityOfBlock typeTables topLevelItems declaration.functionBody
        else Right ()
    _ => Right ()

||| Run passes A and B, then the const-eligibility walk over every constant
||| initializer and every `const fn` body, in source order. `Right ()` when all
||| are eligible, otherwise the first error, shown.
export
constEligibilityOutcome : String -> Either String ()
constEligibilityOutcome inputProgram =
  bimap show (const ()) (checkResolvedFixture checkEligibilityAfterBodies "test-fixture.rs" inputProgram)
  where
    checkEligibilityAfterBodies : ResolvedModule -> Either TypeError ()
    checkEligibilityAfterBodies resolvedModule = do
      typeTables <- typeCheckSignaturesAndBodies resolvedModule
      let MkAstNode _ _ (MkSourceFileNode _ resolvedItems) = resolvedModule.ast
      let topLevelItems = fromList (concatMap topLevelItemEntries resolvedItems)
      traverse_ (checkItemConstEligibility typeTables topLevelItems) resolvedItems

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

-- Until pass B itself evaluates initializers, use its retry and cycle logic
-- here. A const function becomes callable only after its eligibility check.
evaluateConstItem : ResolvedItem -> StateT TypeCheckerState (Either CheckFailure) ()
evaluateConstItem item = do
  checkerState <- get
  lift (mapFst Failed (checkItemConstEligibility checkerState.typeTables checkerState.topLevelItems item))
  case item.nodeValue of
    ItemConst declaration => do
      value <- lift (evaluateConstantExpression checkerState declaration.constValue)
      recordConstValue declaration.constName.nodeValue.nameNodeSymbolId value
    ItemFunction declaration =>
      when (isJust declaration.functionConstness) $
        modify $ \currentState => { checkedBodies $= insert declaration.functionName.nodeValue.nameNodeSymbolId } currentState
    _ => pure ()

-- A successful round removes at least one item. Only blocked items run again.
evaluateConstItems : Nat -> List ResolvedItem -> TypeCheckerState -> Either TypeError TypeTables
evaluateConstItems _ [] checkerState = Right checkerState.typeTables
evaluateConstItems Z _ _ = unreachable __FILE__ {function = "evaluateConstItems"} {reason = "each productive round finishes at least one item"}
evaluateConstItems (S rounds) pending checkerState =
  case runStateT checkerState (runChecksAndCollectBlockedItems evaluateConstItem pending) of
    Left (Failed typeError) => Left typeError
    Left (Blocked _) => unreachable __FILE__ {function = "evaluateConstItems"} {reason = "the round collects all blocked checks"}
    Right (nextState, waiting) =>
      if length waiting == length pending
        then Left (resolutionCycleTypeError nextState.typeTables waiting)
        else evaluateConstItems rounds (map fst waiting) nextState

||| Run passes A and B, check eligibility and evaluate constants. Return the
||| published values in source order, regardless of which items had to wait.
export
constantValuesOutcome : String -> Either String (List (String, TestConstValue))
constantValuesOutcome inputProgram =
  mapFst show (checkResolvedFixture evaluateConstantsAfterBodies "test-fixture.rs" inputProgram)
  where
    publishedConstant : TypeTables -> ResolvedItem -> Maybe (String, TestConstValue)
    publishedConstant tables (MkAstNode _ _ (ItemConst declaration)) =
      let name = declaration.constName.nodeValue
      in case lookup name.nameNodeSymbolId tables.constValues of
           Just value => Just (name.nameNodeText, MkTestConstValue value)
           Nothing => unreachable __FILE__ {function = "publishedConstant"} {reason = "evaluation published every constant"}
    publishedConstant _ _ = Nothing

    evaluateConstantsAfterBodies : ResolvedModule -> Either TypeError (List (String, TestConstValue))
    evaluateConstantsAfterBodies resolvedModule = do
      typeTables <- typeCheckSignaturesAndBodies resolvedModule
      let MkAstNode _ _ (MkSourceFileNode _ resolvedItems) = resolvedModule.ast
      let topLevelItems = fromList (concatMap topLevelItemEntries resolvedItems)
      let initialState = MkTypeCheckerState typeTables Nothing emptyInferenceState topLevelItems empty empty
      tables <- evaluateConstItems (length resolvedItems) resolvedItems initialState
      pure (mapMaybe (publishedConstant tables) resolvedItems)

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
  modify $ \currentState => { enclosingFunctionReturnType := Just (LeafPrimitiveType TypPrimI32) } currentState
  ignore (liftInferenceOperationIntoTypeChecker (freshTypeVariable (MkSourceSpan "test-fixture.rs" (MkSourcePos 1 1) (MkSourcePos 1 1)) AnyTypeDomain))
  pushEnclosingLoop UnitLoop
  setCurrentPathDiverges True

||| Run `checkCount` on the count of the program's only `qalloc(count);`, from the state of
||| enterLoopInFunctionBody. Pass B cannot type a qalloc call yet, so the function that holds
||| it is left out of passes A and B, which run on the other items first. Return the count,
||| the state that `checkCount` leaves and its result.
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
      typeTables <- typeCheckSignaturesAndBodies
        ({ ast := MkAstNode sourceFileInfo sourceFileMetadata (MkSourceFileNode sourceFileDocs itemsWithoutQalloc) } resolvedModule)
      let initialState = MkTypeCheckerState typeTables Nothing emptyInferenceState (fromList (concatMap topLevelItemEntries resolvedItems)) empty empty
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
    [ "return type " ++ maybe "none" show finalState.enclosingFunctionReturnType
    , "enclosing loops " ++ show (length inferenceState.enclosingLoops)
    , "path diverges " ++ show inferenceState.currentPathDiverges
    , "variables " ++ joinBy ", " (map describeVariable (SortedMap.toList inferenceState.inferenceVariables))
    ]
  where
    describeVariable : (Nat, InferenceVariableState) -> String
    describeVariable (variableId, OpenTypeVariable AnyTypeDomain _) = show variableId ++ " open"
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
-- Types in expected errors
--------------------------------------------------------------------------------

export
i8 : LeafType
i8 = LeafPrimitiveType TypPrimI8

export
i16 : LeafType
i16 = LeafPrimitiveType TypPrimI16

export
i32 : LeafType
i32 = LeafPrimitiveType TypPrimI32

export
i64 : LeafType
i64 = LeafPrimitiveType TypPrimI64

export
u8 : LeafType
u8 = LeafPrimitiveType TypPrimU8

export
u32 : LeafType
u32 = LeafPrimitiveType TypPrimU32

export
u64 : LeafType
u64 = LeafPrimitiveType TypPrimU64

export
u128 : LeafType
u128 = LeafPrimitiveType TypPrimU128

export
usize : LeafType
usize = LeafPrimitiveType TypPrimUsize

export
f32 : LeafType
f32 = LeafPrimitiveType TypPrimF32

export
f64 : LeafType
f64 = LeafPrimitiveType TypPrimF64

export
bool : LeafType
bool = LeafPrimitiveType TypPrimBool

export
bit : LeafType
bit = LeafPrimitiveType TypPrimBit

export
angle32 : LeafType
angle32 = LeafPrimitiveType TypPrimAngle32

export
angle64 : LeafType
angle64 = LeafPrimitiveType TypPrimAngle64

export
param : LeafType
param = LeafPrimitiveType TypPrimParam

export
unit : LeafType
unit = LeafUnitType

export
linearQbit : LeafType
linearQbit = LeafQuantumQualifiedType QuantumUsageLinear (LeafPrimitiveType TypPrimQbit)

export
affineQbit : LeafType
affineQbit = LeafQuantumQualifiedType QuantumUsageAffine (LeafPrimitiveType TypPrimQbit)

||| `&qbit`: a reference to a linear or an affine qbit.
export
qbitRef : LeafType
qbitRef = LeafReferenceType SharedBorrow (LeafPrimitiveType TypPrimQbit)

export
array : LeafType -> Nat -> LeafType
array = LeafArrayType

export
slice : LeafType -> LeafType
slice = LeafSliceType

export
ref : LeafType -> LeafType
ref = LeafReferenceType SharedBorrow

export
refMut : LeafType -> LeafType
refMut = LeafReferenceType MutableBorrow

||| The tuple of the given element types; the empty tuple is unit.
export
tuple : List LeafType -> LeafType
tuple [] = LeafUnitType
tuple (firstType :: remainingTypes) = LeafTupleType (firstType ::: remainingTypes)

||| A function type without declared capabilities, as every written function type is.
export
fnType : FunctionEffect -> List LeafType -> LeafType -> LeafType
fnType effect parameterTypes resultType = LeafFunctionType effect [] parameterTypes resultType
