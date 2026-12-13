module Compiler.Frontend.Parser.Item

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Syntax.Common
import Compiler.Frontend.Syntax.Attribute
import Compiler.Frontend.Parser.Attribute
import Compiler.Frontend.Parser.Declaration
import Compiler.Frontend.Parser.Error
import Compiler.Frontend.Parser.Helper
import Compiler.Frontend.Parser.RuleTypes

%default total

||| Reports the common top-level error after all recognized prefixes have been read.
unexpectedTopLevelItem :
     {isStrict : Bool}
  -> {tokens : List (Bounded Token)}
  -> Token
  -> Bounds
  -> Res isStrict Token tokens CustomParseError a
unexpectedTopLevelItem token bounds =
  failWithCustomError
    (UnexpectedToken
      ("Unexpected token: `" ++ interpolate token ++
       "` at module level. Only function and constant declarations are currently supported."))
    bounds

||| Preserves the diagnostic associated with the most specific parsed item prefix.
invalidItemAfterPrefix :
     {isStrict : Bool}
  -> {tokens : List (Bounded Token)}
  -> ItemPrefix
  -> Token
  -> Bounds
  -> Res isStrict Token tokens CustomParseError a
invalidItemAfterPrefix itemPrefix token bounds =
  case itemPrefix.state of
    PrefixEffect _ locatedEffect =>
      failWithCustomError
        (ParseErrorWithMessage
          "Expected `fn` after `\{show locatedEffect.nodeValue}` effect modifier, found instead: `\{interpolate token}`.")
        bounds
    PrefixOrdinary visibility =>
      case visibility of
        Just _ =>
          failWithCustomError
            (ParseErrorWithMessage
              "Expected function or constant declaration after `pub` visibility modifier, found instead: `\{interpolate token}`.")
            bounds
        Nothing =>
          case itemPrefix.attributes of
            [<] => unexpectedTopLevelItem token bounds
            _ :< _ =>
              failWithCustomError
                (ParseErrorWithMessage
                  "Expected function declaration after attribute, found instead: `\{interpolate token}`.")
                bounds
    PrefixConst _ _ =>
      failWithCustomError
        (ParseErrorWithMessage
          "Expected a function or constant declaration after `const`, found instead: `\{interpolate token}`.")
        bounds
    PrefixConstEffect _ _ locatedEffect =>
      failWithCustomError
        (ParseErrorWithMessage
          "Expected `fn` after `\{show locatedEffect.nodeValue}` effect modifier, found instead: `\{interpolate token}`.")
        bounds

||| Dispatches the item keyword after attributes, visibility, constness, and effect
||| have been accumulated. This is the only top-level declaration dispatcher.
||| A `fn` keyword accepts every accumulated prefix; anything else is either the
||| name of a `const` value declaration or the most specific prefix diagnostic.
parseItemAfterPrefix : ItemPrefix -> Rule True SurfaceItem
parseItemAfterPrefix _ _ [] _ = Fail0 (B EOI NoBounds)
parseItemAfterPrefix itemPrefix nodeId
    ((B (TokKw KwFn) _) :: remaining) (SA recur) =
  let (visibility, prefixConstness, effect) = prefixComponents itemPrefix.state
      (constness, nextNodeId) = locatedConstness prefixConstness
   in succT $ parseFunctionDeclaration
        itemPrefix.itemNodeId itemPrefix.declarationStart
        (itemPrefix.attributes <>> []) visibility constness effect nextNodeId
        remaining recur
  where
    locatedConstness :
      PrefixConstness -> (Maybe (SurfaceAstNode FunctionConstness), Nat)
    locatedConstness NoPrefixConstness = (Nothing, nodeId)
    locatedConstness (LocatedPrefixConstness constness) = (Just constness, nodeId)
    locatedConstness (PendingPrefixConstness constBounds) =
      let (constnessNodeId, nextNodeId) = reserveNodeId nodeId
       in ( Just (surfaceAstNode
              (MkAstInfo constnessNodeId (sourceSpan constBounds)) ConstFunction)
          , nextNodeId)
parseItemAfterPrefix itemPrefix nodeId
    ((B token bounds) :: remaining) acc =
  case itemPrefix.state of
    PrefixConst visibility _ =>
      parseConstantDeclaration itemPrefix.itemNodeId itemPrefix.declarationStart
        (itemPrefix.attributes <>> []) visibility nodeId
        (B token bounds :: remaining) acc
    _ =>
      case token of
        TokKw keyword =>
          case unsupportedTopLevelItem keyword of
            Just parseError => failWithCustomError parseError bounds
            Nothing => invalidItemAfterPrefix itemPrefix token bounds
        _ => invalidItemAfterPrefix itemPrefix token bounds

||| Collects the ordered prefix of a top-level declaration. Attributes must precede
||| visibility, which must precede constness or a function effect; duplicate or
||| misplaced modifiers fall through to the terminal dispatcher and are rejected.
parseItemPrefix : ItemPrefix -> Rule True SurfaceItem
parseItemPrefix _ _ [] _ = Fail0 (B EOI NoBounds)
parseItemPrefix itemPrefix nodeId
    ((B token bounds) :: remaining) acc@(SA recur) =
  case token of
    TokOuterDoc _ =>
      failWithCustomError
        (UnsupportedFeature "Outer doc comments are not yet supported.") bounds

    TokInnerDoc _ =>
      failWithCustomError
        (UnsupportedFeature "Inner doc comments are not yet supported.") bounds

    TokSym SymHash =>
      case itemPrefix.state of
        PrefixOrdinary Nothing =>
          case parseAttribute nodeId
                 (B (TokSym SymHash) bounds :: remaining) acc of
            Fail0 parseError => Fail0 parseError
            Succ0 (attribute, nextNodeId) afterAttribute =>
              let nextPrefix =
                    { attributes := itemPrefix.attributes :< attribute } itemPrefix
               in succT $
                    parseItemPrefix nextPrefix nextNodeId afterAttribute recur
        _ => parseItemAfterPrefix itemPrefix nodeId
               (B (TokSym SymHash) bounds :: remaining) acc

    TokKw KwPub =>
      case itemPrefix.state of
        PrefixOrdinary Nothing =>
          let (visibilityNodeId, nextNodeId) = reserveNodeId nodeId
              locatedVisibility = surfaceAstNode
                (MkAstInfo visibilityNodeId (sourceSpan bounds)) VisibilityPublic
              nextPrefix =
                { state := PrefixOrdinary (Just locatedVisibility) } itemPrefix
           in succT $ parseItemPrefix nextPrefix nextNodeId remaining recur
        _ => parseItemAfterPrefix itemPrefix nodeId
               (B (TokKw KwPub) bounds :: remaining) acc

    TokKw KwConst =>
      case itemPrefix.state of
        PrefixOrdinary visibility =>
          let nextPrefix = { state := PrefixConst visibility bounds } itemPrefix
           in succT $ parseItemPrefix nextPrefix nodeId remaining recur
        _ => parseItemAfterPrefix itemPrefix nodeId
               (B (TokKw KwConst) bounds :: remaining) acc

    TokKw keyword =>
      case (itemPrefix.state, functionEffectFromKeyword keyword) of
        (PrefixOrdinary visibility, Just effectValue) =>
          let (effectNodeId, nextNodeId) = reserveNodeId nodeId
              locatedEffect = surfaceAstNode
                (MkAstInfo effectNodeId (sourceSpan bounds)) effectValue
              nextPrefix = { state := PrefixEffect visibility locatedEffect } itemPrefix
           in succT $ parseItemPrefix nextPrefix nextNodeId remaining recur
        (PrefixConst visibility constBounds, Just effectValue) =>
          let (constnessNodeId, afterConstnessNodeId) = reserveNodeId nodeId
              (effectNodeId, nextNodeId) = reserveNodeId afterConstnessNodeId
              locatedConstness = surfaceAstNode
                (MkAstInfo constnessNodeId (sourceSpan constBounds)) ConstFunction
              locatedEffect = surfaceAstNode
                (MkAstInfo effectNodeId (sourceSpan bounds)) effectValue
              nextPrefix =
                { state := PrefixConstEffect visibility locatedConstness locatedEffect }
                  itemPrefix
           in succT $ parseItemPrefix nextPrefix nextNodeId remaining recur
        _ => parseItemAfterPrefix itemPrefix nodeId
               (B (TokKw keyword) bounds :: remaining) acc

    _ => parseItemAfterPrefix itemPrefix nodeId
           (B token bounds :: remaining) acc

||| Parses one top-level item by collecting its prefix and dispatching once.
||| Tested by:
||| `const N: i64 = 4;`,
||| `pub unitary fn empty() {}`
||| `#[qasm_gate] pub fn annotated() {}`.
parseItem : Rule True SurfaceItem
parseItem _ [] _ = Fail0 (B EOI NoBounds)
parseItem nodeId ((B firstToken startBounds) :: remaining) acc =
  let (itemNodeId, nextNodeId) = reserveNodeId nodeId
   in parseItemPrefix
        (MkItemPrefix itemNodeId startBounds [<] (PrefixOrdinary Nothing))
        nextNodeId (B firstToken startBounds :: remaining) acc

||| Parses top-level items until end of input while preserving source order.
||| Items accumulate in a `SnocList` and are converted once at EOF. A valid lexer
||| stream must contain exactly one final `TokEOF`; missing EOF or tokens following
||| EOF are rejected. Each iteration resumes with both the remaining suffix and the
||| next free node ID returned by `parseItem`.
||| Tested by:
||| `const N: i64 = 4;\nfn arrays() { let c: [i32; N]; }`.
export
parseItems : SnocList SurfaceItem -> Rule True (List SurfaceItem)
parseItems _ _ [] _ =
    Fail0 (B EOI NoBounds)  -- every valid token stream must contain TokEOF
parseItems parsedItems nextNodeId [B TokEOF _] _ =
    Succ0 (parsedItems <>> [], nextNodeId) []
parseItems _ _ ((B TokEOF _) :: (B _ bounds) :: _) _ =
    Fail0 (B EOI bounds)
parseItems parsedItems nextNodeId tokens acc@(SA recur) =
    case parseItem nextNodeId tokens acc of
        Fail0 parseError =>
            Fail0 parseError

        Succ0 (parsedItem, followingNodeId) remaining =>
            succT $ parseItems (parsedItems :< parsedItem) followingNodeId remaining recur
