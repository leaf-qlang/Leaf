module Compiler.Frontend.Parser.RuleTypes

import Text.Bounds
import Text.Parse.Manual

import Compiler.Frontend.ASTPhases
import Compiler.Frontend.Source
import Compiler.Frontend.Token
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Parser.Error

%default total

public export
0 Rule : Bool -> Type -> Type
Rule strict result =
     SourceFileName
  => (nextNodeId : Nat)
  -> (tokens : List (Bounded Token))
  -> (0 acc : SuffixAcc tokens)
  -> Res strict Token tokens CustomParseError (result, Nat)

||| Transports accessibility along a parser result's suffix proof.
||| A non-consuming result retains the current witness; a consuming result uses
||| the strict-suffix recursion supplied by that witness.
export
0 suffixAccFrom :
     {0 strict : Bool}
  -> {0 before, after : List token}
  -> (0 suffix : Suffix strict after before)
  -> (0 acc : SuffixAcc before)
  -> SuffixAcc after
suffixAccFrom Same acc = acc
suffixAccFrom (Uncons suffix) (SA recur) = recur @{Uncons suffix}

||| Composes a parser or delimiter suffix with the current expression root.
export
0 suffixWithin :
     {0 strict : Bool}
  -> {0 root, before, after : List token}
  -> (0 step : Suffix strict after before)
  -> (0 within : Suffix False before root)
  -> Suffix False after root
suffixWithin step within = weaken $ trans step within

||| How a new expression is parsed: as a complete expression, at the start of
||| a statement, where a leading block form ends the statement, or as the head
||| of `if`, `while` or `for`, directly before a block.
public export
data ExpressionParseMode = CompleteExpression | StatementStartExpression | HeadExpression

||| Parses a value starting strictly after the beginning of the enclosing rule.
public export
0 StrictSuffixEntry : Type -> List (Bounded Token) -> Type
StrictSuffixEntry result root =
     (nextNodeId : Nat)
  -> (tokens : List (Bounded Token))
  -> (0 suffix : Suffix True tokens root)
  -> Res True Token tokens CustomParseError (result, Nat)

||| A nested expression selects the grammar for its position.
public export
0 ExpressionEntry : List (Bounded Token) -> Type
ExpressionEntry root = ExpressionParseMode -> StrictSuffixEntry SurfaceExpr root

||| The entry for nested expressions, together with what the expression being
||| parsed allows. Every operator and postfix level of one expression shares
||| it; a nested expression parsed through `entry` starts afresh.
|||
||| As in Rust, a head (`if FLAG { ... }`) does not allow struct literals, so an
||| uppercase name followed by `{` ends the head there. Inside parentheses,
||| brackets, blocks or a `return` value, a new expression allows them again.
public export
record SmallerExpression (root : List (Bounded Token)) where
  constructor MkSmallerExpression
  structLiteralsAllowed : Bool
  entry : ExpressionEntry root

||| Restricts an already-rooted expression entry to a strict suffix chosen by a type
||| parser. This lets array-length expressions share the enclosing expression's
||| structural recursion witness without calling the global expression entry.
export
rebaseSmaller :
     {0 root, tokens : List (Bounded Token)}
  -> SmallerExpression root
  -> (0 within : Suffix True tokens root)
  -> SmallerExpression tokens
rebaseSmaller smaller within =
  MkSmallerExpression smaller.structLiteralsAllowed (rebasedEntry smaller.entry within)
  where
    rebasedEntry : ExpressionEntry root -> (0 _ : Suffix True tokens root) -> ExpressionEntry tokens
    rebasedEntry enter inside mode nextNodeId remaining suffix =
      enter mode nextNodeId remaining (trans suffix inside)

||| A type parser whose array-length expressions are restricted to strict
||| suffixes of the type parser's current input.
public export
0 TypeRule : Bool -> Type -> Type
TypeRule strict result =
     SourceFileName
  => (nextNodeId : Nat)
  -> (tokens : List (Bounded Token))
  -> (smaller : SmallerExpression tokens)
  -> (0 acc : SuffixAcc tokens)
  -> Res strict Token tokens CustomParseError (result, Nat)

||| A parser phase whose current input may be the root itself or any suffix of it.
public export
0 RootedRule : Bool -> Type -> List (Bounded Token) -> Type
RootedRule strict result root =
     SourceFileName
  => (smaller : SmallerExpression root)
  -> (nextNodeId : Nat)
  -> (tokens : List (Bounded Token))
  -> (0 suffix : Suffix False tokens root)
  -> (0 acc : SuffixAcc tokens)
  -> Res strict Token tokens CustomParseError (result, Nat)

||| An expression-parser phase carrying both the recursive entry above and the
||| proof that its current input is a suffix of that entry's root input.
public export
0 ExpressionRule : Bool -> List (Bounded Token) -> Type
ExpressionRule strict root = RootedRule strict SurfaceExpr root

||| A parser phase whose current input is known to be a strict suffix of its root.
public export
0 NestedRule : Bool -> Type -> List (Bounded Token) -> Type
NestedRule strict result root =
     SourceFileName
  => (smaller : SmallerExpression root)
  -> (nextNodeId : Nat)
  -> (tokens : List (Bounded Token))
  -> (0 suffix : Suffix True tokens root)
  -> (0 acc : SuffixAcc tokens)
  -> Res strict Token tokens CustomParseError (result, Nat)

export
0 suffixWithinStrict :
     {0 strict : Bool}
  -> {0 root, before, after : List token}
  -> (0 step : Suffix strict after before)
  -> (0 within : Suffix True before root)
  -> Suffix True after root
suffixWithinStrict step within = orTrue $ trans step within
