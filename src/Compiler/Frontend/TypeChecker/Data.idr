module Compiler.Frontend.TypeChecker.Data

import Data.List1
import Data.SortedMap

import Compiler.Frontend.Resolver.Data
import Compiler.Frontend.TypeChecker.ArrayValue
import Compiler.Frontend.TypeChecker.Type
import Compiler.Frontend.ASTData
import Compiler.Frontend.ASTPhases
import Compiler.Frontend.QuantumAnnotations
import Compiler.Frontend.Syntax.AST
import Compiler.Frontend.Token

%default total

public export
data InferredType
  = TypeNotYetResolved
  | ResolvedType LeafType
  | NoValueType                                              -- not usable as a value: a module, or the prelude's `phase` or `Param`

public export
TypedSymbolInfo : Type
TypedSymbolInfo = SymbolInfo InferredType

public export
data QbitStorageStatus
  = PendingQbitClassification
  | NotQbitLocal
  | AssignedQbitStorage QuantumStorageProperties

public export
TypedLocalVarQualifiers : Type
TypedLocalVarQualifiers = LocalVarQualifiers QbitStorageStatus

public export
data ConstValue
  = ConstInteger Integer
  | ConstFloat Double
  | ConstBool Bool
  | ConstUnit
  | ConstTuple (List1 ConstValue)
  | ConstArray (ArrayValue ConstValue)    -- held compactly, so `[(); 1000000000]` takes no more memory than `[(); 1]`
  | ConstAngle Integer Integer            -- an angle32 or angle64 constant: numerator and denominator of a multiple of pi, kept
                                          -- exact as in DSL.Angle, in lowest terms with 0 < denominator <= 2^62 and
                                          -- -2 * denominator <= numerator < 2 * denominator; turns(1, 7) is ConstAngle 2 7
  | ConstReference ConstValue             -- a shared reference, holding its referent; a slice reference holds its elements as a ConstArray
  | ConstFunction SymbolId                -- the function a function value names

public export
data Coercion
  = ArrayToSlice Nat                       -- &[T; N] passed as &[T]; N is the slice's length, kept for constant evaluation and so
                                           -- lowering can specialize
  | MutableToSharedReference               -- &mut T passed as &T
  | ReferenceToInnerReference              -- & &T or &mut &T passed as &T: the inner reference is read and passed
  | BitToBool                              -- a bit condition: `if b` means `if b == 1`
  | Reborrow                               -- an exclusive reference, a &mut T or a qbit reference, used without being moved:
                                           -- `inc(m)` passes `&mut *m`, so m can be used again; always the node's first coercion.
                                           -- Also recorded while the referent's type is still open, so the reference may turn out
                                           -- to be a shared one to classical data, which is copied

public export
data BuiltinForm                           -- which documented overload of a builtin was chosen
  = SingleQbit                             -- measr(q), qalloc(), barrier(&q), and barrier(), for every qubit
  | SelectedQbits Nat                      -- measr(q1, q2, q3), barrier(&q1, &q2, &q3)
  | QbitArray Nat                          -- measr(qs), qalloc(3)
  | QbitSlice                              -- reset(qs), barrier(qs) with qs: &[qbit], whose length no type states
  | NoOverload                             -- len(a), rev(0..n)

public export
data Callee
  = FunctionCall SymbolId                  -- declared, prelude or associated function named at the call
  | MethodCall SymbolId                    -- resolved method
  | ValueCall                              -- a function-typed value or a gate held by a value, or a reference to one: a
                                           -- parameter or another local, a constant, adjoint(f), ctrl(..).apply(f)
  | BuiltinCall Builtin BuiltinForm

public export
data ArgumentPassing
  = ByValue                                -- copied (classical) or moved (quantum)
  | Threaded                               -- &q, &qs[1..], &mut x, or a qbit reference: the place is updated

public export
record CallResolution where
  constructor MkCallResolution
  callee          : Callee
  argumentPassing : List ArgumentPassing   -- one per argument, in order

public export
record TypeTables where
  constructor MkTypeTables
  -- Scope structure and lexical environments.
  scopes           : SortedMap ScopeId ScopeInfo
  nodeScopes       : SortedMap NodeId ScopeId                       -- lexical environment used to resolve a node
  -- Symbols, declaration metadata, and uses.
  symbols          : SortedMap SymbolId TypedSymbolInfo
  localVarsMeta    : SortedMap SymbolId TypedLocalVarQualifiers     -- Local/parameter declaration metadata, keyed by the corresponding SymbolId.
  memberScopes     : SortedMap SymbolId ScopeId                     -- Given a symbol, which scope contains its members? Member example: const and functions inside a module
  references       : SortedMap SymbolId (SnocList SymbolReference)  -- records where each symbol appears in the program
  -- Evaluated constant values.
  constValues      : SortedMap SymbolId ConstValue
  -- Types assigned to expression and pattern nodes.
  expressionTypes  : SortedMap NodeId LeafType                      -- every Expr node, type before any coercion, and every assignment target, type of its place
  patternTypes     : SortedMap NodeId LeafType                      -- patterns describe how to match or unpack a value and bind names to its parts.
  -- Typing decisions used by later compiler stages.
  coercions        : SortedMap NodeId (List Coercion)               -- Expr nodes whose value is implicitly converted, each with its conversions in the order they apply
  calls            : SortedMap NodeId CallResolution                -- every ExprCall / ExprMethodCall node

--------------------------------------------------------------------------------
-- Ownership
--------------------------------------------------------------------------------
-- To be filled by the OwnershipCheck pass from the typed AST; that pass is a stub
-- for now and leaves every table empty. An access event records what an operation
-- does to a place; whether that is legal, and whether it is the place's last use,
-- is decided by the ownership analysis over control flow.
--------------------------------------------------------------------------------

public export
data AccessKind
  = ReadAccess          -- Observe/copy a value without transferring ownership.
  | WriteAccess         -- Initialize or replace a value.
  | MoveAccess          -- Transfer ownership elsewhere.
  | SharedBorrowAccess  -- Borrow without allowing mutation through this borrow.
  | MutableBorrowAccess -- Borrow with permission to mutate through this borrow.
  | ConsumeAccess       -- Consume a resource without transferring it onward.

public export
data PlaceRoot
  = LocalRoot SymbolId   -- A local variable or parameter, including a generated local.
  | TemporaryRoot NodeId -- Temporary storage produced by an expression, such as f() in f().x.

-- Projections are applied from left to right, starting at the place's root.
public export
data PlaceProjection
  = FieldProjection SymbolId -- The resolved field declaration, not its written spelling.
  | TupleProjection Nat      -- A zero-based tuple element index.
  | IndexProjection NodeId   -- The expression computing an array/slice index or range.
  | DereferenceProjection    -- The storage reached through a reference.

-- A field SymbolId alone identifies a declaration, not a particular value's
-- storage. For p.x, retain LocalRoot p and [FieldProjection x].
-- Different index-expression IDs or reference roots do not prove disjointness:
-- ownership analysis must account for dynamic indices and reference aliasing.
public export
record Place where
  constructor MkPlace
  root        : PlaceRoot
  projections : List PlaceProjection

public export
record AccessEvent where
  constructor MkAccessEvent
  kind       : AccessKind -- Classified using types and the operation's semantics.
  place      : Place      -- The affected local, temporary, field, element or referent.
  occurrence : AstInfo    -- The access's AST occurrence and diagnostic source span.

-- What a loop, adjoint or ctrl body touches from outside it. Lowering turns
-- `updated` into letrec parameters and results, or into a unitary's inputs
-- and outputs, and passes `readOnly` in unchanged.
public export
record Footprint where
  constructor MkFootprint
  updated  : List Place
  readOnly : List Place

public export
data CleanupAction
  = ResetScratch SymbolId                 -- `scratch` local: uncompute, then release, at scope exit
  | UncomputeLocal SymbolId               -- `:=` local: uncompute when the enclosing function returns

public export
record OwnershipTables where
  constructor MkOwnershipTables
  -- Events directly attributed to an expression/statement, in local evaluation
  -- order; accesses recorded on child nodes must not be duplicated here.
  -- Compile-time-only references (e.g. path qualifiers) produce no access event.
  -- SortedMap key order is NOT execution order.
  accesses       : SortedMap NodeId (List AccessEvent)
  footprints     : SortedMap NodeId Footprint             -- loop / while / for / adjoint { } / ctrl(..) { } nodes
  cleanups       : SortedMap NodeId (List CleanupAction)  -- scope exits: block ends, return, break, continue
  borrowedPlaces : SortedMap SymbolId Place               -- reference locals: `let qv = &qs[1..]` gives qv -> qs[1..]

public export
record TypedModule where
  constructor MkTypedModule
  rootSymbolId    : SymbolId
  rootScopeId     : ScopeId
  ast             : TypedSourceFile
  typeTables      : TypeTables
  ownershipTables : OwnershipTables
