This project is the compiler for the Leaf quantum programming language.

Leaf is a strongl, statically typed quantum programming language with a Rust-inspired syntax that compiles to OpenQASM 3. The compiler is implemented in Idris 2 and will support Lean-based formal verification of quantum algorithms.

Leaf follows Rust’s syntax conventions unless otherwise specified. Its quantum extensions introduce additional semantic rules; for example, qubit ownership is linear or affine. Unlike Rust, Leaf compiles programs to OpenQASM 3 code for execution on a quantum computer rather than to machine code.

The specification for the Leaf programming language can be found in `specs/Language-Syntax-Specification.rs`. Leaf is deliberately designed to replicate Rust’s basic syntax, with conservative extensions for quantum programming that are meant to look and feel like Rust.

The Markdown documentation for the Leaf language can be found in `docs/README.md` and the Markdown documents linked from it. Not all features described in the documentation are currently supported. A tentative list of unsupported features planned for future work can be found in `docs/todo.md`.

Whenever specification and documentation are in conlict and you need to take a decission based on those two, ask for clarifications.

The Leaf source code is organized as follows:

```text
src/
├── Core/                       # Quantum lambda calculus high-level IR (PLANNED)
├── DSL/                        # Idris 2 DSL low-level IR
├── Compiler/
│   ├── Frontend/
│   │   ├── Lexer/
│   │   ├── Parser/
│   │   ├── Syntax/
│   │   ├── Validator/
│   │   ├── Desugarer/
│   │   ├── Resolver/
│   │   ├── TypeChecker/        # WIP
│   │   └── Tooling/            # AST printing utilities
│   ├── Lowering/               # Translation between program representations
│   │   ├── ToCore/             # Typed AST (surface syntax) to high-level IR  (PLANNED)
│   │   └── CoreToDSL/          # High-level IR to low-level IR (PLANNED)
│   ├── Backend/                # Output code generation
│   │   └── OpenQASM3/          # Low-level IR to OpenQASM 3 3 3 
│   └── Exporter/               # Low-level IR to Lean exporter (PLANNED)
├── Leaf.idr                    # REPL entry point
└── Main.idr                    # Command-line entry point
test/                           # Tests folder
```

The intended compilation pipeline for Leaf code can be described as follows:

- Frontend: lexes and parses Leaf source code, validates and desugars its syntax, resolves names, and checks types, ownership, and effects to produce a checked AST.
- Lowering to Core: translates the checked AST into a small, typed IR based on quantum lambda calculus (TODO).
- Lowering to DSL: translates Core into the circuit-oriented IR implemented as an Idris 2 DSL (TODO).
- Exporter: generates an equivalent Lean representation from the Idris 2 DSL program representation (TODO).
- Backend: emits code in the target representation. OpenQASM 3 is currently supported; QIR support will be added later.

The current command-line pipeline stops when typchecking has run. The typechecker is still a work in progress. Later stages are either planned or work in progress.

Useful commands:

- Build the compiler: `pack build leaf`

- Run the current command-line frontend: `pack run leaf examples/01_coin_flip.rs`

- Run tests using the command used by CI: `pack -v test leaf`

Preserve the existing library dependencies, the code layout and the code conventions for both production and test code. Ask for clarification when uncertainty affects language semantics, public interfaces, dependencies, or the scope of the requested change. Follow existing conventions for routine implementation choices.

All code edits you should follow the clean code principles and common clean code practices. In general I prefer slightly longer but more explicit names to short ones. Avoid introducing helper functions for trivial single-line code fragments unless you really believe this will significantly improve code readability and ease of understanding. The names of helper functions should describe explicitly what each function is doing. As I already said, longer but more descriptive names are fine with me.

The Leaf executable runs the compiler on a Leaf program supplied as an input file argument, as far as the copiler pipeline is implemented (currently from lexing up to type checking) and print outs errors is any. This is an useful tool for debugging because if the compiler passes, it prints a representation of the AST of the program using the `ASTDebugPrinter`. The output is mostly self explanatory and ">" means the node on the right is the only child of the node on the left. Then it uses `ASTPrettyPrinter` to reconstruct the program soyrce code starting from its AST representation in two styles: lax, which adds only the parentheses needed for the output to re-parse to the same tree, and strict, which also parenthesizes every unary, binary, cast and range expression. 

## Totality and proofs

- Keep `%default total`. Never use `believe_me` or `postulate`, and never weaken a type or proof obligation to make code compile. Stop and ask instead.
- Use `assert_smaller` only for a genuine subterm that the totality checker cannot see. Justify any new `assert_total` in a comment.
- Do not add holes. Use `UnsupportedFeature` for constructs outside the current release, `notImplemented` for unfinished branches, and `unreachable` for broken invariants.

## Testing

- Do not weaken or erase tests just to make the test suite pass, test should be modified such that will test expected behavior in the code.