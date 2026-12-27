
### Features Pending Implementation

This document compiles a list of features which are covered by the [language documentation](README.md) but not planned to be included in the Alpha release.

#### Planned for Beta release:

- Lean serializer.
- Core (Quantum Lambda Calculus IR) handles classical code.
- Lowering code handles classical expressions.
- Add a classical expression to:
  - Idris2 DSL.
  - Lean exported code.
  - OpenQASM 3 serializer.

#### To be delivered in the first Release Candidate and subsequent releases:

- Modules and imports.
- Uncomputation support, enable: `:=`, `uncompute`, `scratch`.
- Handle supports adjoint/ctrl function clauses.
- Support for `adjoint` operation.
- Support for `ctrl` blocks: `ctrl(...) { ... }`. The callable form `ctrl(...).apply(f)` is supported.
- Quantum contracts.
- Add parametrized angles to language core, Idris2 DSL, OpenQASM 3 serializer.
- Add support for `affine` qubits.


#### Long-term plans:

- Quantum conditionals.
  - `qif`+`qelse` & `qmatch`.
  - `sif`+`selse` & `smatch`.
- Rust style generic types and generic const parameters.
- Quantum Boolean data and Boolean coherent operations.
- Signed/unsigned quantum integers and quantum arithmetic.
- Signed/unsigned quantum floats and quantum operations.
- Arrays, tuples formed from the 3 above must work.
- Sum & Product data types:
  - `enum`
  - `qenum`
  - `struct` + `impl` blocks.
- Recursive data structures.
- Documentation comments.


