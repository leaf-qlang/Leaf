### Borrow Syntax

Borrowing syntax in Leaf follows the borrow syntax used by the Rust programming language except for the `qbit` type. Since a qubit operation cannot be read-only (with the trivial exception of the identity gate), any qubit used as function argument must be consumed either by applying a unitary operation on the qubit (which generates a new qubit), by applying a `measure` or `reset` operation or by explicit discarding using the `discard` built-in function. For this reason `&mut qbit` syntax is redundant and for borrowing qubits the simpler `&qbit` syntax will be used. A reference to a qubit reference is treated like a qubit reference and is also mutable by default.

The `linear` and `affine` qualifiers are never written behind a reference. A qualifier states how the owner of a qubit must consume it: a linear qubit exactly once, an affine qubit at most once. A reference only borrows the qubit and never consumes it; when the borrow ends, the qubit is still owned by its owner, which remains responsible for consuming it. Borrowing a linear qubit and borrowing an affine qubit therefore both give a `&qbit`. This holds wherever the qualifier would appear inside the borrowed type:

```leaf
let r: &qbit = &q;                 // valid, whether q is linear or affine
let v: &[qbit] = &qs[..];          // valid, whether qs holds linear or affine qubits
let r: &affine qbit = &q;          // INVALID
let r: &(linear qbit) = &q;        // INVALID
let a: &[affine qbit; 2] = &qs;    // INVALID
```
