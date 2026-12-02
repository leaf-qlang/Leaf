### Function Attributes

By default, a quantum program written in Leaf is compiled as a flat OpenQASM file. Function attributes instruct the compiler to generate OpenQASM subroutines that correspond to functions in Leaf code, possibly generating more compact OpenQASM code. Two such attributes are currently supported: `qasm_gate` and `qasm_def` which are mutually exclusive. A function decorated with `qasm_gate` attribute is compiled to a `gate` unitary OpenQASM subroutine while a function decorated to `qasm_def` is compiled to a general `def` OpenQASM subroutine. Only functions with unitary, isometry and coisometry effects accept `qasm_gate` attribute. The attribute argument translates to OpenQASM routine name. If an attribute does not have a string argument, the function name is used instead for OpenQASM routine name, being interpreted as a default argument.

```leaf
#[qasm_gate]
unitary fn myfun(q: qbit) -> qbit {
  let q = H(q);
  q
}

#[qasm_gate("qasm_subroutine_name")]
unitary fn myfun(q: qbit) -> qbit {
  let q = H(q);
  q
}

#[qasm_def]
general fn myfun(q: qbit) -> bit {
  let q = H(q);
  measr(q)
}

#[qasm_def("qasm_subroutine_name")]
general fn myfun(q: qbit) -> bit {
  let q = H(q);
  measr(q)
}
```

**Note on `qasm_gate` signatures.** A function annotated with `qasm_gate` must return the unit type `()`, which is also what an omitted return type means. Its parameters can only be of type `angle32`, `angle64`, `qbit` (also written `linear qbit` or `affine qbit`) or `&qbit`; arrays, slices and tuples are not accepted. It must have at least one `qbit` or `&qbit` parameter, and its angle parameters, if it has any, must be either all `angle32` or all `angle64`.

**Note on `qasm_def` signatures.** A function annotated with `qasm_def` can take any number of parameters and returns a single value. Every parameter type and the return type must be the unit type `()` (an omitted return type is unit), one of `bit`, `qbit` (also written `linear qbit` or `affine qbit`), `bool`, `i8`, `i16`, `i32`, `i64`, `i128`, `u8`, `u16`, `u32`, `u64`, `u128`, `f32`, `f64`, `angle32` or `angle64`, an array of one of these types, or a reference to a `qbit` or to an array of `qbit`s, such as `&[qbit; 4]`. Slices, tuples and nested arrays are not accepted.

