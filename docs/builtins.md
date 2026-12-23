### Built-in Functions


#### [Qubit operations](quantum-data-operations.md#operations-on-qubits):
```leaf
qalloc(), measr(), discard(), reset(), uncompute(), weaken(), tensor()
```

#### [Quantum contracts](quantum-contracts.md#quantum-contracts):
```leaf
clean(), basis(), isolated(), product(), separable(), stabilized()
```

#### [Circuit operations](quantum-gates.md#barrier):
```leaf
barrier()
```

#### [Adjoint operations](adjoint-operator.md):
```leaf
adjoint()
```

#### [Control operations](control-modifiers.md):
```leaf
ctrl().on().apply()
```

####  Array, slice and range operations:

`len()` returns the number of elements of an array, a slice, or a reference to either, as a `usize`.

`rev()` reverses a range, which is how a `for` loop counts down. It requires a range with both endpoints, so `rev(1..)` and `rev(..6)` are invalid.

```leaf
for i in rev(1..6) {
  // 5, 4, 3, 2, 1
}
```

#### Angles and phases:

The `turns(n, d)` Prelude function converts the fraction n/d of 2π into an angle where `n` and `d` are integers, `d > 0`. A constant `d` above 2^62 is a compile error. The angle type is either `angle32` or `angle64`, `angle32` is the default. Angles support basic operations and are represented internally by the compiler as 2π times a decimal in the [-1, 1) range:

```leaf
turns(1, 4) = π/2;
```

Parametric angles are serialized as circuit parameters (`input`) in OpenQASM 3. Declaring angle parameters in Leaf code can be done via the `Param()` Prelude built-in:

```leaf
Param("theta")
```

#### Trigonometric Prelude functions:

```leaf
cos(), acos(), sin(), asin(), tan(), atan()
```

Trigonometric functions apply to `f32` and `f64`.

#### Math utility Prelude functions:

```leaf
abs(), exp(), ceil(), floor(), ln(), log2(), log10(), max(), min(), round(), sqrt()
```
Here `abs` can be applied to signed integers and floats, `min/max` apply to any numeric type, and all the other functions apply to `f32` and `f64` only. Each function is overloaded per numeric type and its result has the type of its argument(s): `sqrt(x)` is an `f32` when `x` is an `f32` and an `f64` when `x` is an `f64`, and `min(a, b)` requires `a` and `b` to have the same type. Use `as` to convert between numeric types.


Complex-valued `phase()` Prelude function are intended to be used as helper for quantum states specification but quantum states are not yet supported.

```leaf
phase(1.23) = exp(i * 1.23);
```