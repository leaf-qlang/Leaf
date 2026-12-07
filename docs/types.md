### Leaf Basic Types

(1) Quantum computing specific types:
```leaf
bit, qbit, qstate
```

where the `qbit` type is used for ordinary qubits to which gates can be applied:
```leaf
let q: qbit = H(q);
```

while the `qstate` is used for expression that declare quantum states like this:

```leaf
let plusAlias : qstate = 1/sqrt(2) * (zero + one);
let oneAlias  : qstate = 1/sqrt(2) * (plus - minus);
```

(2) Angle types

```leaf
angle32, angle64
```

Leaf stores an angle exactly, as a rational multiple of $\pi$ in lowest terms in $[-2\pi, 2\pi)$, with a denominator of at most $2^{62}$.
`angle32` and `angle64` set the width $w$ of the OpenQASM `angle[w]` it is written as; the target rounds it to a step of $2\pi/2^w$.
The target computes the angle as a double first, so an `angle64` is only as precise as a double, about $10^{-15}$ rad.
Converting a floating-point value reduces it modulo $4\pi$ and rounds it to the nearest multiple of $2\pi/2^{32}$ for `angle32`, or of $4\pi/2^{64}$ for `angle64`.

(3) Param type:
```leaf
let theta: param = Param("theta");
```

(4) Signed integer types:
```leaf
i8, i16, i32, i64, i128
```

(5) Unsigned integer types:
```leaf
u8, u16, u32, u64, u128, usize
```

(6) Floating-point types:
```leaf
f32, f64
```

(7) Boolean type:
```leaf
bool
```

(9) Unit type:
```leaf
()
```
