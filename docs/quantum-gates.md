### Quantum Gates

Example gate applications:

```leaf
let q: qbit = H(q);

// or:

let q = H(q);
```

For a two-qubit gate:

```leaf
let (q0, q1): (qbit, qbit) = CX(q0, q1);

// or:

let (q0, q1) = CNOT(q0, q1);
```

These gates are prelude functions. Besides taking and returning qubits, they can borrow their qubit arguments:

```leaf
H(&q);
CNOT(&q1, &q2);
```

Qubits are mutable by default, so the `H(&q)` syntax accepted by Leaf would have been written in Rust as: `H(&mut q)`. All prelude quantum gates CAN be shadowed by a local declaration. Gate angles are in radians. Angle values (angle32, angle64 and float literals) are stored modulo 4π in the [-2π, 2π) range. OpenQASM 3 angles lie in [0, 2π), so a negative angle is written shifted up by 2π; when that flips the sign of a gate whose angle has period 4π, the compiler adds a `gphase(pi)` on the gate's controls. Each section below gives the periods of its angles.

### Identity

```leaf
I(&q);
```

### Global Phase Gate

`GPHASE(λ)` multiplies the whole quantum state by e^{iλ}. It takes no qubit argument and returns `()`. On its own the phase cannot be observed; under `ctrl` it becomes a relative phase on the control qubits. It compiles to the OpenQASM 3 `gphase` instruction. The angle λ is 2π-periodic.

```leaf
GPHASE(λ);
```

### Single-Qubit Gates

```leaf
X(&q);
Y(&q);
Z(&q);
H(&q);
S(&q);
SDG(&q);
SX(&q);
SXDG(&q);
T(&q);
TDG(&q);
```

### Single-Qubit Rotation Gates

Rotation angles are 4π-periodic.

```leaf
RX(θ, &q);
RY(θ, &q);
RZ(θ, &q);
```

### Single-Qubit Parametric Gates

The U gates serialize to their OpenQASM 3 definitions: U(θ, φ, λ) is the built-in OpenQASM 3 gate, and U1, U2 and U3 are defined in the OpenQASM 3 stdgates.inc library.

```leaf
U(θ, φ, λ, &q);

U1(λ, &q);                // U1(λ) = U(0,0,λ) = p(λ)
U2(φ, λ, &q);             // U2(φ,λ) = U3(π/2,φ,λ) = e^{−i(φ+λ+π/2)/2} · U(π/2,φ,λ)
U3(θ, φ, λ, &q);          // U3(θ,φ,λ) = e^{−i(θ+φ+λ)/2} · U(θ,φ,λ)
```

The U gate uses the OpenQASM 3 definition which differs by the global phase e^{iθ/2} from Qiskit's U gate:

```text
U(θ, φ, λ) = e^{iθ/2} · | cos(θ/2)           −e^{iλ} sin(θ/2)     |
                        | e^{iφ} sin(θ/2)     e^{i(φ+λ)} cos(θ/2)  |
```

It follows that U3(θ, φ, λ) = RZ(φ) · RY(θ) · RZ(λ). The periods of the angles differ from gate to gate:

| Gate | θ  | φ  | λ  |
| ---- | -- | -- | -- |
| U    | 2π | 2π | 2π |
| U1   | —  | —  | 2π |
| U2   | —  | 4π | 4π |
| U3   | 4π | 4π | 4π |

Up to a global phase every angle has period 2π. When one of these gates is controlled, for example with `ctrl` or as CU1, CU2 or CU3, the global phase becomes a relative phase, so the 4π periods in the table become observable. Storing angles modulo 4π is therefore safe for all four gates.

### Controlled Phase Gates

The phase `P(λ)` gate is the controlled version of GPHASE, as defined by the OpenQASM 3 stdgates.inc library. It multiplies the |1⟩ component of its qubit by e^{iλ}, and λ is 2π-periodic. These two forms are equivalent:

```leaf
P(λ, &q);

ctrl(&q) {
  GPHASE(λ);
}
```

The controlled phase `CP(λ)` gate is the controlled version of P, mirroring the definition in the OpenQASM 3 stdgates.inc library. It multiplies the |11⟩ component of its two qubits by e^{iλ}, so it does not matter which qubit is the control, and λ is 2π-periodic. CP(λ) equals CU1(λ). These two forms are equivalent:

```leaf
CP(λ, &q1, &q2);

ctrl(&q1) {
  P(λ, &q2);
}
```

### Other Controlled Gates

Except for CU (described below), each controlled gate applies `ctrl @` to the corresponding OpenQASM 3 gate, so a global phase in that gate's definition becomes a relative phase on the control qubit.

```leaf
CX(&q1, &q2);
CNOT(&q1, &q2);
CY(&q1, &q2);
CZ(&q1, &q2);
CH(&q1, &q2);
CS(&q1, &q2);
CSDG(&q1, &q2);
CSX(&q1, &q2);
CSXDG(&q1, &q2);
CT(&q1, &q2);
CTDG(&q1, &q2);
CRX(θ, &q1, &q2);
CRY(θ, &q1, &q2);
CRZ(θ, &q1, &q2);
CU(θ, φ, λ, γ, &q1, &q2);
CU3(θ, φ, λ, &q1, &q2);
CU2(φ, λ, &q1, &q2);
CU1(λ, &q1, &q2);
CP(λ, &q1, &q2);
```

CRX, CRY and CRZ have period 4π in θ. CU1, CU2 and CU3 have the periods of U1, U2 and U3 in the table above. CP, the controlled phase gate described above, has period 2π in λ.

`CU(θ, φ, λ, γ)` Leaf gate compiles to the OpenQASM 3 `cu` gate from stdgates.inc. Its fourth angle γ adds a relative phase on the control qubit as shown in its OpenQASM definition:

```text
gate cu(θ, φ, λ, γ) a, b { p(γ-θ/2) a; ctrl @ U(θ, φ, λ) a, b; }
```

CU has period 4π in θ and 2π in φ, λ and γ.

### Two-Qubit Interaction Gates

Rotation angles are 4π-periodic.

```leaf
SWAP(&q1, &q2);
RXX(θ, &q1, &q2);
RYY(θ, &q1, &q2);
RZZ(θ, &q1, &q2);
RZX(θ, &q1, &q2);
```

RXX, RYY and RZZ treat their two qubits alike. RZX does not: RZX(θ) = exp(−iθ/2 · Z⊗X), so Z acts on the first qubit and X on the second.

### Three-Qubit Gates

```leaf
CCX(&q1, &q2, &q3);
CSWAP(&q1, &q2, &q3);
```

### Barrier

Barrier is a built-in function, not a quantum gate, and is compiled directly to an OpenQASM 3 barrier instruction:

```leaf
barrier();
barrier(&q1, &q2);
barrier(&qs);
```

A barrier cannot consume qubits, so its qubit arguments must be borrowed. With no arguments, `barrier()` applies to every qubit, like OpenQASM 3's `barrier;`. It returns `()`.

### Handling Parameterized Gates

The angle arguments of parameterized gates can be of type param, angle32 or angle64, or it can be float literals.

(i) an angle is stored exactly, as a rational multiple of π in lowest terms in [-2π, 2π), with a denominator of at most 2^62. angle32 and angle64 set the width of the OpenQASM 3 angle it is written as, e.g. `angle[32](3*pi/7)`; the target rounds it to a step of 2π/2^32 or 2π/2^64. The target computes the angle as a double first, so an angle64 is only as precise as a double, about 10⁻¹⁵ rad. A floating-point value is reduced modulo 4π and rounded to the nearest multiple of 2π/2^32 for angle32, or of 4π/2^64 for angle64.


```leaf
let angle: angle64 = 1.07;
let q: qbit = U1(angle, q);
```

(ii) a float literal is read as an angle, just as in `let a: angle32 = 1.12;`. A value of type f32 or f64 is never converted to an angle implicitly; convert it explicitly with `as`:

```leaf
let q: qbit = U1(0.25, q);

let x: f64 = 0.25;
let q: qbit = U1(x as angle64, q);
```

(iii) use turns(n, d) to write the fraction n/d of 2π; n and d are integers, d > 0. The expected type selects angle32 or angle64, angle32 by default. The result is exact for d up to 2^62; a constant d above 2^62 is a compile error, and otherwise the result is rounded like a floating-point value.

```leaf
turns(1, 4) = π/2;
turns(-1, 4) = -π/2;
```

```leaf
let q: qbit = U1(turns(1, 7), q);
```

(iv) use symbolic compile-time parameters that get compiled to OpenQASM "input" parameters.

```leaf
let theta: param = Param("theta");
let q: qbit = U1(theta, q);
```
