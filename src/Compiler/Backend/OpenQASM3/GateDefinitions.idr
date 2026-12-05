module Compiler.Backend.OpenQASM3.GateDefinitions

%default total

--------------------------------------------------------------------------------
-- OpenQASM 3 definitions of the gates that stdgates.inc does not define
--
-- stdgates.inc defines p, x, y, z, h, s, sdg, t, tdg, sx, rx, ry, rz, cx, cy,
-- cz, cp, crx, cry, crz, ch, swap, ccx, cswap, cu, CX, phase, cphase, id, u1,
-- u2 and u3, and OpenQASM 3 has U and gphase built in.
-- unitaryToOpenQasmGateCall attaches one of the definitions below to every
-- other gate it produces, and a program states the definition before the first
-- use of its gate. Each body equals its gate exactly, global phase included,
-- because under ctrl a global phase becomes a relative phase:
--   - sxdg is inv @ sx, and cs, csdg, ct, ctdg, csx, csxdg and cu1 apply ctrl @
--     to the one-qubit gate their name controls;
--   - cu2 and cu3 apply ctrl @ to U, with the global phase of u2 and u3 as a
--     phase on the control. A target may compute with angles modulo 2π:
--       - u2 and u3 in stdgates.inc halve a sum of angles, which can wrap
--         before the halving. So each angle, which the serializer writes in
--         [0, 2π), is halved on its own;
--       - unary minus binds tighter than /, so -theta/2 would mean (-theta)/2,
--         and the target computes -θ as 2π - θ, which the halving turns into
--         an extra π. So each angle is halved before it is negated:
--         -(theta/2);
--   - rxx, ryy, rzz and rzx are exp(-iθ/2 P⊗Q), with P on the first qubit and
--     Q on the second. rz(θ) between two cx gives exp(-iθ/2 Z⊗Z); h, or rx(π/2)
--     before and rx(-π/2) after, turns a Z factor into X or Y.
--------------------------------------------------------------------------------

public export
sxdgGateDefinition : String
sxdgGateDefinition = "gate sxdg a { inv @ sx a; }"

public export
csGateDefinition : String
csGateDefinition = "gate cs a, b { ctrl @ s a, b; }"

public export
csdgGateDefinition : String
csdgGateDefinition = "gate csdg a, b { ctrl @ sdg a, b; }"

public export
ctGateDefinition : String
ctGateDefinition = "gate ct a, b { ctrl @ t a, b; }"

public export
ctdgGateDefinition : String
ctdgGateDefinition = "gate ctdg a, b { ctrl @ tdg a, b; }"

public export
csxGateDefinition : String
csxGateDefinition = "gate csx a, b { ctrl @ sx a, b; }"

public export
csxdgGateDefinition : String
csxdgGateDefinition = "gate csxdg a, b { ctrl @ inv @ sx a, b; }"

public export
cu1GateDefinition : String
cu1GateDefinition = "gate cu1(lambda) a, b { ctrl @ u1(lambda) a, b; }"

public export
cu2GateDefinition : String
cu2GateDefinition =
  "gate cu2(phi, lambda) a, b { "
    ++ "p(-(pi/4)) a; p(-(phi/2)) a; p(-(lambda/2)) a; ctrl @ U(pi/2, phi, lambda) a, b; }"

public export
cu3GateDefinition : String
cu3GateDefinition =
  "gate cu3(theta, phi, lambda) a, b { "
    ++ "p(-(theta/2)) a; p(-(phi/2)) a; p(-(lambda/2)) a; ctrl @ U(theta, phi, lambda) a, b; }"

public export
rxxGateDefinition : String
rxxGateDefinition = "gate rxx(theta) a, b { h a; h b; cx a, b; rz(theta) b; cx a, b; h a; h b; }"

public export
ryyGateDefinition : String
ryyGateDefinition =
  "gate ryy(theta) a, b { rx(pi/2) a; rx(pi/2) b; cx a, b; rz(theta) b; cx a, b; rx(-pi/2) a; rx(-pi/2) b; }"

public export
rzzGateDefinition : String
rzzGateDefinition = "gate rzz(theta) a, b { cx a, b; rz(theta) b; cx a, b; }"

public export
rzxGateDefinition : String
rzxGateDefinition = "gate rzx(theta) a, b { h b; cx a, b; rz(theta) b; cx a, b; h b; }"
