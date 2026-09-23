"""Exact algebra checks for the explanatory examples; not a DRK proof.

Requires SymPy. A paper-local installation in .build/python-deps is also
recognized, so the verification does not require changing a global Python.
"""
from pathlib import Path
import hashlib
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / ".build" / "python-deps"))
import sympy as sp

checks = []


def check(name, condition):
    if not bool(condition):
        raise AssertionError(name)
    checks.append(name)
    print(f"PASS {name}")


def zero(name, expression):
    check(name, sp.simplify(expression) == 0)


# Independent holomorphic and antiholomorphic coordinates make metric
# differentiation algebraic; their interpretation as conjugates is imposed later.
z1, z2, b1, b2 = sp.symbols("z1 z2 b1 b2")
for eps in (1, -1):
    d = 1 + eps * (z1 * b1 + z2 * b2)
    potential = eps * sp.log(d)
    h = sp.Matrix(2, 2, lambda i, j: sp.diff(
        potential, (z1, z2)[i], (b1, b2)[j]))
    zero(f"signed metric determinant epsilon={eps}", h.det() - d**-3)

# Primitive joint-volume weights and the sixth-root kernel of the covering map.
check("primitive circle weights (-2,3)", 3 * (-2) + 2 * 3 == 0
      and sp.gcd(2, 3) == 1)
check("combined Lie algebra dimension", 3**2 + 2**2 - 1 == 12)
kernel_exponents = []
for k in range(6):
    # A=zeta^2 I3, B=zeta^-3 I2, zeta=exp(2 pi i k/6).
    a, b, c = 2 * k % 6, -3 * k % 6, k
    check(f"center element {k} has unit special-unitary determinants",
          (3 * a) % 6 == 0 and (2 * b) % 6 == 0)
    check(f"center element {k} maps to identity",
          (-2 * c + a) % 6 == 0 and (3 * c + b) % 6 == 0)
    kernel_exponents.append((a, b, c))
check("six distinct central presentations", len(set(kernel_exponents)) == 6)

# Compute the table's weights from tensor/exterior/dual operations.
rows = [
    ("q_L", (-2) + 3, 1, 1, sp.Rational(1, 6), 3 * 2),
    ("u_R^c", 2 * (-2), 2, 0, sp.Rational(-2, 3), sp.binomial(3, 2)),
    ("d_R^c", -(-2), 2, 0, sp.Rational(1, 3), 3),
    ("ell_L", -3, 0, 1, sp.Rational(-1, 2), 2),
    ("e_R^c", 2 * 3, 0, 0, sp.Integer(1), sp.binomial(2, 2)),
]
for name, q, triality, parity, y, dim in rows:
    check(f"{name} hypercharge", sp.Rational(q, 6) == y)
    check(f"{name} descends through Z6", (q + 2 * triality + 3 * parity) % 6 == 0)
check("one-generation internal component count", sum(r[-1] for r in rows) == 15)
check("quark electric charges", [sp.Rational(1, 6) + t for t in
      (sp.Rational(1, 2), sp.Rational(-1, 2))] == [sp.Rational(2, 3), sp.Rational(-1, 3)])
check("lepton electric charges", [sp.Rational(-1, 2) + t for t in
      (sp.Rational(1, 2), sp.Rational(-1, 2))] == [0, -1])
check("exterior-square decomposition dimension", sp.binomial(5, 2)
      == sp.binomial(3, 2) + 3 * 2 + sp.binomial(2, 2))

# Exact polynomial checks of the Hermitian determinant and boost.
x0, x1, x2, x3 = sp.symbols("x0 x1 x2 x3", real=True)
X = sp.Matrix([[x0 + x3, x1 - sp.I * x2],
               [x1 + sp.I * x2, x0 - x3]])
zero("Hermitian determinant is Minkowski form", X.det() - (x0**2 - x1**2 - x2**2 - x3**2))
t = sp.symbols("t", positive=True)
A = sp.diag(t, 1 / t)
Xp = A * X * A.conjugate().T
zero("boost preserves determinant", Xp.det() - X.det())
c, s = (t**2 + t**-2) / 2, (t**2 - t**-2) / 2
zero("boost time component", (Xp[0, 0] + Xp[1, 1]) / 2 - (c * x0 + s * x3))
zero("boost spatial component", (Xp[0, 0] - Xp[1, 1]) / 2 - (s * x0 + c * x3))
zero("boost transverse component", Xp[0, 1] - X[0, 1])
a, b, u, v = sp.symbols("a b u v", real=True)
psi = sp.Matrix([a + sp.I * b, u + sp.I * v])
zero("one spinor square is null", (psi * psi.conjugate().T).det())

check("canonical spinor parity ranks", sp.binomial(2, 0) + sp.binomial(2, 2)
      == sp.binomial(2, 1) == 2)
check("cubic section dimension", sp.binomial(3 + 2, 2) == 10)
check("twisted determinant degree", 3 + 2 * 3 == 9)

# Check the new real projective Killing generator against both signed metrics.
for eps in (1, -1):
    zs, bs = (z1, z2), (b1, b2)
    phi = eps * sp.log(1 + eps * (z1*b1 + z2*b2))
    h = sp.Matrix(2, 2, lambda i,j: sp.diff(phi,zs[i],bs[j]))
    vs = (1 + eps*z1**2, eps*z1*z2)
    vb = (1 + eps*b1**2, eps*b1*b2)
    for i in range(2):
        for j in range(2):
            lie = sum(vs[k]*sp.diff(h[i,j],zs[k])
                      + vb[k]*sp.diff(h[i,j],bs[k])
                      + sp.diff(vs[k],zs[i])*h[k,j]
                      + sp.diff(vb[k],bs[j])*h[i,k] for k in range(2))
            zero(f"projective Killing equation epsilon={eps}, component={i}{j}", lie)

baseline = ROOT / "archive/2026-09-17-first-full-draft/tex/introduction.tex"
original = baseline.read_text()
check("archived approved introduction preserved",
      hashlib.sha256(baseline.read_bytes()).hexdigest() ==
      "a824492e7f212a3549892a0ac4f3e804441279dafe8fe083b6ab562e1f99bce3")
expected = original.replace("compact-dual object", r"$\CH^2/\CP^2$ compact dual")
expected = expected.replace("compact-dual space", r"$\CH^2/\CP^2$ compact dual")
check("introduction changes limited to requested terminology",
      (ROOT / "tex/introduction.tex").read_text() == expected)
print(f"\n{len(checks)} exact checks passed.")
print("These checks validate displayed algebra and the limited introduction edits.")
print("They do not establish physical dynamics or derive the response-model requirements from primitive closure.")
