#!/usr/bin/env python3
"""Exact algebra for the CH2/CP2 carried-frame metric calculation.

Uses rational Gaussian matrices and Laurent polynomials, with no numerical
sampling or third-party dependencies. This is an executable algebra check,
not a Lean proof, and does not derive a physical action from DRK.
"""
from fractions import Fraction as Q
from pathlib import Path
import json


class Gaussian:
    def __init__(self, real=0, imag=0):
        self.r, self.i = Q(real), Q(imag)

    @staticmethod
    def cast(x):
        return x if isinstance(x, Gaussian) else Gaussian(x)

    def __add__(self, other):
        o = self.cast(other)
        return Gaussian(self.r + o.r, self.i + o.i)

    __radd__ = __add__

    def __neg__(self):
        return Gaussian(-self.r, -self.i)

    def __sub__(self, other):
        return self + -self.cast(other)

    def __mul__(self, other):
        o = self.cast(other)
        return Gaussian(self.r * o.r - self.i * o.i,
                        self.r * o.i + self.i * o.r)

    __rmul__ = __mul__

    def conjugate(self):
        return Gaussian(self.r, -self.i)

    def __eq__(self, other):
        o = self.cast(other)
        return (self.r, self.i) == (o.r, o.i)


class Laurent:
    """Finite rational Laurent polynomials in (lambda1, lambda2, lambda3)."""
    def __init__(self, terms=None):
        self.terms = {k: Q(v) for k, v in (terms or {}).items() if v}

    @staticmethod
    def monomial(coefficient=1, powers=(0, 0, 0)):
        return Laurent({powers: Q(coefficient)})

    @staticmethod
    def cast(x):
        return x if isinstance(x, Laurent) else Laurent.monomial(x)

    def __add__(self, other):
        out = self.terms.copy()
        for k, v in self.cast(other).terms.items():
            out[k] = out.get(k, 0) + v
        return Laurent(out)

    __radd__ = __add__

    def __neg__(self):
        return Laurent({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self + -self.cast(other)

    def __mul__(self, other):
        out = {}
        for a, u in self.terms.items():
            for b, v in self.cast(other).terms.items():
                k = tuple(x + y for x, y in zip(a, b))
                out[k] = out.get(k, 0) + u * v
        return Laurent(out)

    __rmul__ = __mul__

    def __truediv__(self, other):
        o = self.cast(other)
        assert len(o.terms) == 1, "Only monomial division is needed."
        (b, v), = o.terms.items()
        return Laurent({tuple(x - y for x, y in zip(a, b)): u / v
                        for a, u in self.terms.items()})

    def __eq__(self, other):
        return self.terms == self.cast(other).terms


def mm(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def subtract(a, b):
    return [[x - y for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def dagger(a):
    return [[x.conjugate() for x in col] for col in zip(*a)]


def bracket(a, b):
    return subtract(mm(a, b), mm(b, a))


def lie_basis(epsilon):
    z, i = Gaussian(), Gaussian(0, 1)
    basis = [
        [[i, z, z], [z, i, z], [z, z, -2 * i]],
        [[z, i, z], [i, z, z], [z, z, z]],
        [[z, Gaussian(1), z], [Gaussian(-1), z, z], [z, z, z]],
        [[i, z, z], [z, -i, z], [z, z, z]],
    ]
    for u, v in [(Gaussian(1), z), (i, z), (z, Gaussian(1)), (z, i)]:
        basis.append([[z, z, u], [z, z, v],
                      [-epsilon * u.conjugate(), -epsilon * v.conjugate(), z]])
    return basis


def coordinates(a):
    return [-a[2][2].i / 2, a[0][1].i, a[0][1].r,
            (a[0][0].i - a[1][1].i) / 2,
            a[0][2].r, a[0][2].i, a[1][2].r, a[1][2].i]


def structure_constants(epsilon):
    basis = lie_basis(epsilon)
    constants = []
    for a in basis:
        row = []
        for b in basis:
            comm = bracket(a, b)
            coeff = coordinates(comm)
            reconstructed = [[sum(coeff[k] * basis[k][u][v] for k in range(8))
                              for v in range(3)] for u in range(3)]
            assert reconstructed == comm
            row.append(coeff)
        constants.append(row)
    return constants


def check_ricci(epsilon):
    c = structure_constants(epsilon)
    l1, l2, l3 = [Laurent.monomial(powers=p) for p in
                  [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    d = [6 * l1] + [2 * l2] * 3 + [2 * l3] * 4
    gamma = [[[((d[k] * c[i][j][k] - d[i] * c[j][k][i]
                 + d[j] * c[k][i][j]) / (2 * d[k]))
               for k in range(8)] for j in range(8)] for i in range(8)]
    ric = [[sum((gamma[j][k][m] * gamma[i][m][i]
                 - gamma[i][k][m] * gamma[j][m][i]
                 - gamma[m][k][i] * c[i][j][m])
                for i in range(8) for m in range(8))
            for k in range(8)] for j in range(8)]
    r1 = 3 * l1 / (2 * l3 * l3)
    r2 = Laurent.monomial() / l2 + l2 / (2 * l3 * l3)
    rp = Laurent.monomial(3 * epsilon) / l3 - 3 * (l1 + l2) / (4 * l3 * l3)
    expected = [r1] + [r2] * 3 + [rp] * 4
    for j in range(8):
        for k in range(8):
            assert ric[j][k] == (d[j] * expected[j] if j == k else 0), (epsilon, j, k)
    scalar = sum(ric[j][j] / d[j] for j in range(8))
    formula = (Laurent.monomial(3) / l2 + Laurent.monomial(12 * epsilon) / l3
               - 3 * (l1 + l2) / (2 * l3 * l3))
    assert scalar == formula

    # Horizontal orthonormal vectors are p_i / sqrt(2 lambda3).
    # For a connection on G -> G/H, F(p_i,p_j) = -[p_i,p_j]_h.
    raw = [sum(c[i][j][a] ** 2 for i in range(4, 8) for j in range(i + 1, 8))
           for a in range(4)]
    fw_norm = Laurent.monomial(2 * sum(raw[1:])) / (4 * l3 * l3)
    db_norm = Laurent.monomial(raw[0]) / (4 * l3 * l3)
    assert fw_norm == Laurent.monomial(3) / (l3 * l3)
    assert db_norm == Laurent.monomial(Q(1, 2)) / (l3 * l3)
    submersion = (Laurent.monomial(12 * epsilon) / l3
                  + Laurent.monomial(3) / l2
                  - (l2 * fw_norm + 6 * l1 * db_norm) / 2)
    assert scalar == submersion
    # Horizontal curvature signs change with epsilon, but squared norms do not.
    assert raw == [Q(2), Q(2), Q(2), Q(2)]
    return {
        "epsilon": epsilon,
        "ricci_components_checked_as_Laurent_identities": 64,
        "ricci_eigenvalues": ["3*l1/(2*l3^2)", "1/l2+l2/(2*l3^2)",
                              f"{3*epsilon}/l3-3*(l1+l2)/(4*l3^2)"],
        "multiplicities": [1, 3, 4],
        "scalar_curvature": f"3/l2{12*epsilon:+d}/l3-3*(l1+l2)/(2*l3^2)",
        "scalar_submersion_identity": "passed",
        "kernel_normalization": "l3=2",
        "curvature_two_form_norms_at_l3_2": {"FW": "3/4", "db": "1/8"},
    }


def matrix_rank(rows, ncols):
    """Exact row elimination, retaining only independent pivot rows."""
    pivots = {}
    for row in rows:
        row = [Q(x) for x in row]
        for j in range(ncols):
            if not row[j]:
                continue
            if j in pivots:
                factor = row[j]
                row = [a - factor * b for a, b in zip(row, pivots[j])]
            else:
                factor = row[j]
                pivots[j] = [a / factor for a in row]
                break
    return len(pivots)


def check_kernel_representation():
    monomials = [(a, b, 3 - a - b) for a in range(4) for b in range(4 - a)]
    position = {a: j for j, a in enumerate(monomials)}

    def generator(i, j):
        # Contragredient convention: E_ij acts as -Z_j partial_i.
        m = [[0] * 10 for _ in range(10)]
        for col, a in enumerate(monomials):
            if a[i]:
                b = list(a)
                b[i] -= 1
                b[j] += 1
                m[position[tuple(b)]][col] -= a[i]
        return m

    generators = [generator(i, j) for i, j in [(0, 1), (1, 0), (1, 2), (2, 1)]]
    rows = []
    for m in generators:
        for i in range(10):
            for j in range(10):
                row = [0] * 100
                for k in range(10):
                    row[10 * i + k] += m[k][j]
                    row[10 * k + j] -= m[i][k]
                rows.append(row)
    rank = matrix_rank(rows, 100)
    assert rank == 99
    weights = {}
    for a in monomials:
        q = -a[0] - a[1] + 2 * a[2]
        weights[q] = weights.get(q, 0) + 1
    assert weights == {6: 1, 3: 2, 0: 3, -3: 4}

    # Check all three Casimirs explicitly in the ten-dimensional kernel sector.
    elementary = {(i, j): generator(i, j) for i in range(3) for j in range(3)}
    represented = []
    for x in lie_basis(1):
        represented.append([[sum(x[i][j] * elementary[i, j][a][b]
                                 for i in range(3) for j in range(3))
                             for b in range(10)] for a in range(10)])
    squares = [mm(m, m) for m in represented]
    inverse_norm = [Q(1, 6)] + [Q(1, 2)] * 7
    expected_c2 = [Q((a[0] + a[1]) * (a[0] + a[1] + 2), 2) for a in monomials]
    expected_c1 = [Q((-a[0] - a[1] + 2 * a[2]) ** 2, 6) for a in monomials]
    for a in range(10):
        for b in range(10):
            c3 = -sum(inverse_norm[k] * squares[k][a][b] for k in range(8))
            c2 = -sum(inverse_norm[k] * squares[k][a][b] for k in range(1, 4))
            c1 = -inverse_norm[0] * squares[0][a][b]
            assert c3 == (12 if a == b else 0)
            assert c2 == (expected_c2[a] if a == b else 0)
            assert c1 == (expected_c1[a] if a == b else 0)
    return {"space": "Sym^3((C^3)^*)", "dimension": 10,
            "commutant_constraint_rank": rank, "complex_commutant_dimension": 100 - rank,
            "U1_generator": "diag(i,i,-2i)", "charge_multiplicities": weights,
            "U2_decomposition": "1_6 + 2_3 + 3_0 + 4_-3",
            "casimir_component_checks": 300,
            "C_SU3": 12, "C_SU2": "2*j*(j+1)", "C_U1": "q^2/6",
            "bundle_Laplacian": "C_SU3/l3+(1/l2-1/l3)*C_SU2+(1/l1-1/l3)*C_U1",
            "associated_O3_horizontal_eigenvalue_at_l3_2": 3}


def check_frame_examples():
    # Rational points on the unit spheres, including nontrivial complex phases.
    i = Gaussian(0, 1)
    directions = [(Gaussian(1), Gaussian()),
                  (Gaussian(Q(3, 5)), Gaussian(0, Q(4, 5))),
                  (Gaussian(Q(1, 2), Q(1, 2)), Gaussian(Q(1, 2), Q(-1, 2)))]
    phases = [Gaussian(1), i, Gaussian(Q(3, 5), Q(4, 5))]
    j = [[Gaussian(), Gaussian(1)], [Gaussian(-1), Gaussian()]]
    identity = [[Gaussian(1), Gaussian()], [Gaussian(), Gaussian(1)]]
    count = 0
    for nu in directions:
        for delta in phases:
            mu = [-delta * nu[1].conjugate(), delta * nu[0].conjugate()]
            f = [[nu[0], mu[0]], [nu[1], mu[1]]]
            assert mm(dagger(f), f) == identity
            q = mm(mm(f, j), dagger(f))
            assert mm(q, f) == mm(f, j)
            nu_next = [sum(q[a][b] * nu[b] for b in range(2)) for a in range(2)]
            mu_next = [-delta * nu_next[1].conjugate(), delta * nu_next[0].conjugate()]
            f_next = [[nu_next[0], mu_next[0]], [nu_next[1], mu_next[1]]]
            assert f_next == mm(f, j)
            assert mm(q, q) == [[-v for v in row] for row in identity]
            count += 1
    return {"exact_rational_examples": count, "identity": "F_next=QF=FJ", "status": "passed",
            "scope": "Finite examples supplement the universal derivation; fixed-return sector only."}


def main():
    result = {"status": "passed", "method": "exact rational algebra; no floating-point sampling",
              "scope": "Executable algebra checks, not Lean proofs or a derivation of a physical action.",
              "metric_curvature": [check_ricci(1), check_ricci(-1)],
              "compact_kernel_representation": check_kernel_representation(),
              "DRK_frame_examples": check_frame_examples()}
    destination = Path(__file__).resolve().parents[1] / "checks/carried-frame-metric-diagnostics.json"
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
