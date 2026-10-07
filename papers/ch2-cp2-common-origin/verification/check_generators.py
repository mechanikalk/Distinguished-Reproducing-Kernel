"""Compare the affine section lift with the homogeneous cubic action.

The eight standard su(3) generators and ten cubic basis elements span
the relevant spaces. Gaussian-integer arithmetic is exact at these sizes.
The Gram check uses six times the manuscript's diagonal monomial norms.
"""
from math import factorial
from pathlib import Path
import json


def add_term(p, degree, value):
    p[degree] = p.get(degree, 0) + value
    if p[degree] == 0:
        del p[degree]


def multiply(p, q):
    out = {}
    for (a, b), c in p.items():
        for (d, e), f in q.items():
            add_term(out, (a + d, b + e), c * f)
    return out


def derivative(p, i):
    out = {}
    for degree, c in p.items():
        if degree[i]:
            reduced = list(degree)
            reduced[i] -= 1
            add_term(out, tuple(reduced), c * degree[i])
    return out


def affine_action(A, p):
    z = [{(1, 0): 1}, {(0, 1): 1}]
    a = {}
    add_term(a, (0, 0), A[2][2])
    for j in range(2):
        add_term(a, next(iter(z[j])), A[2][j])
    result = {degree: -3 * c for degree, c in multiply(a, p).items()}
    for i in range(2):
        v = {}
        add_term(v, (0, 0), A[i][2])
        for j in range(2):
            add_term(v, next(iter(z[j])), A[i][j])
        for degree, c in multiply(z[i], a).items():
            add_term(v, degree, -c)
        for degree, c in multiply(v, derivative(p, i)).items():
            add_term(result, degree, -c)
    return result


def homogeneous_action(A, beta):
    # Directly differentiate P(exp(-tA)Z), then set Z_3 = 1.
    out = {}
    for i in range(3):
        if not beta[i]:
            continue
        for j in range(3):
            degree = list(beta)
            degree[i] -= 1
            degree[j] += 1
            add_term(out, tuple(degree[:2]), -beta[i] * A[i][j])
    return out


generators = []
for i in range(3):
    for j in range(i + 1, 3):
        real = [[0j] * 3 for _ in range(3)]
        real[i][j], real[j][i] = 1, -1
        imaginary = [[0j] * 3 for _ in range(3)]
        imaginary[i][j] = imaginary[j][i] = 1j
        generators.extend([real, imaginary])
for i in range(2):
    diagonal = [[0j] * 3 for _ in range(3)]
    diagonal[i][i], diagonal[2][2] = 1j, -1j
    generators.append(diagonal)

basis = [(a, b, 3 - a - b) for a in range(4) for b in range(4 - a)]
gram = [factorial(a) * factorial(b) * factorial(c) for a, b, c in basis]
for A in generators:
    columns = []
    for beta in basis:
        direct = homogeneous_action(A, beta)
        local = affine_action(A, {beta[:2]: 1})
        assert direct == local, (A, beta, direct, local)
        assert all(sum(degree) <= 3 for degree in local)
        columns.append(local)
    for r, beta_r in enumerate(basis):
        for c, beta_c in enumerate(basis):
            d_rc = columns[c].get(beta_r[:2], 0j)
            d_cr = columns[r].get(beta_c[:2], 0j)
            assert gram[r] * d_rc + d_cr.conjugate() * gram[c] == 0

report = {
    "status": "passed",
    "su3_basis_generators": len(generators),
    "cubic_basis_elements": len(basis),
    "affine_vs_homogeneous_comparisons": len(generators) * len(basis),
    "gram_skew_hermiticity_entries": len(generators) * len(basis)**2,
    "scope": "Compact O(3) section lift and its skew-Hermitian action; no assertion about full field dynamics."
}
Path(__file__).with_name("generator-results.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
