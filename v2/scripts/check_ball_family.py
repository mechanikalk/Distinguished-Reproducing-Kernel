#!/usr/bin/env python3
"""Exact arithmetic probes of one fixed ball-kernel/metric/norm recipe.

Finite probes are not proofs of the full C1–C6 conjunction or of analytic
completeness. Ordinary scalar reproduction does not test non-projective DRK
reproduction. No floating point arithmetic or optional packages are used.
"""
import argparse
from fractions import Fraction as Q
from itertools import product
import json
from math import comb, factorial, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def neg(a):
    return (-a[0], -a[1])


def mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def conj(a):
    return (a[0], -a[1])


def scale(c, a):
    return (c * a[0], c * a[1])


def div(a, b):
    return scale(1 / (b[0] ** 2 + b[1] ** 2), mul(a, conj(b)))


def determinant(matrix):
    """Gaussian elimination over Q(i), independent of the proposed determinant formula."""
    a = [row[:] for row in matrix]
    result = ONE
    for j in range(len(a)):
        pivot = next((k for k in range(j, len(a)) if a[k][j] != ZERO), None)
        if pivot is None:
            return ZERO
        if pivot != j:
            a[pivot], a[j] = a[j], a[pivot]
            result = neg(result)
        result = mul(result, a[j][j])
        for k in range(j + 1, len(a)):
            factor = div(a[k][j], a[j][j])
            for l in range(j, len(a)):
                a[k][l] = add(a[k][l], neg(mul(factor, a[j][l])))
    return result


def beta_polynomial(a, b):
    """Integrate u^a(1-u)^b by binomial expansion, not by the factorial formula."""
    return sum((Q((-1) ** k * comb(b, k), a + k + 1) for k in range(b + 1)), Q(0))


def simplex_moment(alpha):
    # Stick breaking t_i=u_i*prod_{j<i}(1-u_j) separates the simplex integral.
    n = len(alpha)
    return prod(beta_polynomial(a, sum(alpha[i + 1:]) + n - i - 1)
                for i, a in enumerate(alpha))


def kernel_coefficient(n, alpha):
    # Taylor coefficient of (1 - sum z_i*conj(w_i))^(-(n+1)).
    k = sum(alpha)
    return Q(prod(range(n + 1, n + k + 1)), prod(factorial(a) for a in alpha))


def hermitian_inner(z, w):
    out = ZERO
    for a, b in zip(z, w):
        out = add(out, mul(conj(a), b))
    return out


def run():
    rows = []
    for n in range(1, 6):
        p = n + 1
        # Fixed recipe, with no CH2-specific choices.
        z = [(Q(1, 2 * (n + 1)), Q(j + 1, 4 * (n + 1) ** 2)) for j in range(n)]
        q = 1 - sum(a * a + b * b for a, b in z)
        assert q > 0
        metric = [[scale(p, add((Q(i == j) / q, Q(0)),
                                 scale(1 / q ** 2, mul(conj(z[i]), z[j]))))
                   for j in range(n)] for i in range(n)]
        det = determinant(metric)
        assert det == (Q(p ** n) / q ** (n + 1), Q(0))
        # An actual complex-linear unitary phase change preserves the pair base.
        iz = [mul((Q(0), Q(1)), a) for a in z]
        w = list(reversed(z))
        iw = [mul((Q(0), Q(1)), a) for a in w]
        assert hermitian_inner(iz, iw) == hermitian_inner(z, w)
        moments = 0
        for alpha in product(range(6), repeat=n):
            if sum(alpha) > 5:
                continue
            moment = factorial(n) * simplex_moment(alpha)
            assert moment > 0
            assert kernel_coefficient(n, alpha) * moment == 1, (n, alpha)
            moments += 1
        # Raw metric volume, squared-radius cutoff a=R/(1+R):
        # radial primitive a^n / (n*(1-a)^n) = R^n/n.
        primitive = {str(R): str(Q(R ** n, n)) for R in (1, 10, 100)}
        assert Q(10 ** n, n) < Q(100 ** n, n)
        rows.append({
            "complex_dimension": n,
            "kernel_exponent": p,
            "horizontal_complex_dimension": n - 1,
            "vertical_real_dimension": 1,
            "metric_determinant_at_probe": str(det[0]),
            "metric_determinant_verified": True,
            "exact_monomial_moments_checked": moments,
            "max_total_monomial_degree": 5,
            "raw_volume_radial_primitive": primitive,
            "normalized_bergman_component": "passes exact finite moment tests",
            "whole_state_C2": "not tested: no realized pair-valued closure output",
            "nonprojective_DRK_reproduction": "fails as constructed: independent domain and normalized pairing",
            "whole_state_C1": "unresolved",
            "intrinsic_generation_C3": "fails as constructed: independent domain and normalized pairing",
            "full_C1_C6_verdict": "Trial B fails as constructed at C3",
            "geometry_exclusion": "not established by rejection of this supplied trial"
        })
    return {
        "recipe": "K_n=(1-z.conj(w))^(-(n+1)); g=complex Hessian of log K_n(z,z); fixed normalized top-form coefficient norm",
        "dimensions_tested": [1, 2, 3, 4, 5],
        "arithmetic": "exact rational and Gaussian rational",
        "moment_count": sum(row["exact_monomial_moments_checked"] for row in rows),
        "scope": "Auxiliary kernel/metric/norm probes only. No C2 verdict for a realized DRK action or dimension selection is certified.",
        "DRK_verdict_basis": "Construction audit: the domain and normalized pairing were supplied independently, violating joint generation. This verdict is not derived from the arithmetic checks or a Lean formalization of C3.",
        "rows": rows
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="Save the checked result snapshot")
    args = parser.parse_args()
    result = run()
    path = ROOT / "papers/no-free-parameters/verification/ball-family-results.json"
    if args.write:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(result, indent=2) + "\n")
    else:
        assert json.loads(path.read_text()) == result, "Saved result differs; inspect before updating"
    print(f"Exact ball-family checks passed for n=1..5: {result['moment_count']} monomial moments, "
          "5 Hermitian metric determinants, and 5 pair-invariance checks.")
