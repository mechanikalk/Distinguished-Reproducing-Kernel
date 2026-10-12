#!/usr/bin/env python3
"""Exact finite checks of joint dual activity and full-kernel observability.

The joint pair generates a three-dimensional homogeneous subspace. Its
complement is fixed by Cayley events but is visible to the maintained kernel.
These checks do not identify the abstract admitted state space with that
minimal generated subspace.
"""

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path

from check_alternative_returns import Checks, carrier, combine, pair_data
from check_ball_family import ONE, ZERO, add, conj, mul, scale
from check_carried_anchor_transport import apply_matrix, inner, scalar
from check_cayley_pair_return import cayley
from check_matrix_examples import dagger, identity, matmul, power
from check_oscillator_full_return import unitary_frame


ROOT = Path(__file__).resolve().parents[1]


def displacement(u):
    n = len(u)
    result = [[ZERO for _ in range(n + 1)] for _ in range(n + 1)]
    for i in range(n):
        result[i][n] = u[i]
        result[n][i] = conj(u[i])
    return result


def times_i(matrix):
    return [[mul(scalar(0, 1), x) for x in row] for row in matrix]


def chart_kernel(sign, degree, z, w):
    return power(add(ONE, scale(sign, inner(w, z))), sign * degree)


def run():
    checks = Checks()
    rows = []
    for n in range(2, 7):
        for name, frame in (("coordinate", identity(n)), ("Gaussian rational", unitary_frame(n))):
            u, mu = [row[0] for row in frame], [row[1] for row in frame]
            q, p, complement = pair_data(u, mu)
            xu, xm = displacement(u), displacement(mu)
            responses = [xu, xm, times_i(xu), times_i(xm)]
            active = carrier(p)
            inactive = combine((1, identity(n + 1)), (-1, active))
            gram = combine(*[(1, matmul(dagger(x), x)) for x in responses])
            expected = combine((2, active))
            expected[n][n] = scalar(4)
            checks.require(gram == expected, "joint_response_gram")
            checks.require(matmul(active, active) == active, "active_projector")
            checks.require(matmul(gram, inactive) == [[ZERO] * (n + 1) for _ in range(n + 1)],
                           "inactive_complement_annihilated")
            anchor = [ZERO] * n + [ONE]
            checks.require(apply_matrix(xu, anchor) == u + [ZERO], "line_generates_first_direction")
            checks.require(apply_matrix(xm, anchor) == mu + [ZERO], "line_generates_second_direction")
            for x in responses:
                checks.require(matmul(active, x) == x and matmul(x, active) == x,
                               "minimal_carrier_invariant")
            basis = [[u[i], mu[i], ZERO] for i in range(n)] + [[ZERO, ZERO, ONE]]
            checks.require(matmul(dagger(basis), basis) == identity(3), "generated_frame_independent")
            checks.require(matmul(basis, dagger(basis)) == active, "generated_frame_exhausts_active_carrier")
            for j in range(2, n):
                w = [row[j] for row in frame]
                checks.require(apply_matrix(q, w) == [ZERO] * n, "generator_inactive_direction")
                for x in responses:
                    checks.require(apply_matrix(x, w + [ZERO]) == [ZERO] * (n + 1),
                                   "both_dual_displacements_inactive")
                probe = [mul(scalar(F(1, 4)), z) for z in w]
                for degree in (3, n + 1):
                    checks.require(mul(scalar(degree), inner(w, probe)) != ZERO,
                                   "nonzero_maintained_kernel_first_jet")
                    for sign in (-1, 1):
                        value = chart_kernel(sign, degree, probe, probe)
                        checks.require(value != ONE, "both_kernels_detect_inactive_direction")
                        projected = apply_matrix(p, probe)
                        checks.require(chart_kernel(sign, degree, projected, projected) == ONE,
                                       "projection_changes_maintained_kernel")
                for t in (F(0), F(1, 2), F(1), F(-1), F(2)):
                    r = cayley(q, t)
                    checks.require(apply_matrix(r, w) == w, "successor_transmits_inactive_direction")
                    value = probe
                    for _ in range(6):
                        value = apply_matrix(r, value)
                        checks.require(value == probe, "recursive_variation_preserved")
            # Restriction to the active plane keeps the original exponent.
            z2, w2 = [scalar(F(1, 4)), scalar(F(1, 5))], [scalar(F(1, 6)), scalar(0, F(1, 7))]
            z = [add(mul(u[i], z2[0]), mul(mu[i], z2[1])) for i in range(n)]
            w = [add(mul(u[i], w2[0]), mul(mu[i], w2[1])) for i in range(n)]
            for sign in (-1, 1):
                checks.require(chart_kernel(sign, n + 1, z, w) == chart_kernel(sign, n + 1, z2, w2),
                               "active_restriction_retains_degree")
                if n > 2:
                    checks.require(chart_kernel(sign, n + 1, z2, w2) != chart_kernel(sign, 3, z2, w2),
                                   "restriction_does_not_replace_degree_by_three")
            rows.append({"dimension": n, "frame": name, "generated_homogeneous_dimension": 3,
                         "joint_inactive_dimension": n - 2, "restricted_kernel_degree": n + 1})

    sources = [Path(__file__).resolve(), *[ROOT / "scripts" / name for name in
               ("check_alternative_returns.py", "check_ball_family.py", "check_carried_anchor_transport.py",
                "check_cayley_pair_return.py", "check_matrix_examples.py", "check_oscillator_full_return.py")]]
    return {"status": "passed", "total_checks": sum(checks.counts.values()), "counts": checks.counts,
            "arithmetic": "Exact rational and Gaussian rational, without floating tolerances", "rows": rows,
            "source_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
            "scope": ["Finite checks support the accompanying arbitrary-dimensional algebra.",
                      "No inference equates generator inactivity with a zero successor derivative.",
                      "The minimal generated carrier is not identified with the abstract admitted domain.",
                      "Restricting the kernel to the active plane retains its degree, and is not quotient descent."]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = run()
    if args.write:
        (ROOT / "checks/joint-dual-response-diagnostics.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"Joint dual response diagnostics passed: {result['total_checks']} exact checks.")
