"""Exact, reproducible checks of the new manuscript's algebraic formulas.

These checks supplement the analytic proofs; finite ball checks do not
prove convergence of the infinite reproducing-kernel expansion.
"""
from fractions import Fraction as F
from math import factorial as fact, comb
import json
from pathlib import Path


def ball_integral_over_pi2(a, b):
    # r_j = |z_j|^2 reduces the ball integral to a simplex integral.
    # Integrate the inner variable, then the beta integral in r_1.
    return F(1, b + 1) * F(fact(a) * fact(b + 1), fact(a + b + 2))


def compact_integral_over_pi2(a, b):
    # Integrate r_2 over [0,infinity), then r_1: two beta integrals.
    first = F(fact(b) * fact(4 - b), fact(5))
    second = F(fact(a) * fact(3 - a - b), fact(4 - b))
    return first * second


compact_rows = []
for n in range(4):
    for a in range(n + 1):
        b = n - a
        coefficient = comb(3, n) * comb(n, a)
        norm2 = 20 * compact_integral_over_pi2(a, b)
        assert coefficient * norm2 == 1
        compact_rows.append({"alpha": [a, b], "coefficient": coefficient,
                             "norm_squared": str(norm2)})
assert len(compact_rows) == 10

ball_count = 0
for n in range(41):
    for a in range(n + 1):
        b = n - a
        coefficient = comb(n + 2, 2) * comb(n, a)
        norm2 = 2 * ball_integral_over_pi2(a, b)
        assert coefficient * norm2 == 1
        ball_count += 1

# The compact coherent-state measure has total mass dim H = 10.
# Integrate the diagonal polynomial against the coefficient measure.
trace = sum(row["coefficient"] * F(row["norm_squared"])
            for row in compact_rows)
assert trace == 10

representations = {
    "q_L": (1, 1, 1, 6),
    "u_R^c": (-4, 2, 0, 3),
    "d_R^c": (2, 2, 0, 3),
    "l_L": (-3, 0, 1, 2),
    "e_R^c": (6, 0, 0, 1),
}
for q, t, s, dimension in representations.values():
    assert (q + 2 * t + 3 * s) % 6 == 0
assert sum(row[3] for row in representations.values()) == 15
assert 3 * (-2) + 2 * 3 == 0
assert [F(1, 6) + F(1, 2), F(1, 6) - F(1, 2)] == [F(2, 3), F(-1, 3)]
assert [F(-1, 2) + F(1, 2), F(-1, 2) - F(1, 2)] == [0, -1]

# Pauli-coordinate determinant identity over exact integers.
pauli_count = 0
for t in range(-2, 3):
    for x in range(-2, 3):
        for y in range(-2, 3):
            for z in range(-2, 3):
                determinant = (t + z) * (t - z) - (x*x + y*y)
                assert determinant == t*t - x*x - y*y - z*z
                pauli_count += 1

report = {
    "status": "passed",
    "compact_monomials": compact_rows,
    "ball_moments_checked": ball_count,
    "maximum_ball_degree": 40,
    "compact_projector_trace": str(trace),
    "representation_descent_rows": len(representations),
    "fermion_internal_dimension": 15,
    "pauli_coordinate_cases": pauli_count,
    "limitations": "Finite algebra checks supplement, not replace, the analytic and group-theoretic proofs."
}
destination = Path(__file__).with_name("algebra-results.json")
destination.write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({k: v for k, v in report.items() if k != "compact_monomials"}, indent=2))
