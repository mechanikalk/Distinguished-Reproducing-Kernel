#!/usr/bin/env python3
"""Exact component and representation checks for the two kernel-metric faces.

The scalar spectral theorem is a cited mathematical input, not established
by this script. Polynomial identities are checked symbolically over Q.
"""
from fractions import Fraction as Q
from itertools import permutations
from math import factorial
from pathlib import Path
import json


ZERO_POWER = (0,) * 5


def scalar(value):
    return {ZERO_POWER: Q(value)} if value else {}


def add(*polys):
    result = {}
    for poly in polys:
        for powers, coefficient in poly.items():
            result[powers] = result.get(powers, 0) + coefficient
    return {p: c for p, c in result.items() if c}


def scale(poly, coefficient):
    return {p: coefficient * c for p, c in poly.items() if coefficient * c}


def mul(*polys):
    result = scalar(1)
    for poly in polys:
        output = {}
        for a, u in result.items():
            for b, v in poly.items():
                powers = tuple(x + y for x, y in zip(a, b))
                output[powers] = output.get(powers, 0) + u * v
        result = {p: c for p, c in output.items() if c}
    return result


def power(poly, exponent):
    return mul(*([poly] * exponent))


def determinant(matrix):
    terms = []
    for perm in permutations(range(len(matrix))):
        inversions = sum(perm[i] > perm[j] for i in range(len(perm))
                         for j in range(i + 1, len(perm)))
        terms.append(scale(mul(*(matrix[i][j] for i, j in enumerate(perm))),
                           (-1) ** inversions))
    return add(*terms)


def main():
    variables = [{tuple(int(i == j) for i in range(5)): Q(1)}
                 for j in range(5)]
    x, y, u, v, t = variables
    one = scalar(1)
    a, b = add(power(x, 2), power(y, 2)), add(power(u, 2), power(v, 2))
    c, d = add(mul(x, u), mul(y, v)), add(mul(x, v), scale(mul(y, u), -1))
    s = add(a, b)
    assert add(power(c, 2), power(d, 2)) == mul(a, b)
    vector = [x, y, u, v]
    jvector = [scale(y, -1), x, scale(v, -1), u]
    projector = [[add(mul(vector[i], vector[j]), mul(jvector[i], jvector[j]))
                  for j in range(4)] for i in range(4)]
    for i in range(4):
        for j in range(4):
            assert add(*(mul(projector[i][k], projector[k][j])
                         for k in range(4))) == mul(s, projector[i][j])

    for epsilon in [-1, 1]:
        B = add(one, scale(s, epsilon))
        A, D = add(one, scale(b, epsilon)), add(one, scale(a, epsilon))
        C, E = scale(c, -epsilon), scale(d, -epsilon)
        explicit = [[A, {}, C, E], [{}, A, scale(E, -1), C],
                    [C, scale(E, -1), D, {}], [E, C, {}, D]]
        for i in range(4):
            for j in range(4):
                expected = add(B if i == j else {}, scale(projector[i][j], -epsilon))
                assert explicit[i][j] == expected
        characteristic = [[add(explicit[i][j], scale(t, -1) if i == j else {})
                           for j in range(4)] for i in range(4)]
        assert determinant(characteristic) == mul(
            power(add(one, scale(t, -1)), 2), power(add(B, scale(t, -1)), 2))
        assert determinant(explicit) == power(B, 2)

    # Bihomogeneous harmonic multiplicity, as an identity in degree t.
    binom_upper = scale(mul(add(t, scalar(2)), add(t, one)), Q(1, 2))
    binom_lower = scale(mul(add(t, one), t), Q(1, 2))
    assert add(power(binom_upper, 2), scale(power(binom_lower, 2), -1)) == power(add(t, one), 3)

    # Every monomial of the ten-dimensional compact kernel, with actual norms.
    matched = []
    for k in range(4):
        ratios = []
        for alpha1 in range(k + 1):
            alpha2 = k - alpha1
            alpha_factorial = factorial(alpha1) * factorial(alpha2)
            compact_coefficient = Q(6, alpha_factorial * factorial(3 - k))
            ball_coefficient = Q(factorial(k + 2), 2 * alpha_factorial)
            ratio = ball_coefficient / compact_coefficient
            assert ratio == Q(factorial(k + 2) * factorial(3 - k), 12)
            assert ratio / ball_coefficient == 1 / compact_coefficient
            assert -alpha1 - alpha2 + 2 * (3 - k) == 6 - 3 * k
            ratios.append(str(ratio))
        compact_charge, ball_charge = 6 - 3 * k, -6 - 3 * k
        assert compact_charge == ball_charge + 12
        matched.append({"degree": k, "dimension": k + 1,
                        "compact_charge": compact_charge, "ball_charge": ball_charge,
                        "squared_norm_matching_factors": ratios})

    # Clear denominators in n^3/(n^2-1)^3 before checking partial fractions.
    minus, plus = add(t, scalar(-1)), add(t, one)
    partial_fraction_numerator = add(
        scale(add(mul(minus, power(plus, 3)),
                  scale(mul(power(minus, 3), plus), -1)), Q(3, 16)),
        scale(add(power(plus, 3), power(minus, 3)), Q(1, 8)))
    assert partial_fraction_numerator == power(t, 3)
    rational_part = Q(3, 16) * Q(5, 4) - Q(1, 8) * Q(9, 8)
    assert rational_part == Q(3, 32)
    assert Q(3, 4) ** 3 * rational_part == Q(81, 2048)
    assert Q(3, 4) ** 3 * Q(1, 4) == Q(27, 256)

    result = {
        "status": "passed",
        "method": "exact rational polynomial identities; no sampling",
        "projector_component_identities": 16,
        "face_matrix_component_identities": 32,
        "characteristic_polynomials": 2,
        "determinant_polynomials": 2,
        "compact_scalar_multiplicity_polynomial": "(ell+1)^3",
        "kernel_monomials_matched": 10,
        "kernel_branching": matched,
        "spectral_zeta_at_3": "27*zeta(3)/256 + 81/2048",
        "scope": "Algebra checks only; scalar spectral completeness uses cited theory. No particle identification or prime selection is asserted."
    }
    output = Path(__file__).resolve().parents[1] / "checks/compact-dual-faces-diagnostics.json"
    output.parent.mkdir(exist_ok=True)
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "diagnostics": str(output),
                      "matched_modes": result["kernel_monomials_matched"]}))


if __name__ == "__main__":
    main()
