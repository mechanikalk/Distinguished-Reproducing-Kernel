#!/usr/bin/env python3
"""Exact rational diagnostics for the coupled return and boost matrices.

The two schedules are tested separately: the boost axis carried by each
return and a fixed laboratory boost axis. All matrix arithmetic is exact.
This tests specified compositions, not an arithmetic spectral selection.
"""
from fractions import Fraction as F
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]


def matrix(rows):
    return tuple(tuple(F(x) for x in row) for row in rows)


IDENTITY = matrix(((1, 0, 0), (0, 1, 0), (0, 0, 1)))
SIGNATURE = matrix(((1, 0, 0), (0, 1, 0), (0, 0, -1)))
RETURN = matrix(((0, 1, 0), (-1, 0, 0), (0, 0, 1)))


def mul(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(3))
                       for j in range(3)) for i in range(3))


def product(*matrices):
    result = IDENTITY
    for value in matrices:
        result = mul(result, value)
    return result


def power(a, n):
    result = IDENTITY
    for _ in range(n):
        result = mul(result, a)
    return result


def transpose(a):
    return tuple(tuple(a[j][i] for j in range(3)) for i in range(3))


def trace(a):
    return sum(a[i][i] for i in range(3))


def det(a):
    return (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1])
            - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
            + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]))


def characteristic(a, x):
    return det(tuple(tuple(x * IDENTITY[i][j] - a[i][j]
                           for j in range(3)) for i in range(3)))


def apply(a, v):
    return tuple(sum(a[i][j] * v[j] for j in range(3)) for i in range(3))


def boost_one(c, s):
    return matrix(((c, 0, s), (0, 1, 0), (s, 0, c)))


def boost_two(c, s):
    return matrix(((1, 0, 0), (0, c, s), (0, s, c)))


def run():
    count = 0

    def check(actual, expected, description):
        nonlocal count
        assert actual == expected, (description, actual, expected)
        count += 1

    r = RETURN
    ri = power(r, 3)
    check(power(r, 4), IDENTITY, "return has order four")
    check(product(transpose(r), SIGNATURE, r), SIGNATURE, "return preserves signature")
    check(det(r), F(1), "return determinant one")

    # Rational half-angle parameter: u = tanh(t/2). Values beyond 1/sqrt(2)
    # include c > 3, while u = 0 includes the original order-four return.
    positive = (F(1, 5), F(1, 3), F(1, 2), F(2, 3), F(3, 4), F(4, 5), F(9, 10))
    parameters = (F(0),) + tuple(u for a in positive for u in (a, -a))
    spectral_samples = tuple(map(F, (-3, -1, 0, 1, 2, 4))) + (F(1, 3),)
    samples = []
    for u in parameters:
        start = count
        c = (1 + u*u) / (1 - u*u)
        s = 2*u / (1 - u*u)
        g1, g2 = boost_one(c, s), boost_two(c, s)
        g1i, g2i = boost_one(c, -s), boost_two(c, -s)
        check(c*c - s*s, F(1), "hyperbolic relation")
        for g, gi, label in ((g1, g1i, "axis one"), (g2, g2i, "axis two")):
            check(product(transpose(g), SIGNATURE, g), SIGNATURE, label + " metric")
            check(det(g), F(1), label + " determinant")
            check(mul(g, gi), IDENTITY, label + " inverse")

        check(product(r, g1, ri), g2i, "quarter-return carries first axis to negative second")
        check(product(power(r, 2), g1, power(r, 2)), g1i,
              "half-return reverses first axis")
        a = mul(r, g1)
        check(a, matrix(((0, 1, 0), (-c, 0, -s), (s, 0, c))), "one-step matrix")
        check(power(a, 4), product(g2i, g1i, g2, g1), "fixed-axis four-step commutator")

        carried_product = IDENTITY
        for j in range(4):
            axis = product(power(r, j), g1, power(ri, j))
            carried_product = mul(mul(r, axis), carried_product)
        check(carried_product, power(g1, 4), "carried-axis four-step product")

        for x in spectral_samples:
            check(characteristic(a, x), (x - 1) * (x*x + (1-c)*x + 1),
                  "finite characteristic at x=" + str(x))
        check(trace(power(a, 4)), (c-1)**4 - 4*(c-1)**2 + 3,
              "full four-cycle trace polynomial")
        fixed_vector = (s, s, -(c+1))
        check(apply(a, fixed_vector), fixed_vector, "one-eigenvector")
        signature_norm = fixed_vector[0]**2 + fixed_vector[1]**2 - fixed_vector[2]**2
        check(signature_norm, (c+1)*(c-3), "one-eigenvector signature")
        if u == 0:
            check(power(a, 4), IDENTITY, "zero boost reproduces full four-cycle")
        else:
            check(power(a, 4) == carried_product, False,
                  "fixed and carried schedules are distinct at nonzero boost")
        samples.append({
            "half_angle_parameter": str(u), "cosh_parameter": str(c),
            "sinh_parameter": str(s), "exact_checks": count-start,
            "regime": "elliptic" if c < 3 else "hyperbolic" if c > 3 else "threshold",
            "four_cycle_trace": str(trace(power(a, 4))),
            "fixed_vector_signature": str(signature_norm),
        })

    result = {
        "status": "passed", "exact_checks": count, "rational_boost_samples": len(samples),
        "characteristic_samples_per_boost": len(spectral_samples),
        "arithmetic": "fractions.Fraction; no floating point or external dependencies",
        "checks": samples,
        "scope": "Exact signature preservation, determinant one, quarter/half conjugacies, "
                 "fixed-axis commutator, carried-axis product, characteristic samples, "
                 "four-cycle trace, and one-eigenvector signature. Specified schedules only; "
                 "no arithmetic-zero spectrum identification.",
    }
    output = ROOT / "verification/coupled-monodromy-diagnostics.json"
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: value for key, value in result.items() if key != "checks"}, indent=2))


if __name__ == "__main__":
    run()
