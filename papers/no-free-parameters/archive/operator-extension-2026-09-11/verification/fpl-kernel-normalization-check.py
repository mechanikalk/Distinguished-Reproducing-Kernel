#!/usr/bin/env python3
"""Exact factorial checks for the ball and compact-dual kernel formulas.

Uses only the Python standard library. Angular orthogonality and the beta
integral are established analytically in fpl-kernel-normalization-review.md.
The normalization factors cancel pi^2, so every checked value is rational.
These checks concern reproducing kernels at specified Hilbert data, not
the construction of a full DRK closure realization.
"""

from fractions import Fraction
from math import comb, factorial


def beta_integer(p, q):
    assert p > 0 and q > 0
    return Fraction(factorial(p - 1) * factorial(q - 1), factorial(p + q - 1))


def compact_moment_from_beta(k, a, b):
    m = a + b
    assert m <= k
    return (k + 1) * (k + 2) * beta_integer(a + 1, b + 1) * beta_integer(m + 2, k - m + 1)


def compact_moment_closed(k, a, b):
    m = a + b
    return Fraction(factorial(a) * factorial(b) * factorial(k - m), factorial(k))


def compact_coefficient(k, a, b):
    m = a + b
    return comb(k, m) * comb(m, a)


def ball_moment_from_beta(a, b):
    m = a + b
    return 2 * beta_integer(a + 1, b + 1) / (m + 2)


def ball_moment_closed(a, b):
    m = a + b
    return Fraction(2 * factorial(a) * factorial(b), factorial(m + 2))


def ball_coefficient(a, b):
    m = a + b
    return comb(m + 2, 2) * comb(m, a)


def verify(max_degree=12):
    compact_checks = 0
    for k in range(max_degree + 1):
        for m in range(k + 1):
            for a in range(m + 1):
                b = m - a
                moment = compact_moment_from_beta(k, a, b)
                coefficient = compact_coefficient(k, a, b)
                assert moment == compact_moment_closed(k, a, b)
                assert moment * coefficient == 1
                assert coefficient * coefficient * moment == coefficient
                compact_checks += 1

    ball_checks = 0
    for m in range(max_degree + 1):
        for a in range(m + 1):
            b = m - a
            moment = ball_moment_from_beta(a, b)
            coefficient = ball_coefficient(a, b)
            assert moment == ball_moment_closed(a, b)
            assert moment * coefficient == 1
            assert coefficient * coefficient * moment == coefficient
            ball_checks += 1

    assert compact_moment_closed(3, 0, 0) == 1
    assert compact_moment_closed(3, 1, 0) == Fraction(1, 3)
    assert ball_moment_closed(0, 0) == 1
    assert ball_moment_closed(1, 0) == Fraction(1, 3)

    fixed_measure_images = {
        k: k * compact_moment_closed(3, 1, 0) for k in range(4)
    }
    assert [k for k, image in fixed_measure_images.items() if image == 1] == [3]

    print("Ball and compact-dual kernel normalizations: exact factorial verification")
    print("Ball measure: (2/pi^2) dV on B^2")
    print("Ball kernel: (1 - z.wbar)^(-3)")
    print("Compact weight k measure: ((k+1)(k+2)/pi^2)(1+|w|^2)^(-k-3) dV")
    print("Compact weight k kernel: (1 + z.wbar)^k on polynomials of degree <= k")
    print(f"Compact monomials checked for 0 <= k <= {max_degree}: {compact_checks}")
    print(f"Ball monomials checked through total degree {max_degree}: {ball_checks}")
    print("Each check verifies: beta moment = factorial moment; coefficient*moment = 1;")
    print("and coefficient^2*moment = coefficient (kernel composition).")
    print("Weight 3 compact prefactor: 20/pi^2; density exponent: -6")
    print("Weight 3 section dimension: 10")
    print("Fixed compact weight-3 measure: image of w_j under candidate power k")
    for k, image in fixed_measure_images.items():
        print(f"  k={k}: ({image}) z_j")
    print("Candidate integer k>3 is outside the fixed section space; no integral test needed.")
    print("PASS: all exact comparisons agree; fixed-data reproduction forces k=3.")
    print("Scope: changing both space and measure with k gives valid reproduction for every k>=0.")


if __name__ == "__main__":
    verify()
