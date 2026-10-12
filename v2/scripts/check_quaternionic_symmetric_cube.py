#!/usr/bin/env python3
"""Exact compact Sym^3 coefficient and reproducing-measure diagnostics.

Let M(q)=[[z,w],[-conj(w),conj(z)]] for q=z+w*j, and let
F_q=Sym^3([I_2 M(q)]): Sym^3(C^4) -> Sym^3(C^2).  This script
calculates all coefficients of F and verifies, with Fraction arithmetic,

    K(q,r) = F_q F_r^* = Sym^3(I_2 + M(q) M(r)^*),
    K(q,q) = (1+|q|^2)^3 I_4,
    integral F_q^* F_q dmu(q) = I_20,

where dmu=(30/pi^2)(1+|q|^2)^(-7) d^4q.  The integration step uses
the beta-integral moment formula derived in the output report; that analytic
formula is not proved by this script or in Lean.  The coefficient arithmetic
is exact, with no numerical quadrature or floating-point tolerances.

This is a positive compact kernel with a four-complex-dimensional value
fiber.  It is not a construction of a full DRK closure, and says nothing by
itself about the noncompact dual or the required reproductive dynamics.
"""

import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
from itertools import product
import json
from math import comb, factorial, prod
from pathlib import Path
import platform


ROOT = Path(__file__).resolve().parents[1]
DEGREE = 3


def add(*polynomials):
    result = defaultdict(Fraction)
    for polynomial in polynomials:
        for exponent, coefficient in polynomial.items():
            result[exponent] += coefficient
    return {exponent: coefficient for exponent, coefficient in result.items()
            if coefficient}


def scale(polynomial, coefficient):
    return {exponent: coefficient * value
            for exponent, value in polynomial.items() if coefficient * value}


def multiply(left, right):
    result = defaultdict(Fraction)
    for left_exponent, left_coefficient in left.items():
        for right_exponent, right_coefficient in right.items():
            exponent = tuple(a + b for a, b in zip(left_exponent, right_exponent))
            result[exponent] += left_coefficient * right_coefficient
    return {exponent: coefficient for exponent, coefficient in result.items()
            if coefficient}


def power(polynomial, exponent, variables):
    result = {(0,) * variables: Fraction(1)}
    for _ in range(exponent):
        result = multiply(result, polynomial)
    return result


def monomial(variables, *indices, coefficient=1):
    exponent = [0] * variables
    for index in indices:
        exponent[index] += 1
    return {tuple(exponent): Fraction(coefficient)}


def multinomial(exponent):
    return factorial(sum(exponent)) // prod(factorial(k) for k in exponent)


def moment(exponent):
    """Analytically derived moment of z^a w^b conjugate(z)^c conjugate(w)^d."""
    a, b, c, d = exponent
    if a != c or b != d:
        return Fraction(0)
    if a + b > DEGREE:
        raise ValueError("Moment outside the degree range of this certificate")
    return Fraction(factorial(a) * factorial(b) * factorial(4 - a - b), 24)


def integral_inner(left, right):
    result = Fraction(0)
    for (a, b, c, d), left_coefficient in left.items():
        conjugate_exponent = (c, d, a, b)
        for right_exponent, right_coefficient in right.items():
            exponent = tuple(x + y for x, y in zip(conjugate_exponent, right_exponent))
            result += left_coefficient * right_coefficient * moment(exponent)
    return result


def feature_coefficients():
    # First four variables are input coordinates, followed by z,w,zb,wb.
    first = add(monomial(8, 0), monomial(8, 2, 4), monomial(8, 3, 5))
    second = add(monomial(8, 1), monomial(8, 2, 7, coefficient=-1),
                 monomial(8, 3, 6))
    columns = [alpha for alpha in product(range(DEGREE + 1), repeat=4)
               if sum(alpha) == DEGREE]
    rows = []
    for k in range(DEGREE + 1):
        row = {alpha: {} for alpha in columns}
        polynomial = multiply(power(first, DEGREE - k, 8), power(second, k, 8))
        for exponent, coefficient in polynomial.items():
            row[exponent[:4]][exponent[4:]] = coefficient
        rows.append(row)
    return columns, rows


def two_label_product(left, right):
    """P(q) conjugate(Q(r)); variables are z,w,zb,wb,Z,W,Zb,Wb."""
    result = defaultdict(Fraction)
    for left_exponent, left_coefficient in left.items():
        for (a, b, c, d), right_coefficient in right.items():
            result[left_exponent + (c, d, a, b)] += left_coefficient * right_coefficient
    return {exponent: coefficient for exponent, coefficient in result.items()
            if coefficient}


def diagonal_restriction(polynomial):
    result = defaultdict(Fraction)
    for exponent, coefficient in polynomial.items():
        result[tuple(exponent[i] + exponent[i + 4] for i in range(4))] += coefficient
    return {exponent: coefficient for exponent, coefficient in result.items()
            if coefficient}


def serialized_polynomial(polynomial):
    return [{"exponents": list(exponent), "coefficient": str(coefficient)}
            for exponent, coefficient in sorted(polynomial.items())]


def run():
    counts = defaultdict(int)

    def require(condition, category):
        if not condition:
            raise AssertionError(category)
        counts[category] += 1

    columns, rows = feature_coefficients()
    column_norms = [multinomial(alpha) for alpha in columns]
    # In normalized symmetric-tensor bases:
    # F[k,alpha] = sqrt(binomial(3,k)/multinomial(alpha)) P[k,alpha].
    raw_gram = [
        [sum((comb(DEGREE, k) * integral_inner(rows[k][alpha], rows[k][beta])
              for k in range(DEGREE + 1)), Fraction(0))
         for beta in columns]
        for alpha in columns
    ]
    for i, alpha in enumerate(columns):
        for j, _ in enumerate(columns):
            require(raw_gram[i][j] == (multinomial(alpha) if i == j else 0),
                    "exact_integrated_feature_gram_entry")

    # Unnormalized kernel entries Q[k,l] satisfy K[k,l]=sqrt(B_k B_l) Q[k,l].
    raw_kernel = [[add(*(scale(two_label_product(rows[k][alpha], rows[l][alpha]),
                              Fraction(1, multinomial(alpha)))
                          for alpha in columns))
                   for l in range(DEGREE + 1)] for k in range(DEGREE + 1)]
    one = monomial(8)
    t00 = add(one, monomial(8, 0, 6), monomial(8, 1, 7))
    t01 = add(monomial(8, 0, 5, coefficient=-1), monomial(8, 1, 4))
    t10 = add(monomial(8, 3, 6, coefficient=-1), monomial(8, 2, 7))
    t11 = add(one, monomial(8, 3, 5), monomial(8, 2, 4))
    for k in range(DEGREE + 1):
        for l in range(DEGREE + 1):
            expected = {}
            for i in range(DEGREE - k + 1):
                j = l - i
                if not 0 <= j <= k:
                    continue
                term = multiply(power(t00, DEGREE - k - i, 8), power(t01, i, 8))
                term = multiply(term, power(t10, k - j, 8))
                term = multiply(term, power(t11, j, 8))
                expected = add(expected, scale(term, Fraction(
                    comb(DEGREE - k, i) * comb(k, j), comb(DEGREE, l))))
            require(raw_kernel[k][l] == expected, "exact_symmetric_cube_kernel_entry")

    cubic_diagonal = power(add(monomial(4), monomial(4, 0, 2),
                              monomial(4, 1, 3)), DEGREE, 4)
    for k in range(DEGREE + 1):
        for l in range(DEGREE + 1):
            expected = scale(cubic_diagonal, Fraction(1, comb(DEGREE, k))) if k == l else {}
            require(diagonal_restriction(raw_kernel[k][l]) == expected,
                    "exact_cubic_diagonal_entry")

    radial_moments = []
    expected_moments = [Fraction(1), Fraction(1, 2), Fraction(1, 2), Fraction(1)]
    for k in range(DEGREE + 1):
        value = sum((comb(k, a) * moment((a, k - a, a, k - a))
                     for a in range(k + 1)), Fraction(0))
        require(value == expected_moments[k], "exact_radial_moment")
        radial_moments.append(str(value))
    diagonal_integral = sum((comb(DEGREE, k) * expected_moments[k]
                             for k in range(DEGREE + 1)), Fraction(0))
    require(diagonal_integral == 5, "integrated_scalar_cubic_diagonal")
    require((DEGREE + 1) * diagonal_integral == len(columns),
            "integrated_kernel_trace_equals_feature_dimension")

    return {
        "status": "all exact compact quaternionic symmetric-cube diagnostics passed",
        "total_checks": sum(counts.values()),
        "counts": dict(counts),
        "provenance": {
            "python": platform.python_version(),
            "dependencies": "Python standard library only",
            "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "arithmetic": "Integer polynomial coefficients and exact fractions; no floating-point calculations",
            "analytic_input": "The beta-integral moment identity derived below; not proved in Lean or by this script",
            "scope": "One positive compact operator-valued kernel and its sampling identity, not a full DRK closure or a noncompact realization",
        },
        "construction": {
            "quaternion_convention": "q=z+w*j, z=q.re+i*q.imI, w=q.imJ+i*q.imK",
            "quaternion_matrix": "M(q)=[[z,w],[-conjugate(w),conjugate(z)]]",
            "evaluation": "E_q=[I_2 M(q)]: C^4 -> C^2",
            "feature": "F_q=Sym^3(E_q): Sym^3(C^4) -> Sym^3(C^2)",
            "feature_complex_dimension": len(columns),
            "value_complex_dimension": DEGREE + 1,
            "kernel": "K(q,r)=F_q F_r^*=Sym^3(I_2+M(q)M(r)^*)",
            "origin_row": "K(0,r)=I_4",
            "diagonal": "K(q,q)=(1+|q|^2)^3 I_4",
            "measure": "dmu(q)=(30/pi^2)(1+|q|^2)^(-7) d^4q",
            "reproduction": "integral K(q,x) K(x,r) dmu(x)=K(q,r), by integral F_x^* F_x dmu(x)=I_20",
            "positivity": "sum v_i^* K(q_i,q_j) v_j=norm(sum F_(q_i)^* v_i)^2 >= 0",
        },
        "analytic_moment_derivation": {
            "formula": "Integral z^a w^b conjugate(z)^c conjugate(w)^d dmu is zero unless a=c and b=d; otherwise it is a! b! (4-a-b)!/24 for a+b<=3",
            "steps": [
                "Independent circle rotations of z and w annihilate every unbalanced monomial.",
                "For a=c and b=d, polar coordinates s=|z|^2 and t=|w|^2 give d^2z d^2w=pi^2 ds dt after integrating the two angles.",
                "The moment is therefore 30 integral_(s,t>=0) s^a t^b (1+s+t)^(-7) ds dt.",
                "Set R=s+t and u=s/(s+t), with Jacobian R. The u integral is B(a+1,b+1)=a! b!/(a+b+1)!.",
                "The R integral is B(a+b+2,5-a-b)=(a+b+1)! (4-a-b)!/6!; all moments used have a+b<=3, so the integral converges.",
                "Multiplying both beta factors by 30 yields a! b! (4-a-b)!/24.",
            ],
            "balanced_moments": [
                {"a": a, "b": b, "value": str(moment((a, b, a, b)))}
                for a in range(DEGREE + 1) for b in range(DEGREE + 1 - a)
            ],
            "radial_moments_for_powers_0_through_3": radial_moments,
            "integral_cubic_diagonal": str(diagonal_integral),
            "integral_trace_kernel_diagonal": str((DEGREE + 1) * diagonal_integral),
        },
        "coefficient_certificate": {
            "input_multiindices": [list(alpha) for alpha in columns],
            "input_multinomial_coefficients": column_norms,
            "output_binomial_coefficients": [comb(DEGREE, k) for k in range(DEGREE + 1)],
            "raw_coefficients": "P[k,alpha] is the coefficient of a^alpha in (a0+z*a2+w*a3)^(3-k) (a1-conjugate(w)*a2+conjugate(z)*a3)^k",
            "normalized_coefficients": "F[k,alpha]=sqrt(binomial(3,k)/multinomial(alpha))*P[k,alpha]",
            "label_monomial_order": ["z", "w", "conjugate(z)", "conjugate(w)"],
            "raw_feature_polynomials": [[serialized_polynomial(rows[k][alpha])
                                         for alpha in columns] for k in range(DEGREE + 1)],
            "raw_integrated_gram": [[str(value) for value in row] for row in raw_gram],
            "raw_gram_identity": "sum_k binomial(3,k) integral conjugate(P[k,alpha]) P[k,beta] dmu = multinomial(alpha) delta_(alpha,beta)",
            "normalized_integrated_gram": "I_20",
            "exact_defects": 0,
        },
        "limitations": [
            "This uses the four-dimensional complex fiber Sym^3(C^2), not the one-dimensional complex fiber of the existing CH2/CP2 scalar construction.",
            "The sampling measure and finite compact model are explicit; no assertion is made that the full field-neutral reproductive datum requires this fiber or this measure.",
            "The noncompact dual, exact return, phase progression, and recursive admission requirements are not verified here.",
            "The analytic moment derivation and the finite rational checks are not Lean theorems.",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=ROOT / "checks/quaternionic-symmetric-cube-diagnostics.json")
    args = parser.parse_args()
    result = run()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"PASS: {result['total_checks']} exact rational checks; "
          "400 integrated feature Gram entries, 16 kernel entries, "
          "16 cubic diagonal entries.")
    print(f"Report: {args.output}")


if __name__ == "__main__":
    main()
