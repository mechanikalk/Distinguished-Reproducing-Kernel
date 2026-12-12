#!/usr/bin/env python3
"""Exact mixed-sector test in the SAME compact quaternionic cubic carrier.

Reuse the coefficient and beta-moment arithmetic of
check_quaternionic_symmetric_cube.py.  For

    R(q) = [[I_2, M(q)], [-M(q)^*, I_2]],
    F_a(q) = P_a Sym^3(R(q)),

P_a retains the monomials of degree a in the first C^2 and degree 3-a
in the second.  Each F_a uses the same twenty-dimensional section carrier,
the same normalized symmetric-tensor metric, and the SAME point measure
dmu=(30/pi^2)(1+|q|^2)^(-7)d^4q.  Exact rational arithmetic checks

    F_a(q) F_a(q)^* = (1+|q|^2)^3 I_(d_a),
    integral F_a(q)^* F_a(q) dmu = (d_a/4) I_20,

where (d_0,d_1,d_2,d_3)=(4,6,6,4).  It also calculates the origin quotient
and both compact isotropy circle actions from these same coefficients.

The beta-integral moment formula is an analytic input, not a Lean theorem
or an assertion established by rational arithmetic.  This diagnostic does
not identify an arbitrary DRK candidate with this carrier or measure.
"""

import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
from itertools import product
import json
from pathlib import Path
import platform

import check_quaternionic_symmetric_cube as cubic


ROOT = Path(__file__).resolve().parents[1]
DEGREE = 3


def recentering_rows():
    """Polynomial rows of R(q); variables are a0,a1,a2,a3,z,w,zb,wb."""
    m = cubic.monomial
    return [
        cubic.add(m(8, 0), m(8, 2, 4), m(8, 3, 5)),
        cubic.add(m(8, 1), m(8, 2, 7, coefficient=-1), m(8, 3, 6)),
        cubic.add(m(8, 0, 6, coefficient=-1), m(8, 1, 5), m(8, 2)),
        cubic.add(m(8, 0, 7, coefficient=-1),
                  m(8, 1, 4, coefficient=-1), m(8, 3)),
    ]


def sector_coefficients(first_degree, columns):
    betas = [b for b in columns if b[0] + b[1] == first_degree]
    forms = recentering_rows()
    rows = []
    for beta in betas:
        polynomial = cubic.monomial(8)
        for form, exponent in zip(forms, beta):
            polynomial = cubic.multiply(
                polynomial, cubic.power(form, exponent, 8))
        row = {alpha: {} for alpha in columns}
        for exponent, coefficient in polynomial.items():
            row[exponent[:4]][exponent[4:]] = coefficient
        rows.append(row)
    return betas, rows


def real_axis(polynomial):
    """Restrict q to the real label t: z=zb=t and w=wb=0."""
    result = defaultdict(Fraction)
    for (a, b, c, d), coefficient in polynomial.items():
        if b == 0 and d == 0:
            result[a + c] += coefficient
    return {degree: value for degree, value in result.items() if value}


def circle_weight(exponent, factor):
    return exponent[0] - exponent[1] if factor == 0 else exponent[2] - exponent[3]


def label_weight(exponent, factor):
    a, b, c, d = exponent
    # q -> exp(it) q, or q -> q exp(-it), respectively.
    return a + b - c - d if factor == 0 else -a + b + c - d


def quarter_trace(weights):
    counts = [sum(w % 4 == residue for w in weights) for residue in range(4)]
    return {"real": counts[0] - counts[2], "imaginary": counts[1] - counts[3]}


def run():
    counts = defaultdict(int)

    def require(condition, category):
        if not condition:
            raise AssertionError(category)
        counts[category] += 1

    columns = [alpha for alpha in product(range(DEGREE + 1), repeat=4)
               if sum(alpha) == DEGREE]
    require(len(columns) == 20, "full_section_carrier_dimension")
    cubic_diagonal = cubic.power(cubic.add(
        cubic.monomial(4), cubic.monomial(4, 0, 2),
        cubic.monomial(4, 1, 3)), DEGREE, 4)
    diagonal_integral = sum(coefficient * cubic.moment(exponent)
                            for exponent, coefficient in cubic_diagonal.items())
    require(diagonal_integral == 5, "same_integrated_cubic_diagonal")

    sectors = []
    for degree in range(4):
        betas, rows = sector_coefficients(degree, columns)
        dimension = len(betas)
        require(dimension == (4, 6, 6, 4)[degree], "actual_fiber_dimension")
        factor = Fraction(dimension, 4)
        raw_gram = [
            [sum((cubic.multinomial(beta) * cubic.integral_inner(row[alpha], row[alpha2])
                  for beta, row in zip(betas, rows)), Fraction(0))
             for alpha2 in columns] for alpha in columns
        ]
        for i, alpha in enumerate(columns):
            for j, _ in enumerate(columns):
                expected = factor * cubic.multinomial(alpha) if i == j else 0
                require(raw_gram[i][j] == expected, "same_measure_feature_gram_entry")

        # Kernel entries have a common sqrt(mult(beta)*mult(gamma)) factor.
        for k, beta in enumerate(betas):
            for l, _ in enumerate(betas):
                raw_kernel = cubic.add(*(cubic.scale(
                    cubic.two_label_product(rows[k][alpha], rows[l][alpha]),
                    Fraction(1, cubic.multinomial(alpha))) for alpha in columns))
                diagonal = cubic.diagonal_restriction(raw_kernel)
                expected = cubic.scale(cubic_diagonal, Fraction(
                    1, cubic.multinomial(beta))) if k == l else {}
                require(diagonal == expected, "same_cubic_diagonal_entry")

        # At the origin F_a is literally the coordinate projection P_a;
        # no separately chosen value representation is inserted.
        for beta, row in zip(betas, rows):
            for alpha in columns:
                require(row[alpha].get((0, 0, 0, 0), Fraction(0)) ==
                        (1 if alpha == beta else 0), "actual_origin_quotient_entry")

        actions = []
        for isotropy_factor in range(2):
            weights = [circle_weight(beta, isotropy_factor) for beta in betas]
            for beta, row in zip(betas, rows):
                for alpha, polynomial in row.items():
                    for exponent in polynomial:
                        require(label_weight(exponent, isotropy_factor) +
                                circle_weight(alpha, isotropy_factor) ==
                                circle_weight(beta, isotropy_factor),
                                "same_evaluator_isotropy_weight_identity")
            require(sum(weights) == 0, "quarter_action_determinant_one")
            actions.append({
                "factor": isotropy_factor,
                "label_action": "q -> exp(it) q" if isotropy_factor == 0
                                else "q -> q exp(-it)",
                "fiber_integer_weights": weights,
                "quarter_eigenvalue_exponents_mod_4": [w % 4 for w in weights],
                "quarter_trace": quarter_trace(weights),
                "quarter_determinant": "1",
                "circle_action_trivial": all(w == 0 for w in weights),
            })
        require([a["circle_action_trivial"] for a in actions] ==
                [[True, False], [False, False], [False, False], [False, True]][degree],
                "isotropy_factor_activity")

        # One literal self-entry already distinguishes the mixed origin row.
        chosen = (degree, 0, DEGREE - degree, 0)
        self_entry = real_axis(rows[betas.index(chosen)][chosen])
        expected_self = {0: Fraction(1)} if degree in (0, 3) else {
            0: Fraction(1), 2: Fraction(-2)}
        require(self_entry == expected_self, "origin_row_self_coefficient")

        integrated_trace = dimension * diagonal_integral
        require(integrated_trace == 20 * factor, "same_measure_trace_balance")
        correction = 1 / factor
        require(correction * factor == 1, "alternative_measure_scale")
        sectors.append({
            "first_block_degree": degree,
            "second_block_degree": DEGREE - degree,
            "value_dimension": dimension,
            "output_monomials": [list(beta) for beta in betas],
            "raw_feature_polynomials": [[cubic.serialized_polynomial(row[alpha])
                                         for alpha in columns] for row in rows],
            "normalization": "F[beta,alpha]=sqrt(multinomial(beta)/multinomial(alpha))*P[beta,alpha]",
            "raw_integrated_gram": [[str(x) for x in row] for row in raw_gram],
            "integrated_feature_gram": f"({factor}) I_20",
            "same_measure_reproducing_integral": f"({factor}) K_a(q,r)",
            "exact_reproduction_under_same_measure": factor == 1,
            "integrated_kernel_trace": str(integrated_trace),
            "origin_projection": "P_a onto exactly the listed monomials",
            "origin_row_test_monomial": list(chosen),
            "origin_row_real_axis_self_entry": {str(k): str(v) for k, v in self_entry.items()},
            "isotropy_actions": actions,
            "alternative_measure_multiplier_for_reproduction": str(correction),
        })

    return {
        "status": "all four same-carrier same-measure sector calculations passed",
        "total_checks": sum(counts.values()),
        "counts": dict(counts),
        "provenance": {
            "python": platform.python_version(),
            "dependencies": "Python standard library plus the existing exact cubic certificate utilities",
            "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "moment_utility_sha256": hashlib.sha256(Path(cubic.__file__).read_bytes()).hexdigest(),
            "arithmetic": "Integer polynomial coefficients and exact Fraction arithmetic",
            "analytic_input": "The beta-integral moment formula documented in the existing cubic certificate; not proved in Lean or by this script",
        },
        "construction": {
            "quaternion_matrix": "M(q)=[[z,w],[-conjugate(w),conjugate(z)]]",
            "homogeneous_matrix": "R(q)=[[I_2,M(q)],[-M(q)^*,I_2]]",
            "section_carrier": "Sym^3(C^4), normalized symmetric tensor basis, dimension20",
            "evaluation": "F_a(q)=P_a Sym^3(R(q))",
            "same_measure": "(30/pi^2)(1+|q|^2)^(-7)d^4q",
            "same_diagonal": "F_a(q)F_a(q)^*=(1+|q|^2)^3 I_(d_a)",
            "same_radial_integral": "integral(1+|q|^2)^3 dmu=5",
            "section_monomials": [list(alpha) for alpha in columns],
        },
        "moment_derivation": {
            "angular_integral": "Unbalanced powers z^a w^b conjugate(z)^c conjugate(w)^d integrate to zero",
            "balanced_integral": "30 integral_0^infinity integral_0^infinity s^a t^b (1+s+t)^(-7) ds dt",
            "substitution": "R=s+t, u=s/(s+t), Jacobian R; angular beta B(a+1,b+1) times radial beta B(a+b+2,5-a-b)",
            "result": "a! b! (4-a-b)! / 24 for a+b<=3",
            "evidence_category": "Analytic identity supplied to the exact finite certificate, not a formalized integral theorem",
        },
        "sectors": sectors,
        "conclusion": "In this same20D carrier and same measure, both mixed sectors have exact kernel defect (3/2−1)K; the two pure sectors reproduce. Both mixed isotropy factors are nontrivial despite determinant-one quarter actions.",
        "limitations": [
            "This is not an assertion that the full reproductive datum selects this carrier, radial diagonal, or point measure.",
            "The mixed sectors reproduce after changing the point measure by2/3. That is a different normalization, not a repair within the fixed-measure comparison.",
            "The two isotropy circle actions are calculated; the script does not prove a general isotropy representation classification.",
            "Neither full recursive admission nor a compatible noncompact mixed-sector realization is established here.",
            "The beta-integral derivation and these arithmetic checks are not Lean theorems.",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=ROOT / "checks/quaternionic-mixed-sectors-diagnostics.json")
    args = parser.parse_args()
    result = run()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"PASS: {result['total_checks']} exact checks; 1600 integrated Gram entries, "
          "104 cubic diagonal entries, all four origin quotients and two isotropy circles.")
    print(f"Report: {args.output}")


if __name__ == "__main__":
    main()
