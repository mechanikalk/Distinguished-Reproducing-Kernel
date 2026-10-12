#!/usr/bin/env python3
"""Exact constant-section calculation for the four actual compact sectors.

The inputs are the SAME polynomial coefficients of F_a(q)=P_a Sym^3(R(q))
used by check_quaternionic_mixed_sectors.py.  No integral or beta moment is
used here.  In the normalized tensor basis,

  F[beta,alpha] = sqrt(mult(beta)/mult(alpha)) P[beta,alpha].

Set x_alpha=v_alpha/sqrt(mult(alpha)).  Then F_a(q)v is constant exactly
when every nonconstant coefficient of sum_alpha P[beta,alpha](q)x_alpha
vanishes.  This fixed invertible coordinate rescaling introduces no new
metric.  The four formal variables z,w,zb,wb are related to the four real
quaternion coordinates by an invertible complex-linear polynomial change.

Exact rational elimination, independently verified minor inverses, and
direct polynomial substitution calculate the full constant-section spaces.
For each mixed sector first and second coefficient orders already suffice:
twenty selected equations have only twenty-six nonzero entries.

This is a finite construction certificate, not a Lean theorem, a requirement
that every DRK proposal carry constant sections, or a full H/O exclusion.
"""

import argparse
from fractions import Fraction
import hashlib
from itertools import product
import json
from pathlib import Path
import platform

import check_quaternionic_mixed_sectors as mixed


ROOT = Path(__file__).resolve().parents[1]
ZERO = Fraction(0)


def multiply(a, b):
    if not a:
        return []
    return [[sum((x * y for x, y in zip(row, col)), ZERO)
             for col in zip(*b)] for row in a]


def rref(matrix, columns):
    result = [row[:] for row in matrix]
    pivots = []
    for j in range(columns):
        p = next((i for i in range(len(pivots), len(result)) if result[i][j]), None)
        if p is None:
            continue
        k = len(pivots)
        result[k], result[p] = result[p], result[k]
        scale = result[k][j]
        result[k] = [x / scale for x in result[k]]
        for i in range(len(result)):
            if i != k and result[i][j]:
                scale = result[i][j]
                result[i] = [x - scale * y for x, y in zip(result[i], result[k])]
        pivots.append(j)
    return result, pivots


def inverse(matrix):
    n = len(matrix)
    augmented = [row + [Fraction(i == j) for j in range(n)]
                 for i, row in enumerate(matrix)]
    reduced, pivots = rref(augmented, n)
    if pivots != list(range(n)):
        raise AssertionError("Selected minor is singular")
    return [row[n:] for row in reduced]


def sparse(row):
    return [{"index": i, "coefficient": str(value)}
            for i, value in enumerate(row) if value]


def constraints(betas, rows, columns, max_degree=3):
    result = []
    for beta, row in zip(betas, rows):
        exponents = sorted({e for p in row.values() for e in p
                            if 0 < sum(e) <= max_degree})
        for exponent in exponents:
            result.append({"beta": beta, "exponent": exponent,
                           "row": [row[a].get(exponent, ZERO) for a in columns]})
    return result


def independent_rows(equations):
    ordered = sorted(equations, key=lambda e: (
        sum(bool(x) for x in e["row"]), sum(e["exponent"]), e["beta"], e["exponent"]))
    pivots = {}
    chosen = []
    for equation in ordered:
        row = equation["row"][:]
        for p, previous in sorted(pivots.items()):
            scale = row[p]
            if scale:
                row = [x - scale * y for x, y in zip(row, previous)]
        p = next((j for j, x in enumerate(row) if x), None)
        if p is not None:
            scale = row[p]
            pivots[p] = [x / scale for x in row]
            chosen.append(equation)
    return chosen


def serialized_equation(equation):
    return {"output_monomial": list(equation["beta"]),
            "label_exponent_z_w_zbar_wbar": list(equation["exponent"]),
            "order": sum(equation["exponent"]),
            "input_coefficients": sparse(equation["row"])}


def run():
    counts = {}

    def require(condition, category):
        if not condition:
            raise AssertionError(category)
        counts[category] = counts.get(category, 0) + 1

    columns = [a for a in product(range(4), repeat=4) if sum(a) == 3]
    sectors = []
    for degree in range(4):
        betas, rows = mixed.sector_coefficients(degree, columns)
        all_equations = constraints(betas, rows, columns)
        matrix = [e["row"] for e in all_equations]
        reduced, pivots = rref(matrix, 20)
        expected_rank = 16 if degree in (0, 3) else 20
        require(len(pivots) == expected_rank, "full_constraint_rank")
        free = [j for j in range(20) if j not in pivots]
        basis = []
        for j in free:
            vector = [ZERO] * 20
            vector[j] = Fraction(1)
            for i, p in enumerate(pivots):
                vector[p] = -reduced[i][j]
            basis.append(vector)
        for k, vector in enumerate(basis):
            for j, free_index in enumerate(free):
                require(vector[free_index] == (1 if k == j else 0),
                        "nullspace_basis_independence_entry")
            for equation in all_equations:
                require(sum((x * y for x, y in zip(equation["row"], vector)), ZERO) == 0,
                        "nullspace_equation")
            for row in rows:
                polynomial = mixed.cubic.add(*(mixed.cubic.scale(row[a], vector[i])
                                               for i, a in enumerate(columns)))
                require(all(not any(e) for e in polynomial), "direct_constant_polynomial_identity")

        order_ranks = {}
        for order in (1, 2, 3):
            equations = constraints(betas, rows, columns, order)
            _, order_pivots = rref([e["row"] for e in equations], 20)
            expected = ({1: 6, 2: 12, 3: 16} if degree in (0, 3)
                        else {1: 10, 2: 20, 3: 20})
            require(len(order_pivots) == expected[order], "bounded_order_rank")
            order_ranks[str(order)] = {"equations": len(equations), "rank": len(order_pivots)}

        max_order = 3 if degree in (0, 3) else 2
        selected = independent_rows(constraints(betas, rows, columns, max_order))
        require(len(selected) == expected_rank, "selected_rows_count")
        minor = [[e["row"][j] for j in pivots] for e in selected]
        inv = inverse(minor)
        for product_matrix in (multiply(inv, minor), multiply(minor, inv)):
            for i, row in enumerate(product_matrix):
                for j, value in enumerate(row):
                    require(value == (1 if i == j else 0), "selected_minor_inverse_entry")
        # For mixed sectors these equations reconstruct EVERY input coefficient.
        if degree in (1, 2):
            require(sum(sum(bool(x) for x in e["row"]) for e in selected) == 26,
                    "sparse_mixed_equation_count")
            for i, row in enumerate(multiply(inv, [e["row"] for e in selected])):
                for j, value in enumerate(row):
                    require(value == (1 if i == j else 0), "mixed_full_reconstruction_entry")

        sectors.append({
            "first_block_degree": degree,
            "value_dimension": len(betas),
            "full_constraint_rank": len(pivots),
            "constant_section_dimension": len(free),
            "full_equations": [serialized_equation(e) for e in all_equations],
            "bounded_order_ranks": order_ranks,
            "pivot_input_indices": pivots,
            "free_input_indices": free,
            "constant_section_basis_in_rescaled_input_coordinates": [sparse(v) for v in basis],
            "constant_outputs_in_rescaled_output_coordinates": [
                [str(sum((row[a].get((0, 0, 0, 0), ZERO) * vector[i]
                          for i, a in enumerate(columns)), ZERO)) for row in rows] for vector in basis],
            "selected_equations": [serialized_equation(e) for e in selected],
            "selected_minor_inverse": [[str(v) for v in row] for row in inv],
            "sparse_reconstruction_rows": [sparse(row) for row in inv],
            "reconstruction_convention": "For mixed sectors, x_i=sum_j inverse[i,j] b_j, where b_j is the actual coefficient selected in equation j. Pure-sector rows invert only the pivot-column minor.",
        })

    return {
        "status": "all exact coefficient, nullspace and inverse checks passed",
        "total_checks": sum(counts.values()),
        "counts": counts,
        "provenance": {
            "python": platform.python_version(),
            "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "coefficient_utility_sha256": hashlib.sha256(Path(mixed.__file__).read_bytes()).hexdigest(),
            "arithmetic": "Exact integer polynomial coefficients and Fraction elimination; no numerical tolerances",
            "integrals_used": False,
            "evidence_category": "Reproducible finite algebra certificate; not a Lean theorem",
        },
        "construction": {
            "evaluation": "The same F_a(q)=P_a Sym^3([[I,M(q)],[-M(q)^*,I]]) as the mixed-sector certificate",
            "normalization": "x_alpha=v_alpha/sqrt(multinomial(alpha)); output row divided by sqrt(multinomial(beta))",
            "input_monomials": [list(a) for a in columns],
            "coefficient_variables": ["z", "w", "conjugate(z)", "conjugate(w)"],
            "real_coordinate_identification": "z=x+iy, w=u+iv, zbar=x-iy, wbar=u-iv; this invertible complex-linear change identifies polynomial constancy on real quaternion coordinates with vanishing of all nonconstant coefficients",
        },
        "sectors": sectors,
        "conclusion": "Both pure sectors have four independent constant sections. Both mixed sectors have no nonzero constant section, already forced by the first two coefficient orders of their actual finite evaluators.",
        "limitations": [
            "The full reproductive datum has not been shown to require a nonzero constant section in every candidate's coefficient chart.",
            "The coefficient identities classify these four fixed finite evaluators, not all quaternionic or octonionic realizations.",
            "No scalar evaluation fiber, maintained-measure formula, or new normalization is postulated by this calculation.",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=ROOT / "checks/quaternionic-constant-sections-diagnostics.json")
    args = parser.parse_args()
    report = run()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(f"PASS: {report['total_checks']} exact checks; constant-section dimensions4,0,0,4; "
          "each mixed second-jet certificate has20 rows and26 nonzero entries.")
    print(f"Report: {args.output}")


if __name__ == "__main__":
    main()
