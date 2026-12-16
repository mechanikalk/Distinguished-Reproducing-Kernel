#!/usr/bin/env python3
"""Exact shared-line, compact-dual and intrinsic-pair diagnostics for n=2..6.

Uses standard-library Gaussian rationals; no numerical tolerances, network, or
optional packages. Finite examples are diagnostics, not a universal selection
proof or an identification of this transport with the complete DRK successor.
The full carrier determinant, tangent determinant character, and determinant
of a carried frame are explicitly kept distinct.
"""

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path

from check_ball_family import ONE, ZERO, add, conj, determinant, div, mul, neg, scale
from check_matrix_examples import dagger, encode, identity, matmul, points, power, total

ROOT = Path(__file__).resolve().parents[1]


def real(x):
    return (Q(x), Q(0))


def matrix_add(a, b):
    return [[add(x, y) for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def matrix_scale(c, a):
    return [[mul(c, x) for x in row] for row in a]


def bracket(a, b):
    return matrix_add(matmul(a, b), matrix_scale(real(-1), matmul(b, a)))


def mv(a, v):
    return [total(mul(x, y) for x, y in zip(row, v)) for row in a]


def trace(a):
    return total(a[j][j] for j in range(len(a)))


def displacement(u):
    n = len(u)
    out = [[ZERO for _ in range(n + 1)] for _ in range(n + 1)]
    for j in range(n):
        out[j][n], out[n][j] = u[j], conj(u[j])
    return out


def carrier(a, lam):
    return [[*row, ZERO] for row in a] + [[ZERO] * len(a) + [lam]]


def pair(u, v):
    return [[add(mul(u[i], conj(v[j])), neg(mul(v[i], conj(u[j]))))
             for j in range(len(u))] for i in range(len(u))]


def kernel(compact, z, w):
    overlap = total(mul(a, conj(b)) for a, b in zip(z, w))
    sign = 1 if compact else -1
    return power(add(ONE, scale(sign, overlap)), sign * (len(z) + 1))


class Checks:
    def __init__(self):
        self.counts = {}

    def require(self, condition, name):
        if not condition:
            raise AssertionError(name)
        self.counts[name] = self.counts.get(name, 0) + 1


def run():
    check = Checks()
    rows = []
    phase = (Q(3, 5), Q(4, 5))
    other = (Q(5, 13), Q(12, 13))
    delta = (Q(8, 17), Q(15, 17))
    for n in range(2, 7):
        row = {"dimension": n}
        e0, e1 = [ZERO] * n, [ZERO] * n
        e0[0], e1[1] = ONE, ONE
        mixed_u = [(Q(j + 1, 3 * n), Q((-1) ** j, 5 * n)) for j in range(n)]
        mixed_v = [(Q((-1) ** j, 7 * n), Q(j + 1, 4 * n)) for j in range(n)]
        for u, v in ((e0, e1), (mixed_u, mixed_v)):
            a = pair(u, v)
            xm, ym = displacement(u), displacement(v)
            computed = bracket(xm, ym)
            check.require(computed == carrier(a, neg(trace(a))), "noncompact_bracket")
            xp, yp = matrix_scale((Q(0), Q(1)), xm), matrix_scale((Q(0), Q(1)), ym)
            check.require(bracket(xp, yp) == matrix_scale(real(-1), computed), "compact_opposite_bracket")
            check.require(trace(computed) == ZERO, "carrier_bracket_trace_zero")
            relative = matrix_add(a, matrix_scale(neg(computed[n][n]), identity(n)))
            q = matrix_add(a, matrix_scale(trace(a), identity(n)))
            check.require(relative == q, "relative_tangent_trace_correction")
            check.require(trace(relative) == scale(n + 1, trace(a)), "relative_trace_weight")

        q = pair(e0, e1)  # trace zero, so this is also A+tr(A)I.
        returned = matrix_add(matrix_scale(real(Q(3, 5)), identity(n)),
                              matrix_scale(real(Q(4, 5)), q))
        projection = [[ONE if i == j and i < 2 else ZERO for j in range(n)] for i in range(n)]
        check.require(matmul(q, q) == matrix_scale(real(-1), projection), "pair_square_active_projection")
        euler = matrix_add(matrix_add(identity(n), matrix_scale(real(Q(4, 5)), q)),
                           matrix_scale(real(Q(2, 5)), matmul(q, q)))
        difference = matrix_add(euler, matrix_scale(real(-1), returned))
        complement = matrix_add(identity(n), matrix_scale(real(-1), projection))
        check.require(difference == matrix_scale(real(Q(2, 5)), complement),
                      "exponential_vs_global_two_term_difference")
        check.require(matmul(dagger(euler), euler) == identity(n), "active_plane_euler_unitary")
        check.require(determinant(euler) == ONE, "active_plane_euler_det_one")
        check.require(determinant(returned) == real(Q(3, 5) ** (n - 2)), "global_two_term_determinant")
        for z in points(n):
            for w in points(n):
                for compact in (False, True):
                    check.require(kernel(compact, mv(euler, z), mv(euler, w)) == kernel(compact, z, w),
                                  "active_plane_euler_kernel_exact")
        gram = matmul(dagger(returned), returned)
        if n == 2:
            check.require(gram == identity(n), "dimension_two_gram_exact")
            for z in points(n):
                for w in points(n):
                    for compact in (False, True):
                        check.require(kernel(compact, mv(returned, z), mv(returned, w)) ==
                                      kernel(compact, z, w), "dimension_two_kernel_exact")
            row["complement_defect"] = None
        else:
            z = [ZERO] * n
            z[2] = real(Q(1, 4))
            check.require(gram[2][2] == real(Q(9, 25)), "complement_gram_factor")
            check.require(add(gram[2][2], neg(ONE)) == real(Q(-16, 25)), "complement_gram_defect")
            defects = {}
            for compact in (False, True):
                before, after = kernel(compact, z, z), kernel(compact, mv(returned, z), mv(returned, z))
                check.require(before != after, "raw_kernel_defect_without_normalization")
                ratio = div(after, before)
                expected_ratio = Q(409, 425) ** (n + 1) if compact else Q(375, 391) ** (n + 1)
                check.require(ratio == real(expected_ratio), "raw_kernel_defect_ratio")
                defects["compact" if compact else "noncompact"] = {
                    "before": encode(before), "after": encode(after),
                    "difference": encode(add(after, neg(before))), "ratio": encode(ratio)}
            row["complement_defect"] = {"radius": "1/4", "gram_defect": "-16/25", "kernels": defects}

        product_carrier, product_tangent = identity(n + 1), identity(n)
        character_product = ONE
        full_frame = identity(n + 1)
        full_frame[0][0] = delta
        original_full_frame = full_frame
        tangent_frame = identity(n)
        tangent_frame[0][0] = delta
        rows_phase = []
        for lam in (phase, other, conj(phase), conj(other)):
            a = identity(n)
            a[0][0] = div(ONE, lam)
            g = carrier(a, lam)
            tangent = matrix_scale(div(ONE, lam), a)
            character = determinant(tangent)
            check.require(determinant(g) == ONE, "shared_carrier_det_one")
            check.require(character == power(lam, -(n + 1)), "shared_tangent_character")
            check.require(mul(character, div(ONE, character)) == ONE, "signed_characters_cancel")
            check.require(character != ONE, "carrier_det_one_does_not_fix_tangent_volume")
            signature = identity(n + 1)
            signature[n][n] = real(-1)
            check.require(matmul(dagger(g), g) == identity(n + 1), "compact_carrier_form")
            check.require(matmul(matmul(dagger(g), signature), g) == signature, "noncompact_carrier_form")
            for z in points(n):
                for w in points(n):
                    for compact in (False, True):
                        check.require(kernel(compact, mv(tangent, z), mv(tangent, w)) ==
                                      kernel(compact, z, w), "shared_tangent_kernel_invariant")
            previous_tangent_det = determinant(tangent_frame)
            full_frame = matmul(g, full_frame)
            tangent_frame = matmul(tangent, tangent_frame)
            check.require(determinant(full_frame) == delta, "full_frame_phase_preserved")
            check.require(determinant(tangent_frame) == mul(character, previous_tangent_det),
                          "tangent_frame_phase_character")
            product_carrier = matmul(g, product_carrier)
            product_tangent = matmul(tangent, product_tangent)
            character_product = mul(character, character_product)
            check.require(determinant(product_carrier) == ONE, "recursive_carrier_det_one")
            check.require(determinant(product_tangent) == character_product, "recursive_character_product")
            rows_phase.append({"line_phase": encode(lam), "tangent_character": encode(character)})
        check.require(product_carrier == identity(n + 1) and product_tangent == identity(n),
                      "chosen_inverse_sequence_closes")
        check.require(full_frame == original_full_frame and determinant(tangent_frame) == delta,
                      "chosen_inverse_sequence_restores_frame")
        row["shared_line_steps"] = rows_phase
        rows.append(row)
    return {"status": "passed", "arithmetic": "Exact Gaussian rational fractions; no floating point.",
            "scope": "Finite diagnostics, not a universal DRK necessity or dimension-selection proof.",
            "counts": check.counts, "total_checks": sum(check.counts.values()), "dimensions": rows,
            "conclusions": [
                "Compact and noncompact displacement brackets differ by sign; both use the same relative trace correction.",
                "The specified intrinsic pair two-term return has an unscaled complement defect in every tested n>2.",
                "The full active-plane Euler exponential leaves the complement unchanged and preserves both kernels in every tested dimension; it differs from the global two-term return.",
                "Shared-line character and signed-character cancellation also work in higher dimensions and do not alone select n=2.",
                "Carrier determinant one preserves a full carrier frame phase, while the induced tangent frame transforms by its own character.",
                "The four-step inverse sequence is an example chosen for this test, not a forced reproductive period."]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, default=ROOT / "checks/shared-line-compatibility-diagnostics.json")
    args = parser.parse_args()
    result = run()
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(result, indent=2) + "\n")
    print(f"PASS: {result['total_checks']} exact shared-line checks in n=2..6.")
    print("Both duals: same-line compatibility passes; specified two-term return has raw complement defects for n>2.")
    print(f"Report: {args.json.resolve()}")


if __name__ == "__main__":
    main()
