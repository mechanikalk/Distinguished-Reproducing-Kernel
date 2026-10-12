#!/usr/bin/env python3
"""Exact finite diagnostics for the normalized pairwise Cayley return family.

R_t=(I+tQ)(I-tQ)^-1 fixes the orthogonal complement of a normalized carried
pair. The projective parameter [x:y] includes its half-return at x=0 and
closes its composition law. Tests use Gaussian rational matrices, signed
canonical kernels, actual section pullback, and varying-parameter recursion.
They do not verify a universal DRK successor specification.
"""

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path

from check_alternative_returns import Checks, carrier, combine, pair_data, signed_kernel
from check_ball_family import ONE, ZERO, determinant, mul, scale
from check_carried_anchor_transport import apply_matrix, inner, scalar
from check_matrix_examples import dagger, encode, fractional_action, identity, matmul, power
from check_oscillator_full_return import unitary_frame


ROOT = Path(__file__).resolve().parents[1]


def cayley(q, t):
    denominator = 1 + t * t
    return combine((1, identity(len(q))), (2 * t / denominator, q),
                   (2 * t * t / denominator, matmul(q, q)))


def denominator_inverse(q, t):
    denominator = 1 + t * t
    return combine((1, identity(len(q))), (t / denominator, q),
                   (t * t / denominator, matmul(q, q)))


def homogeneous_return(q, x, y):
    denominator = x * x + y * y
    if denominator == 0:
        raise ValueError("The homogeneous pair [x:y] must be nonzero")
    return combine((1, identity(len(q))), (2 * x * y / denominator, q),
                   (2 * y * y / denominator, matmul(q, q)))


def parameter_product(left, right):
    x, y = left
    z, w = right
    return x * z - y * w, x * w + y * z


def run():
    checks = Checks()
    t_values = [F(0), F(1, 2), F(-1, 2), F(1), F(-1), F(2)]
    homogeneous_values = [(F(x), F(y)) for x, y in
                          ((1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (-2, 3), (3, -2))]
    recursive_parameters = [F(1, 2), F(-1), F(2), F(0), F(1), F(-1, 2), F(1, 3), F(-2)]
    rows = []
    for n in range(2, 7):
        z = [scalar(F(j + 1, 20 * n), F((-1) ** j, 30 * n)) for j in range(n)]
        w = [scalar(F(n - j, 25 * n), F(j + 1, 35 * n)) for j in range(n)]
        coordinate_frame = identity(n)
        coordinate_q = pair_data([row[0] for row in coordinate_frame],
                                 [row[1] for row in coordinate_frame])[0]
        for frame_name, frame in (("coordinate", coordinate_frame),
                                  ("Gaussian rational mixed", unitary_frame(n))):
            u, v = [row[0] for row in frame], [row[1] for row in frame]
            q, projector, complement = pair_data(u, v)
            checks.require(inner(u, u) == inner(v, v) == ONE and inner(u, v) == ZERO,
                           "exact_normalized_pair")
            checks.require(matmul(q, q) == combine((-1, projector)), "exact_pair_quadratic_identity")
            checks.require(matmul(dagger(frame), frame) == identity(n), "exact_unitary_frame")
            half_return = combine((1, identity(n)), (-2, projector))
            parameter_rows = []
            for t in t_values:
                result = cayley(q, t)
                minus, plus = combine((1, identity(n)), (-t, q)), combine((1, identity(n)), (t, q))
                inverse = denominator_inverse(q, t)
                checks.require(matmul(minus, inverse) == matmul(inverse, minus) == identity(n),
                               "exact_denominator_inverse_both_sides")
                checks.require(matmul(result, minus) == plus and matmul(minus, result) == plus,
                               "exact_defining_fraction_equation")
                checks.require(result == matmul(plus, inverse), "exact_Cayley_fraction_equals_polynomial")
                alpha, beta = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
                checks.require(result == combine((alpha, projector), (beta, q), (1, complement)),
                               "exact_pair_and_complement_formula")
                checks.require(matmul(dagger(result), result) == identity(n) and determinant(result) == ONE,
                               "exact_unitary_determinant_one")
                checks.require(cayley(q, -t) == dagger(result), "exact_inverse_parameter")
                checks.require(result == matmul(matmul(frame, cayley(coordinate_q, t)), dagger(frame)),
                               "exact_dense_frame_covariance")
                checks.require(matmul(result, complement) == complement, "exact_spectators_fixed")
                homogeneous = carrier(result)
                checks.require(determinant(homogeneous) == ONE, "exact_homogeneous_determinant_one")
                for sign in (-1, 1):
                    form = identity(n + 1)
                    form[-1][-1] = scalar(sign)
                    checks.require(matmul(matmul(dagger(homogeneous), form), homogeneous) == form,
                                   "exact_both_homogeneous_forms")
                    checks.require(signed_kernel(sign, apply_matrix(result, z), apply_matrix(result, w))
                                   == signed_kernel(sign, z, w), "exact_both_signed_kernel_covariance")
                    predecessor, denominator, _ = fractional_action(carrier(dagger(result)), z)
                    pullback = mul(power(denominator, sign * (n + 1)), signed_kernel(sign, predecessor, w))
                    checks.require(denominator == ONE and pullback == signed_kernel(sign, z, apply_matrix(result, w)),
                                   "exact_actual_section_transport")
                parameter_rows.append({"t": str(t), "pair_cosine": str(alpha), "pair_sine": str(beta),
                                       "spectator_coefficient": "1"})

            ordinary_compositions, half_compositions = 0, 0
            for t in t_values:
                for s in t_values:
                    composed = matmul(cayley(q, t), cayley(q, s))
                    if s * t == 1:
                        checks.require(composed == half_return, "exact_affine_exception_is_half_return")
                        half_compositions += 1
                    else:
                        checks.require(composed == cayley(q, (t + s) / (1 - s * t)),
                                       "exact_affine_parameter_composition")
                        ordinary_compositions += 1
                    checks.require(composed == homogeneous_return(q, 1 - s * t, t + s),
                                   "exact_homogeneous_completion_of_affine_composition")
            quarter = cayley(q, F(1))
            checks.require(matmul(quarter, quarter) == half_return, "exact_quarter_square_is_half_return")
            checks.require(matmul(matmul(quarter, quarter), matmul(quarter, quarter)) == identity(n),
                           "exact_quarter_fourth_power")
            checks.require(homogeneous_return(q, F(0), F(1)) == half_return,
                           "exact_homogeneous_infinity_is_half_return")

            for x, y in homogeneous_values:
                result = homogeneous_return(q, x, y)
                alpha, beta = (x * x - y * y) / (x * x + y * y), 2 * x * y / (x * x + y * y)
                checks.require(result == combine((alpha, projector), (beta, q), (1, complement)),
                               "exact_homogeneous_parameter_formula")
                checks.require(matmul(dagger(result), result) == identity(n) and determinant(result) == ONE,
                               "exact_homogeneous_parameter_unitarity")
                for factor in (F(-3, 2), F(2)):
                    checks.require(homogeneous_return(q, factor * x, factor * y) == result,
                                   "exact_projective_parameter_scaling")
                if x != 0:
                    checks.require(result == cayley(q, y / x), "exact_affine_chart_of_projective_parameter")
                for z_parameter, w_parameter in homogeneous_values:
                    product = parameter_product((x, y), (z_parameter, w_parameter))
                    checks.require(product != (0, 0), "exact_nonzero_homogeneous_parameter_product")
                    checks.require(matmul(result, homogeneous_return(q, z_parameter, w_parameter))
                                   == homogeneous_return(q, *product), "exact_projective_parameter_composition")

            carried_u, carried_v, current_frame = u, v, frame
            accumulated, label, current_pair = identity(n), w, (F(1), F(0))
            for t in recursive_parameters:
                current_q, _, _ = pair_data(carried_u, carried_v)
                current_return = cayley(current_q, t)
                checks.require(current_q == q and current_return == cayley(q, t),
                               "exact_varying_parameter_return_regeneration")
                carried_u, carried_v = apply_matrix(current_return, carried_u), apply_matrix(current_return, carried_v)
                checks.require(pair_data(carried_u, carried_v)[0] == q, "exact_recursive_carried_pair_generator")
                current_frame = matmul(current_return, current_frame)
                checks.require(determinant(current_frame) == determinant(frame), "exact_recursive_frame_delta")
                accumulated, label = matmul(current_return, accumulated), apply_matrix(current_return, label)
                current_pair = parameter_product((F(1), t), current_pair)
                checks.require(accumulated == homogeneous_return(q, *current_pair)
                               and label == apply_matrix(accumulated, w), "exact_recursive_projective_parameter_and_label")
                for sign in (-1, 1):
                    checks.require(signed_kernel(sign, apply_matrix(dagger(accumulated), z), w)
                                   == signed_kernel(sign, z, label), "exact_recursive_actual_section_content")
            rows.append({"dimension": n, "frame": frame_name, "parameters": parameter_rows,
                         "ordinary_affine_compositions": ordinary_compositions,
                         "half_return_affine_compositions": half_compositions,
                         "homogeneous_parameter_samples": [[str(x), str(y)] for x, y in homogeneous_values],
                         "homogeneous_composition_pairs": len(homogeneous_values) ** 2,
                         "recursive_parameter_sequence": [str(t) for t in recursive_parameters],
                         "final_projective_parameter": [str(value) for value in current_pair],
                         "final_carried_frame_phase": encode(determinant(current_frame)),
                         "finite_cycle_imposed": False})

    sources = [Path(__file__).resolve(), ROOT / "scripts/check_alternative_returns.py",
               ROOT / "scripts/check_oscillator_full_return.py", ROOT / "scripts/check_matrix_examples.py",
               ROOT / "scripts/check_carried_anchor_transport.py", ROOT / "scripts/check_ball_family.py"]
    return {
        "status": "all pairwise Cayley return diagnostics passed",
        "total_checks": sum(checks.counts.values()), "counts": checks.counts,
        "arithmetic": "Exact Fraction rational and Gaussian rational; no floating tolerances",
        "dimensions": list(range(2, 7)), "frames_per_dimension": 2,
        "source_sha256": {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                          for path in sources},
        "formulas": {
            "pair": "Q=u v*-v u*, Pi=-Q^2, Pi_perp=I+Q^2, with u,v orthonormal.",
            "denominator_inverse": "D_t=(I-tQ)^(-1)=I+t/(1+t^2) Q+t^2/(1+t^2) Q^2, for real t.",
            "Cayley": "R_t=(I+tQ)D_t=I+2t/(1+t^2)Q+2t^2/(1+t^2)Q^2.",
            "pair_rotation": "R_t=((1-t^2)/(1+t^2))Pi+(2t/(1+t^2))Q+Pi_perp; it is unitary with determinant 1 and fixes spectators.",
            "affine_composition": "R_t R_s=R_((t+s)/(1-ts)) when ts!=1; if ts=1 the product is I-2Pi.",
            "projective_completion": "R_[x:y]=((x^2-y^2)/(x^2+y^2))Pi+(2xy/(x^2+y^2))Q+Pi_perp for real [x:y] in RP^1.",
            "projective_composition": "[x:y]*[z:w]=[xz-yw:xw+yz]; nonzero real parameter pairs have nonzero product.",
            "half_and_quarter": "R_[0:1]=I-2Pi; R_1=Q+Pi_perp, R_1^2=I-2Pi, R_1^4=I.",
            "covariance": "R_t(V Q V*)=V R_t(Q) V* for a unitary change of frame V.",
            "sections": "The homogeneous carrier diag(R_t,1) preserves both canonical forms and has determinant 1. Its actual inverse section pullback has line denominator 1 and sends k_w to k_(R_t w).",
            "regeneration": "Transporting the pair and content by each R_t reconstructs the same Q; the accumulated parameter follows projective multiplication, and the complete frame preserves its determinant phase delta.",
        },
        "rows": rows,
        "scope": [
            "These are finite exact checks of the stated formulas in dimensions 2 through 6, including coordinate and Gaussian rational mixed frames.",
            "The projective parameter includes the affine composition pole as an ordinary half-return; no infinite matrix entries are used.",
            "The varying-parameter recursion imposes no finite cycle. The quarter-return fourth-power identity is checked only for its specified parameter t=1.",
            "A pairwise Cayley family is a carrier/kernel/section-compatible alternative; these diagnostics do not prove that the existing full DRK data intrinsically choose its parameter or implement this alternative successor.",
            "No universal DRK conjunction, dimension exclusion, production Lean theorem, or arithmetic spectral conclusion is claimed.",
        ],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Write the checked diagnostic JSON snapshot")
    args = parser.parse_args()
    result = run()
    if args.write:
        target = ROOT / "checks/cayley-pair-return-diagnostics.json"
        target.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{result['status']}: {result['total_checks']} exact checks in dimensions 2-6.")
