#!/usr/bin/env python3
"""Exact finite tests of return families beyond the whole-space two-term rule.

All scalar arithmetic is rational or Gaussian rational. Matrices act on a
normalized carried pair and explicit spectator directions. Checks cover the
canonical signed kernels, actual homogeneous section pullback, and eight
regeneration steps; they do not verify the full abstract DRK conjunction or
assume a finite cycle. No Lean/manuscript/production files are modified.
"""

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path

from check_ball_family import ONE, ZERO, add, conj, determinant, mul, neg, scale
from check_carried_anchor_transport import (
    apply_matrix, inner, matrix_add, matrix_scale, outer, pair_generator, scalar,
)
from check_matrix_examples import dagger, encode, fractional_action, identity, matmul, power, total
from check_oscillator_full_return import unitary_frame


ROOT = Path(__file__).resolve().parents[1]


class Checks:
    def __init__(self):
        self.counts = {}

    def require(self, condition, category):
        if not condition:
            raise AssertionError(category)
        self.counts[category] = self.counts.get(category, 0) + 1


def combine(*terms):
    result = [[ZERO] * len(terms[0][1]) for _ in terms[0][1]]
    for coefficient, matrix in terms:
        result = matrix_add(result, matrix_scale(scalar(coefficient), matrix))
    return result


def pair_data(u, v):
    q = pair_generator(u, v)
    projector = matrix_add(outer(u, u), outer(v, v))
    complement = combine((1, identity(len(u))), (-1, projector))
    return q, projector, complement


def carrier(matrix):
    n = len(matrix)
    return [[*row, ZERO] for row in matrix] + [[*([ZERO] * n), ONE]]


def signed_kernel(sign, z, w):
    base = add(ONE, scale(sign, total(mul(a, conj(b)) for a, b in zip(z, w))))
    return power(base, sign * (len(z) + 1))


def run():
    checks = Checks()
    rows, cayley_rows, two_pair_rows = [], [], []
    cases = [
        ("raw_Q", F(0), F(1), F(0)),
        ("I_plus_Q", F(1), F(1), F(1)),
        ("second_order_Taylor", F(1, 2), F(1), F(1)),
        ("original_two_term_rotation", F(3, 5), F(4, 5), F(3, 5)),
        ("spectator_preserving_pair_rotation", F(3, 5), F(4, 5), F(1)),
        ("negative_spectator_pair_rotation", F(3, 5), F(4, 5), F(-1)),
    ]
    for n in range(2, 7):
        z = [scalar(F(j + 1, 20 * n), F((-1) ** j, 30 * n)) for j in range(n)]
        w = [scalar(F(n - j, 25 * n), F(j + 1, 35 * n)) for j in range(n)]
        for frame_name, frame in (("coordinate", identity(n)), ("Gaussian rational mixed", unitary_frame(n))):
            u, v = [row[0] for row in frame], [row[1] for row in frame]
            q, projector, complement = pair_data(u, v)
            q_squared = matmul(q, q)
            checks.require(inner(u, u) == inner(v, v) == ONE and inner(u, v) == ZERO,
                           "exact_normalized_orthopair")
            checks.require(q_squared == matrix_scale(neg(ONE), projector), "exact_Q_squared_minus_projector")
            checks.require(complement == combine((1, identity(n)), (1, q_squared)),
                           "exact_complement_polynomial")
            for name, alpha, beta, gamma in cases:
                rotation = combine((alpha, projector), (beta, q), (gamma, complement))
                a, b, c = gamma, beta, gamma - alpha
                checks.require(rotation == combine((a, identity(n)), (b, q), (c, q_squared)),
                               "exact_quadratic_polynomial_conversion")
                pair_norm = alpha * alpha + beta * beta
                predicted_gram = combine((pair_norm, projector), (gamma * gamma, complement))
                actual_gram = matmul(dagger(rotation), rotation)
                predicted_determinant = pair_norm * gamma ** (n - 2)
                checks.require(actual_gram == predicted_gram, "exact_general_Gram_formula")
                checks.require(determinant(rotation) == scalar(predicted_determinant), "exact_general_determinant_formula")
                isometry = pair_norm == 1 and (n == 2 or gamma * gamma == 1)
                determinant_one = predicted_determinant == 1
                survives = isometry and determinant_one
                checks.require((actual_gram == identity(n)) == isometry, "exact_isometry_classification")
                homogeneous = carrier(rotation)
                checks.require(determinant(homogeneous) == scalar(predicted_determinant),
                               "exact_homogeneous_determinant")
                defects = {}
                for sign in (-1, 1):
                    form = identity(n + 1)
                    form[-1][-1] = scalar(sign)
                    preserves_form = matmul(matmul(dagger(homogeneous), form), homogeneous) == form
                    checks.require(preserves_form == isometry, "exact_both_homogeneous_forms")
                    if isometry:
                        checks.require(signed_kernel(sign, apply_matrix(rotation, z), apply_matrix(rotation, w))
                                       == signed_kernel(sign, z, w), "exact_both_signed_kernel_covariance")
                        predecessor, denominator, _ = fractional_action(carrier(dagger(rotation)), z)
                        weighted_pullback = mul(power(denominator, sign * (n + 1)),
                                                signed_kernel(sign, predecessor, w))
                        checks.require(denominator == ONE and weighted_pullback
                                       == signed_kernel(sign, z, apply_matrix(rotation, w)),
                                       "exact_actual_section_pullback")
                    else:
                        direction = u if pair_norm != 1 else [row[2] for row in frame]
                        probe = [scale(F(1, 5), value) for value in direction]
                        before = signed_kernel(sign, probe, probe)
                        after = signed_kernel(sign, apply_matrix(rotation, probe), apply_matrix(rotation, probe))
                        checks.require(before != after, "exact_failed_kernel_diagonal_witness")
                        defects[str(sign)] = {"before": encode(before), "after": encode(after)}

                eighth_is_identity = None
                if survives:
                    carried_u, carried_v, current_frame = u, v, frame
                    accumulated, label = identity(n), w
                    for _ in range(8):
                        carried_u, carried_v = apply_matrix(rotation, carried_u), apply_matrix(rotation, carried_v)
                        current_frame = matmul(rotation, current_frame)
                        regenerated_q, regenerated_projector, regenerated_complement = pair_data(carried_u, carried_v)
                        regenerated = combine((alpha, regenerated_projector), (beta, regenerated_q),
                                              (gamma, regenerated_complement))
                        checks.require(regenerated_q == q and regenerated_projector == projector
                                       and regenerated == rotation, "exact_recursive_generator_and_return_regeneration")
                        checks.require(determinant(current_frame) == determinant(frame),
                                       "exact_recursive_carried_frame_phase")
                        accumulated, label = matmul(rotation, accumulated), apply_matrix(rotation, label)
                        checks.require(label == apply_matrix(accumulated, w), "exact_recursive_label_composition")
                        for sign in (-1, 1):
                            checks.require(signed_kernel(sign, apply_matrix(dagger(accumulated), z), w)
                                           == signed_kernel(sign, z, label), "exact_recursive_section_pullback")
                    eighth_is_identity = accumulated == identity(n)
                rows.append({"dimension": n, "frame": frame_name, "case": name,
                             "pair_coefficients": {"alpha": str(alpha), "beta": str(beta), "gamma": str(gamma)},
                             "polynomial_coefficients": {"a": str(a), "b": str(b), "c": str(c)},
                             "pair_Gram_scalar": str(pair_norm), "spectator_Gram_scalar": str(gamma * gamma),
                             "determinant": str(predicted_determinant), "both_kernel_and_form_isometry": isometry,
                             "homogeneous_determinant_one": determinant_one,
                             "passes_tested_carrier_kernel_section_conditions": survives,
                             "kernel_failure_witnesses": defects,
                             "regeneration_steps_checked": 8 if survives else 0,
                             "eighth_iterate_is_identity_observed_not_required": eighth_is_identity})

            t = F(1, 2)
            minus = combine((1, identity(n)), (-t, q))
            plus = combine((1, identity(n)), (t, q))
            inverse = combine((1, identity(n)), (t / (1 + t * t), q),
                              (t * t / (1 + t * t), q_squared))
            checks.require(matmul(minus, inverse) == matmul(inverse, minus) == identity(n),
                           "exact_Cayley_denominator_inverse")
            cayley = matmul(plus, inverse)
            repaired = combine((F(3, 5), projector), (F(4, 5), q), (1, complement))
            checks.require(cayley == repaired == combine((1, identity(n)), (F(4, 5), q), (F(2, 5), q_squared)),
                           "exact_same_Q_Cayley_is_quadratic_repair")
            cayley_rows.append({"dimension": n, "frame": frame_name, "t": "1/2",
                                "verified": "(I+tQ)(I-tQ)^(-1)=I+(4/5)Q+(2/5)Q^2"})

            if n >= 4:
                second_q, second_projector, _ = pair_data([row[2] for row in frame], [row[3] for row in frame])
                # The second plane uses angle 2theta: cos(2theta)=-7/25,
                # sin(2theta)=24/25, while the first uses 3/5,4/5.
                two_pair = combine((1, identity(n)), (F(-2, 5), projector), (F(4, 5), q),
                                   (F(-32, 25), second_projector), (F(24, 25), second_q))
                checks.require(matmul(dagger(two_pair), two_pair) == identity(n) and determinant(two_pair) == ONE,
                               "exact_two_independent_plane_return")
                for sign in (-1, 1):
                    checks.require(signed_kernel(sign, apply_matrix(two_pair, z), apply_matrix(two_pair, w))
                                   == signed_kernel(sign, z, w), "exact_two_plane_signed_kernel_covariance")
                two_pair_rows.append({"dimension": n, "frame": frame_name,
                                      "first_pair_cos_sin": ["3/5", "4/5"],
                                      "second_pair_cos_sin": ["-7/25", "24/25"],
                                      "extra_input": "A second orthonormal carried pair is supplied; it is not determined by the original Q."})

    dependencies = [Path(__file__).resolve(), ROOT / "scripts/check_oscillator_full_return.py",
                    ROOT / "scripts/check_carried_anchor_transport.py", ROOT / "scripts/check_matrix_examples.py",
                    ROOT / "scripts/check_ball_family.py"]
    return {
        "status": "all alternative return diagnostics passed",
        "total_checks": sum(checks.counts.values()), "counts": checks.counts,
        "arithmetic": "Exact Fraction rational and Gaussian rational; no floating tolerances",
        "dimensions": list(range(2, 7)), "frames_per_dimension": 2,
        "provenance": {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                       for path in dependencies},
        "general_real_coefficient_formulas": {
            "setup": "Q=u v*-v u* for an orthonormal complex pair; Pi=-Q^2; Pi_perp=I+Q^2.",
            "family": "R=alpha Pi+beta Q+gamma Pi_perp, with alpha,beta,gamma real.",
            "Gram": "R*R=(alpha^2+beta^2)Pi+gamma^2 Pi_perp.",
            "determinant": "det R=(alpha^2+beta^2) gamma^(n-2), with gamma^0=1 also when gamma=0.",
            "polynomial": "The canonical conversion to R=aI+bQ+cQ^2 is a=gamma, b=beta, c=gamma-alpha. In n=2 the coefficients are not unique because Q^2=-I and the spectator coefficient has no effect.",
            "survival_criterion": "For n=2: alpha^2+beta^2=1. For n>2, isometry also requires gamma^2=1; determinant one additionally requires gamma^(n-2)=1.",
            "negative_complement": "gamma=-1 passes the determinant-one condition exactly when the spectator dimension n-2 is even.",
            "canonical_kernels": "K_epsilon(z,w)=(1+epsilon z.conjugate(w))^(epsilon(n+1)), epsilon=-1,+1; on their canonical charts.",
            "section_action": "The homogeneous carrier is diag(R,1); its inverse pullback has line denominator one. Unitary R gives U_R k_w=k_(Rw). A determinant-minus-one case preserves both kernels but fails this carrier's determinant lock.",
            "regeneration": "For pair_norm=alpha^2+beta^2=1, the transported pair reconstructs Q and Pi; with det R=1 a complete frame retains its determinant phase.",
        },
        "case_results": rows, "same_Q_Cayley": cayley_rows, "additional_pair_examples": two_pair_rows,
        "scope": [
            "These finite diagnostics test specific carrier, kernel, section, and regeneration conditions; they are not a universal counterexample to the full abstract DRK conjunction.",
            "The all-dimension survivor I+(4/5)Q+(2/5)Q^2 uses only the original pair generator, through its canonical spectator projector; no second pair is needed for this repair.",
            "Eight recursive steps are checked without requiring a finite cycle. The rational-angle pair rotation need not be a prescribed quarter/sixth event.",
            "The multi-plane examples require a separately supplied second pair. Their tested symmetry does not show that the existing data intrinsically generate that pair.",
            "General formulas are elementary analytic algebra recorded for interpretation; finite rational instances do not replace Lean proofs or verify a changed nonlinear successor specification.",
        ],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Write the checked diagnostic JSON snapshot")
    args = parser.parse_args()
    result = run()
    if args.write:
        target = ROOT / "checks/alternative-return-diagnostics.json"
        target.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{result['status']}: {result['total_checks']} exact checks in dimensions 2-6.")
