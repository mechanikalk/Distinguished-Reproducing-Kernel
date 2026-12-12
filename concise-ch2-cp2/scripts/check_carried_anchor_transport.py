#!/usr/bin/env python3
"""Exact probes of the determinant-carried CH2/CP2 anchor construction.

The second tangent is reconstructed from the first tangent and the carried
unit determinant.  Full homogeneous transport includes anchor centering and
the forced signed-kernel section multipliers.  These finite algebraic checks
do not identify this construction with the complete DRK action or prove a
dimension-selection theorem. A diagnostic records the rejected per-content
reseeding recipe's failed normalized-section comparison, followed by an
exact shared-return regression. No unrepresented comparison is asserted
to be a datum-required readout. Only standard-library Gaussian rationals are
used; no saved outputs or external
dependencies are needed.
"""

from fractions import Fraction as Q

from check_ball_family import ONE, ZERO, add, conj, determinant, div, mul, neg, scale
from check_matrix_examples import (
    dagger,
    fractional_action,
    identity,
    matmul,
    points,
    power,
    total,
)


def scalar(real=0, imaginary=0):
    return (Q(real), Q(imaginary))


def matrix_add(a, b):
    return [[add(x, y) for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def matrix_scale(value, a):
    return [[mul(value, x) for x in row] for row in a]


def apply_matrix(a, vector):
    return [total(mul(x, y) for x, y in zip(row, vector)) for row in a]


def outer(x, y):
    return [[mul(a, conj(b)) for b in y] for a in x]


def inner(x, y):
    return total(mul(conj(a), b) for a, b in zip(x, y))


def second_tangent(nu, delta):
    return [mul(delta, neg(conj(nu[1]))), mul(delta, conj(nu[0]))]


def pair_generator(nu, m):
    return matrix_add(outer(nu, m), matrix_scale(neg(ONE), outer(m, nu)))


def carrier(a, line=ONE):
    return [[a[0][0], a[0][1], ZERO],
            [a[1][0], a[1][1], ZERO], [ZERO, ZERO, line]]


def signed_form(epsilon):
    out = identity(3)
    out[2][2] = scalar(epsilon)
    return out


def form_inverse(a, signature):
    return matmul(matmul(signature, dagger(a)), signature)


def check_carrier(a, signature):
    assert determinant(a) == ONE
    assert matmul(matmul(dagger(a), signature), a) == signature
    inverse = form_inverse(a, signature)
    assert matmul(a, inverse) == identity(3)
    assert matmul(inverse, a) == identity(3)
    return inverse


def centering(epsilon):
    # The last coordinate is homogeneous. Both choices have determinant one.
    if epsilon == -1:
        mixing = [[scalar(Q(5, 4)), ZERO, scalar(Q(3, 4))],
                  [ZERO, ONE, ZERO],
                  [scalar(Q(3, 4)), ZERO, scalar(Q(5, 4))]]
    else:
        mixing = [[scalar(Q(3, 5)), ZERO, scalar(Q(4, 5))],
                  [ZERO, ONE, ZERO],
                  [scalar(Q(-4, 5)), ZERO, scalar(Q(3, 5))]]
    phase = scalar(Q(3, 5), Q(4, 5))
    phases = [[phase, ZERO, ZERO], [ZERO, ONE, ZERO],
              [ZERO, ZERO, conj(phase)]]
    return matmul(phases, mixing)


def signed_base(epsilon, z, w):
    return add(ONE, scale(epsilon, total(mul(a, conj(b)) for a, b in zip(z, w))))


def kernel(epsilon, z, w):
    return power(signed_base(epsilon, z, w), epsilon * 3)


def section_multiplier(epsilon, denominator):
    return power(denominator, epsilon * 3)


def run():
    counts = {"frames": 0, "returns": 0, "chart_changes": 0,
              "kernel_pairs": 0, "section_values": 0, "anchor_values": 0,
              "expected_cross_state_mismatches": 0, "shared_operator_checks": 0,
              "shared_kernel_pairs": 0, "compatibility_checks": 0}
    nu = [scalar(Q(3, 5)), scalar(0, Q(4, 5))]
    beta = scalar(Q(3, 5), Q(4, 5))
    # A non-real, mixing unitary with determinant i tests the determinant phase.
    frame_change = [[scalar(0, Q(3, 5)), scalar(0, Q(4, 5))],
                    [scalar(Q(-4, 5)), scalar(Q(3, 5))]]
    assert matmul(dagger(frame_change), frame_change) == identity(2)
    assert determinant(frame_change) == scalar(0, 1)
    # Its genuine SU(3)/SU(2,1) stabilizer lift has tangent action frame_change.
    line_phase = scalar(0, 1)
    stabilizer = carrier(matrix_scale(line_phase, frame_change), line_phase)

    for epsilon in (-1, 1):
        signature = signed_form(epsilon)
        delta = power(beta, epsilon)
        m = second_tangent(nu, delta)
        frame = [[nu[0], m[0]], [nu[1], m[1]]]
        assert inner(nu, nu) == inner(m, m) == ONE
        assert inner(nu, m) == ZERO
        assert determinant(frame) == delta
        a = pair_generator(nu, m)
        assert dagger(a) == matrix_scale(neg(ONE), a)
        assert add(a[0][0], a[1][1]) == ZERO
        assert matmul(a, a) == matrix_scale(neg(ONE), identity(2))

        changed_beta = mul(power(determinant(frame_change), epsilon), beta)
        changed_nu = apply_matrix(frame_change, nu)
        changed_m = second_tangent(changed_nu, power(changed_beta, epsilon))
        assert changed_m == apply_matrix(frame_change, m)
        changed_a = pair_generator(changed_nu, changed_m)
        assert changed_a == matmul(matmul(frame_change, a), dagger(frame_change))
        counts["frames"] += 1

        center = centering(epsilon)
        uncenter = check_carrier(center, signature)
        check_carrier(stabilizer, signature)
        changed_center = matmul(stabilizer, center)
        changed_uncenter = check_carrier(changed_center, signature)
        origin = [ZERO, ZERO]
        anchor, _, _ = fractional_action(uncenter, origin)
        assert anchor != origin
        centered_anchor, center_denominator, _ = fractional_action(center, anchor)
        assert centered_anchor == origin and center_denominator[1] != 0
        sample = [*points(2), anchor]

        # Rational points on the SAME Euler circle, including quarter and half turns.
        for cosine, sine in ((Q(3, 5), Q(4, 5)), (Q(0), Q(1)), (Q(-1), Q(0))):
            rotation = matrix_add(matrix_scale(scalar(cosine), identity(2)),
                                  matrix_scale(scalar(-epsilon * sine), a))
            assert determinant(rotation) == ONE
            assert matmul(dagger(rotation), rotation) == identity(2)
            returned_nu = apply_matrix(rotation, nu)
            returned_m = second_tangent(returned_nu, delta)
            assert returned_m == apply_matrix(rotation, m)
            assert pair_generator(returned_nu, returned_m) == a

            whole = matmul(matmul(uncenter, carrier(rotation)), center)
            whole_inverse = check_carrier(whole, signature)
            changed_rotation = matrix_add(
                matrix_scale(scalar(cosine), identity(2)),
                matrix_scale(scalar(-epsilon * sine), changed_a))
            same_whole = matmul(matmul(changed_uncenter, carrier(changed_rotation)),
                                changed_center)
            assert same_whole == whole
            counts["chart_changes"] += 1
            counts["returns"] += 1

            anchor_out, anchor_denominator, _ = fractional_action(whole, anchor)
            assert anchor_out == anchor and anchor_denominator == ONE
            images = [fractional_action(whole, z) for z in sample]
            # This is a moving projective chart, not just a constant denominator.
            assert any(denominator != ONE for _, denominator, _ in images)
            assert any(denominator[1] != 0 for _, denominator, _ in images)
            for i, z in enumerate(sample):
                fz, dz, _ = images[i]
                if epsilon == -1:
                    assert signed_base(epsilon, z, z)[0] > 0
                    assert signed_base(epsilon, fz, fz)[0] > 0
                inverse_z, inverse_dz, _ = fractional_action(whole_inverse, z)
                inverse_factor = section_multiplier(epsilon, inverse_dz)
                # The actual unnormalized anchor kernel section is fixed.
                assert mul(inverse_factor, kernel(epsilon, inverse_z, anchor)) == kernel(epsilon, z, anchor)
                counts["anchor_values"] += 1
                for j, w in enumerate(sample):
                    fw, dw, _ = images[j]
                    assert signed_base(epsilon, fz, fw) == div(
                        signed_base(epsilon, z, w), mul(dz, conj(dw)))
                    endpoint_factors = mul(section_multiplier(epsilon, dz),
                                           conj(section_multiplier(epsilon, dw)))
                    assert mul(endpoint_factors, kernel(epsilon, fz, fw)) == kernel(epsilon, z, w)
                    counts["kernel_pairs"] += 1
                    # U_g k_w = conjugate(d_g(w)^(epsilon*p)) k_(g.w).
                    assert mul(inverse_factor, kernel(epsilon, inverse_z, w)) == mul(
                        conj(section_multiplier(epsilon, dw)), kernel(epsilon, z, fw))
                    counts["section_values"] += 1

    # Rejected reseeding recipe: replace the operator separately for each
    # content item, instead of applying one shared return to all content.
    # On the negative branch, beta=delta=1 and the quarter return is A itself.
    # Recomputing A from e1 and i*e1 sends these directions to -e2 and i*e2.
    # Their same-radius normalized kernel-vector comparison is conjugated.
    radius = Q(3, 5)
    input_directions = [[ONE, ZERO], [scalar(0, 1), ZERO]]
    outputs = []
    for direction in input_directions:
        companion = second_tangent(direction, ONE)
        generator = pair_generator(direction, companion)
        outputs.append(apply_matrix(generator, direction))
    assert outputs == [[ZERO, neg(ONE)], [ZERO, scalar(0, 1)]]
    input_points = [[scale(radius, x) for x in v] for v in input_directions]
    output_points = [[scale(radius, x) for x in v] for v in outputs]
    diagonal = kernel(-1, input_points[0], input_points[0])
    for point in [*input_points, *output_points]:
        assert kernel(-1, point, point) == diagonal
        assert kernel(-1, origin, point) == ONE
    # Both diagonal normalizers coincide, so their product is the rational N.
    # Linear-first section convention: <e_z,e_w> = K(w,z)/N at equal radius.
    before = div(kernel(-1, input_points[1], input_points[0]), diagonal)
    after = div(kernel(-1, output_points[1], output_points[0]), diagonal)
    assert after == conj(before)
    assert before[1] > 0 and after != before
    counts["expected_cross_state_mismatches"] += 1

    # Correct shared-return regression: obtain Q once from the carried frame,
    # then apply its SAME quarter return to every input, including i*e1.
    first = [ONE, ZERO]
    second = second_tangent(first, ONE)
    shared_q = pair_generator(first, second)
    assert shared_q == [[ZERO, ONE], [neg(ONE), ZERO]]
    shared_outputs = [apply_matrix(shared_q, v) for v in input_directions]
    assert shared_outputs == [[ZERO, neg(ONE)], [ZERO, scalar(0, -1)]]
    counts["shared_operator_checks"] += 1
    shared_points = [[scale(radius, x) for x in v] for v in shared_outputs]
    shared_comparison = div(kernel(-1, shared_points[1], shared_points[0]), diagonal)
    assert shared_comparison == before
    counts["shared_operator_checks"] += 1

    shared_probe = [*input_points, [scalar(Q(1, 5)), scalar(0, Q(1, 7))], origin]
    shared_probe_outputs = [apply_matrix(shared_q, z) for z in shared_probe]
    for z, fz in zip(shared_probe, shared_probe_outputs):
        for w, fw in zip(shared_probe, shared_probe_outputs):
            assert kernel(-1, fz, fw) == kernel(-1, z, w)
            counts["shared_kernel_pairs"] += 1

    # Both finite returns are polynomials in the same Q; no new input seeds
    # another generator. Their product uses the ordinary sine/cosine addition.
    return_one = matrix_add(matrix_scale(scalar(Q(3, 5)), identity(2)),
                            matrix_scale(scalar(Q(4, 5)), shared_q))
    return_two = matrix_add(matrix_scale(scalar(Q(5, 13)), identity(2)),
                            matrix_scale(scalar(Q(12, 13)), shared_q))
    return_sum = matrix_add(matrix_scale(scalar(Q(-33, 65)), identity(2)),
                            matrix_scale(scalar(Q(56, 65)), shared_q))
    assert matmul(return_two, return_one) == return_sum
    counts["shared_operator_checks"] += 1
    primary = first
    accumulated = identity(2)
    for _ in range(5):
        assert pair_generator(primary, second_tangent(primary, ONE)) == shared_q
        assert primary == apply_matrix(accumulated, first)
        assert matmul(accumulated, shared_q) == matmul(shared_q, accumulated)
        counts["shared_operator_checks"] += 1
        primary = apply_matrix(return_one, primary)
        accumulated = matmul(return_one, accumulated)

    # Passive coordinates never require every chart change to commute with Q:
    # the matrix in frame F is F† Q F, and reconstructs the SAME physical Q.
    # Forcing the unchanged matrix J into each frame is a different operation.
    imaginary_identity = matrix_scale(scalar(0, 1), identity(2))
    fixed_delta_frame = [[scalar(0, 1), ZERO], [ZERO, scalar(0, -1)]]
    assert second_tangent(input_directions[1], ONE) == [ZERO, scalar(0, -1)]
    assert second_tangent(input_directions[1], neg(ONE)) == [ZERO, scalar(0, 1)]
    assert determinant(imaginary_identity) == neg(ONE)
    assert determinant(fixed_delta_frame) == ONE
    for frame in (identity(2), imaginary_identity, fixed_delta_frame, frame_change):
        assert matmul(dagger(frame), frame) == identity(2)
        coordinate_q = matmul(matmul(dagger(frame), shared_q), frame)
        assert matmul(matmul(frame, coordinate_q), dagger(frame)) == shared_q
        coordinate_return = matmul(matmul(dagger(frame), return_one), frame)
        assert matmul(matmul(frame, coordinate_return), dagger(frame)) == return_one
        reselected_q = matmul(matmul(frame, shared_q), dagger(frame))
        commutes = matmul(frame, shared_q) == matmul(shared_q, frame)
        assert (reselected_q == shared_q) == commutes
        counts["compatibility_checks"] += 1
    assert matmul(matmul(dagger(fixed_delta_frame), shared_q), fixed_delta_frame) == matrix_scale(neg(ONE), shared_q)
    return counts


if __name__ == "__main__":
    result = run()
    print("Exact carried-anchor transport checks passed: "
          f"{result['frames']} determinant-carried frames, "
          f"{result['returns']} signed full-carrier returns, "
          f"{result['chart_changes']} centering changes, "
          f"{result['kernel_pairs']} weighted kernel pairs, "
          f"{result['section_values']} section values, "
          f"{result['anchor_values']} fixed-anchor values, "
          f"{result['expected_cross_state_mismatches']} rejected-reseeding mismatch, "
          f"{result['shared_operator_checks']} shared-return cases, "
          f"{result['shared_kernel_pairs']} shared kernel pairs, "
          f"{result['compatibility_checks']} passive-frame cases.")
