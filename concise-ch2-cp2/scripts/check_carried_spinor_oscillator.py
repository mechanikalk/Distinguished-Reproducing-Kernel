#!/usr/bin/env python3
"""Exact diagnostics for the carried return, its spin lift, and oscillator claims.

The source return is Q = u mu* - mu u*, where
mu = delta (-conj(u_2), conj(u_1)).  The unit frame makes Q traceless,
anti-Hermitian, and Q^2=-I_2.  Here its canonical exterior lift on
[1,e1,e2,e1 wedge e2] is compared with a single Clifford-plane bivector.

All matrix entries and ladder-coefficient squares are Gaussian rationals or
rationals.  The fermionic representation is genuinely finite dimensional;
the bosonic matrices below are complete fixed-total-degree sectors, not
finite truncations claimed to satisfy the CCR.  These finite diagnostics do
not construct a geometric quantization, global spin connection, or DRK
oscillator sector.  Symbolic ladder identities are recorded alongside small
exact samples, not presented as new Lean proofs.
"""

import argparse
from fractions import Fraction as F
import json
from math import comb, factorial
from pathlib import Path

from check_ball_family import ONE, ZERO, add, conj, determinant, mul, neg, scale
from check_carried_anchor_transport import (
    apply_matrix,
    inner,
    matrix_add,
    matrix_scale,
    pair_generator,
    scalar,
    second_tangent,
)
from check_matrix_examples import dagger, encode, identity, matmul, power, total


ROOT = Path(__file__).resolve().parents[1]
I = scalar(0, 1)


def zeros(size):
    return [[ZERO for _ in range(size)] for _ in range(size)]


def trace(matrix):
    return total(matrix[i][i] for i in range(len(matrix)))


def diagonal(entries):
    return [[x if i == j else ZERO for j in range(len(entries))]
            for i, x in enumerate(entries)]


def commutator(a, b):
    return matrix_add(matmul(a, b), matrix_scale(neg(ONE), matmul(b, a)))


def anticommutator(a, b):
    return matrix_add(matmul(a, b), matmul(b, a))


def matrix_power(matrix, exponent):
    result = identity(len(matrix))
    for _ in range(exponent):
        result = matmul(result, matrix)
    return result


def exterior_lift(matrix):
    """Lambda^0 + Lambda^1 + Lambda^2, in the declared four-element basis."""
    result = zeros(4)
    result[0][0] = ONE
    result[3][3] = determinant(matrix)
    for i in range(2):
        for j in range(2):
            result[1 + i][1 + j] = matrix[i][j]
    return result


def exterior_derivative(matrix):
    result = zeros(4)
    result[3][3] = trace(matrix)
    for i in range(2):
        for j in range(2):
            result[1 + i][1 + j] = matrix[i][j]
    return result


def creator(mode):
    """Exterior multiplication by e_mode; basis masks 0,1,2,3."""
    result = zeros(4)
    for occupied in range(4):
        if not occupied & (1 << mode):
            sign = (-1) ** ((occupied & ((1 << mode) - 1)).bit_count())
            result[occupied | (1 << mode)][occupied] = scalar(sign)
    return result


def symplectic(x, y):
    """The real symplectic form omega(x,y)=Im <x,y> on C^2."""
    return inner(x, y)[1]


def vector_scale(value, vector):
    return [mul(value, entry) for entry in vector]


def vector_add(x, y):
    return [add(a, b) for a, b in zip(x, y)]


def symmetric_power(matrix, degree):
    """Exact action on x1^n x2^(degree-n), n=0,...,degree.

    This is the unnormalized symmetric tensor basis.  It is similar to the
    usual orthonormal bosonic basis; coefficients need not be square roots.
    """
    result = zeros(degree + 1)
    for first in range(degree + 1):
        second = degree - first
        for x1_from_first in range(first + 1):
            for x1_from_second in range(second + 1):
                target = x1_from_first + x1_from_second
                coefficient = scalar(comb(first, x1_from_first)
                                     * comb(second, x1_from_second))
                for entry, exponent in (
                    (matrix[0][0], x1_from_first),
                    (matrix[1][0], first - x1_from_first),
                    (matrix[0][1], x1_from_second),
                    (matrix[1][1], second - x1_from_second),
                ):
                    coefficient = mul(coefficient, power(entry, exponent))
                result[target][first] = add(result[target][first], coefficient)
    return result


def symmetric_derivative(matrix, degree):
    """Sum a_i^dagger Q_ij a_j, without bosonic truncation."""
    result = zeros(degree + 1)
    for first in range(degree + 1):
        second = degree - first
        result[first][first] = add(scale(first, matrix[0][0]),
                                   scale(second, matrix[1][1]))
        if first:
            result[first - 1][first] = scale(first, matrix[1][0])
        if second:
            result[first + 1][first] = scale(second, matrix[0][1])
    return result


def encode_matrix(matrix):
    return [[encode(entry) for entry in row] for row in matrix]


def full_turn_character(weight):
    """exp(2 pi i weight), exact for weights in (1/4)Z."""
    quarter_turns = 4 * F(weight)
    assert quarter_turns.denominator == 1
    return power(I, quarter_turns.numerator % 4)


def run():
    quarter = [[ZERO, ONE], [neg(ONE), ZERO]]
    creators = [creator(0), creator(1)]
    annihilators = [dagger(value) for value in creators]
    for i in range(2):
        for j in range(2):
            assert anticommutator(annihilators[i], creators[j]) == (
                identity(4) if i == j else zeros(4))
            assert anticommutator(creators[i], creators[j]) == zeros(4)
            assert anticommutator(annihilators[i], annihilators[j]) == zeros(4)

    # Clifford matrices are constructed independently from the exact CAR.
    gamma1 = matrix_add(creators[0], annihilators[0])
    gamma2 = matrix_scale(I, matrix_add(creators[0],
                                       matrix_scale(neg(ONE), annihilators[0])))
    assert matmul(gamma1, gamma1) == identity(4)
    assert matmul(gamma2, gamma2) == identity(4)
    assert anticommutator(gamma1, gamma2) == zeros(4)
    bare_bivector = matmul(gamma1, gamma2)
    assert dagger(bare_bivector) == matrix_scale(neg(ONE), bare_bivector)
    assert matmul(bare_bivector, bare_bivector) == matrix_scale(neg(ONE), identity(4))
    assert trace(bare_bivector) == ZERO and determinant(bare_bivector) == ONE

    spin_generator = exterior_derivative(quarter)
    number_conserving_fermion = matrix_add(matmul(creators[0], annihilators[1]),
                                          matrix_scale(neg(ONE),
                                                       matmul(creators[1], annihilators[0])))
    assert spin_generator == number_conserving_fermion
    odd_projector = diagonal([ZERO, ONE, ONE, ZERO])
    assert matmul(spin_generator, spin_generator) == matrix_scale(neg(ONE), odd_projector)
    assert trace(spin_generator) == ZERO and determinant(spin_generator) == ZERO
    spin_quarter = exterior_lift(quarter)
    spin_parity = diagonal([ONE, neg(ONE), neg(ONE), ONE])
    assert matmul(spin_quarter, spin_quarter) == spin_parity
    assert matrix_power(spin_quarter, 4) == identity(4)
    assert trace(spin_quarter) == scalar(2) and determinant(spin_quarter) == ONE

    frame_rows = []
    frames = (
        ([ONE, ZERO], ONE),
        ([scalar(F(3, 5)), scalar(0, F(4, 5))], scalar(F(3, 5), F(4, 5))),
        ([scalar(0, F(5, 13)), scalar(F(12, 13))], scalar(0, -1)),
    )
    rational_angles = ((F(1), F(0)), (F(3, 5), F(4, 5)), (F(0), F(1)),
                       (F(-1), F(0)))
    for direction, phase in frames:
        companion = second_tangent(direction, phase)
        frame = [[direction[0], companion[0]], [direction[1], companion[1]]]
        carried_q = pair_generator(direction, companion)
        assert inner(direction, direction) == inner(companion, companion) == ONE
        assert inner(direction, companion) == ZERO
        assert determinant(frame) == phase and matmul(dagger(frame), frame) == identity(2)
        assert carried_q == matmul(matmul(frame, quarter), dagger(frame))
        assert trace(carried_q) == ZERO
        assert matmul(carried_q, carried_q) == matrix_scale(neg(ONE), identity(2))
        assert apply_matrix(carried_q, direction) == vector_scale(neg(ONE), companion)
        assert apply_matrix(carried_q, companion) == direction
        assert symplectic(direction, companion) == 0
        eigenline_rows = []
        for sign in (1, -1):
            eigenvector = vector_add(direction, vector_scale(scalar(0, sign), companion))
            assert apply_matrix(carried_q, eigenvector) == vector_scale(scalar(0, sign), eigenvector)
            assert inner(eigenvector, eigenvector) == scalar(2)
            area = symplectic(eigenvector, vector_scale(I, eigenvector))
            assert area == 2
            eigenline_rows.append({"Q_eigenvalue": encode(scalar(0, sign)),
                                   "omega_z_iz": str(area)})
        plus = vector_add(direction, vector_scale(I, companion))
        minus = vector_add(direction, vector_scale(neg(I), companion))
        assert inner(plus, minus) == ZERO

        lifted_q = exterior_derivative(carried_q)
        assert matmul(lifted_q, lifted_q) == matrix_scale(neg(ONE), odd_projector)
        for cosine, sine in rational_angles:
            rotation = matrix_add(matrix_scale(scalar(cosine), identity(2)),
                                  matrix_scale(scalar(sine), carried_q))
            assert determinant(rotation) == ONE
            assert matmul(dagger(rotation), rotation) == identity(2)
            lifted_rotation = exterior_lift(rotation)
            assert determinant(lifted_rotation) == ONE
            assert trace(lifted_rotation) == scalar(2 + 2 * cosine)
            assert matmul(dagger(lifted_rotation), lifted_rotation) == identity(4)
        first = matrix_add(matrix_scale(scalar(F(3, 5)), identity(2)),
                           matrix_scale(scalar(F(4, 5)), carried_q))
        second = matrix_add(matrix_scale(scalar(F(5, 13)), identity(2)),
                            matrix_scale(scalar(F(12, 13)), carried_q))
        assert exterior_lift(matmul(first, second)) == matmul(exterior_lift(first),
                                                             exterior_lift(second))
        frame_rows.append({"direction": [encode(x) for x in direction],
                           "determinant_phase": encode(phase),
                           "Q": encode_matrix(carried_q),
                           "omega_u_mu": "0",
                           "real_frame_plane": "Lagrangian; Q-invariant",
                           "complex_eigenlines": eigenline_rows})

    # Complete fixed-degree symmetric powers avoid a false finite-CCR test.
    degree_rows = []
    rational_return = matrix_add(matrix_scale(scalar(F(3, 5)), identity(2)),
                                 matrix_scale(scalar(F(4, 5)), quarter))
    diagonal_eigen_q = diagonal([I, neg(I)])
    for degree in range(5):
        generator = symmetric_derivative(quarter, degree)
        sector_return = symmetric_power(quarter, degree)
        number = matrix_scale(scalar(degree), identity(degree + 1))
        assert commutator(generator, number) == zeros(degree + 1)
        assert trace(generator) == ZERO
        assert matrix_power(sector_return, 2) == matrix_scale(scalar((-1) ** degree),
                                                            identity(degree + 1))
        assert matrix_power(sector_return, 4) == identity(degree + 1)
        assert symmetric_power(matmul(quarter, rational_return), degree) == matmul(
            sector_return, symmetric_power(rational_return, degree))
        expected_weights = [scalar(0, 2 * first - degree) for first in range(degree + 1)]
        assert symmetric_derivative(diagonal_eigen_q, degree) == diagonal(expected_weights)
        for first in range(degree + 1):
            second = degree - first
            assert F(first) + F(1, 2) - (F(second) + F(1, 2)) == first - second
        if degree == 0:
            assert generator == [[ZERO]] and sector_return == [[ONE]]
        degree_rows.append({"total_number": degree, "dimension": degree + 1,
                            "Q_eigenweights_divided_by_i": [2 * first - degree
                                                            for first in range(degree + 1)],
                            "return_square": f"{(-1) ** degree} times identity"})

    ladder_rows = []
    for j in range(12):
        even_raise_squared = F((2 * j + 1) * (2 * j + 2), 4)
        even_lower_squared = F((2 * j) * (2 * j - 1), 4)
        odd_raise_squared = F((2 * j + 2) * (2 * j + 3), 4)
        odd_lower_squared = F((2 * j + 1) * (2 * j), 4)
        bergman_raise_squared = F((j + 1) * (j + 3))
        bergman_lower_squared = F(j * (j + 2))
        # The |j+2,j> pair-creation model has exactly the p=3 coefficients.
        two_mode_raise_squared = F((j + 2 + 1) * (j + 1))
        two_mode_lower_squared = F((j + 2) * j)
        two_mode_k0 = F((j + 2) + j + 1, 2)
        assert two_mode_raise_squared == bergman_raise_squared
        assert two_mode_lower_squared == bergman_lower_squared
        assert two_mode_k0 == j + F(3, 2)
        for k, raising, lowering in (
            (F(1, 4), even_raise_squared, even_lower_squared),
            (F(3, 4), odd_raise_squared, odd_lower_squared),
            (F(3, 2), bergman_raise_squared, bergman_lower_squared),
        ):
            assert raising == (j + 1) * (j + 2 * k)
            assert lowering == j * (j + 2 * k - 1)
            assert raising - lowering == 2 * (j + k)
            assert (j + k) * (j + k - 1) - lowering == k * (k - 1)
        assert even_raise_squared != bergman_raise_squared
        ladder_rows.append({"j": j, "even_single_mode_raise_squared": str(even_raise_squared),
                            "odd_single_mode_raise_squared": str(odd_raise_squared),
                            "bergman_p3_raise_squared": str(bergman_raise_squared),
                            "two_mode_occupation": [j + 2, j],
                            "two_mode_pair_raise_squared": str(two_mode_raise_squared)})

    # The full p=3 ball representation has two holomorphic indices.  Its
    # three-boson model must not be confused with the axial two-boson ladder.
    three_mode_rows = []
    for degree in range(5):
        for first in range(degree + 1):
            second = degree - first
            auxiliary = degree + 2
            coefficient = F(factorial(degree + 2),
                            factorial(2) * factorial(first) * factorial(second))
            rising_p3 = 1
            for index in range(degree):
                rising_p3 *= 3 + index
            assert coefficient == F(rising_p3, factorial(first) * factorial(second))
            assert auxiliary - first - second == 2
            assert (first + second + auxiliary) % 2 == 0
            raises_squared = []
            for occupation in (first, second):
                pair_raise_squared = (occupation + 1) * (auxiliary + 1)
                assert pair_raise_squared == (occupation + 1) * (degree + 3)
                raises_squared.append(pair_raise_squared)
            compact_energy = first + auxiliary + 1
            assert compact_energy == 2 * first + second + 3
            three_mode_rows.append({"holomorphic_indices": [first, second],
                                    "bosonic_occupation": [first, second, auxiliary],
                                    "kernel_monomial_coefficient": str(coefficient),
                                    "pair_creation_amplitudes_squared": raises_squared,
                                    "axial_compact_energy": compact_energy})
    # The axial boost G=K_plus+K_minus maps the scalar vacuum to sqrt(3)e_10.
    # The polynomial parity changes even though the three-boson parity does not.
    vacuum_boost_amplitude_squared = (0 + 1) * (0 + 3)
    assert vacuum_boost_amplitude_squared == 3
    assert (-1) ** (0 + 0) != (-1) ** (1 + 0)
    assert (-1) ** (0 + 0 + 2) == (-1) ** (1 + 0 + 3) == 1

    # Group characters use weights, not particular Clifford matrix entries.
    # This axial circle is distinct from the carried SU(2) Euler return circle.
    spin_c_weights = [F(0), F(2), F(1), F(3)]
    raw_spin_weights = [weight - F(3, 2) for weight in spin_c_weights]
    assert all(full_turn_character(weight) == ONE for weight in spin_c_weights)
    assert all(full_turn_character(weight) == neg(ONE) for weight in raw_spin_weights)
    determinant_half_weight = F(3, 2)
    for raw_spin, spin_c in zip(raw_spin_weights, spin_c_weights):
        assert raw_spin + determinant_half_weight == spin_c
        assert mul(full_turn_character(raw_spin),
                   full_turn_character(determinant_half_weight)) == ONE
    central_rows = []
    for j in range(4):
        bergman_weight = F(2 * j + 3)
        even_oscillator_weight = 2 * j + F(1, 2)
        assert full_turn_character(bergman_weight) == ONE
        assert full_turn_character(even_oscillator_weight) == neg(ONE)
        for fibre_weight in spin_c_weights:
            assert full_turn_character(bergman_weight + fibre_weight) == ONE
        central_rows.append({"j": j, "bergman_H_K_weight": str(bergman_weight),
                             "even_single_oscillator_H_weight": str(even_oscillator_weight),
                             "bergman_2pi_character": "+1",
                             "even_single_oscillator_2pi_character": "-1"})

    return {
        "status": "all exact diagnostics passed",
        "arithmetic": "Python Fraction rational and Gaussian rational; no floating tolerances",
        "scope": "Finite matrix diagnostics and sampled exact ladder identities, not Lean proofs or a geometric oscillator construction.",
        "source_correspondence": {
            "Drk/Papers/NoFreeParameters/CarriedAnchorFrame.lean": [
                "companion", "frame", "tangentGenerator_eq_pairBlock", "pairBlock_square"],
            "Drk/Papers/NoFreeParameters/IntrinsicPhaseSuccessor.lean": [
                "own_direction", "coordinate_return"],
            "conventions": "mu=delta*(-conj(u2),conj(u1)); Q=u mu* - mu u*; Q u=-mu; Q mu=u; R(theta)=cos(theta) I+sin(theta) Q",
        },
        "fermionic_spin_lift": {
            "basis": ["1", "e1", "e2", "e1 wedge e2"],
            "algebra": "Two fermionic modes: {c_i,c_j^dagger}=delta_ij I; {c_i,c_j}=0; {c_i^dagger,c_j^dagger}=0",
            "exterior_return": "rho(R)=diag(1,R,det(R)); on SU(2), diag(1,R,1)",
            "generator": "d rho(Q)=diag(0,Q,0)=c1^dagger c2-c2^dagger c1 in the carried frame",
            "generator_matrix": encode_matrix(spin_generator),
            "generator_eigenvalues": ["0", "i", "-i", "0"],
            "generator_square": "-P_odd=diag(0,-1,-1,0)",
            "generator_trace": "0",
            "generator_determinant": "0",
            "return_character": "2+2 cos(theta)",
            "return_determinant": "1",
            "quarter_return_matrix": encode_matrix(spin_quarter),
            "quarter_return_square": "diag(1,-1,-1,1)=fermion parity",
            "quarter_return_fourth_power": "I_4",
            "even_spinor_action": "Identity on Lambda^0 plus Lambda^2; two-dimensional, not an infinite even oscillator ladder",
            "bare_clifford_bivector": {
                "construction": "gamma1=c1^dagger+c1; gamma2=i(c1^dagger-c1); B=gamma1 gamma2",
                "matrix": encode_matrix(bare_bivector),
                "square": "-I_4", "trace": "0", "determinant": "1",
                "eigenvalues": ["i", "i", "-i", "-i"],
                "conclusion": "Different from the canonical lift of the actual SU(2) return; its square cannot identify that lift.",
            },
            "spin_c_convention": "The U(2) isotropy action on Lambda^(0,*) is identified with exterior C^2 using the Hermitian metric. Its determinant line is det(T^(1,0)); det(R)=1 on this carried subgroup.",
        },
        "frame_and_symplectic_checks": frame_rows,
        "two_mode_metaplectic_return": {
            "conditional_setup": "Assume bosonic quantization of the full real symplectic tangent C^2.",
            "generator": "d Gamma(Q)=a1^dagger a2-a2^dagger a1=i(N_plus-N_minus)",
            "zero_point_terms": "i[(N_plus+1/2)-(N_minus+1/2)]=i(N_plus-N_minus); trace(Q)/2=0",
            "vacuum": "Fixed by the connected SU(2) lift",
            "preservation": "Total number N_plus+N_minus, and each complete finite homogeneous degree sector, is preserved.",
            "fixed_degree_checks": degree_rows,
            "limits": "The full bosonic Fock space is infinite. These complete degree blocks test its number-preserving SU(2) action, not a CCR on a finite truncated Fock space. No parity projection or one-mode squeezing follows from this compact return alone.",
        },
        "ladder_comparison": {
            "normalization": "[K0,K_plus]=K_plus; [K_minus,K_plus]=2 K0; C=K0(K0-1)-K_plus K_minus; G=K_plus+K_minus up to a diagonal phase convention",
            "general_identities": "K0|j>=(j+k)|j>; a_j^2=(j+1)(j+2k); a_(j-1)^2=j(j+2k-1); C=k(k-1)",
            "even_single_mode": {
                "basis": "|2j>", "K_plus": "(a^dagger)^2/2", "K_minus": "a^2/2",
                "K0": "(N+1/2)/2", "k": "1/4", "Casimir": "-3/16",
                "Jacobi_raise_squared": "(j+1)(j+1/2)",
            },
            "odd_single_mode": {
                "basis": "|2j+1>", "k": "3/4", "Casimir": "-3/16",
                "Jacobi_raise_squared": "(j+1)(j+3/2)",
            },
            "actual_bergman_p3": {
                "k": "3/2", "Casimir": "3/4",
                "Jacobi_raise_squared": "(j+1)(j+3)",
                "two_mode_realization": "|j+2,j>; K_plus=a^dagger b^dagger, K_minus=ab, K0=(N_a+N_b+1)/2",
                "occupation_difference": "N_a-N_b=2",
                "interpretation": "An algebraic representation match for the existing p=3 boost ladder. It is not evidence that the carried return physically generates two bosons.",
            },
            "exact_samples": ladder_rows,
            "conclusion": "The existing Bergman boost ladder and the even single-mode ladder have different lowest weights, Casimirs, and Jacobi coefficients. A unitary equivalence intertwining these normalized sl(2) generators cannot identify them.",
        },
        "full_scalar_su21_three_mode_model": {
            "basis_map": "e_(j,ell) maps to |j,ell,j+ell+2> in modes (a1,a2,b)",
            "charge_constraint": "N_b-N_a1-N_a2=2",
            "kernel_coefficient": "(3)_(j+ell)/(j! ell!)=(j+ell+2)!/(2! j! ell!)",
            "noncompact_pair_creators": "K_i_plus=a_i^dagger b^dagger; amplitude squared (m_i+1)(m+3), m=j+ell",
            "compact_su2": "Acts on a1,a2 at fixed j+ell, leaving b unchanged; its generators preserve total holomorphic degree.",
            "axial_compact_energy": "N_a1+N_b+1=2j+ell+3",
            "bosonic_total_parity": "Always even: N_a1+N_a2+N_b=2(j+ell)+2",
            "polynomial_parity_counterexample": {
                "boost_action": "G e_(0,0)=sqrt(3) e_(1,0), up to an overall phase for the equivalent self-adjoint boost convention",
                "amplitude_squared": vacuum_boost_amplitude_squared,
                "input_boson_occupation": [0, 0, 2],
                "output_boson_occupation": [1, 0, 3],
                "conclusion": "Holomorphic polynomial parity flips; three-mode total boson parity stays even. Even total parity does not imply an even one-mode oscillator sector.",
            },
            "exact_samples": three_mode_rows,
            "interpretation": "Algebraic oscillator realization of the existing scalar p=3 representation. It neither constructs physical bosonic degrees of freedom from the carried return nor changes its lowest-weight invariant to k=1/4.",
        },
        "group_central_character_comparison": {
            "carried_circle": "R(theta)=exp(theta Q) lies in the compact SU(2) stabilizer; its canonical spin lift is 1 plus 2 plus 1 and has rho(R(2pi))=I_4.",
            "axial_circle": "c_t=diag(exp(it),1,exp(-it)) lies in the axial SU(1,1) subgroup of SU(2,1). At the fixed origin its tangent action is A_t=diag(exp(2it),exp(it)). This is not R(theta).",
            "scalar_bergman_weights": "H_K=2K0 has weights 2j+3 on the axial cyclic sector, so exp(2pi i H_K)=+I.",
            "canonical_spin_c_fibre_weights": [str(weight) for weight in spin_c_weights],
            "canonical_spin_c_2pi_character": "+I_4",
            "raw_spin_fibre_weights": [str(weight) for weight in raw_spin_weights],
            "raw_spin_2pi_character": "-I_4",
            "determinant_line_half_weight": str(determinant_half_weight),
            "spin_c_cancellation": "The determinant-line half weight 3/2 adds to each raw spin weight, yielding 0,2,1,3; both raw factors have -1 full-turn character, so their product is +1.",
            "target_even_oscillator_weights": "H=2K0=N+1/2 has weights 2j+1/2; exp(2pi i H)=-I, the nontrivial metaplectic full-turn character.",
            "exact_samples": central_rows,
            "conclusion": "With this compact-subgroup normalization, the natural scalar and canonical spin-c representations descend through a full axial 2pi turn, while the target one-mode oscillator representation requires the metaplectic double cover. This group-character mismatch is invariant under a change of matrix basis. A different covering-group construction would be additional structure requiring its own geometric justification.",
        },
        "unproved_bridges": [
            "Global transport on the canonical spin-c bundle, including connection holonomy along any proposed base path.",
            "A bosonic quantization and its relation to the existing nonlinear whole-state successor.",
            "Selection of one complex eigenline, its vacuum and polarization, plus a compatible noncompact squeezing action.",
            "An argument selecting the bosonic even sector; fermionic chirality alone is not that argument.",
            "Identification of an oscillator Mellin gamma factor with the retained kernel-section transport and its normalization.",
        ],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Write the exact diagnostic JSON snapshot")
    args = parser.parse_args()
    result = run()
    if args.write:
        target = ROOT / "checks/carried-spinor-oscillator-diagnostics.json"
        target.write_text(json.dumps(result, indent=2) + "\n")
    print(result["status"] + ": CAR, canonical spin lift, frame symplectic forms, "
          "five complete SU(2) degree sectors, and twelve exact ladder comparisons.")
