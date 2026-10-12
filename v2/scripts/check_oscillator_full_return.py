#!/usr/bin/env python3
"""Exact diagnostics of the full fixed-charge oscillator return.

Creation is multiplication and annihilation is differentiation on polynomial
Fock monomials. Intermediate raised states are retained; no finite matrix is
claimed to satisfy the CCR. Compact returns are checked on complete spatial
degree sectors. All arithmetic is rational or Gaussian rational.

The reported general identities have elementary algebraic derivations stated
in the JSON. The assertions are finite exact diagnostics, not Lean proofs,
analytic completeness proofs, or a derivation of a DRK successor/quantization.
"""

import argparse
from fractions import Fraction as F
import json
from math import comb, factorial, prod
from pathlib import Path

from check_ball_family import ONE, ZERO, add, conj, determinant, mul, neg, scale
from check_carried_anchor_transport import (
    apply_matrix, inner, matrix_add, matrix_scale, outer, pair_generator, scalar,
)
from check_carried_spinor_oscillator import symmetric_derivative, symmetric_power
from check_matrix_examples import dagger, encode, identity, kernel_shape, matmul


ROOT = Path(__file__).resolve().parents[1]


def occupations(n, degree):
    if n == 1:
        yield (degree,)
        return
    for first in range(degree + 1):
        for tail in occupations(n - 1, degree - first):
            yield (first, *tail)


def polynomial_add(*terms):
    result = {}
    for polynomial in terms:
        for index, coefficient in polynomial.items():
            value = add(result.get(index, ZERO), coefficient)
            if value == ZERO:
                result.pop(index, None)
            else:
                result[index] = value
    return result


def polynomial_scale(value, polynomial):
    return {index: mul(value, coefficient) for index, coefficient in polynomial.items()
            if mul(value, coefficient) != ZERO}


def polynomial_multiply(left, right):
    result = {}
    for a, ca in left.items():
        for b, cb in right.items():
            index = tuple(x + y for x, y in zip(a, b))
            result = polynomial_add(result, {index: mul(ca, cb)})
    return result


def creation(polynomial, mode):
    result = {}
    for index, coefficient in polynomial.items():
        target = list(index)
        target[mode] += 1
        result[tuple(target)] = coefficient
    return result


def annihilation(polynomial, mode):
    result = {}
    for index, coefficient in polynomial.items():
        if index[mode]:
            target = list(index)
            target[mode] -= 1
            result[tuple(target)] = scale(index[mode], coefficient)
    return result


def e(polynomial, i, j):
    return creation(annihilation(polynomial, j), i)


def x(polynomial, i, n):
    return creation(creation(polynomial, n), i)


def y(polynomial, i, n):
    return annihilation(annihilation(polynomial, i), n)


def boost(polynomial, i, n):
    return polynomial_add(x(polynomial, i, n), polynomial_scale(neg(ONE), y(polynomial, i, n)))


def directional_boost(polynomial, vector):
    n = len(vector)
    return polynomial_add(*[
        polynomial_add(polynomial_scale(vector[i], x(polynomial, i, n)),
                       polynomial_scale(neg(conj(vector[i])), y(polynomial, i, n)))
        for i in range(n)])


def charge(polynomial, n):
    return polynomial_add(e(polynomial, n, n), *[
        polynomial_scale(neg(ONE), e(polynomial, i, i)) for i in range(n)])


def bracket(a, b, polynomial):
    return polynomial_add(a(b(polynomial)), polynomial_scale(neg(ONE), b(a(polynomial))))


def derivative(matrix, polynomial):
    n = len(matrix)
    return polynomial_add(*[polynomial_scale(matrix[i][j], e(polynomial, i, j))
                            for i in range(n) for j in range(n) if matrix[i][j] != ZERO])


def gamma(matrix, polynomial):
    """Gamma(R) a_j^dagger Gamma(R)^-1 = sum_i R_ij a_i^dagger.

    The final polynomial variable is the auxiliary b creation variable;
    Gamma(R) leaves it fixed. Thus the coherent-state label becomes R z.
    """
    n = len(matrix)
    zero = (0,) * (n + 1)
    linear = []
    for j in range(n):
        column = {}
        for i in range(n):
            if matrix[i][j] != ZERO:
                index = list(zero)
                index[i] = 1
                column[tuple(index)] = matrix[i][j]
        linear.append(column)
    result = {}
    for index, coefficient in polynomial.items():
        auxiliary = (*([0] * n), index[n])
        term = {auxiliary: coefficient}
        for j in range(n):
            for _ in range(index[j]):
                term = polynomial_multiply(term, linear[j])
        result = polynomial_add(result, term)
    return result


def polynomial_inner(left, right):
    """Unnormalized bosonic monomial norm squared is the product of factorials."""
    result = ZERO
    for index, coefficient in left.items():
        result = add(result, scale(prod(factorial(a) for a in index),
                                   mul(conj(coefficient), right.get(index, ZERO))))
    return result


def encode_polynomial(polynomial):
    return [{"occupation": list(index), "coefficient": encode(value)}
            for index, value in sorted(polynomial.items())]


def encode_matrix(matrix):
    return [[encode(entry) for entry in row] for row in matrix]


def unitary_frame(n):
    """A reproducible Q(i)-unitary mixing the carried pair and every spectator."""
    result = identity(n)
    for j in range(1, n):
        rotation = identity(n)
        rotation[0][0] = rotation[j][j] = scalar(F(3, 5))
        rotation[0][j], rotation[j][0] = scalar(F(4, 5)), scalar(F(-4, 5))
        result = matmul(rotation, result)
    phases = identity(n)
    for j in range(n):
        phases[j][j] = (scalar(F(3, 5), F(4, 5)) if j % 2 == 0 else scalar(0, 1))
    return matmul(phases, result)


def run():
    dimensions = []
    total_lie_samples = 0
    total_sector_basis = 0
    rational_angle = (F(3, 5), F(4, 5))
    quarter_angle = (F(0), F(1))
    for n in range(2, 6):
        kernel_samples = 0
        lie_samples = 0
        for degree in range(5):
            for m in occupations(n, degree):
                coefficient = F(factorial(degree + n), factorial(n) * prod(factorial(a) for a in m))
                # Independently extract the coefficient of (sum t_i)^degree
                # in (1-sum t_i)^(-(n+1)).
                binomial_coefficient = F(comb(n + degree, degree) * factorial(degree),
                                         prod(factorial(a) for a in m))
                assert coefficient == binomial_coefficient
                # exp(sum z_i a_i^dagger b^dagger)|0,n> gives monomial
                # amplitude 1/prod(m_i!); the bosonic norm supplies factorials.
                exponential_norm = F(prod(factorial(a) for a in m) * factorial(degree + n),
                                     factorial(n) * prod(factorial(a) for a in m) ** 2)
                assert coefficient == exponential_norm
                kernel_samples += 1

        # Complete spatial monomial inputs of degree <= 3, with all intermediate
        # creations/differentiations performed in the unrestricted polynomial ring.
        for degree in range(4):
            for m in occupations(n, degree):
                state = {(*m, degree + n): ONE}
                assert charge(state, n) == polynomial_scale(scalar(n), state)
                for i in range(n):
                    raised = x(state, i, n)
                    lowered = y(state, i, n)
                    for image in (raised, lowered):
                        assert charge(image, n) == polynomial_scale(scalar(n), image)
                    assert polynomial_inner(raised, raised) == scale(
                        (m[i] + 1) * (degree + n + 1), polynomial_inner(state, state))
                    assert polynomial_inner(lowered, lowered) == scale(
                        m[i] * (degree + n), polynomial_inner(state, state))
                    for j in range(n):
                        xi, yj = lambda p: x(p, i, n), lambda p: y(p, j, n)
                        expected = polynomial_scale(neg(ONE), e(state, i, j))
                        if i == j:
                            expected = polynomial_add(expected, polynomial_scale(
                                neg(ONE), polynomial_add(e(state, n, n), state)))
                        assert bracket(xi, yj, state) == expected
                        assert bracket(lambda p: boost(p, i, n),
                                       lambda p: boost(p, j, n), state) == polynomial_add(
                            e(state, i, j), polynomial_scale(neg(ONE), e(state, j, i)))
                        assert bracket(xi, lambda p: x(p, j, n), state) == {}
                        assert bracket(lambda p: y(p, i, n), yj, state) == {}
                        lie_samples += 4
                        eij = lambda p: e(p, i, j)
                        for k in range(n):
                            assert bracket(eij, lambda p: x(p, k, n), state) == (
                                x(state, i, n) if j == k else {})
                            assert bracket(eij, lambda p: y(p, k, n), state) == (
                                polynomial_scale(neg(ONE), y(state, j, n)) if i == k else {})
                            lie_samples += 2
                            if degree <= 2:
                                for ell in range(n):
                                    expected = polynomial_add(
                                        e(state, i, ell) if j == k else {},
                                        polynomial_scale(neg(ONE), e(state, k, j)) if i == ell else {})
                                    assert bracket(eij, lambda p: e(p, k, ell), state) == expected
                                    lie_samples += 1

        # Nonorthogonal complex directions expose the scalar trace term that
        # vanishes for the real orthogonal coordinate pair.
        phase_u = [ONE, *([ZERO] * (n - 1))]
        phase_v = [scalar(0, 1), ONE, *([ZERO] * (n - 2))]
        phase_a = pair_generator(phase_u, phase_v)
        trace_a = scalar(0, -2)
        assert sum((phase_a[i][i][0] for i in range(n)), F(0)) == trace_a[0]
        assert sum((phase_a[i][i][1] for i in range(n)), F(0)) == trace_a[1]
        phase_q = matrix_add(phase_a, matrix_scale(trace_a, identity(n)))
        conjugate_q = [[conj(value) for value in row] for row in phase_q]
        phase_samples = 0
        for degree in range(4):
            for m in occupations(n, degree):
                state = {(*m, degree + n): ONE}
                actual_bracket = bracket(lambda p: directional_boost(p, phase_u),
                                         lambda p: directional_boost(p, phase_v), state)
                trace_formula = polynomial_add(derivative(phase_a, state), polynomial_scale(
                    trace_a, polynomial_add(e(state, n, n), state)))
                charge_formula = polynomial_add(derivative(phase_q, state),
                                                polynomial_scale(scale(n + 1, trace_a), state))
                assert actual_bracket == trace_formula == charge_formula
                conjugate_bracket = bracket(
                    lambda p: directional_boost(p, [conj(v) for v in phase_u]),
                    lambda p: directional_boost(p, [conj(v) for v in phase_v]), state)
                section_formula = polynomial_add(derivative(conjugate_q, state),
                                                  polynomial_scale(scale(-(n + 1), trace_a), state))
                # Direct differentiation of exp(-p t tr A) f(exp(-t Q) z).
                inverse_pullback_derivative = polynomial_add(
                    polynomial_scale(scale(-(n + 1), trace_a), state),
                    *[polynomial_scale(neg(phase_q[i][j]), e(state, j, i))
                      for i in range(n) for j in range(n)])
                assert conjugate_bracket == section_formula == inverse_pullback_derivative
                phase_samples += 1

        frame_rows = []
        for name, frame in (("coordinate frame", identity(n)),
                            ("Gaussian rational mixed frame", unitary_frame(n))):
            assert matmul(dagger(frame), frame) == identity(n)
            u, companion = [row[0] for row in frame], [row[1] for row in frame]
            q = pair_generator(u, companion)
            projector = matrix_add(outer(u, u), outer(companion, companion))
            complement = matrix_add(identity(n), matrix_scale(neg(ONE), projector))
            assert matmul(q, q) == matrix_scale(neg(ONE), projector)
            assert dagger(q) == matrix_scale(neg(ONE), q)
            assert matmul(q, complement) == [[ZERO] * n for _ in range(n)]
            angle_rows = []
            for cosine, sine in (rational_angle, quarter_angle):
                actual = matrix_add(matrix_add(matrix_scale(scalar(cosine), projector),
                                               matrix_scale(scalar(sine), q)), complement)
                two_term = matrix_add(matrix_scale(scalar(cosine), identity(n)),
                                      matrix_scale(scalar(sine), q))
                assert matmul(dagger(actual), actual) == identity(n)
                assert determinant(actual) == ONE
                assert (actual == two_term) == (n == 2)
                transported_u, transported_companion = apply_matrix(actual, u), apply_matrix(actual, companion)
                assert pair_generator(transported_u, transported_companion) == q
                assert matmul(matmul(actual, q), dagger(actual)) == q
                assert determinant(matmul(actual, frame)) == determinant(frame)
                label = [scalar(F(j + 1, 8 * n), F((-1) ** j, 10 * n)) for j in range(n)]
                other = list(reversed(label))
                image = apply_matrix(actual, label)
                assert kernel_shape(image, apply_matrix(actual, other)) == kernel_shape(label, other)
                # First homogeneous coherent coefficients, with the fixed y^n
                # factored out, are exactly z_i; equality reconstructs the label.
                first_jet = {tuple(1 if j == i else 0 for j in range(n)) + (n + 1,): label[i]
                             for i in range(n)}
                moved_jet = gamma(actual, first_jet)
                reconstructed = [moved_jet.get(tuple(1 if j == i else 0 for j in range(n))
                                               + (n + 1,), ZERO) for i in range(n)]
                assert reconstructed == image
                assert gamma(dagger(actual), moved_jet) == first_jet
                # V k_w = |conjugate(w);n>, so inverse pullback on sections
                # corresponds to Gamma(conjugate(R)), not Gamma(R).
                kernel_jet = {index: conj(value) for index, value in first_jet.items()}
                conjugate_actual = [[conj(value) for value in row] for row in actual]
                moved_kernel_jet = gamma(conjugate_actual, kernel_jet)
                assert moved_kernel_jet == {index: conj(value) for index, value in moved_jet.items()}
                angle_rows.append({"cosine": str(cosine), "sine": str(sine),
                                   "actual_return_unitary": True,
                                   "two_term_return_is_actual": n == 2,
                                   "pair_generator_recurs_to_itself": True,
                                   "full_frame_determinant_phase_preserved": True,
                                   "kernel_covariance_and_first_jet_reconstruction": True,
                                   "inverse_pullback_uses_conjugate_R_on_kernel_kets": True})
            frame_rows.append({"frame": name, "determinant_phase": encode(determinant(frame)),
                               "Q": encode_matrix(q), "angles": angle_rows})

        q = [[ZERO] * n for _ in range(n)]
        q[0][1], q[1][0] = ONE, neg(ONE)
        pair_projection = [[ZERO] * n for _ in range(n)]
        pair_projection[0][0] = pair_projection[1][1] = ONE
        actual_quarter = identity(n)
        actual_quarter[0][0] = actual_quarter[1][1] = ZERO
        actual_quarter[0][1], actual_quarter[1][0] = ONE, neg(ONE)
        actual_rational = identity(n)
        actual_rational[0][0] = actual_rational[1][1] = scalar(F(3, 5))
        actual_rational[0][1], actual_rational[1][0] = scalar(F(4, 5)), scalar(F(-4, 5))
        sector_rows = []
        for degree in range(5):
            basis = [{(*m, degree + n): ONE} for m in occupations(n, degree)]
            images = [gamma(actual_rational, state) for state in basis]
            prescribed_quarter_images = [gamma(q, state) for state in basis]
            projected_states = [gamma(pair_projection, state) for state in basis]
            for index, state in enumerate(basis):
                m = next(iter(state))
                assert gamma(dagger(q), prescribed_quarter_images[index]) == projected_states[index]
                assert polynomial_inner(prescribed_quarter_images[index], prescribed_quarter_images[index]) == (
                    polynomial_inner(projected_states[index], projected_states[index]))
                assert gamma(actual_quarter, gamma(actual_quarter, state)) == polynomial_scale(
                    scalar((-1) ** (m[0] + m[1])), state)
                assert gamma(dagger(actual_rational), images[index]) == state
                assert gamma(matmul(actual_quarter, actual_rational), state) == gamma(
                    actual_quarter, images[index])
                assert derivative(q, images[index]) == gamma(actual_rational, derivative(q, state))
                for j in range(index + 1):
                    assert polynomial_inner(images[index], images[j]) == polynomial_inner(state, basis[j])
                    assert polynomial_inner(prescribed_quarter_images[index], prescribed_quarter_images[j]) == (
                        polynomial_inner(state, projected_states[j]))
            sector_rows.append({"spatial_degree": degree, "complete_sector_dimension": len(basis),
                                "unitarity_in_bosonic_factorial_norm": True,
                                "literal_Q_return_Gram_identity": "<Gamma(Q) f,Gamma(Q) g>=<f,Gamma(Pi) g>",
                                "literal_Q_return_isometry_on_this_sector": n == 2 or degree == 0,
                                "quarter_return_square": "(-1)^(m1+m2) on each occupation monomial",
                                "group_composition_and_generator_covariance": True})
            total_sector_basis += len(basis)

        vacuum = {(*([0] * n), n): ONE}
        assert derivative(q, vacuum) == {}
        assert gamma(actual_rational, vacuum) == vacuum
        assert polynomial_add(polynomial_scale(scalar(F(3, 5)), vacuum),
                              polynomial_scale(scalar(F(4, 5)), derivative(q, vacuum))) != vacuum
        degree_two = {(2, *([0] * (n - 1)), n + 2): ONE}
        derivative_square = derivative(q, derivative(q, degree_two))
        assert derivative_square != polynomial_scale(neg(ONE), degree_two)
        # Even allowing arbitrary scalars a,b cannot repair Gamma(R)=aI+b dGamma(Q):
        # the vacuum forces a=1, while the e1 component of the degree-one action
        # forces a=3/5 at this rational angle.
        spectator = None
        if n > 2:
            point = [ZERO] * n
            point[2] = scalar(F(1, 2))
            assert apply_matrix(actual_quarter, point) == point
            assert apply_matrix(q, point) == [ZERO] * n
            original = kernel_shape(point, point)
            incorrect = kernel_shape(apply_matrix(q, point), apply_matrix(q, point))
            assert original == scalar(F(4, 3) ** (n + 1))
            assert incorrect == ONE and original != incorrect
            spectator_state = {(0, 0, 1, *([0] * (n - 3)), n + 1): ONE}
            assert gamma(q, spectator_state) == {}
            assert gamma(pair_projection, spectator_state) == {}
            assert polynomial_inner(spectator_state, spectator_state) != ZERO
            assert gamma(actual_quarter, gamma(actual_quarter, spectator_state)) == spectator_state
            assert gamma(actual_quarter, gamma(actual_quarter, spectator_state)) != polynomial_scale(
                neg(ONE), spectator_state)
            spectator = {"point": "z=w=(1/2)e3", "actual_return": "z unchanged",
                         "kernel_before_and_after_actual_return": str(original[0]),
                         "kernel_after_two_term_quarter_map": str(incorrect[0]),
                         "literal_Q_kills_spectator_one_particle_state": True,
                         "spectator_one_particle_input_norm_squared": str(polynomial_inner(spectator_state, spectator_state)[0]),
                         "spectator_one_particle_output_norm_squared": "0",
                         "total_degree_parity_is_not_pair_parity": True}
        dimensions.append({"complex_dimension": n, "bosonic_modes": n + 1,
                           "charge": n, "kernel_exponent": n + 1,
                           "kernel_coefficients_checked": kernel_samples,
                           "lie_commutators_checked": lie_samples,
                           "nonorthogonal_complex_boost_checks": {
                               "u": "e1", "v": "i e1+e2", "trace_A": encode(trace_a),
                               "A": encode_matrix(phase_a),
                               "complete_spatial_monomial_inputs": phase_samples,
                               "trace_term_and_inverse_pullback_conjugation_verified": True},
                           "frames": frame_rows, "complete_degree_sectors": sector_rows,
                           "vacuum_generator": "0", "vacuum_finite_return": "identity",
                           "dGamma_Q_squared_on_x1_squared": encode_polynomial(derivative_square),
                           "spectator_counterexample": spectator})
        total_lie_samples += lie_samples

    # Independent regression against the existing two-mode implementation.
    pair_q = [[ZERO, ONE], [neg(ONE), ZERO]]
    for degree in range(5):
        assert matmul(symmetric_power(pair_q, degree), symmetric_power(pair_q, degree)) == matrix_scale(
            scalar((-1) ** degree), identity(degree + 1))
        for first in range(degree + 1):
            state = {(first, degree - first, degree + 2): ONE}
            lifted, differentiated = gamma(pair_q, state), derivative(pair_q, state)
            for row in range(degree + 1):
                index = (row, degree - row, degree + 2)
                assert lifted.get(index, ZERO) == symmetric_power(pair_q, degree)[row][first]
                assert differentiated.get(index, ZERO) == symmetric_derivative(pair_q, degree)[row][first]

    return {
        "status": "all exact full oscillator return diagnostics passed",
        "arithmetic": "Python Fraction rational and Gaussian rational; no numerical tolerances",
        "evidence_category": "finite exact diagnostics, accompanied by general algebraic derivations; not Lean theorems",
        "dimensions_tested": [2, 3, 4, 5],
        "max_spatial_degree": {"kernel_coefficients": 4, "commutator_inputs": 3, "complete_compact_sectors": 4},
        "commutator_sample_count": total_lie_samples,
        "complete_compact_sector_basis_count": total_sector_basis,
        "general_algebraic_identities": {
            "charge_model": "|m1,...,mn,|m|+n>; Nb-sum Na_i=n",
            "coherent_expansion": "exp(sum z_i Xi)|0,...,0,n> = sum_m sqrt((|m|+n)!/(n! product(m_i!))) z^m |m,|m|+n>",
            "kernel": "K(z,w)=(1-sum z_i conjugate(w_i))^(-(n+1))",
            "kernel_derivation": "In each degree d, the negative-binomial coefficient binom(n+d,d) times the multinomial coefficient d!/product(m_i!) equals the coherent coefficient square. The infinite series converges for ||z||,||w||<1; the finite script checks coefficients through degree 4, not convergence/completeness.",
            "operators": "Eij=xi partial_j; Xi=xi y; Yi=partial_y partial_i; Nb=y partial_y",
            "commutator_XY": "[Xi,Yj]=-Eij-delta_ij(Nb+1)",
            "compact_and_mixed_commutators": "[Eij,Ekl]=delta_jk Eil-delta_il Ekj; [Eij,Xk]=delta_jk Xi; [Eij,Yk]=-delta_ik Yj",
            "commutator_XY_derivation": "Apply the product rule twice to partial_y partial_j(xi y f); subtract xi y partial_y partial_j f. The surviving terms are delta_ij f + delta_ij y partial_y f + xi partial_j f, with the minus sign from [Xi,Yj].",
            "commutator_boosts": "For Bi=Xi-Yi, [Bi,Bj]=Eij-Eji; for Hi=Xi+Yi, [Hi,Hj]=-Eij+Eji.",
            "directional_boosts": "B(u)=sum_i(u_i Xi-conjugate(u_i) Yi). For A=u v*-v u*, [B(u),B(v)]=dGamma(A)+tr(A)(Nb+1). On charge n, writing p=n+1 and Q=A+tr(A)I gives dGamma(Q)+p tr(A).",
            "compact_generator": "Q=u mu* - mu u*, Q^2=-Pi, Pi=uu*+mu mu*; dGamma(Q)=sum Qij Eij",
            "actual_return": "R(theta)=exp(theta Q)=cos(theta) Pi+sin(theta) Q+(I-Pi)",
            "literal_prescribed_quarter_return": "If the prescribed label successor is Q itself, its section lift is Gamma(conjugate(Q)), not Gamma(conjugate(exp(pi Q/2))). Since Q*Q=Pi, Gamma(conjugate(Q))* Gamma(conjugate(Q))=Gamma(conjugate(Pi)). Its full scalar-section action is isometric iff Pi=I, hence iff n=2 for this rank-two Q. A spectator one-particle state has positive norm and is annihilated for n>2.",
            "literal_quarter_identity_derivation": "Second quantization respects composition and adjoints in the bosonic factorial inner product. Thus the Gram operator of Gamma(conjugate(Q)) is Gamma(conjugate(Q*Q))=Gamma(conjugate(Pi)). The degree-one subspace detects Pi!=I. The script checks the operator identity and every Gram pairing in complete degree sectors 0 through 4.",
            "return_derivation": "Q vanishes on Pi_perp and squares to -I on the carried pair. The exponential therefore rotates the pair and fixes every spectator.",
            "coherent_covariance": "For forward coherent kets, Gamma(R)|z;n>=|Rz;n>; constant coherent coefficient is 1 and first normalized Fock coefficients are sqrt(n+1) z_i, so equality of coherent states fixes the label exactly.",
            "kernel_section_conjugation": "For holomorphic sections k_w(z)=K(z,w) and the linear coefficient-basis unitary V, V k_w=|conjugate(w);n>. Thus inverse pullback U_R f(z)=f(R^-1 z), for this trace-free carried return, obeys V U_R V^-1=Gamma(conjugate(R)); U_R k_w=k_(Rw).",
            "general_compact_section_generator": "For anti-Hermitian A=u v*-v u*, Q=A+tr(A)I, and p=n+1, differentiate U_t f(z)=exp(-p t tr(A)) f(exp(-t Q) z). Since -Q^T=conjugate(Q), V dU V^-1=dGamma(conjugate(Q))-p tr(A). This is the conjugate directional-boost bracket, rather than the forward-ket formula dGamma(Q)+p tr(A).",
            "recursion": "u'=Ru, mu'=Rmu implies Q'=R Q R*=Q and u' wedge mu'=u wedge mu; det(R F)=det(F). The same statement holds with spectator modes.",
            "lift_not_Euler_formula": "Gamma(R) is not cos(theta) I+sin(theta) dGamma(Q): the vacuum is fixed by Gamma(R) and annihilated by dGamma(Q). At cos(theta)=3/5, no a,b can satisfy Gamma(R)=aI+b dGamma(Q) on all degrees, because degree 0 forces a=1 while the degree-1 e1 coefficient forces a=3/5.",
            "quarter_return_square": "In two spatial modes, Gamma(Q)^2=(-1)^d on degree d. For n>2 the actual quarter return is S=Q+Pi_perp, and Gamma(S)^2=(-1)^(m1+m2) in an adapted occupation basis, not total spatial parity.",
        },
        "scope_limits": [
            "The fixed-charge construction realizes an algebraic scalar Bergman representation. It does not derive physical oscillator degrees of freedom from the carried return.",
            "Kernel covariance of the actual exponential holds with spectator modes; it does not establish the full non-projective DRK reproductive identity or a dimension-selection theorem.",
            "Failure of cos(theta) I+sin(theta) Q in n>2 excludes that specified label map, not the actual full oscillator return, which fixes spectators.",
            "The positive n=2 endpoint for the literal prescribed Q successor is conditional on requiring that specific successor and full scalar-section isometry. The natural exponential gives a different successor when spectators exist and must not silently replace the prescribed one.",
            "The two-dimensional first-jet label relation must not be substituted for an operator quadratic identity on the full section/Fock space.",
            "General analytic convergence, completed Hilbert spaces, unbounded-operator domains, and equality with the repository's full nonlinear successor are not tested.",
        ],
        "rows": dimensions,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Write the checked diagnostic JSON snapshot")
    args = parser.parse_args()
    result = run()
    if args.write:
        target = ROOT / "checks/oscillator-full-return-diagnostics.json"
        target.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{result['status']}: dimensions 2-5, "
          f"{result['commutator_sample_count']} untruncated polynomial commutator samples, "
          f"{result['complete_compact_sector_basis_count']} complete-sector basis states.")
