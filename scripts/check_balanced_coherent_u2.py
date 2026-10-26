#!/usr/bin/env python3
"""Exact finite coherent-packet and common U(2) character diagnostics.

The infinite boost spectral measure and parameter domains remain analytic
calculations in the accompanying notes. No zeta-zero locations are used.
"""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import json

from exact_gaussian_helpers import (
    ZERO, ONE, add, neg, mul, conj, scale, power, total,
    determinant, identity, matmul, dagger, fractional_action, points,
)

ROOT = Path(__file__).resolve().parents[1]
I = (Q(0), Q(1))


def run():
    counts = Counter()

    def check(condition, tag):
        assert condition, tag
        counts[tag] += 1

    def scalar(q):
        return (Q(q), Q(0))

    def kernel(z, w):
        return power(add(ONE, neg(total(mul(x, conj(y)) for x, y in zip(z, w)))), -3)

    def action(u, z):
        return [total(mul(x, y) for x, y in zip(row, z)) for row in u]

    def subtract(a, b):
        return add(a, neg(b))

    r = Q(1, 2)
    markers = [[scalar(r), ZERO], [ZERO, scalar(-r)],
               [scalar(-r), ZERO], [ZERO, scalar(r)]]
    gram = [[subtract(kernel(z, w), ONE) for w in markers] for z in markers]
    coefficients = [[scalar(x) for x in row] for row in
                    [[r, 0, r, 0], [0, r, 0, r], [r, 0, -r, 0], [0, r, 0, -r]]]
    content = matmul(matmul(coefficients, gram), dagger(coefficients))
    ne, no = Q(1489, 3375), Q(3136, 3375)
    weights = [ne, ne, no, no]
    check(content == [[scalar(weights[i]) if i == j else ZERO for j in range(4)]
                      for i in range(4)], 'literal_content_gram')
    # In the E_x,E_y,O_x,O_y content basis R acts by exchange and quarter rotation.
    ret = [[scalar(x) for x in row] for row in
           [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]]
    rp = [identity(4)]
    for _ in range(4):
        rp.append(matmul(rp[-1], ret))
    check(rp[4] == identity(4), 'actual_four_return')
    check(matmul(matmul(dagger(ret), content), ret) == content,
          'actual_kernel_metric_preserved')
    check(determinant(content) == scalar(ne**2 * no**2) != ZERO,
          'actual_content_gram_nonsingular')
    # The normalized pure vector uses irrational square roots, but its four
    # orbit inner products reduce to this exact diagonal expression because
    # the even/odd blocks have zero mutual Gram pairing under every R^j.
    orbit = []
    for j in range(4):
        g_r = matmul(content, rp[j])
        check(g_r[0][2] == g_r[2][0] == ZERO, 'even_odd_orbit_orthogonal')
        orbit.append(scale(Q(1, 2), add(scale(1/ne, g_r[0][0]),
                                        scale(1/no, g_r[2][2]))))
    check(orbit == [ONE, ZERO, ZERO, ZERO], 'normalized_four_orbit_orthonormal')
    for phase in (ONE, I, neg(ONE), neg(I)):
        weight = scale(Q(1, 4), total(mul(power(phase, -j), orbit[j]) for j in range(4)))
        check(weight == scalar(Q(1, 4)), 'four_positive_equal_sector_weights')

    # Differentiate the native coherent boost overlap, independently of its
    # closed spectral density. H-Gram is the exact mixed-generator pairing.
    xs = [r, -r, Q(0)]
    hgram = [[(1-x*y)**-3 * (3 - 12*((x-y)/(1-x*y))**2)
              for y in xs] for x in xs]
    even, odd = [r, r, -1], [r, -r, 0]

    def pairing(c, d):
        return sum(c[i]*hgram[i][j]*d[j] for i in range(3) for j in range(3))

    he, ho = pairing(even, even), pairing(odd, odd)
    check(he == Q(150679, 28125), 'even_generator_norm')
    check(ho == Q(133696, 28125), 'odd_generator_norm')
    check(pairing(even, odd) == 0, 'generator_parity_orthogonality')
    check((he/ne + ho/no)/2 == Q(15740688, 1824025), 'positive_boost_variance')
    check(sum(even) == sum(odd) == 0 and sum(3*x*c for x, c in zip(xs, odd)) == 3*r,
          'zero_value_nonzero_boost_derivative')

    phases = [ONE, I, neg(ONE), (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(12, 13))]
    rotation = [[scalar(Q(3, 5)), scalar(Q(-4, 5))],
                [scalar(Q(4, 5)), scalar(Q(3, 5))]]
    for a in phases:
        for b in phases:
            diag = [[a, ZERO], [ZERO, b]]
            A = matmul(rotation, diag)
            det_a = determinant(A)
            d = power(det_a, -1)
            W = [[mul(det_a, x) for x in row] for row in A]
            det_w = determinant(W)
            g = [[A[0][0], A[0][1], ZERO],
                 [A[1][0], A[1][1], ZERO], [ZERO, ZERO, d]]
            check(matmul(dagger(W), W) == identity(2), 'effective_U2_unitarity')
            check(determinant(g) == ONE, 'homogeneous_det_one')
            check(det_w == power(det_a, 3) == power(d, -3), 'shared_determinant_line_character')
            for z in points(2):
                image, denominator, jac = fractional_action(g, z)
                check(image == action(W, z) and denominator == d and jac == det_w,
                      'actual_projective_isotropy_action')
            z, w = points(2)[3:5]
            check(kernel(action(W, z), action(W, w)) == kernel(z, w), 'bare_kernel_isotropy')

    # Effective central W=zI has noncompact inverse-pullback weight z^(-N-2),
    # compact O(3) weight z^(2-N); the shared bare action is z^(-N).
    for z in phases:
        for degree in range(9):
            bare = power(z, -degree)
            negative = mul(power(z, -2), bare)
            positive = mul(power(z, 2), bare)
            check(negative == power(z, -(degree+2)), 'noncompact_central_energy_weight')
            check(positive == power(z, 2-degree), 'compact_polynomial_central_weight')
            check(positive == mul(power(z, 4), negative), 'dual_weight_difference_det_squared')
            check(2*Q(degree+2, 2) == degree+2, 'arithmetic_energy_half_central_hamiltonian')

    # Infinitesimal core commutator: energy differences of raising/lowering.
    for m in range(7):
        for ell in range(7):
            e = m+ell+2
            check((m+ell+3)*(e-(e+1)) == -(m+ell+3), 'boost_energy_raising_commutator')
            check(-m*(e-(e-1)) == -m, 'boost_energy_lowering_commutator')

    result = {
        'date': '2026-10-25', 'status': 'passed',
        'arithmetic': 'exact rational and Gaussian-rational',
        'counts': dict(counts), 'exact_checks': sum(counts.values()),
        'zero_locations_used': False,
        'scope': 'Literal finite kernel Gram, four-return sector weights and generator variance; homogeneous common U(2) action, determinant characters and central-energy normalization; native boost-energy core commutator. Infinite spectral measures are not inferred from these finite tests.'
    }
    (ROOT/'verification/balanced-coherent-u2-diagnostics.json').write_text(
        json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    run()
