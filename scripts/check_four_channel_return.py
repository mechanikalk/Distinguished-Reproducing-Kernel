#!/usr/bin/env python3
"""Exact diagnostics of the four event/frequency channel return.

All entries are in Q(i). General phases are tested independently of the
reciprocal and unitary cases. The logarithm is an explicitly chosen event
logarithm, not the noncompact dilation generator. Formal frequency slots
are not interpreted as normalizable point-spectrum vectors.
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import json

from exact_gaussian_helpers import (
    ZERO, ONE, add, neg, mul, div, scale, conj, power, total,
    determinant, identity, matmul, dagger,
)

ROOT = Path(__file__).resolve().parents[1]
I = (F(0), F(1))
ROOTS = [ONE, neg(ONE), I, neg(I)]
EVENT_WEIGHTS = [F(0), F(1), F(-1, 2), F(1, 2)]
UNIT_PHASES = ROOTS + [
    (F(3, 5), F(4, 5)), (F(5, 13), F(-12, 13)),
    (F(-7, 25), F(24, 25)), (F(-20, 29), F(-21, 29)),
]
GENERAL = [ZERO, ONE, I, neg(ONE), (F(2), F(0)),
           (F(1, 2), F(1, 3)), (F(-3, 4), F(5, 7))]


def plus(a, b):
    return [[add(x, y) for x, y in zip(row, other)]
            for row, other in zip(a, b)]


def times(z, a):
    return [[mul(z, x) for x in row] for row in a]


def matvec(a, v):
    return [total(mul(x, y) for x, y in zip(row, v)) for row in a]


def diagonal(v):
    return [[v[j] if j == k else ZERO for k in range(len(v))]
            for j in range(len(v))]


def matrix(c, d):
    return [[ZERO, ONE, ZERO, ZERO], [ZERO, ZERO, c, ZERO],
            [ZERO, ZERO, ZERO, ONE], [d, ZERO, ZERO, ZERO]]


def powers(a, n=4):
    out = [identity(len(a))]
    for _ in range(n):
        out.append(matmul(out[-1], a))
    return out


def outer(v, w):
    return [[mul(x, conj(y)) for y in w] for x in v]


def trace(a):
    return total(a[j][j] for j in range(len(a)))


def run():
    counts = Counter()

    def check(condition, tag):
        if not condition:
            raise AssertionError(tag)
        counts[tag] += 1

    eye, zero = identity(4), [[ZERO] * 4 for _ in range(4)]
    shift = matrix(ONE, ONE)
    for c in GENERAL:
        for d in GENERAL:
            m = matrix(c, d)
            mp = powers(m)
            check(mp[4] == times(mul(c, d), eye), 'general_fourth_power')
            for lam in GENERAL:
                pencil = plus(times(lam, eye), times(neg(ONE), m))
                delta = add(power(lam, 4), neg(mul(c, d)))
                check(determinant(pencil) == delta, 'general_characteristic')
                numerator = zero
                for j in range(4):
                    numerator = plus(numerator, times(power(lam, 3-j), mp[j]))
                check(matmul(pencil, numerator) == times(delta, eye),
                      'general_left_pencil_identity')
                check(matmul(numerator, pencil) == times(delta, eye),
                      'general_right_pencil_identity')

    # Also test an actual formal eigenvector without assuming c*d=1.
    for c in GENERAL[1:]:
        for lam in GENERAL:
            d = div(power(lam, 4), c)
            v = [c, mul(c, lam), power(lam, 2), power(lam, 3)]
            check(v != [ZERO]*4, 'general_nonzero_eigenvector')
            check(matvec(matrix(c, d), v) == [mul(lam, x) for x in v],
                  'general_eigenvector_matching')

    for c in UNIT_PHASES:
        d = conj(c)
        check(mul(c, d) == ONE, 'unit_phase_reversal')
        m = matrix(c, d)
        mp = powers(m)
        gauge = diagonal([ONE, ONE, d, d])
        gauge_inverse = diagonal([ONE, ONE, c, c])
        check(matmul(gauge, gauge_inverse) == eye, 'gauge_inverse')
        check(matmul(matmul(gauge, shift), gauge_inverse) == m,
              'gauge_conjugacy')
        check(matmul(dagger(m), m) == eye, 'return_left_unitarity')
        check(matmul(m, dagger(m)) == eye, 'return_right_unitarity')
        check(dagger(m) == mp[3], 'return_adjoint')
        check(mp[4] == eye, 'unitary_four_event_return')

        eigenvectors, projectors = [], []
        for lam in ROOTS:
            v = [scale(F(1, 2), x) for x in
                 [ONE, lam, mul(power(lam, 2), d), mul(power(lam, 3), d)]]
            check(matvec(m, v) == [mul(lam, x) for x in v],
                  'normalized_eigenvector_matching')
            check(total(mul(conj(x), x) for x in v) == ONE,
                  'eigenvector_normalization')
            eigenvectors.append(v)
            p = zero
            for j in range(4):
                p = plus(p, times(scale(F(1, 4), power(lam, -j)), mp[j]))
            check(p == outer(v, v), 'projector_outer_product')
            check(dagger(p) == p, 'projector_self_adjointness')
            check(matmul(p, p) == p, 'projector_idempotence')
            check(matmul(m, p) == times(lam, p), 'projector_matching')
            projectors.append(p)
        sum_p, spectral_return, spectral_h = zero, zero, zero
        for j, (lam, weight, p) in enumerate(zip(ROOTS, EVENT_WEIGHTS, projectors)):
            # Since -2*weight is an integer, exp(-i*pi*weight)
            # is exactly this power of i, with no numerical exponential.
            exponent = -2 * weight
            check(exponent.denominator == 1 and power(I, int(exponent)) == lam,
                  'event_logarithm_exponential_phase')
            check(power(I, int(4 * exponent)) == ONE,
                  'event_logarithm_four_event_phase')
            sum_p = plus(sum_p, p)
            spectral_return = plus(spectral_return, times(lam, p))
            spectral_h = plus(spectral_h, times((weight, F(0)), p))
            for k in range(4):
                check(total(mul(conj(x), y) for x, y in
                            zip(eigenvectors[j], eigenvectors[k])) ==
                      (ONE if j == k else ZERO), 'eigenbasis_orthonormality')
                check(matmul(p, projectors[k]) == (p if j == k else zero),
                      'projector_orthogonality')
        check(sum_p == eye, 'projector_exhaustion')
        check(spectral_return == m, 'spectral_return_reconstruction')

        # H/pi = [I+M^2-M-M^3+i(M-M^3)]/4. Its explicit branch
        # weights are (0,1,-1/2,1/2) at event phases (1,-1,i,-i).
        h = times((F(1, 4), F(0)), plus(
            plus(plus(eye, mp[2]), times(neg(ONE), plus(m, mp[3]))),
            times(I, plus(m, times(neg(ONE), mp[3])))))
        check(h == spectral_h, 'event_logarithm_polynomial')
        check(dagger(h) == h, 'event_logarithm_self_adjointness')
        check(matmul(h, m) == matmul(m, h), 'event_logarithm_commutes_return')
        check(trace(h) == ONE, 'event_logarithm_trace')
        for v, weight in zip(eigenvectors, EVENT_WEIGHTS):
            check(matvec(h, v) == [scale(weight, x) for x in v],
                  'event_logarithm_eigenvalues')

        for gamma in (F(0), F(1, 3), F(1), F(7, 2), F(-5, 4)):
            g = (gamma, F(0))
            a = diagonal([g, g, neg(g), neg(g)])
            check(dagger(a) == a, 'frequency_operator_self_adjointness')
            check(matmul(mp[2], a) == times(neg(ONE), matmul(a, mp[2])),
                  'half_return_reverses_frequency')
            a2 = matmul(a, a)
            check(a2 == times((gamma*gamma, F(0)), eye), 'frequency_square')
            check(matmul(m, a2) == matmul(a2, m), 'return_preserves_frequency_square')

        # Exact algebraic translation phases; no particular boost time is
        # supplied or inferred by this diagnostic.
        for p in UNIT_PHASES:
            boost = diagonal([p, p, conj(p), conj(p)])
            inverse_boost = dagger(boost)
            check(matmul(dagger(boost), boost) == eye, 'band_boost_unitarity')
            check(matmul(mp[2], boost) == matmul(inverse_boost, mp[2]),
                  'half_return_reverses_boost')
            check(powers(matmul(m, boost))[4] == eye,
                  'uniform_band_boost_four_cycle')

    report = {
        'date': '2026-10-25',
        'status': 'passed',
        'arithmetic': 'Exact fractions.Fraction pairs in Q(i); no floating point',
        'counts': dict(counts),
        'exact_checks': sum(counts.values()),
        'event_logarithm': {
            'operator': 'H/pi=(I+M^2-M-M^3+i(M-M^3))/4',
            'event_phases': ['1', '-1', 'i', '-i'],
            'weights_H_over_pi': ['0', '1', '-1/2', '1/2'],
            'meaning': 'Explicit chosen self-adjoint event logarithm, not the dilation generator',
        },
        'scope': 'Finite four-channel transport with reciprocal phases, exact matrix matching, unitary spectral projections, an event logarithm, and reversal of formal boost frequencies. Sample diagnostics complement symbolic proofs; no full spectral transform or arithmetic-zero identification is asserted.',
    }
    destination = ROOT / 'verification/four-channel-return-diagnostics.json'
    destination.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    run()
