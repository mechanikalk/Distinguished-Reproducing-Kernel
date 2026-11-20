#!/usr/bin/env python3
"""Exact checks of matching from actual kernel-section four-event transport.

All arithmetic is in Q(i). These are exact finite section-transport checks;
infinite-dimensional results are not inferred from sample tests.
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
PHASES = [ONE, I, neg(ONE), neg(I)]


def plus(a, b):
    return [[add(x, y) for x, y in zip(row, other)] for row, other in zip(a, b)]


def times(z, a):
    return [[mul(z, x) for x in row] for row in a]


def matvec(a, v):
    return [total(mul(x, y) for x, y in zip(row, v)) for row in a]


def kernel(compact, z, w):
    overlap = total(mul(x, conj(y)) for x, y in zip(z, w))
    if compact:
        return power(add(ONE, overlap), 3)
    return div(ONE, power(add(ONE, neg(overlap)), 3))


def quarter(z):
    # Forward label action Q(z0,z1)=(z1,-z0); sections obey R k_w=k_(Qw).
    return [z[1], neg(z[0])]


def run():
    counts = Counter()

    def check(condition, tag):
        if not condition:
            raise AssertionError(tag)
        counts[tag] += 1

    eye = identity(4)
    shift = [[ONE if j == (k + 1) % 4 else ZERO for k in range(4)] for j in range(4)]
    powers = [eye]
    for _ in range(4):
        powers.append(matmul(powers[-1], shift))
    check(powers[4] == eye, 'actual_orbit_four_return')

    projectors = []
    for lam in PHASES:
        p = [[ZERO] * 4 for _ in range(4)]
        for j in range(4):
            p = plus(p, times(scale(F(1, 4), power(lam, -j)), powers[j]))
        check(matmul(shift, p) == times(lam, p), 'projector_matching')
        check(matmul(p, p) == p, 'projector_idempotence')
        projectors.append(p)
    total_p = [[ZERO] * 4 for _ in range(4)]
    for j, p in enumerate(projectors):
        total_p = plus(total_p, p)
        for k, q in enumerate(projectors):
            if j != k:
                check(matmul(p, q) == [[ZERO] * 4 for _ in range(4)], 'projector_orthogonality')
    check(total_p == eye, 'projector_exhaustion')

    for compact in (False, True):
        for radius in (F(1, 8), F(1, 3), F(1, 2), F(2, 3), F(7, 8)):
            labels = [[(radius, F(0)), ZERO]]
            for _ in range(3):
                labels.append(quarter(labels[-1]))
            check(quarter(labels[-1]) == labels[0], 'literal_marker_four_return')
            gram = [[kernel(compact, z, w) for w in labels] for z in labels]
            check(determinant(gram)[0] > 0 and determinant(gram)[1] == 0,
                  'literal_kernel_orbit_independence')
            check(matmul(matmul(dagger(shift), gram), shift) == gram,
                  'literal_kernel_unitarity')
            for lam, p in zip(PHASES, projectors):
                coeff = [scale(F(1, 4), power(lam, -j)) for j in range(4)]
                check(matvec(shift, coeff) == [mul(lam, c) for c in coeff],
                      'coherent_section_eigenmatching')
                witness = total(mul(c, kernel(compact, labels[0], w))
                                for c, w in zip(coeff, labels))
                check(witness != ZERO, 'nonzero_actual_section_evaluation')
                check(matmul(dagger(p), gram) == matmul(gram, p),
                      'projector_kernel_metric_adjointness')
                # Evaluate the transported function, independently of coefficients.
                for z in (labels[0], labels[1], [ZERO, ZERO],
                          [(F(1, 7), F(1, 9)), (F(-1, 8), F(1, 10))]):
                    f = total(mul(c, kernel(compact, z, w)) for c, w in zip(coeff, labels))
                    rf = total(mul(c, kernel(compact, z, quarter(w))) for c, w in zip(coeff, labels))
                    check(rf == mul(lam, f), 'pointwise_kernel_matching')

    for z in (ZERO, (F(2), F(0)), (F(1, 2), F(0)), (F(0), F(1, 2)),
              (F(1), F(1)), (F(2), F(-1))):
        delta = add(power(z, 4), neg(ONE))
        check(delta != ZERO, 'resolvent_parameter_off_roots')
        pencil = plus(times(z, eye), times(neg(ONE), shift))
        numerator = [[ZERO] * 4 for _ in range(4)]
        for j in range(4):
            numerator = plus(numerator, times(power(z, 3 - j), powers[j]))
        check(matmul(pencil, numerator) == times(delta, eye), 'left_polynomial_factorization')
        check(matmul(numerator, pencil) == times(delta, eye), 'right_polynomial_factorization')
        inverse = times(div(ONE, delta), numerator)
        check(matmul(pencil, inverse) == eye, 'left_resolvent')
        check(matmul(inverse, pencil) == eye, 'right_resolvent')
        check(determinant(pencil) == delta, 'coherent_orbit_characteristic')

    report = {
        'date': '2026-10-25', 'status': 'passed',
        'arithmetic': 'fractions.Fraction pairs for Q(i); no floating point',
        'counts': dict(counts), 'exact_checks': sum(counts.values()),
        'scope': 'Literal compact/noncompact kernel-section eigenwitnesses, native projectors in the kernel Gram metric, and polynomial inverse. Finite exact checks complement the Lean proofs; no arithmetic-zero identification.'
    }
    (ROOT/'verification/native-spectral-matching-diagnostics.json').write_text(
        json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    run()
