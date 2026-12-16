"""Exact Gaussian-integer tests for signed pole pairs and polar-line spread."""
from collections import Counter
from fractions import Fraction
from itertools import product

from examples import (O, E, I, add, check, det, diagonal, form, mul, neg, norm,
                      proportional, scale, signed, star, sub, wedge)

ZERO = (O, O, O)
VECTORS = (
    ZERO, (E, O, O), (O, E, O), (O, O, E), (E, E, O), (I, O, E),
    ((1, 1), I, neg(E)), (E, (-1, 2), (2, 1)),
)
# Matrices are written in row-major order. Both columns act on the same pair.
BASES = (
    (E, O, O, E),
    (O, E, E, O),
    (E, I, O, E),
    ((1, 1), E, I, (2, 1)),
)
SINGULAR = ((E, I, I, neg(E)), (O, O, O, O))
VOLUMES = (O, I, (2, -1))


def change(pair, matrix):
    a, b = pair
    p, q, r, t = matrix

    def combine(x, y):
        return tuple(add(u, v) for u, v in zip(scale(x, a), scale(y, b)))

    return (combine(p, r), combine(q, t)), sub(mul(p, t), mul(q, r))


def pole(pair, sign):
    a, b, c = wedge(*pair)
    return star(a), signed(star(b), sign), signed(star(c), sign)


def exterior(left, right, sign):
    a, b = left
    c, d = right
    return sub(mul(form(a, c, sign), form(b, d, sign)),
               mul(form(a, d, sign), form(b, c, sign)))


def gram(pair, sign):
    a, b = pair
    return diagonal(a, sign) * diagonal(b, sign) - norm(form(a, b, sign))


def projected_spread(p, q, sign):
    # Project p away from q after clearing the denominator H(q,q).
    a, b = diagonal(p, sign), diagonal(q, sign)
    if a == 0 or b == 0:
        return None
    residual = tuple(sub(u, v) for u, v in zip(scale((b, 0), p), scale(form(p, q, sign), q)))
    check(form(residual, q, sign) == O, 'incidence', p, q, sign)
    return Fraction(diagonal(residual, sign), a*b*b)


def changes(pair, sign, stats):
    p = pole(pair, sign)
    probe = VECTORS[-1]
    check(diagonal(p, sign) == gram(pair, sign), 'self Lagrange', pair, sign)
    check((p == ZERO) == proportional(*pair), 'degeneracy', pair, sign)
    if p != ZERO and diagonal(p, sign) == 0:
        check(sign == -1, 'compact null pole', pair)
        stats['independent null poles'] += 1
    volume = det(*pair, probe)
    check(form(probe, p, sign) == volume, 'Riesz', pair, sign)
    if form(probe, pole(pair, -sign), sign) != volume:
        stats['wrong sign detected'] += 1
    for lam in VOLUMES:
        scaled = scale(star(lam), p)
        check(form(probe, scaled, sign) == mul(lam, volume), 'scaled Riesz', pair, sign, lam)
        check((scaled == ZERO) == (p == ZERO or lam == O), 'scaled degeneracy', pair, sign, lam)
    changed = []
    for matrix in BASES + SINGULAR:
        transformed, delta = change(pair, matrix)
        check((delta == O) == (matrix in SINGULAR), 'matrix class', matrix)
        value = pole(transformed, sign)
        check(value == scale(star(delta), p), 'basis covariance', pair, sign, matrix)
        if value != scale(delta, p):
            stats['wrong determinant conjugation detected'] += 1
        if delta == O:
            check(value == ZERO, 'singular change', pair, sign, matrix)
            stats['singular changes'] += 1
        else:
            stats['invertible changes'] += 1
        changed.append((transformed, delta, value))
    return changed


def check_orientation(sign, stats):
    a, b, c = VECTORS[1:4]
    p = pole((a, b), sign)
    ic = scale(I, c)
    check(form(c, p, sign) == E and form(ic, p, sign) == I, 'linear slot', sign)
    check(form(p, c, sign) == E and form(p, ic, sign) == neg(I), 'adjoint slot', sign)
    # The three basis values recover the original vector, component by component.
    for v in VECTORS:
        r, s, t = (form(x, v, sign) for x in (a, b, c))
        restored = (star(r), signed(star(s), sign), signed(star(t), sign))
        check(restored == v, 'basis probes', sign, v)
        stats['basis recoveries'] += 1


def check_pole_addition(sign, stats):
    def plus(a, b):
        return tuple(add(i, j) for i, j in zip(a, b))

    for a, b, c in product(VECTORS, repeat=3):
        p = pole((a, b), sign)
        check(pole((plus(a, c), b), sign) == plus(p, pole((c, b), sign)),
              'add left', sign, a, b, c)
        check(pole((a, plus(b, c)), sign) == plus(p, pole((a, c), sign)),
              'add right', sign, a, b, c)
        stats['addition triples'] += 1


def run():
    stats = Counter()
    boundary = ((E, E, O), (O, O, E))
    check(not proportional(*boundary), 'independent boundary pair')
    check(pole(boundary, -1) == boundary[0] and gram(boundary, -1) == 0,
          'nonzero null pole')
    check(gram(boundary, 1) == 2, 'compact pole norm')
    for sign in (1, -1):
        check_orientation(sign, stats)
        check_pole_addition(sign, stats)
        lines = {pair: changes(pair, sign, stats) for pair in product(VECTORS, repeat=2)}
        for left, right in product(lines, repeat=2):
            p, q = pole(left, sign), pole(right, sign)
            mixed = exterior(left, right, sign)
            value = form(p, q, sign)
            check(value == star(mixed), 'mixed Lagrange', sign, left, right)
            check(norm(value) == norm(mixed), 'mixed modulus', sign, left, right)
            stats['signed quadruples'] += 1
            if value != mixed:
                stats['wrong mixed conjugation detected'] += 1
            den = gram(left, sign) * gram(right, sign)
            spread = 1 - Fraction(norm(mixed), den) if den else None
            check(projected_spread(p, q, sign) == spread, 'polar spread', sign, left, right)
            stats['excluded' if spread is None else 'normalized'] += 1
            for lam in VOLUMES:
                u, v = scale(star(lam), p), scale(star(lam), q)
                check(form(u, v, sign) == scale_value(lam, value), 'scaled mixed', sign, left, right, lam)
                check(projected_spread(u, v, sign) == (spread if lam != O else None),
                      'volume normalization', sign, left, right, lam)
            for (ab, m, u), (cd, n, v) in product(lines[left], lines[right]):
                target = mul(mul(m, star(n)), mixed)
                check(exterior(ab, cd, sign) == target, 'exterior transform', sign, ab, cd)
                check(form(u, v, sign) == star(target), 'mixed transform', sign, ab, cd)
                if m != O and n != O and spread is not None:
                    stats['normalized basis changes'] += 1
                    check(projected_spread(u, v, sign) == spread, 'basis invariance', sign, ab, cd)
                else:
                    check(diagonal(u, sign)*diagonal(v, sign) == 0, 'transformed domain', sign, ab, cd)
    required = ('wrong sign detected', 'wrong determinant conjugation detected',
                'wrong mixed conjugation detected', 'independent null poles',
                'excluded', 'normalized', 'singular changes', 'invertible changes')
    check(all(stats[k] > 0 for k in required), 'coverage', stats)
    check(stats['signed quadruples'] == 2*len(VECTORS)**4, 'quadruple count', stats)
    check(stats['normalized basis changes'] == len(BASES)**2*stats['normalized'], 'basis count', stats)
    return stats


def scale_value(lam, value):
    return mul((norm(lam), 0), value)


if __name__ == '__main__':
    print(dict(run()))
