"""Exact chart translations on a finite sample, built in an adapted basis."""
from examples import E, I, O, add, check, det, form, inverse, mul, neg, scale, sub
from center_examples import reading
from converse_examples import UNIT, sample
from feedback_examples import move
from length_examples import attainable
from mixed_cubic_examples import value as mixed

BASE = (E, O, O)
F = (O, E)
ZERO = (O, O)
PROBE = (add(E, I), neg(I))


def plus(a, b):
    return tuple(add(x, y) for x, y in zip(a, b))


def minus(a, b):
    return tuple(sub(x, y) for x, y in zip(a, b))


def area(u, v):
    return sub(mul(u[0], v[1]), mul(u[1], v[0]))


def lift(v, center, sign):
    # Choose the first coordinate so the whole vector is at infinity.
    a = neg(form((O, *v), center, sign))
    result = (a, *v)
    check(form(result, center, sign) == O, 'lift')
    return result


def coordinates(w, basis):
    a, b, c = basis
    volume = det(a, b, c)
    check(volume != O, 'singular basis')
    coeffs = (det(w, b, c), det(a, w, c), det(a, b, w))
    return coeffs if volume == E else scale(inverse(volume), coeffs)


def combine(coords, basis):
    a, b, c = (scale(l, v) for l, v in zip(coords, basis))
    return plus(plus(a, b), c)


def translate(w, basis, seed):
    # Only the first basis image changes. This does not use the chart
    # level formula, the label response, areas on the plane or cut counts.
    a, b, c = basis
    return combine(coordinates(w, basis), (plus(a, seed), b, c))


def quotient(delta, x):
    return minus(delta[1:], scale(delta[0], x))


def action(x, basis, seed):
    w = (E, *x)
    image = translate(w, basis, seed)
    check(translate(image, basis, scale(neg(E), seed)) == w, 'inverse')
    check(translate(translate(w, basis, scale(neg(E), seed)), basis, seed) == w, 'preimage')
    delta = minus(image, w)
    result = quotient(delta, x)
    check(quotient(plus(delta, scale(I, w)), x) == result, 'representative of increment')
    return result


def tests(points, sign):
    direct = sign == 1
    boundary = changed = real = off_axis = 0
    counts = attainable(points, neg(E) if direct else E)
    for y in points:
        center = (E, *y)
        seeds = tuple(lift(v, center, sign) for v in (UNIT, F, PROBE))
        a, b, c = basis = (BASE, *seeds[:2])
        other = (a, plus(b, c), scale(I, b))
        check(translate(a, basis, seeds[2]) == plus(a, seeds[2]), 'origin')
        for h in (b, c, plus(b, c)):
            check(translate(h, basis, seeds[2]) == h, 'fixed hyperplane')
        for x in points:
            w = (E, *x)
            q = form(w, center, sign)
            r, s, t = (action(x, basis, d) for d in seeds)
            check(action(x, other, seeds[2]) == t, 'change of basis at infinity')
            check(t == scale(q, move(x, y, PROBE, E if direct else neg(E))), 'level')
            check(area(t, s) == mul(area(r, s), area(PROBE, F)), 'ordered area')
            check(area(r, t) == mul(area(r, s), area(UNIT, PROBE)), 'ordered area')
            for l in (O, add(E, I)):
                check(translate(scale(l, w), basis, seeds[2]) ==
                      scale(l, translate(w, basis, seeds[2])), 'homogeneous')
            if q == O:
                check(r == s == t == ZERO, 'boundary quotient')
                check(translate(w, basis, seeds[0]) == w, 'boundary fixed')
                boundary += 1
            else:
                normalized = scale(inverse(q), w)
                check(translate(normalized, basis, seeds[2]) ==
                      plus(normalized, seeds[2]), 'finite chart')
            output = area(r, s)
            label = output if direct else inverse(output)
            check(label == reading(x, y, direct), 'table', x, y)
            real += all(z[1] == 0 for z in x+y)
            off_axis += label[1] != 0
            changed += label != mixed(x, y, direct)
    check(boundary and changed and real and off_axis, 'missing test cases')
    # Evaluate at (e,e) or (-e,e) and compare with candidate powers
    # only after the chart computation. Include counts beyond the cuts.
    y = UNIT
    x = UNIT if direct else scale(neg(E), UNIT)
    basis = (BASE, lift(UNIT, (E, *y), sign), lift(F, (E, *y), sign))
    mark = area(action(x, basis, basis[1]), action(x, basis, basis[2]))
    matches = [k for k in range(9) if mark == (2**k, 0)]
    check(matches == [len(counts) - 1] and mark == (8, 0), 'mark', counts)
    print('compact' if direct else 'partner', len(points)**2, 'pairs,', boundary,
          'boundary,', real, 'real pairs,', off_axis, 'nonreal outputs,', changed,
          'different from mixed cubic, matching counts', matches)


if __name__ == '__main__':
    for sign in (1, -1):
        tests(sample(), sign)
