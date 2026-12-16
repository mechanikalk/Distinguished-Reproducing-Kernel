"""Small exact checks of frame reconstruction on the two signed forms."""
from collections import Counter
from fractions import Fraction
from itertools import product

from examples import E, I, O, add, check, det, form, inverse, mul, norm, scale, signed, star, wedge


BASIS = ((E, O, O), (O, E, O), (O, O, E))
SAMPLES = BASIS + (
    (O, O, O), (E, E, O), (I, O, E), ((1, 2), (-1, 1), I),
    ((2, -1), (0, Fraction(1, 3)), (Fraction(-3, 4), 1)),
)


def transform(x, sign, reverse):
    a, b, c = map(star, x) if reverse else x
    # Rotate the first two coordinates or apply a hyperbolic boost.
    # The complex phase gives the linear part a nonreal determinant.
    a = mul((Fraction(3, 5), Fraction(4, 5)), a)
    u, v = ((Fraction(3, 5), Fraction(4, 5)) if sign == 1
            else (Fraction(5, 3), Fraction(4, 3)))
    p = add(mul((u, 0), a), mul((-sign*v, 0), b))
    q = add(mul((v, 0), a), mul((u, 0), b))
    # Mix the two plane coordinates as well.
    r, t = Fraction(3, 5), Fraction(4, 5)
    return (p, add(mul((r, 0), q), mul((-t, 0), c)),
            add(mul((t, 0), q), mul((r, 0), c)))


def pole(x, y, sign):
    a, b, c = wedge(x, y)
    return star(a), signed(star(b), sign), signed(star(c), sign)


def combine(coeffs, frame):
    x, y, z = (scale(a, v) for a, v in zip(coeffs, frame))
    return tuple(add(add(i, j), k) for i, j, k in zip(x, y, z))


def frame_check(sign, reverse):
    counts = Counter()

    def g(x):
        return transform(x, sign, reverse)

    def scalar(z):
        return star(z) if reverse else z

    columns = tuple(map(g, BASIS))
    delta = det(*columns)
    check(norm(delta) == 1 and delta != star(delta), 'volume factor', delta)
    for x, y in product(SAMPLES, repeat=2):
        gx, gy = g(x), g(y)
        check(form(gx, gy, sign) == scalar(form(x, y, sign)), 'ordered pairing', x, y)
        p = pole(gx, gy, sign)
        gp = g(pole(x, y, sign))
        check(p == scale(star(delta), gp), 'pole transport', x, y)
        if p != scale(delta, gp):
            counts['wrong determinant detected'] += 1
        probe = SAMPLES[-1]
        check(det(gx, gy, g(probe)) == mul(delta, scalar(det(x, y, probe))), 'volume', x, y)
        counts['ordered pairs'] += 1

    for factors in ((E, E, E), ((1, 2), (-2, 0), (0, Fraction(2, 3)))):
        source = tuple(map(scale, factors, BASIS))
        frame = tuple(map(g, source))
        diag = tuple(form(v, v, sign) for v in frame)
        for i, j in product(range(3), repeat=2):
            entry = form(frame[i], frame[j], sign)
            check(entry == scalar(form(source[i], source[j], sign)), 'frame transport', i, j)
            check((entry != O) == (i == j), 'diagonal nonnull frame', i, j)
        counts['frames'] += 1
        for target in SAMPLES:
            coeffs = tuple(mul(form(target, v, sign), inverse(d)) for v, d in zip(frame, diag))
            check(combine(coeffs, frame) == target, 'image reconstruction', target)
            original = combine(map(scalar, coeffs), source)
            check(g(original) == target, 'constructed preimage', target)
            counts['preimages'] += 1
            if form(target, target, sign) == O and any(a != O for a in target):
                counts['nonzero null targets'] += 1
            if reverse and g(combine(coeffs, source)) != target:
                counts['missed conjugation detected'] += 1

    # Ignore the label in comparisons and always output label zero. A second
    # label is therefore unreachable even though its entire row is attained.
    def named_action(point):
        return g(point[0]), 0

    def reading(point, probe):
        return form(point[0], probe[0], sign)

    for x in SAMPLES:
        reached = named_action((x, 1))
        missing = (g(x), 1)
        check(reached != missing and reached == named_action((x, 0)), 'labels')
        for y, tag in product(SAMPLES, (0, 1)):
            probe = (y, tag)
            check(reading(reached, probe) == reading(missing, probe), 'row agreement')
            check(reading(reached, named_action(probe)) == scalar(reading((x, 1), probe)),
                  'comparison on names')
        counts['omitted labels'] += 1
    check(counts['wrong determinant detected'] > 0, 'volume sensitivity')
    check(bool(counts['missed conjugation detected']) == reverse, 'reversal sensitivity')
    check(bool(counts['nonzero null targets']) == (sign == -1), 'null targets')
    return counts



def joint_check():
    """Reconstruct the second sign, allowing every tested unit phase."""
    counts = Counter()
    origin = BASIS[0]
    phases = (E, I, (Fraction(3, 5), Fraction(-4, 5)))
    for phase in phases:
        t = scale(phase, origin)
        check(form(t, t, 1) == form(t, t, -1) == E, 'unit phase')
        for x, y in product(SAMPLES, repeat=2):
            p = mul(form(x, t, 1), form(t, y, 1))
            check(p == mul(x[0], star(y[0])), 'leading product')
            check(add(form(x, y, 1), form(x, y, -1)) == add(p, p), 'companion form')
            counts['companion readings'] += 1
    for reverse, mix, phase in product((False, True), (False, True), phases):
        def action(x):
            if mix:
                return scale(phase, transform(x, 1, reverse))
            a, b, c = map(star, x) if reverse else x
            return mul(phase, a), mul(I, c), b

        t = action(origin)
        axis = t[1:] == (O, O)
        check(axis != mix, 'axis moved')
        check((form(t, t, 1) == form(t, t, -1)) == axis, 'self comparison')
        failures = 0
        for x, y in product(SAMPLES, repeat=2):
            u, v = action(x), action(y)
            if reverse:
                u, v = v, u
            check(form(x, y, 1) == form(u, v, 1), 'compact transport')
            failures += form(x, y, -1) != form(u, v, -1)
            counts['joint transport tests'] += 1
        check((failures == 0) == axis, 'second sign criterion')
        if axis:
            counts['both faces'] += 1
            u, v = action(scale(I, origin)), t
            if not reverse:
                u, v = v, u
            check(form(u, v, -1) == star(I) != I, 'mixed orientation excluded')
            counts['mixed actions excluded'] += 1
        else:
            counts['compact only'] += 1
            counts['second sign failures'] += failures
    return counts

if __name__ == '__main__':
    for face, reversal in product((1, -1), (False, True)):
        print(face, 'reversing' if reversal else 'preserving', dict(frame_check(face, reversal)))
    print('joint', dict(joint_check()))
