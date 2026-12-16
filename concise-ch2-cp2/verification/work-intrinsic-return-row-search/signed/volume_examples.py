"""Exact row-matrix checks for volume transport and signed pole covariance."""
from collections import Counter
from fractions import Fraction
from itertools import product

from examples import E, I, O, add, check, cube, det, diagonal, form, inverse, mul, neg, norm, scale, star, wedge
from frame_examples import BASIS, SAMPLES, pole, transform


def dot(x, y):
    # Bilinear contraction, including for complex entries.
    return add(mul(x[0], y[0]), add(mul(x[1], y[1]), mul(x[2], y[2])))


def apply_rows(g, x):
    return tuple(dot(row, x) for row in g)


def transpose(g):
    return tuple(zip(*g))


def volume_checks():
    zero = (O, O, O)
    a, b = (I, E, (1, 2)), ((2, -1), I, O)
    matrices = (
        BASIS,
        ((I, (2, -1), E), (O, (2, 1), neg(I)), (O, O, E)),
        (a, b, (E, (2, 3), neg(I))),
        (a, b, tuple(map(add, a, b))),
        (a, scale(I, a), scale((1, 2), a)),
        (zero, zero, zero),
    )
    counts = Counter()
    vectors = SAMPLES[:7]
    for g in matrices:
        delta = det(*g)
        cof = tuple(wedge(g[i], g[j]) for i, j in ((1, 2), (2, 0), (0, 1)))
        adj = transpose(cof)
        counts['matrices'] += 1
        counts['singular'] += delta == O
        counts['nonreal determinant'] += delta != star(delta)
        if delta == O and cof != (zero, zero, zero):
            counts['rank two'] += 1
        images = {x: apply_rows(g, x) for x in vectors}
        for x in vectors:
            check(apply_rows(adj, images[x]) == scale(delta, x), 'left adjugate', g, x)
            check(apply_rows(g, apply_rows(adj, x)) == scale(delta, x), 'right adjugate', g, x)
            counts['adjugate checks'] += 2
        for x, y in product(vectors, repeat=2):
            xy = wedge(x, y)
            image = wedge(images[x], images[y])
            check(image == apply_rows(cof, xy), 'minors', g, x, y)
            counts['wrong cofactor transpose detected'] += image != apply_rows(adj, xy)
            for z in vectors:
                actual = det(images[x], images[y], images[z])
                check(actual == dot(image, images[z]) == dot(xy, apply_rows(adj, images[z])),
                      'adjugate contraction', g, x, y, z)
                check(actual == mul(delta, det(x, y, z)), 'volume transport', g, x, y, z)
                counts['volume checks'] += 1
                counts['singular with live input'] += delta == O and det(x, y, z) != O
    for key in ('rank two', 'nonreal determinant', 'singular with live input',
                'wrong cofactor transpose detected'):
        check(counts[key] > 0, key)
    return counts


def unitary_checks(sign):
    # A rotation or boost, a phase on the leading coordinate and a
    # quarter-turn in the plane. Rows are specified directly.
    u, v = ((Fraction(3, 5), Fraction(4, 5)) if sign == 1
            else (Fraction(5, 3), Fraction(4, 3)))
    g = (((0, u), (-sign*v, 0), O), (O, O, E), ((0, -v), (-u, 0), O))
    delta = det(*g)
    check(delta == I and norm(delta) == 1, 'unitary determinant', sign, delta)
    counts = Counter()
    for x, y in product(SAMPLES, repeat=2):
        gx, gy = apply_rows(g, x), apply_rows(g, y)
        check(form(gx, gy, sign) == form(x, y, sign), 'preservation', sign, x, y)
        p = pole(x, y, sign)
        gp = apply_rows(g, p)
        image = pole(gx, gy, sign)
        check(image == scale(star(delta), gp), 'unitary pole', sign, x, y)
        counts['pole checks'] += 1
        counts['missing adjoint detected'] += image != scale(delta, gp)
        counts['wrong matrix transpose detected'] += image != scale(star(delta), apply_rows(transpose(g), p))
        counts['wrong signature detected'] += form(gx, gy, -sign) != form(x, y, -sign)
    check(all(counts.values()), 'orientation sensitivity', sign)
    return counts



def reconstruction_checks():
    """Infer the action on all test vectors from the three basis images."""
    counts = Counter()
    for sign, reverse in product((1, -1), (False, True)):
        images = tuple(transform(v, sign, reverse) for v in BASIS)
        matrix = transpose(images)
        delta = det(*matrix)
        check(delta == det(*images) and norm(delta) == 1, 'column determinant')
        for x in SAMPLES:
            arg = tuple(map(star, x)) if reverse else x
            actual = transform(x, sign, reverse)
            check(apply_rows(matrix, arg) == actual, 'three basis images', x)
            counts['reconstructed images'] += 1
            if apply_rows(matrix, tuple(map(star, arg))) != actual:
                counts['wrong orientation detected'] += 1
    check(counts['wrong orientation detected'] > 0, 'complex probes')
    return counts


def phase_checks():
    counts = Counter()
    phases = (E, neg(E), I, neg(I), (Fraction(3, 5), Fraction(-4, 5)))
    points = tuple((E, a, b) for a, b in product((O, E, neg(E), I, (0, Fraction(1, 2))), repeat=2))

    def cells(x, y):
        return cube(form(x, y, 1)), inverse(cube(form(x, y, -1)))

    for d in phases:
        g = (BASIS[0], BASIS[1], (O, O, d))
        back = (BASIS[0], BASIS[1], (O, O, star(d)))
        delta = det(*g)
        check(delta == d and norm(d) == 1, 'unit phase', d)
        check(apply_rows(g, BASIS[0]) == BASIS[0], 'origin')
        counts['phases'] += 1
        counts['volume changes'] += delta != E
        images = {x: apply_rows(g, x) for x in points}
        for x, u in images.items():
            check(apply_rows(back, u) == x == apply_rows(g, apply_rows(back, x)), 'inverse phase')
            check(diagonal(x, -1) == diagonal(u, -1), 'ball')
        for x, y in product(points, repeat=2):
            u, v = images[x], images[y]
            for sign in (1, -1):
                check(form(x, y, sign) == form(u, v, sign), 'phase comparison', d, x, y)
            k, l = cells(x, y)
            check(cells(u, v) == (k, l), 'two ordered tables', d, x, y)
            counts['affine pairs'] += 1
            counts['compact zeros'] += k == O
            counts['reciprocal poles'] += l == O
            counts['interior pairs'] += diagonal(x, -1) > 0 and diagonal(y, -1) > 0
    for d in (O, (2, 0), (1, 1)):
        g = (BASIS[0], BASIS[1], (O, O, d))
        x = (E, O, E)
        u = apply_rows(g, x)
        check(all(form(u, u, sign) != form(x, x, sign) for sign in (1, -1)), 'nonunit scale')
        check(all(a != b for a, b in zip(cells(x, x), cells(u, u))), 'nonunit cells')
        counts['nonunit controls'] += 1
    check(all(counts.values()), 'phase coverage')
    return counts

if __name__ == '__main__':
    print('volume', dict(volume_checks()))
    for face in (1, -1):
        print('unitary', face, dict(unitary_checks(face)))
    print('reconstruction', dict(reconstruction_checks()))
    print('phases', dict(phase_checks()))
