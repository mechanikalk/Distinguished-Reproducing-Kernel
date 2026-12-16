"""Bounded exact checks of paired readings, oriented cycles and cross ratios."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import prod

from examples import E, I, O, add, check, cube, diagonal, form, inverse, mul, neg, norm, scale, star

POINTS = ((E, O, O), (O, E, O), (O, O, E), (E, E, O), (E, I, O),
          ((1, 1), I, (-1, 2)), ((2, 0), I, E))
FACTORS = ((1, 2), (-2, 1), I, (2, -2))


def conjugate(x):
    return tuple(map(star, x))


def turn(x):
    # This antiunitary squares to (a, -b, -c), even on the negative face.
    a, b, c = conjugate(x)
    return a, neg(c), b


def rescale(points):
    return tuple(scale(a, x) for a, x in zip(FACTORS, points))


def quotient(z, d):
    return None if d == O else mul(z, inverse(d))


def reflected(z):
    return None if z is None else star(z)


def omega(x, y, z, sign):
    den = prod(diagonal(p, sign) for p in (x, y, z))
    num = mul(mul(form(x, y, sign), form(y, z, sign)), form(z, x, sign))
    return quotient(num, (den, 0))


def ratio(x, y, z, w, sign):
    num = mul(form(x, z, sign), form(y, w, sign))
    den = mul(form(x, w, sign), form(y, z, sign))
    return quotient(num, den)


def packet(points, sign):
    diagonal_rows = tuple(diagonal(x, sign) for x in points)
    pairs = tuple(tuple(mul(form(x, y, sign), form(y, x, sign)) for y in points)
                  for x in points)
    return diagonal_rows, pairs


def laplace(matrix):
    if not matrix:
        return 1
    # Alternating subtraction from right to left, preserving column order.
    total = 0
    for j in reversed(range(len(matrix))):
        minor = tuple(row[:j] + row[j+1:] for row in matrix[1:])
        total = matrix[0][j] * laplace(minor) - total
    return total


def leibniz(matrix):
    n = len(matrix)
    total = 0
    for p in permutations(range(n)):
        inversions = sum(p[i] > p[j] for i in range(n) for j in range(i+1, n))
        total += (-1)**inversions * prod(matrix[i][p[i]] for i in range(n))
    return total


def packet_checks(sign, counts):
    diag, pairs = packet(POINTS, sign)
    check(turn(turn(POINTS[3])) != POINTS[3], 'involutive test map')
    for transform in (conjugate, turn):
        image = tuple(map(transform, POINTS))
        check(len(set(image)) == len(POINTS), 'distinct image points')
        for point, factor in product(POINTS, FACTORS):
            check(transform(scale(factor, point)) == scale(star(factor), transform(point)),
                  'conjugate scaling', sign, point, factor)
            counts['scalings'] += 1
        check(packet(image, sign) == (diag, pairs), 'packet', sign)
        for i, j in product(range(len(image)), repeat=2):
            addition = tuple(map(add, POINTS[i], POINTS[j]))
            check(transform(addition) == tuple(map(add, image[i], image[j])),
                  'additivity', sign, i, j)
            xy = form(POINTS[i], POINTS[j], sign)
            check(form(image[i], image[j], sign) == star(xy), 'antiunitary', sign, i, j)
            check(pairs[i][j] == (norm(xy), 0), 'pair product', sign, i, j)
            counts['ordered pair checks'] += 1
    for n in range(6):
        for shift in range(len(POINTS)):
            idx = [(shift+i) % len(POINTS) for i in range(n)]
            matrix = tuple(tuple(pairs[i][j][0] + (diag[i] if i == j else 0)
                                 for j in idx) for i in idx)
            check(laplace(matrix) == leibniz(matrix), 'packet determinant', sign, idx)
            counts['determinants'] += 1


def affine_triangle(sign):
    half = Fraction(1, 2)
    points = ((E, O, O), (E, (half, 0), O), (E, (0, half), O))
    other = tuple(map(conjugate, points))
    check(packet(points, sign) == packet(other, sign), 'affine packets', sign)
    for i, j in product(range(3), repeat=2):
        def readings(triple):
            x, y = triple[i], triple[j]
            dx, dy = diagonal(x, sign), diagonal(y, sign)
            check(dx > 0 and dy > 0, 'affine domain', sign)
            eta = Fraction(norm(form(x, y, sign)), dx*dy)
            return 1-eta, eta
        check(readings(points) == readings(other), 'affine readings', sign, i, j)
    def cell(triple):
        result = cube(form(triple[1], triple[2], sign))
        return result if sign == 1 else inverse(result)
    expected = (Fraction(52, 64), Fraction(-47, 64))
    if sign == -1:
        expected = inverse(star(expected))
    check(cell(points) == expected and cell(other) == star(expected) != expected,
          'returned cell distinguishes orientation', sign)
    den = (4+sign)**2
    value = omega(*points, sign)
    check(value == (Fraction(16, den), Fraction(-4*sign, den)), 'affine omega', sign)
    check(omega(*other, sign) == star(value) != value, 'phase loss', sign)
    return value, expected


def cycles(sign, counts):
    for points in product(POINTS, repeat=3):
        x, y, z = points
        q = omega(*points, sign)
        rev = omega(x, z, y, sign)
        check(omega(y, z, x, sign) == q == omega(*rescale(points), sign),
              'cycle and scale', sign, points)
        check(omega(*map(turn, points), sign) == rev == reflected(q),
              'triangle reversal', sign, points)
        counts['triangles'] += 1
        counts['triangle excluded' if q is None else 'triangle zero' if q == O
               else 'triangle nonzero'] += 1
    for points in product(POINTS, repeat=4):
        x, y, z, w = points
        q = ratio(*points, sign)
        check(ratio(*rescale(points), sign) == q, 'cross ratio scale', sign, points)
        check(ratio(*map(turn, points), sign) == reflected(q), 'cross ratio turn', sign, points)
        if q is None:
            check(O in (form(x, w, sign), form(y, z, sign)), 'cross exclusion')
        elif q == O:
            check(ratio(x, y, w, z, sign) is None, 'zero ratio reciprocal')
        else:
            check(ratio(x, y, w, z, sign) == inverse(q), 'cross reciprocal')
        counts['quadruples'] += 1
        counts['ratio excluded' if q is None else 'ratio zero' if q == O
               else 'ratio nonzero'] += 1


def skew_checks():
    # The algebraic obstruction has a genuine exception outside the ball.
    # Work in the quadratic extension with generator u satisfying u^2 = -d.
    for d in (Fraction(1, 16), Fraction(99, 100), 1, 2, 3, 4):
        def times(a, b):
            return a[0]*b[0]-d*a[1]*b[1], a[0]*b[1]+a[1]*b[0]
        c, b = (1, 1), (1, -1)
        product = times(c, b)
        check(product == (1+d, 0), 'product of shifts', d)
        collision = times(times(c, c), c) == times(times(b, b), b)
        check(collision == (product == times(add(c, b), add(c, b))) == (d == 3),
              'collision criterion', d)
        if d < 1:
            check(product[0] < 2 and not collision, 'strict interior bound', d)


if __name__ == '__main__':
    skew_checks()
    check(all(a != O for a in FACTORS), 'nonzero scaling')
    for face in (1, -1):
        totals = Counter()
        packet_checks(face, totals)
        cycles(face, totals)
        check(all(totals['ratio '+k] for k in ('excluded', 'zero', 'nonzero')),
              'ratio coverage')
        check(totals['triangle zero'] and totals['triangle nonzero'] and
              bool(totals['triangle excluded']) == (face == -1), 'triangle coverage')
        print(face, affine_triangle(face), dict(totals))
