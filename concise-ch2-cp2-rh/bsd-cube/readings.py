"""Finite checks of signed rational chords and surviving affine cells.

The chosen inputs illustrate the counting rule. They do not certify rank.
"""

from fractions import Fraction
from pathlib import Path
from runpy import run_path
import unittest


spacing = run_path(str(Path(__file__).resolve().parents[1] / "bsd-spacing" / "readings.py"))
curve, divisors = spacing["curve"], spacing["divisors"]
F = Fraction
PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
TRIPLE = ((-1, 4), (3, 4), (1, 2))
CASES = (
    ((-7, 10), TRIPLE),
    ((-4, 1), ((-2, 1), (0, 1), (2, 1))),
    ((-4, 1), ((-2, 1), (0, 1), (F(1, 4), F(-1, 8)))),
    ((-13, 13), ((-1, 5), (1, 1), (3, 1))),
    ((-1, 1), ((3, -5), (-1, 1))),
    ((-1, 0), ((1, 0), (0, 0))),
)


def chord(point, old):
    """Third intersection of the line through (x,-b) and (u,v)."""
    x, b = point
    u, v = old
    m = F(v+b, u-x)
    z = m*m-x-u
    return z, m*(z-x)-b


def recover(a, point, image):
    x, b = point
    z, t = image
    if z == x:
        if t != -b or b == 0:
            raise ValueError("No unique finite tangent")
        m = F(3*x*x+a, -2*b)
    else:
        m = F(t+b, z-x)
    u = m*m-x-z
    return u, m*(u-x)-b


def cube(points):
    """Keep ordered entries, including repeats, so collisions remain visible."""
    marks = ()
    yield marks
    for point in points:
        marks += (point,) + tuple(chord(point, old) for old in marks)
        yield marks


def cells(a, b, p):
    return {(x, y) for x in range(p) for y in range(p)
            if (x**3+a*x+b-y*y) % p == 0}


def reduce_pair(point, p):
    return tuple(q.numerator*pow(q.denominator, -1, p) % p for q in point)


class Readings(unittest.TestCase):
    def test_chords_and_inverse(self):
        for (a, b), points in CASES:
            stages = list(cube(points))
            for s, (point, old, new) in enumerate(zip(points, stages, stages[1:]), 1):
                with self.subTest(model=(a, b), points=points, depth=s):
                    self.assertEqual(len(set(new)), 2**s-1)
                    self.assertEqual(new[:len(old)+1], old+(point,))
                    for x, y in new:
                        self.assertEqual(y*y, x**3+a*x+b)
                    images = new[len(old)+1:]
                    self.assertEqual(tuple(recover(a, point, q) for q in images), old)
                    x, ordinate = point
                    for (u, v), (z, t) in zip(old, images):
                        m = F(v+ordinate, u-x)
                        self.assertEqual((t+ordinate)*(u-x), (v+ordinate)*(z-x))
                        # Check the whole cubic, including repeated roots.
                        for h in (-2, -1, 0, 1):
                            self.assertEqual(h**3+a*h+b-(m*(h-x)-ordinate)**2,
                                             (h-x)*(h-u)*(h-z))
        self.assertEqual(list(cube(TRIPLE))[-1],
                         ((-1, 4), (3, 4), (2, -2), (1, 2), (9, -26), (5, 10), (-3, -2)))

    def test_tangent_at_new_abscissa(self):
        # The image has the new abscissa but the other sign.
        point, old = (-1, 1), (3, -5)
        image = chord(point, old)
        self.assertEqual(image, (-1, -1))
        self.assertEqual(recover(-1, point, image), old)
        marks = list(cube((old, point)))[-1]
        self.assertEqual((len(set(marks)), len(set(x for x, _ in marks))), (3, 2))

    def test_local_loss(self):
        for (a, b), points in CASES:
            h = curve["omitted"](a, b)
            row = curve["coefficients"](a, b)
            for s, marks in enumerate(cube(points)):
                if s:
                    row = divisors(row)
                tested = 0
                for p in PRIMES:
                    if h % p == 0 or any(q.denominator % p == 0 for pair in marks for q in pair):
                        continue
                    marked = {reduce_pair(pair, p) for pair in marks}
                    if len(marked) != len(marks):
                        continue
                    with self.subTest(model=(a, b), depth=s, prime=p):
                        full = cells(a, b, p)
                        self.assertTrue(marked <= full)
                        c = len(full-marked)
                        self.assertEqual(len(full)-c, 2**s-1)
                        self.assertEqual(c+1+(2**s-1), curve["count"](a, b, p))
                        self.assertEqual(row[p]+c+(2**s-1), p+s)
                        tested += 1
                self.assertGreaterEqual(tested, 5)

    def test_nonsingular_zero_ordinate_control(self):
        # The two points in BCuControl have a full set of corners.
        # The first is nevertheless fixed by line closure from itself.
        marks = list(cube(((0, 0), (1, 0))))[-1]
        self.assertEqual(marks, ((0, 0), (1, 0), (-1, 0)))
        row = curve["coefficients"](-1, 0)
        for j in range(5):
            for p in PRIMES:
                full = cells(-1, 0, p)
                rest = full - {reduce_pair(r, p) for r in marks}
                self.assertEqual(len(rest) + 4, len(full) + 1)
                self.assertEqual(row[p] + len(rest) + 4, p + 1 + j)
            row = divisors(row)

    def test_prior_span(self):
        # The old tangent returns the old point, even at distinct inputs.
        old, point = (-1, -1), (3, 5)
        self.assertEqual(chord(point, old), old)
        self.assertEqual(len(set(list(cube((old, point)))[-1])), 2)
        # A fourth abscissa absent from the seven marks is already on
        # the line through (1,2) and (5,10) after choosing its other sign.
        point = (-2, 4)
        prior, enlarged = list(cube(TRIPLE+(point,)))[-2:]
        self.assertNotIn(point[0], [x for x, _ in prior])
        self.assertEqual(chord(point, (1, 2)), (5, 10))
        self.assertEqual(chord(point, (5, 10)), (1, 2))
        self.assertEqual((len(enlarged), len(set(enlarged))), (15, 11))

    def test_collisions_at_reduction(self):
        marks = list(cube(TRIPLE))[-1]
        self.assertNotEqual(curve["omitted"](-7, 10) % 5, 0)
        self.assertEqual(reduce_pair((-1, 4), 5), reduce_pair((9, -26), 5))
        self.assertEqual(len({reduce_pair(pair, 5) for pair in marks}), 5)
        self.assertEqual(len({reduce_pair(pair, 7) for pair in marks}), 7)
        row = curve["coefficients"](-7, 10)
        for _ in TRIPLE:
            row = divisors(row)
        for p, expected in ((5, (9, 4, -1)), (7, (12, 5, -2))):
            full = cells(-7, 10, p)
            c = len(full-{reduce_pair(pair, p) for pair in marks})
            self.assertEqual((len(full), c, row[p]), expected)
            self.assertEqual(row[p]+c+7 == p+3, p == 7)
        # At a bad prime both separation and the retained-prime rule can fail.
        bad = list(cube(((-1, 5), (1, 1), (3, 1))))[-1]
        self.assertEqual(curve["omitted"](-13, 13) % 5, 0)
        self.assertEqual(len({reduce_pair(pair, 5) for pair in bad}), 4)
        self.assertEqual(curve["coefficients"](-13, 13)[5], 0)
        self.assertNotEqual(5-len(cells(-13, 13, 5)), 0)

    def test_singular_cusp(self):
        # On y²=x³ both slopes return the same singular point.
        point = (0, 0)
        for old in ((1, 1), (4, 8)):
            self.assertEqual(old[1]**2, old[0]**3)
            self.assertEqual(chord(point, old), point)
        with self.assertRaises(ValueError):
            recover(0, point, point)
        with self.assertRaises(ValueError):
            curve["coefficients"](0, 0)


if __name__ == "__main__":
    unittest.main()
