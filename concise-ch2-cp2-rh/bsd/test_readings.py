"""Independent exact coordinate controls. Nothing here supplies a Lean proof."""
from fractions import Fraction
from itertools import product
import unittest


# Write the two coefficients of x + y sqrt(-3). No floating point comparisons.
def mul(a, b):
    x, y = a
    u, v = b
    return x*u - 3*y*v, x*v + y*u


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


ZERO, ONE, TWO, THREE = ((n, 0) for n in range(4))


def cube(a):
    return mul(a, mul(a, a))


def reciprocal(a):
    r, s = a
    norm = r*r + 3*s*s
    return (Fraction(r, norm), Fraction(-s, norm)) if norm else ZERO


def reports(a):
    x, y = a
    return cube((1 + x, y)), reciprocal(cube((1 - x, -y)))


def trace(a, norm):
    # Each column is a trial with initial position and boundary reading.
    def step(u, h):
        j = add(h, mul(mul(a, a), u))
        return add(mul((norm, 0), u), j), j
    return add(step(ONE, ZERO)[0], step(ZERO, ONE)[1])


def trace_and_change(z, word):
    def column(u, h):
        du, dh = 0, 0
        for n in word:
            h += z*u
            dh += u + z*du
            u, du = n*u + h, n*du + dh
        return u, h, du, dh
    u, _, du, _ = column(1, 0)
    _, g, _, dg = column(0, 1)
    return u + g, du + dg


class Measurements(unittest.TestCase):
    def test_full_cells(self):
        grid = [(Fraction(x, 2), Fraction(y, 2)) for x in range(-10, 11) for y in range(-6, 7)]
        fibres = {}
        for a in grid:
            fibres.setdefault(reports(a), set()).add(a)
        self.assertEqual([group for group in fibres.values() if len(group) > 1],
                         [{(0, 1), (0, -1)}])
        self.assertEqual(reports(ONE), ((8, 0), ZERO))
        self.assertEqual(reports((0, 1)), ((-8, 0), (Fraction(-1, 8), 0)))
        for a in grid:
            group = fibres[reports(a)]
            split = any(reports(add(a, a)) != reports(add(b, b)) for b in group)
            k, l = reports(a)
            rational_labels = k[1] == l[1] == 0
            self.assertEqual(rational_labels, a[1] == 0 or split)
            self.assertEqual(split, rational_labels and a[1] != 0)
            self.assertEqual(split, (k, l) == reports((0, 1)))
            if rational_labels:
                # Invert both measurements, including the blank convention.
                y = (k[0] + reciprocal(l)[0]) / 2
                d = k[0] - y
                z = (y - 1) / 3
                self.assertEqual((z, 0), mul(a, a))
                if 3 + z:
                    self.assertEqual((d / (3 + z), 0), a)
                else:
                    self.assertTrue(split)
            value = trace(a, 2)
            self.assertEqual(split, value == ZERO)
            if split:
                self.assertEqual(trace(a, 5), THREE)
            w = add(ONE, a)
            other = add(w, TWO)
            rhs = add(cube(w), cube(TWO))
            self.assertEqual(rhs, mul(other, value))
            self.assertEqual(rhs == ZERO, split or w == (-2, 0))
            self.assertEqual(rhs == mul(value, value), split or w in (ONE, TWO))
            self.assertEqual(rhs == mul(other, other), w in ((-2, 0), ONE, TWO))
            if a[1] == 0:
                self.assertGreater(value[0], 0)

    def test_loss_is_not_centered_singularity(self):
        self.assertEqual(reports(ZERO), (ONE, ONE))
        self.assertEqual(trace(ZERO, 2), THREE)
        self.assertEqual(trace((0, 1), 2), ZERO)

    def test_words(self):
        for size in range(7):
            for word in product((2, 5, 13), repeat=size):
                for z in (0, 1, 4, 9):
                    self.assertGreater(trace_and_change(z, word)[0], 0)
                t, change = trace_and_change(-3, word)
                if not t:
                    self.assertNotEqual(change, 0)
            t, _ = trace_and_change(-3, (2,)*size)
            self.assertEqual(t == 0, size % 2 == 1)

    def test_same_zero_different_order(self):
        # The squared trace has the same zero set and its linear coefficient
        # there is blank. The undoubled first variation is essential.
        for shift in range(-15, 16):
            value = 3 + shift
            self.assertEqual(value == 0, value*value == 0)
            if not value:
                self.assertEqual(2*value, 0)

    def test_rational_chord(self):
        for w, y in ((-2, 0), (1, 3), (2, 4)):
            self.assertEqual(y*y, w**3 + 8)
            self.assertEqual(y, w + 2)
        self.assertEqual(trace((-3, 0), 2), (12, 0))
        self.assertEqual(Fraction(-3)**2, 1**3 + 8)
        self.assertNotEqual((-3, 0), trace(ZERO, 2))
        # A further rational point on this same cubic misses both readings.
        w, y = Fraction(-7, 4), Fraction(-13, 8)
        self.assertEqual(y*y, w**3 + 8)
        self.assertNotEqual((y, 0), trace((w - 1, 0), 2))
        self.assertNotEqual(y, w + 2)


if __name__ == "__main__":
    unittest.main()
