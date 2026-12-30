"""Bounded exact checks on y² = W³ + 8 over Q. No inputs to the Lean proofs."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, prod
import unittest


ANCHOR = Q(-2), Q(0)
# Positive ordinates, paired by their line through the anchor.
PAIRS = (
    ((Q(1), Q(3)), (Q(2), Q(4))),
    ((Q(-7, 4), Q(13, 8)), (Q(46), Q(312))),
    ((Q(433, 121), Q(9765, 1331)), (Q(34, 225), Q(9548, 3375))),
)
SIGNED = [(x, sign * y) for pair in PAIRS for x, y in pair for sign in (1, -1)]
POINTS = [ANCHOR, *SIGNED]
GRID = {Q(n, 4) for n in range(-16, 17)} | {x for x, _ in POINTS}


def trace(w):
    return (w - 1)**2 + 3


def square(q):
    return q >= 0 and isqrt(q.numerator)**2 == q.numerator and isqrt(q.denominator)**2 == q.denominator


class Intersections(unittest.TestCase):
    def test_trace_and_anchor(self):
        for w in GRID:
            self.assertGreater(trace(w), 0)
            self.assertEqual((w + 2) * trace(w), w**3 + 8)
            self.assertEqual(w**3 + 8 == 0, w == ANCHOR[0])
        for w, value, is_square in ((1, 3, False), (2, 4, True), (-2, 12, False)):
            self.assertEqual(trace(Q(w)), value)
            self.assertEqual(square(trace(Q(w))), is_square)
        for x, y in POINTS:
            self.assertEqual(y*y, (x + 2) * trace(x))

    def check_line(self, m, d, x, u):
        z = m*m - x - u
        self.assertEqual((x + 2) * (u + 2) * (z + 2), d*d)
        # Compare every coefficient of W³ + 8 - (mW + b)² against
        # (W-x)(W-u)(W-z). This includes a repeated abscissa.
        b = 2*m + d
        self.assertEqual((1, -m*m, -2*m*b, 8 - b*b),
                         (1, -(x+u+z), x*u + x*z + u*z, -x*u*z))
        roots = (x, u, z)
        for w in GRID | set(roots):
            r = w + 2
            column = trace(w) - m*m*r - 2*m*d
            self.assertEqual(w**3 + 8 - (m*r+d)**2, r*column - d*d)
            self.assertEqual(r*column == d*d, w in roots)
        for w in set(roots):
            self.assertEqual(3*w*w == 2*m*(m*w+b), roots.count(w) > 1)
        # Count tangencies twice. At d = 0 the anchor contributes T(-2) = 12,
        # exactly the product of the two remaining distances.
        traces = prod(trace(w) for w in roots)
        if d:
            witness = prod(m*w + b for w in roots) / d
        else:
            self.assertEqual(roots.count(ANCHOR[0]), 1)
            others = [w for w in roots if w != ANCHOR[0]]
            self.assertEqual(prod(w + 2 for w in others), trace(ANCHOR[0]))
            witness = prod(m*w + b for w in others)
        self.assertEqual(traces, witness**2)
        self.assertTrue(square(traces))
        return z

    def test_secants(self):
        repetitions = set()
        for (x, y), (u, v) in combinations(POINTS, 2):
            if x == u:  # Vertical lines are outside y = mr + d.
                continue
            with self.subTest(first=(x, y), second=(u, v)):
                m = (v - y) / (u - x)
                d = y - m*(x + 2)
                z = self.check_line(m, d, x, u)
                if z in (x, u):
                    repetitions.add(z)
        self.assertTrue({Q(1), Q(2)} <= repetitions)

    def test_anchor_exchange(self):
        for left, right in PAIRS:
            for (x, y), (u, v) in ((left, right), (right, left)):
                r, s = x + 2, u + 2
                for sign in (1, -1):
                    m = sign*y / r
                    self.assertEqual(self.check_line(m, Q(0), x, ANCHOR[0]), u)
                    self.assertEqual(m*s, sign*v)
                self.assertEqual(r*s, 12)
                self.assertEqual(trace(x)*trace(u), 3*(y*v/6)**2)
                self.assertFalse(square(trace(x)*trace(u)))
                self.assertEqual(square(r), square(s/3))
                self.assertEqual(square(s), square(r/3))
                self.assertNotEqual(square(r), square(s))

    def test_tangent_at_nonanchor(self):
        for x, y in SIGNED:
            with self.subTest(point=(x, y)):
                m = 3*x*x / (2*y)
                d = y - m*(x + 2)
                z = self.check_line(m, d, x, x)
                self.assertNotEqual(z + 2, 0)
                self.assertEqual(z + 2, (d / (x + 2))**2)
                self.assertTrue(square(z + 2))
                self.assertNotEqual(d, 0)
                self.assertEqual(trace(z), ((m*(z + 2) + d)*(x + 2)/d)**2)
                self.assertTrue(square(trace(z)))
                if x in (1, 2):
                    self.assertEqual(z, Q(-7, 4))
                    self.assertEqual(abs(m*(z + 2) + d), Q(13, 8))

    def test_repeated_contact(self):
        # Keep the unreduced signed numerator and denominator used by bp_grow.
        x, y = Q(1), Q(3)
        a, b = 1, 1
        previous = {x, trace(x)}
        proposed = set(range(1, 129))
        for _ in range(5):
            m = 3*x*x / (2*y)
            g = 4*(a**3 + 8*b**3)
            self.assertEqual(g * b * m*m, (3*a*a)**2)
            self.assertTrue(g and g % 2 == 0)
            z = m*m - 2*x
            v = y + m*(z-x)
            self.assertEqual(v*v, z**3 + 8)
            a, b = (3*a*a)**2 - 2*g*a, b*g
            self.assertEqual(a % 2, 1)
            self.assertEqual(z*b, a)
            t = trace(z)
            self.assertEqual(t*b*b, (a-b)**2 + 3*b*b)
            self.assertEqual((t*b*b) % 2, 1)
            self.assertTrue(square(t))
            self.assertNotIn(z, previous)
            self.assertNotIn(t, previous)
            previous.update((z, t))
            proposed = {d for d in proposed if (z*d).denominator == 1 or (t*d).denominator == 1}
            x, y = z, v
        self.assertFalse(proposed)


if __name__ == "__main__":
    unittest.main()
