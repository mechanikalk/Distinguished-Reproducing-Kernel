"""Exact cross-order observer checks for 1+i. No data enter Lean."""
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import unittest


spec = spec_from_file_location("residual", Path(__file__).resolve().parents[1]
                              / "hp-residual" / "test_coordinates.py")
walk = module_from_spec(spec)
spec.loader.exec_module(walk)


# A column (u,v) represents u + sqrt(3) v in the weighted coordinates
# of the residual checks. Both coefficient tables are rational.
def scale(c, u):
    return tuple(c*x for x in u)


def step(u):
    return walk.action(u[0]), walk.action(u[1])


def factor(sign, reading):
    x, y = reading
    return sign*3*y, sign*x


def pair(u, v):
    x, y = u
    z, t = v
    return (walk.pair(x, z) + 3*walk.pair(y, t),
            walk.pair(x, t) + walk.pair(y, z))


def readings(observer, path):
    x, y = observer
    return [(walk.pair(x, u), walk.pair(y, u)) for u in path]


class Site:
    def __init__(self, a, sign):
        self.sign = sign
        self.n = walk.midpoint(a), (0,)*(4*a)
        self.path = walk.orbit(self.n[0], 2*a+1)
        x = walk.trial(a, 3)
        self.mode = x, scale(F(sign, 3), walk.action(x))
        self.first = pair(self.mode, self.n)[0]
        weight = self.first / pair(self.mode, self.mode)[0]
        self.part = tuple(scale(weight, u) for u in self.mode)
        self.mass = pair(self.part, self.n)[0]

    def observer(self, initial):
        return tuple(scale(initial / self.first, u) for u in self.mode)


class Common(unittest.TestCase):
    def measure(self, site, initial):
        observer = site.observer(initial)
        values = readings(observer, site.path)
        self.assertEqual(values[0], (initial, 0))
        self.assertEqual(values[1:], [factor(site.sign, x) for x in values[:-1]])
        return pair(observer, site.part)

    def test_shared_sign_at_odd_powers(self):
        for sign in (-1, 1):
            sites = {a: Site(a, sign) for a in (1, 3, 5, 7)}
            for a, left in sites.items():
                x, y = left.mode
                self.assertEqual(step(left.mode), (scale(3*sign, y), scale(sign, x)))
                self.assertEqual(left.mass, F(1, 2*a))
                self.assertEqual(pair(left.part, left.part), (left.mass, 0))
                for b, right in sites.items():
                    with self.subTest(sign=sign, a=a, b=b):
                        # Each observer starts at the other site's mass.
                        # Reversal on these real readings means equality.
                        forward = self.measure(left, right.mass)
                        backward = self.measure(right, left.mass)
                        self.assertEqual(forward, (right.mass, 0))
                        self.assertEqual(backward, (left.mass, 0))
                        self.assertEqual(forward == backward, a == b)
                        self.assertEqual(self.measure(left, left.mass), backward)

    def test_late_failure_can_fake_reversal(self):
        for sign in (-1, 1):
            one, seven = Site(1, sign), Site(7, sign)
            good = seven.observer(one.mass)
            # Change just the first free position, six positions from
            # the midpoint. The action needs two steps per position.
            first = (0, 1) + (0,)*26
            bad = walk.add(good[0], F(3, 4), first), good[1]
            expected, actual = (readings(u, seven.path) for u in (good, bad))
            self.assertEqual(actual[:12], expected[:12])
            self.assertEqual(actual[0], (F(1, 2), 0))
            self.assertEqual(pair(good, seven.part), (F(1, 2), 0))
            self.assertEqual(pair(bad, seven.part), self.measure(one, seven.mass))
            self.assertEqual(pair(bad, seven.part), (F(1, 14), 0))
            self.assertNotEqual(actual[12], factor(sign, actual[11]))
            self.assertEqual(actual[12], (expected[12][0]+48, 0))

    def test_freedom_outside_the_midpoint_family(self):
        for sign in (-1, 1):
            site = Site(7, sign)
            path = site.path
            self.assertEqual(walk.rank(path[:-1]), 14)
            self.assertEqual(walk.rank(path), 14)
            # Two positions on opposite sides of the midpoint cancel
            # on its entire orbit. The new observer need not be a mode.
            off = (0,)*6 + (1, 0, -2) + (0,)*19
            self.assertEqual(walk.rank(path + [off]), 15)
            good = site.observer(F(1, 2))
            other = walk.add(good[0], 1, off), good[1]
            self.assertEqual(readings(other, path), readings(good, path))
            self.assertEqual(pair(other, site.part), (F(1, 2), 0))
            outside = readings(other, [off, walk.action(off)])
            self.assertNotEqual(outside[1], factor(sign, outside[0]))
            # Remove just this one sign and test successive remainders.
            rest = tuple(walk.add(u, -1, v) for u, v in zip(site.n, site.part, strict=True))
            for _ in range(15):
                self.assertEqual(pair(other, rest), (0, 0))
                rest = step(rest)


if __name__ == "__main__":
    unittest.main()
