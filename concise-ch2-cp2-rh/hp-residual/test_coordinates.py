"""Rational orbit checks for repeated copies of 1+i. No data enter Lean."""
from fractions import Fraction as F
from itertools import product
import unittest


def add(u, a, v):
    return tuple(x + a*y for x, y in zip(u, v, strict=True))


def rank(rows):
    """Eliminate entire measured tables, including the response slot."""
    pivots = {}
    for row in rows:
        for j, pivot in pivots.items():
            if row[j]:
                row = add(row, -row[j], pivot)
        for j, x in enumerate(row):
            if x:
                pivots[j] = tuple(F(y, x) for y in row)
                break
    return len(pivots)


def action(u):
    """The discrepancy and its weighted adjoint with fixed endpoints."""
    n = len(u)//2
    x, r = u[:n] + (0,), u[n:]
    back = (0,) + tuple(r[j-1] - r[j] for j in range(1, n))
    return back + tuple(x[j+1] - 2*x[j] for j in range(n))


def orbit(u, count):
    rows = []
    for _ in range(count):
        rows.append(u)
        u = action(u)
    return rows


def pair(u, v):
    # At position k remove (1+i)^(a-k). Responses start at k=1.
    a = len(u)//4
    weights = (F(2)**(a-k) for start in (0, 1) for k in range(start, start+2*a))
    return sum(w*x*y for w, x, y in zip(weights, u, v, strict=True))


def cut(u, selected):
    for mode in selected:
        u = add(u, -pair(u, mode)/pair(mode, mode), mode)
    return u


def midpoint(a):
    return (0,)*a + (1,) + (0,)*(3*a-1)


def trial(a, square):
    x = [0, 1]
    for _ in range(2*a-2):
        x.append((3-square)*x[-1] - 2*x[-2])
    return tuple(x) + (0,)*(2*a)


class Residual(unittest.TestCase):
    def check_complement(self, a, selected):
        n, k = midpoint(a), len(selected)
        full = orbit(n, 2*a+1)
        self.assertEqual(rank(full[:-1]), 2*a)
        self.assertEqual(rank(full + selected), 2*a)
        for i, u in enumerate(selected):
            self.assertGreater(pair(u, u), 0)
            for v in selected[:i]:
                self.assertEqual(pair(u, v), 0)

        rest = orbit(cut(n, selected), 2*a+1)
        self.assertEqual(rest, [cut(u, selected) for u in full])
        self.assertEqual(pair(rest[0], rest[0]), F(2*a-k, 2*a))
        for u in rest:
            for v in selected:
                self.assertEqual(pair(u, v), 0)
        # Both spaces are invariant. Inclusion, orthogonality and the
        # ranks identify the entire complement inside the original orbit.
        self.assertEqual(rank(full + rest), 2*a)
        self.assertEqual(rank(rest[:2*a-k]), 2*a-k)
        self.assertEqual(rank(rest), 2*a-k)
        for u in rest[:2*a-k]:
            for v in rest[:2*a-k]:
                self.assertEqual(pair(action(u), v), pair(u, action(v)))
        return rest

    def test_two_steps(self):
        # Keep the two irrational signs together. Their joint span has
        # a rational basis consisting of a position and its response.
        x, y = trial(2, 1), trial(2, 5)
        signs = [add(x, h, action(x)) for h in (1, -1)]
        for h, u in zip((1, -1), signs, strict=True):
            self.assertEqual(action(u), tuple(h*t for t in u))
        self.assertEqual(action(action(y)), tuple(5*t for t in y))
        blocks = [[signs[0]], [signs[1]], [y, action(y)]]
        for mask in product((False, True), repeat=3):
            with self.subTest(mask=mask):
                chosen = [u for keep, block in zip(mask, blocks, strict=True) if keep
                          for u in block]
                self.check_complement(2, chosen)

    def test_wrong_sign_passes_position_and_mass_checks(self):
        x, n = trial(2, 1), midpoint(2)
        plus, minus = (add(x, h, action(x)) for h in (1, -1))
        good, bad = cut(n, [plus]), cut(n, [minus])
        self.assertEqual(good[:4], bad[:4])
        self.assertEqual(pair(good, good), pair(bad, bad))
        self.assertEqual(pair(n, good), pair(n, bad))
        self.assertEqual(rank(orbit(bad, 5)), 3)
        self.assertEqual(pair(good, plus), 0)
        self.assertNotEqual(pair(bad, plus), 0)
        self.assertNotEqual(good[4:], bad[4:])

    def test_seventh_power_without_new_roots(self):
        # The old pair at ±sqrt(3) spans x and its response.
        x = trial(7, 3)
        self.assertEqual(action(action(x)), tuple(3*t for t in x))
        rest = self.check_complement(7, [x, action(x)])
        self.assertEqual(rank(rest[::2]), 6)
        self.assertEqual(rank(rest[1::2]), 6)
        self.assertTrue(all(not any(u[14:]) for u in rest[::2]))
        self.assertNotEqual(pair(rest[1], rest[1]), 0)

        # Recover the residual independently from the walk factor
        # q(X) = X^6 - 14 X^4 + 56 X^2 - 56, with X = 3 - T^2.
        def shifted(u):
            return add(tuple(3*t for t in u), -1, action(action(u)))

        def factor(u):
            v = u
            for c in (-14, 56, -56):
                v = add(shifted(shifted(v)), c, u)
            return v

        n = midpoint(7)
        self.assertEqual(add(n, F(1, 56), factor(n)), rest[0])
        self.assertEqual(factor(rest[0]), (0,)*28)


if __name__ == "__main__":
    unittest.main()
