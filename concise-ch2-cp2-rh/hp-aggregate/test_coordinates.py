"""Exact signed projections for two copies of 1+i. No numbers enter Lean."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
import unittest


@dataclass(frozen=True)
class Scalar:
    """Coefficients in the real basis 1, sqrt(5)."""
    a: F
    b: F = F(0)

    def __add__(self, other):
        return Scalar(self.a + other.a, self.b + other.b)

    def __sub__(self, other):
        return Scalar(self.a - other.a, self.b - other.b)

    def __mul__(self, other):
        return Scalar(self.a*other.a + 5*self.b*other.b, self.a*other.b + self.b*other.a)

    def __truediv__(self, other):
        p = self * Scalar(other.a, -other.b)
        d = other.a**2 - 5*other.b**2
        return Scalar(F(p.a, d), F(p.b, d))


ZERO, ONE = Scalar(0), Scalar(1)
SIGNS = (ONE, Scalar(-1), Scalar(0, 1), Scalar(0, -1))
# Coordinates have the common phase and scale (1+i)^(2-k) removed.
# The input starts at k=0 and the response starts at k=1.
WEIGHTS = tuple(Scalar(F(2)**(2-k)) for k in (0, 1, 2, 3, 1, 2, 3, 4))
MIDPOINT = (ZERO, ZERO, ONE, ZERO, ZERO, ZERO, ZERO, ZERO)


def pair(u, v):
    return sum((w*x*y for w, x, y in zip(WEIGHTS, u, v, strict=True)), ZERO)


def combine(columns):
    return tuple(sum((c[j] for c in columns), ZERO) for j in range(8))


def times(a, u):
    return tuple(a*x for x in u)


def action(u):
    """Weighted adjoint on responses and the old discrepancy on positions."""
    x, r = u[:4] + (ZERO,), u[4:]
    back = (ZERO,) + tuple(r[i-1] - r[i] for i in range(1, 4))
    return back + tuple(x[i+1] - Scalar(2)*x[i] for i in range(4))


class Aggregate(unittest.TestCase):
    def lifted(self, h):
        # The trace is x^2-4 with x=z+3. Run the second column twice.
        x = Scalar(3) - h*h
        self.assertEqual(x*x, Scalar(4))
        positions = [ZERO, ONE]
        for _ in range(3):
            positions.append(x*positions[-1] - Scalar(2)*positions[-2])
        response = [positions[j+1] - Scalar(2)*positions[j] for j in range(4)]
        self.assertEqual((positions[-1], response[-1]), (ZERO, Scalar(-4)))
        u = tuple(positions[:-1]) + tuple(r/h for r in response)
        self.assertEqual(action(u), times(h, u))
        return u

    def setUp(self):
        self.modes = [self.lifted(h) for h in SIGNS]
        self.parts = [times(pair(MIDPOINT, u) / pair(u, u), u) for u in self.modes]

    def test_all_subsets(self):
        for bits in product((False, True), repeat=4):
            with self.subTest(bits=bits):
                k = sum(bits)
                total = combine([p for p, keep in zip(self.parts, bits, strict=True) if keep])
                residual = tuple(a-b for a, b in zip(MIDPOINT, total, strict=True))
                self.assertEqual(pair(total, total), pair(total, MIDPOINT))
                self.assertEqual(pair(total, MIDPOINT), Scalar(F(k, 4)))
                self.assertEqual(pair(residual, residual), Scalar(F(4-k, 4)))
                self.assertEqual(pair(total, residual), ZERO)
                self.assertEqual(total == MIDPOINT, k == 4)
                for u, keep in zip(self.modes, bits, strict=True):
                    seen = pair(MIDPOINT, u)
                    self.assertNotEqual(seen, ZERO)
                    self.assertEqual(pair(total, u), seen if keep else ZERO)
                    self.assertEqual(pair(residual, u), ZERO if keep else seen)

    def test_duplicate_in_place_of_opposite_sign(self):
        # The midpoint alone cannot see that +sqrt(5) was counted twice.
        wrong = combine([self.parts[i] for i in (0, 1, 2, 2)])
        self.assertEqual(pair(wrong, MIDPOINT), ONE)
        self.assertEqual(wrong[:4], MIDPOINT[:4])
        self.assertNotEqual(wrong[4:], MIDPOINT[4:])
        self.assertEqual(pair(wrong, self.modes[3]), ZERO)
        self.assertEqual(pair(wrong, wrong), Scalar(F(3, 2)))
        gap = tuple(a-b for a, b in zip(MIDPOINT, wrong, strict=True))
        self.assertEqual(pair(gap, gap), Scalar(F(1, 2)))


if __name__ == "__main__":
    unittest.main()
