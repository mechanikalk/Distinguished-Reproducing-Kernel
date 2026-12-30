"""Exact checks using the existing companion polynomials."""
from itertools import product
from math import prod
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from test_continuants import NORMS, add, companion, transfer


def cleared_trace(coefficients, a, b, unit):
    """Evaluate at ((a+ib)/unit)^2 with a common positive denominator."""
    u, v = a*a - b*b, 2*a*b
    x, y, denominator = coefficients[-1], 0, 1
    for c in reversed(coefficients[:-1]):
        denominator *= unit*unit
        x, y = x*u - y*v + c*denominator, x*v + y*u
    return x, y, denominator


def satisfies_radius(trace, endpoint_norm, a, b, unit):
    x, y, denominator = cleared_trace(trace, a, b, unit)
    # Compare 3 - N(d) - N(trace)/(1+D) to 2 sqrt(2) without rounding.
    scale = (1 + endpoint_norm)*denominator**2
    difference = (3*unit**2 - a*a - b*b)*scale - (x*x + y*y)*unit**2
    return difference <= 0 or difference**2 <= 8*(unit**2*scale)**2


class TraceRadius(unittest.TestCase):
    def test_prime_paths(self):
        for length in range(6):
            for word in product(NORMS, repeat=length):
                u, _, _, v = companion(word)
                trace = add(u, v)
                _, flux, determinant = transfer(word)
                self.assertEqual(trace, flux)
                self.assertEqual(determinant, (prod(word),))
                self.assertEqual(trace[0], 1 + prod(word))
                for a, b in product(range(-4, 5), range(-7, 8)):
                    self.assertTrue(satisfies_radius(trace, prod(word), a, b, 16),
                                    (word, a, b))

    def test_unit_is_not_a_prime_step(self):
        # An inadmissible norm-one word fails the same bound.
        u, _, _, v = companion((1, 1, 1, 1))
        self.assertFalse(satisfies_radius(add(u, v), 1, 0, 25, 64))


if __name__ == "__main__":
    unittest.main()
