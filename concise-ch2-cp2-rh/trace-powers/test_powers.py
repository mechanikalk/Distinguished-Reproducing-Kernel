"""Independent finite tests. All computations use integer coefficients."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from test_continuants import NORMS, add, companion, mul, transfer


def edge_value(coeffs):
    """Evaluate at −3+2√2, returning the pair (a,b) for a+b√2."""
    a = b = 0
    for c in reversed(coeffs):
        a, b = c - 3*a + 4*b, 2*a - 3*b
    return a, b


def positive(a, b):
    if a >= 0:
        return (a > 0 or b > 0) if b >= 0 else a*a > 2*b*b
    return b > 0 and 2*b*b > a*a


class PrimePowers(unittest.TestCase):
    def test_power_sum(self):
        for n in NORMS:
            # Power sums of roots of X²−(n+z+1)X+n, without dividing by their difference.
            traces = [(2,), (n + 1, 1)]
            while len(traces) <= 32:
                traces.append(add(mul(traces[1], traces[-1]), mul((-n,), traces[-2])))
            for k, tr in enumerate(traces):
                word = (n,)*k
                u, _, _, g = companion(word)
                self.assertEqual(tr, add(u, g))
                self.assertEqual(tr, transfer(word)[1])
                if 2*k < len(traces):
                    self.assertEqual(traces[2*k], add(mul(tr, tr), (-2*n**k,)))
                if n == 2:
                    # At the repeated root the trace is exactly 2(√2)^k.
                    a = 2 << (k//2)
                    self.assertEqual(edge_value(tr), (0, a) if k % 2 else (a, 0))

    def test_mixed_paths_at_edge(self):
        for length in range(7):
            for word in product(NORMS, repeat=length):
                u, _, _, g = companion(word)
                self.assertTrue(positive(*edge_value(add(u, g))), word)
        # A one-step exact trace zero occurs at a different shift.
        self.assertEqual(transfer((2,))[1], (3, 1))

    def test_precision_index(self):
        # If 2kD ≤ 1 then 4jD ≤ 2j/k. The strict inequality includes j=0.
        for j in range(1025):
            self.assertLess(2*j, 1 << (2*j))


if __name__ == "__main__":
    unittest.main()
