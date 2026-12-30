"""Exact finite checks. The Lean proof does not import these computations."""
from itertools import accumulate
from math import isqrt
from pathlib import Path
from runpy import run_path
import unittest


readings = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
LIMIT = readings["LIMIT"]
layers = readings["layers"]


class Windows(unittest.TestCase):
    def test_signs_between_squares(self):
        row = layers(0, 8)[0]
        # Compute the weights directly on the original, unshifted coefficient.
        def weighted(n):
            return sum((n+1-d)*row[d] for d in range(1, n+1))

        indices = (400, 403, 441)
        self.assertEqual([weighted(n) for n in indices], [-6232, -6533, -7653])
        self.assertEqual([25*abs(weighted(n)) - n*n for n in indices], [-4200, 916, -3156])

    def test_window_and_endpoints(self):
        for A, B in readings["CURVES"]:
            for depth, row in enumerate(layers(A, B)[:4]):
                first = tuple(accumulate(row))
                total = readings["totals"](row)
                for r in range(1, isqrt(LIMIT)):
                    start, end = r*r, (r+1)**2
                    length = end-start
                    self.assertLessEqual(length*length, 4*end)
                    error = 0
                    with self.subTest(A=A, B=B, depth=depth, r=r):
                        for j in range(1, length+1):
                            error += (length+1-j)*row[start+j]
                        self.assertEqual(total[end], total[start]+length*first[start]+error)
                        change = remainder = 0
                        for j in range(1, length+1):
                            change += row[start+j]
                            remainder += change
                            self.assertEqual(first[start+j]-first[start], change)
                            self.assertEqual(length*total[start+j],
                                             (length-j)*total[start]+j*total[end]
                                             + length*remainder-j*error)

    def test_quotient_cost(self):
        for n in range(LIMIT+1):
            cost = [0] + [(n//d)*isqrt(n//d) for d in range(1, n+1)]
            self.assertLessEqual(sum(cost), 6*n*isqrt(n))
            for i in range(4, n+1):
                self.assertLessEqual(8*cost[i], cost[i//4])

    def test_first_scan_in_both_directions(self):
        for A, B in readings["CURVES"]:
            rows = layers(A, B)
            for depth in range(3):
                prev = tuple(accumulate(rows[depth]))
                after = tuple(accumulate(rows[depth+1]))
                for n in range(1, LIMIT+1):
                    self.assertEqual(sum(prev[n//d] for d in range(1, n+1)), after[n])
                    self.assertLessEqual(abs(prev[n]), sum(abs(after[n//d]) for d in range(1, n+1)))


if __name__ == "__main__":
    unittest.main()
