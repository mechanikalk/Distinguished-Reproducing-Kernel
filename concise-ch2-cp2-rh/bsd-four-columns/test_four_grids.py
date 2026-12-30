"""Finite checks of the four coefficient scans and their original signed totals."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import factorial, prod
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "bsd-column-pairs"))
try:
    from test_residues import general, traces
    from test_totals import divisor, stride, total
finally:
    sys.path.pop(0)


def evaluate(row, x):
    a, b, c, d = row
    return ((a*x + b)*x + c)*x + d


@lru_cache(None)
def grid(p):
    """Keep all coefficient tuples, including zero leading terms and singular cubics."""
    roots = Counter(y*y % p for y in range(p))
    sign = [1 - roots[j] for j in range(p)]
    return {row: tuple(sign[evaluate(row, x) % p] for x in range(p))
            for row in product(range(p), repeat=4)}


def orbit(a, b, q, h, t, p):
    k = a*q**3*t**4
    return tuple(v % p for v in
                 (q, 3*q*h, 3*q*h*h + k, (q*h*h + k)*h + b*q**4*t**6))


class Grids(unittest.TestCase):
    def test_one_moving_column(self):
        for p in (2, 3, 5, 7):
            rows = grid(p)
            for x, y, z in combinations_with_replacement(range(p), 3):
                delta = (1, -x-y-z, x*y+y*z+z*x, -x*y*z)
                for i in range(p):
                    self.assertEqual(evaluate(delta, i), (i-x)*(i-y)*(i-z))
                    if i in (x, y, z):
                        continue
                    for base in ((1, 0, -1, 1), (0, 0, 0, 1)):
                        line = [tuple((a+t*b) % p for a, b in zip(base, delta))
                                for t in range(p)]
                        fixed = {(rows[row][x], rows[row][y], rows[row][z]) for row in line}
                        self.assertEqual(len(fixed), 1)
                        self.assertEqual({evaluate(row, i) % p for row in line}, set(range(p)))
                        self.assertEqual(sum(rows[row][i] for row in line), 0)

    def test_four_column_cancellation(self):
        for p in (2, 3, 5, 7):
            values = tuple(grid(p).values())
            expanded = 0
            for x, y, z, i in combinations_with_replacement(range(p), 4):
                counts = Counter((x, y, z, i))
                ways = factorial(4) // prod(factorial(n) for n in counts.values())
                term = sum(row[x]*row[y]*row[z]*row[i] for row in values)
                if 1 in counts.values():
                    self.assertEqual(term, 0, (p, x, y, z, i))
                else:
                    self.assertTrue(0 <= term <= p**4)
                expanded += ways*term
            self.assertEqual(expanded, sum(sum(v)**4 for v in values))

    def test_complete_fourth_moment(self):
        for p in (2, 3, 5, 7, 11, 13):
            rows = grid(p)
            self.assertEqual(len(rows), p**4)
            moment = sum(sum(v)**4 for v in rows.values())
            self.assertLessEqual(moment, 3*p**6)
            # For odd p, a single repeated label has p−1 nonzero readings
            # per p constants. Two different labels vary independently.
            exact = 0 if p == 2 else p**4*(p-1) + 3*p**3*(p-1)**3
            self.assertEqual(moment, exact, p)
            for a, b in product(range(p), repeat=2):
                self.assertEqual(sum(rows[1, 0, a, b]), traces(a, p)[b])
        self.assertEqual(set(grid(2).values()), {(0, 0)})
        self.assertEqual(sum(grid(3)[1, 0, 2, 1]), -3)
        # This short equation is singular modulo five. Its fourth power
        # counts in the grid although its original coefficient is omitted.
        self.assertEqual(general["omitted"](2, 2) % 5, 0)
        self.assertEqual(general["coefficients"](2, 2)[5], 0)
        self.assertEqual(sum(grid(5)[1, 0, 2, 2]), -1)
        self.assertEqual(sum(grid(5)[0, 0, 0, 1]), -5)

    def test_orbit_and_multiplicity(self):
        for p in (5, 7, 11, 13):
            rows = grid(p)
            for a, b in ((-1, 1), (2, -1), (1, 0)):
                if general["omitted"](a, b) % p == 0:
                    continue
                original = rows[1, 0, a % p, b % p]
                copies = Counter()
                for q in range(1, p):
                    for h in range(p):
                        labels = [orbit(a, b, q, h, t, p) for t in range(p)]
                        self.assertLessEqual(max(Counter(r[2] for r in labels).values()), 4)
                        for t, label in enumerate(labels[1:], 1):
                            copies[label] += 1
                            moved = tuple(rows[label][(q*t*t*x-h) % p] for x in range(p))
                            self.assertEqual(moved, original)
                self.assertEqual(sum(copies.values()), p*(p-1)**2)
                self.assertLessEqual(max(copies.values()), 4)
                packed = sum(n*sum(rows[r])**4 for r, n in copies.items())
                self.assertEqual(packed, p*(p-1)**2*sum(original)**4)
                self.assertLessEqual(packed, 4*sum(sum(v)**4 for v in rows.values()))

    def test_original_pointwise(self):
        for a, b in ((-1, 1), (2, -1), (5, -2), (-14, 3), (0, 8)):
            coeff = general["coefficients"](a, b)
            mask = general["omitted"](a, b)
            for p in general["PRIMES"]:
                if mask % p == 0:
                    self.assertEqual(coeff[p], 0)
                    continue
                self.assertLessEqual(coeff[p]**4, 48*p**3, (a, b, p))
                if a % p == 0:
                    self.assertNotEqual(general["omitted"](0, b) % p, 0)
                    self.assertEqual(coeff[p], general["coefficients"](0, b)[p])
                    self.assertLessEqual(coeff[p]**2, 12*p)
        # The axis case occurs even with a nonzero integral linear term.
        self.assertNotEqual(general["omitted"](5, -2) % 5, 0)
        self.assertNotEqual(general["omitted"](-14, 3) % 7, 0)

    def test_same_last_prime_for_both_lists(self):
        # Select from ALL primes before inspecting the mask or the marks.
        # At every retained p the two signs over x=-1 give separate cells.
        a, b, end = -1, 1, 240
        h = general["omitted"](a, b)
        original = general["coefficients"](a, b)[:end+1]
        row = divisor(divisor(original))
        fixed = total(row)
        missed, samples = [], {}
        for n in range(5, end+1):
            p = max(q for q in general["PRIMES"] if q <= n)
            if not h % p:
                missed.append(n)
                continue
            unmoved = total(divisor(divisor([v if d % p else 0
                                              for d, v in enumerate(original)])))
            first, second = stride(row, p), stride(row, p*p)
            # Count with the original cubic, not by reading off the coefficient.
            cells = {(x, y) for x in range(p) for y in range(p)
                     if general["error"](a, b, x, y) % p == 0}
            left, right = {(p-1, 1)}, {(p-1, p-1)}
            self.assertTrue(left | right <= cells)

            def read(marks, j):
                c = len(cells - marks)
                return fixed[j] - (p-c-2)*first[j] + p*second[j]

            for other, intersection in ((right, 0), (left, 1)):
                both = left | other
                self.assertEqual(read(set(), p) - read(both, p), 2-intersection)
                self.assertEqual(read(both, n), unmoved[n] + intersection*first[n])
                self.assertEqual(read(set(), n) + read(both, n) - read(left, n)
                                 - read(other, n), intersection*first[n])
            samples[n] = p, fixed[n], read(left | right, n), read(left, n)
        self.assertEqual(missed, list(range(23, 29)))
        self.assertEqual(samples[5], (5, 25, 27, 28))
        self.assertEqual(samples[11], (11, 116, 114, 115))
        self.assertEqual(samples[36], (31, 1111, 1129, 1135))
        self.assertEqual(samples[210], (199, 34659, 34779, 34791))

    def test_moving_prime_totals(self):
        end = 240
        for a, b in ((-1, 1), (5, -2)):
            mask = general["omitted"](a, b)
            primes = [p for p in general["PRIMES"] if p <= end and mask % p]
            layers = [v[:end+1] for v in general["layers"](a, b)]
            omitted = {p: tuple(x if n % p else 0 for n, x in enumerate(layers[0]))
                       for p in primes}
            for depth, row in enumerate(layers):
                fixed = total(row)
                filtered = {p: total(v) for p, v in omitted.items()}
                for p in primes:
                    coeff = layers[0][p]
                    self.assertEqual(row[p], coeff + depth)
                    first, second = stride(row, p), stride(row, p*p)
                    self.assertEqual(filtered[p], tuple(x-coeff*y+p*z
                                     for x, y, z in zip(fixed, first, second)))
                radius = 0
                checked = 0
                for n in range(1, end+1):
                    p = next((q for q in reversed(primes) if q <= n), None)
                    if p and radius*(abs(layers[0][p])+1) <= p:
                        self.assertLessEqual(abs(fixed[n]-filtered[p][n]), n*n)
                        checked += 1
                    radius = max(radius, (abs(fixed[n])+n*n-1)//(n*n))
                if depth <= 1:
                    self.assertGreater(checked, 100)
                omitted = {p: divisor(v) for p, v in omitted.items()}


if __name__ == "__main__":
    unittest.main()
