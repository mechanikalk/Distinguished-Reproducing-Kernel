"""Exact finite examples for signed support comparisons, separate from Lean."""
from functools import lru_cache
from itertools import accumulate
from math import gcd
from pathlib import Path
from runpy import run_path
import unittest


general = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
CURVE = (-1, 1)


@lru_cache(None)
def layers(curve):
    return tuple(general["layers"](*curve))


def inside(d, t):
    """Every prime factor of d divides t, with arbitrary multiplicity in d."""
    while (part := gcd(d, t)) != 1:
        d //= part
    return d == 1


def anchored(row, t):
    n = len(row) - 1
    return (0,) + tuple(row[d] if inside(d, n*t) else 0 for d in range(1, n+1))


def scans(row):
    """Read both running sums, then compute the middle scan independently."""
    n = len(row) - 1
    value = sum(accumulate(row))
    weights = [0]*(n+1)
    for k in range(1, n+1):
        weights[k] = k - sum(weights[d]*row[k//d] for d in range(1, k) if k % d == 0)
    middle = sum(weights[p]*sum((n+1-p*d)*row[d] for d in range(1, n//p+1))
                 for p in range(2, n))
    return value, middle, weights


class SignedTotals(unittest.TestCase):
    def compare(self, curve, depth, extra, n, m, first, expected):
        """Check the common weight, every smaller multiplier and both signs."""
        r = 1 if extra is None else extra * general["omitted"](*curve)
        self.assertEqual(gcd(n, r), 1)
        base, later = (g[:n+1] for g in layers(curve)[depth:depth+2])
        row = tuple(x if gcd(d, r) == 1 else 0 for d, x in enumerate(base))
        x, middle, weights = scans(row)
        w, v = scans(base)[2], scans(later)[2]
        self.assertEqual((x, middle, w[n], v[n]), expected)
        self.assertGreater(m*abs(x), n*n)
        for a in (w[n], v[n]):
            self.assertLessEqual(m, a)
            self.assertLessEqual(m*a, n*n)
        gap = sum(v[d] for d in range(1, n) if n % d == 0)
        self.assertEqual(w[n] - v[n], gap)
        if n in general["PRIMES"]:
            self.assertEqual(gap, 1)
        else:
            self.assertGreaterEqual(gap, m+1)
        j = m if x > 0 else -m
        index = sum(d*(n+1-d) for d in range(1, n+1))
        self.assertEqual(x + middle + weights[n], index)
        seen = {}
        for t in range(1, first+1):
            part = anchored(row, t)
            y, other, local = scans(part)
            for d in range(1, n+1):
                if n % d == 0:
                    self.assertEqual(w[d], weights[d])
                    self.assertEqual(local[d], weights[d])
            self.assertEqual(y + other + local[n], index)
            self.assertEqual(x-y, other-middle)
            if t < first:
                self.assertLess(j*y, j*x)
                self.assertLess(j*middle, j*other)
            else:
                self.assertGreaterEqual(j*y, j*x)
                self.assertGreaterEqual(j*middle, j*other)
            seen[t] = (y, other)
        selected = anchored(row, first)
        for p in general["PRIMES"]:
            if first % p:
                continue
            s = first//p
            self.assertEqual(gcd(p, r*n*s), 1)
            loss = sum((n+1-d)*selected[d] for d in range(p, n+1, p))
            self.assertEqual(seen[first][0] - seen[s][0], loss)
            base = anchored(row, s)
            stride = sum((n+1-p*d)*base[d] for d in range(1, n//p+1))
            square = sum((n+1-d)*selected[d] for d in range(p*p, n+1, p*p))
            self.assertEqual(loss, row[p]*stride + square)
            self.assertGreater(j*(x - seen[s][0]), 0)
            self.assertLessEqual(j*(x - seen[s][0]), j*loss)
            # Include every replacement below p, also composite and repeated ones.
            for u in range(1, p):
                change = seen[u*s][0] - seen[s][0]
                self.assertLess(j*change, j*(x - seen[s][0]))
        return row, seen

    def test_three_distinct_first_crossings(self):
        # At depth zero the mask already vanishes on its excluded multiples.
        n, m = 17, 9
        row, seen = self.compare(CURVE, 0, 1, n, m, 455, (-60, 1016, 13, 12))
        self.assertEqual(row, layers(CURVE)[0][:n+1])
        absolute = next(t for t, (y, _) in seen.items() if m*abs(y) > n*n)
        negative = next(t for t, (y, _) in seen.items() if -m*y > n*n)
        self.assertEqual((absolute, seen[absolute]), (11, (35, 921)))
        self.assertEqual((negative, seen[negative]), (35, (-49, 1005)))
        self.assertEqual(seen[35*13], (-74, 1030))
        self.assertEqual(seen[35*11], (-35, 991))
        self.assertEqual(seen[35*13][0]-seen[35][0], 5*row[13])
        self.assertEqual(seen[35*11][0]-seen[35][0], 7*row[11])
        self.assertEqual((row[13], row[11]), (-5, 2))

    def test_marked_prime_exchange_at_depth_one(self):
        n, m = 19, 10
        row, seen = self.compare(CURVE, 1, 17, n, m, 91, (-37, 1347, 20, 19))
        self.assertEqual(next(t for t, (y, _) in seen.items() if m*abs(y) > n*n), 11)
        self.assertEqual(seen[11][0], 45)
        self.assertEqual(next(t for t, (y, _) in seen.items() if -m*y > n*n), 91)
        self.assertEqual(seen[7], (-21, 1331))
        self.assertEqual(seen[7*13], (-49, 1359))
        self.assertEqual(seen[7*11], (6, 1304))
        for p in (11, 13):
            self.assertLess(n, 2*p)
            cells = {(x, y) for x in range(p) for y in range(p)
                     if general["error"](*CURVE, x, y) % p == 0}
            self.assertIn((0, 1), cells)
            cells.remove((0, 1))
            self.assertEqual(row[p], p-len(cells))
            self.assertEqual(seen[7*p][0] - seen[7][0], (n+1-p)*(p-len(cells)))
        self.assertEqual((row[13], row[11]), (-4, 3))
        self.assertEqual(seen[91][0]-seen[77][0], -4*7 - 3*9)
        self.assertEqual(seen[77][1]-seen[91][1], -55)

    def test_two_prime_exchange_and_positive_orientation(self):
        n, m = 29, 22
        row, seen = self.compare((0, 1), 1, 1, n, m, 247, (155, 4312, 28, 27))
        self.assertEqual(next(t for t, (y, _) in seen.items() if m*abs(y) > n*n), 7)
        self.assertEqual(seen[7][0], -39)
        # Replace 13 and 19 by 11 and 17. Mixed products exceed n.
        self.assertEqual(seen[13*19], (180, 4287))
        self.assertEqual(seen[11*17], (62, 4405))
        self.assertEqual(seen[11*19], (148, 4319))
        self.assertEqual(seen[13*17], (94, 4373))
        self.assertEqual((row[13], row[19], row[11], row[17]), (3, 9, 1, 1))
        for a in (11, 13):
            for b in (17, 19):
                self.assertEqual(seen[a*b][0] - seen[1][0],
                                 (n+1-a)*row[a] + (n+1-b)*row[b])
        self.assertEqual(seen[247][0]-seen[187][0], seen[187][1]-seen[247][1])

    def test_vanishing_prime_is_essential(self):
        # The original depth-zero row has no excluded nonzero terms.
        n, m = 31, 6
        row, seen = self.compare((0, -2), 0, 1, n, m, 1235, (-161, 5590, 27, 26))
        self.assertEqual(row, layers((0, -2))[0][:n+1])
        self.assertEqual((row[5], row[25]), (0, -5))
        self.assertEqual(seen[1235], (-186, 5615))
        self.assertEqual(seen[1235//5], (-151, 5580))
        self.assertEqual(seen[1235][0] - seen[1235//5][0], (n+1-25)*row[25])
        self.assertLessEqual(151*m, n*n)
        self.assertLess(n*n, 161*m)
        self.check_small_supports(row, m, 155)

    def check_small_supports(self, row, m, expected):
        # All positive multipliers through n², before adjoining factors of n.
        n = len(row)-1
        maximum = max(abs(sum((n+1-d)*row[d] for d in range(1, n+1) if inside(d, t)))
                      for t in range(1, n*n+1))
        self.assertEqual(maximum, expected)
        self.assertLessEqual(m*maximum, n*n)

    def test_unrestricted_first_layer(self):
        n, m = 83, 17
        row, seen = self.compare((0, 8), 1, None, n, m, 95, (-425, 99113, 82, 81))
        self.assertEqual(row, layers((0, 8))[1][:n+1])
        self.assertEqual(seen[1], (84, 98604))
        self.assertEqual(seen[2], (462, 98226))
        self.assertGreater(m*462, n*n)
        self.assertEqual(seen[19], (-371, 99059))
        self.assertEqual(seen[95], (-528, 99216))
        self.assertEqual(row[5], 1)
        self.assertEqual(row[25], -4)
        self.assertEqual(seen[95][0]-seen[19][0], 79 - 4*59)
        self.assertGreater(-425-seen[19][0], seen[95][0]-seen[19][0])
        self.assertLess(-425-seen[19][0], 0)

    def test_free_position_and_square_reversal(self):
        # BYjStart supplies the free abscissa -7/4 on this curve.
        # At depth one the omitted row can differ from the original.
        for n, whole, readings, maximum, full, expected in (
            (29, 80, (-121, 4588, 28, 27), 117, -133, 5),
            (31, 71, (-146, 5568, 34, 33), 136, -157, -1),
        ):
            m, first = 7, 7*13*19
            row, seen = self.compare((0, 8), 1, 11*17, n, m, first, readings)
            self.assertEqual(scans(layers((0, 8))[1][:n+1])[0], whole)
            self.assertLess(m*abs(whole), n*n)
            self.check_small_supports(row, m, maximum)
            self.assertGreater(first, n*n)
            self.assertEqual(seen[first][0], full)
            for p in (5, 7, 13, 19):
                cells = {(x,y) for x in range(p) for y in range(p)
                         if general["error"](0, 8, x, y) % p == 0}
                mark = (-7*pow(4, -1, p) % p, 13*pow(8, -1, p) % p)
                self.assertIn(mark, cells)
                self.assertEqual(row[p], p-len(cells - {mark}))
                # The other mark is dependent in BYjStart. Only the position sum separates them.
                other = (-2 % p, 0)
                self.assertIn(other, cells)
                self.assertEqual(row[p], p-len(cells - {other}))
                def position_sum(remaining):
                    return sum(1+x+p*y for x,y in remaining)
                self.assertNotEqual(position_sum(cells - {mark}), position_sum(cells - {other}))
            self.assertEqual((row[5], row[25]), (1, -4))
            for p in (7, 13, 19):
                s = first//p
                change = seen[5*s][0] - seen[s][0]
                self.assertEqual(change, expected)
                self.assertEqual(change, (n+1-5)*row[5] + (n+1-25)*row[25])
                self.assertGreater(seen[5*s][0], readings[0])
                self.assertLessEqual(seen[first][0], readings[0])

    def test_exact_contact_is_accepted(self):
        _, seen = self.compare((0, 1), 1, 23, 29, 22, 209, (148, 4319, 28, 27))
        self.assertEqual(seen[209], (148, 4319))

    def test_composite_endpoint_and_mixed_terms(self):
        row, seen = self.compare(CURVE, 0, 1, 65, 8, 29, (-548, 48327, 126, 102))
        self.assertEqual((row[25], row[65]), (-1, 10))
        self.assertEqual(seen[1], (-353, 48132))
        self.assertEqual(seen[29], (-612, 48391))
        # A multiple beyond the first now contributes to the change at 7.
        self.assertEqual(seen[7][0]-seen[1][0], 59*row[7]+31*row[35]+17*row[49])
        self.assertNotEqual(seen[7][0]-seen[1][0], 59*row[7])


if __name__ == "__main__":
    unittest.main()
