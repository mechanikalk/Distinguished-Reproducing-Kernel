"""Small independent arithmetic checks. They supply no premises to Lean."""
from itertools import accumulate
from math import gcd
from pathlib import Path
from runpy import run_path
import unittest

signed = run_path(str(Path(__file__).resolve().parents[1] / "bsd-signed-support/test_signed_totals.py"))
layers, scans = signed["layers"], signed["scans"]
anchored, inside = signed["anchored"], signed["inside"]
general = signed["general"]
CURVE = (0, 8)


class FullTotals(unittest.TestCase):
    def test_actual_first_multiplier(self):
        # Prime and composite endpoints at the same scale on the same row.
        for n, target, prior, at, w, v, parts in [
            (97, -754, -723, -1120, 82, 81, (-700, -567, -1127)),
            (99, -767, -722, -952, 60, 36, (-230, -1206, -1470)),
        ]:
            with self.subTest(n=n):
                row = layers(CURVE)[1][:n+1]
                full, middle, weights = scans(row)
                later, next_middle, next_weights = scans(layers(CURVE)[2][:n+1])
                self.assertEqual(later-full, middle-next_middle+w-v)
                if n == 97:
                    self.assertEqual((later, middle, next_middle), (8833, 157521, 147935))
                self.assertEqual((full, weights[n], next_weights[n]), (target, w, v))
                self.assertEqual(w-v, sum(next_weights[d] for d in range(1, n) if n % d == 0))
                self.assertEqual(w-v, 1 if n == 97 else 24)
                self.assertTrue(13 <= v <= w and 13*w <= n*n < -13*full)
                values = {}
                for t in range(1, 267):
                    part = anchored(row, t)
                    y, rest, local = scans(part)
                    self.assertEqual(local[n], w)
                    self.assertEqual(rest-middle, full-y)
                    self.assertEqual(y, sum((n+1-d)*part[d] for d in range(1, n+1)))
                    values[t] = y
                self.assertEqual(min(values[t] for t in range(1, 266)), prior)
                self.assertEqual(values[266], at)
                self.assertTrue(at <= full < prior)
                kept = anchored(row, 266)
                for p, loss in zip((2, 7, 19), parts):
                    a = 266//p
                    self.assertEqual(gcd(p, n*a), 1)
                    self.assertEqual(at-values[a], loss)
                    self.assertEqual(sum((n+1-d)*kept[d] for d in range(p, n+1, p)), loss)
                    for q in general["PRIMES"]:
                        if q >= p:
                            break
                        if (n*a) % q:
                            self.assertLess(at, full)
                            self.assertLess(full, values[q*a])

    def test_masked_prime_reappears(self):
        self.assertEqual(general["omitted"](*CURVE) % 2, 0)
        for depth, row in enumerate(layers(CURVE)):
            self.assertEqual(row[2], depth)
            self.assertEqual(row[4], depth*(depth+1)//2)
        row = layers(CURVE)[1][:98]
        part = anchored(row, 266)
        self.assertEqual(part[2], 1)
        self.assertEqual(sum((98-d)*part[d] for d in range(4, 98, 4)), -124)
        self.assertEqual(scans(part)[0]-scans(anchored(row, 133))[0], -700)

    def test_support_erasure_all_powers(self):
        for t in (1, 2, 2**6*7*19, 266, 3**4*7**2, 97*266):
            for p in (2, 3, 5, 7, 19, 97):
                u = t
                while u % p == 0:
                    u //= p
                for d in range(1, 151):
                    self.assertEqual(inside(d, u), inside(d, t) and d % p != 0)

    def test_fresh_part_for_every_r(self):
        # Here k=0. Test the implication at k=1 also on a larger prime product.
        for n, t, k in [(97, 266, 0), (99, 266, 0), (97, 266*41, 1), (99, 266*41, 1)]:
            self.assertGreater(t, n**(k+1))
            for r in range(1, n+1):
                b = gcd(r, t)
                a = t//b
                factors = [p for p in general["PRIMES"] if a % p == 0]
                self.assertTrue(a > n**k and len(factors) > k)
                self.assertEqual(factors, [p for p in general["PRIMES"] if t % p == 0 and r % p])
                self.assertEqual(gcd(a, r), 1)

    def test_entry_read_from_supported_sums(self):
        for curve in [CURVE, (-1, 1), (0, -2)]:
            for row in layers(curve):
                for n in range(1, 101):
                    prefix = list(accumulate(anchored(row[:n+1], 1)))
                    self.assertEqual(prefix[-1]-prefix[-2], row[n])


if __name__ == "__main__":
    unittest.main()
