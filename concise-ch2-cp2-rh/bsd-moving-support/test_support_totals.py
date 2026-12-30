"""Finite checks on the original signed readings. No cutoffs here are inputs to Lean."""
from functools import lru_cache
from itertools import accumulate, combinations_with_replacement
from math import gcd, prod
from pathlib import Path
from runpy import run_path
import unittest


general = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
END = 350
PRIMES = tuple(p for p in general["PRIMES"] if p <= END)
CURVE = (-1, 1)


@lru_cache(None)
def layers(curve):
    return tuple(row[:END+1] for row in general["layers"](*curve))


@lru_cache(None)
def inside(t):
    """BFsInside on positive indices through END. Remove any outside prime's multiples."""
    ok = [False] + [True]*END
    for p in PRIMES:
        if t % p:
            for i in range(p, END+1, p):
                ok[i] = False
    return tuple(ok)


def keep(t, row):
    return tuple(x if yes else 0 for x, yes in zip(row, inside(t)))


def total(row):
    return tuple(accumulate(accumulate(row)))


def spaced(sums, p):
    """Total on multiples of p from totals at the preceding two indices."""
    for n in range(END+1):
        q, r = divmod(n, p)
        yield (r+1)*sums[q] + (p-1-r)*sums[q-1] if q else 0


def divisor(row):
    values = [0]*(END+1)
    for d, x in enumerate(row):
        if x:
            for n in range(d, END+1, d):
                values[n] += x
    return tuple(values)


@lru_cache(None)
def cut_at(curve, i, p, j):
    """Remove p at depth j and perform the remaining i-j divisor passes."""
    row = tuple(x if n % p else 0 for n, x in enumerate(layers(curve)[j]))
    for _ in range(i-j):
        row = divisor(row)
    return row


def restore(row, p, trace=None):
    """Undo one difference, or undo the original filter when a trace is supplied."""
    full = list(row)
    for n in range(p, END+1, p):
        full[n] += full[n//p] if trace is None else trace*full[n//p]
        if trace is not None and n % (p*p) == 0:
            full[n] -= p*full[n//(p*p)]
    return tuple(full)


class MovingTotals(unittest.TestCase):
    def test_support_with_multiplicity(self):
        for j in range(4):
            for moves in combinations_with_replacement(PRIMES[:10], j):
                t = 5*prod(moves)
                self.assertEqual(inside(t), inside(t*t))
                # Generate exactly the indices obtainable by arbitrary repetitions.
                generated = {1}
                for p in set((5, *moves)):
                    for n in tuple(generated):
                        while p*n <= END:
                            n *= p
                            generated.add(n)
                self.assertEqual({n for n, ok in enumerate(inside(t)) if ok}, generated)
        self.assertEqual(inside(5*7), inside(5*5*7))
        self.assertTrue(inside(35)[5**2*7])
        self.assertTrue(inside(35)[5*7**2])
        self.assertFalse(inside(35)[5*7*3])
        self.assertFalse(inside(5)[5*7])

    def test_same_sign_intersection(self):
        for i, x, y, xy in ((0, -2, -4, 8), (1, -1, -3, 3)):
            row = layers(CURVE)[i]
            self.assertEqual((row[5], row[7], row[35]), (x, y, xy))
            unit, left, right, both = [total(keep(t, row)) for t in (1, 5, 7, 35)]
            self.assertEqual((unit[35], left[35], right[35], both[35]),
                             ((35, -38, -81, -146), (35, -18, -52, -102))[i])
            mixed = tuple(b-l-r+u for u, l, r, b in zip(unit, left, right, both))
            self.assertEqual(mixed[:35], (0,)*35)
            self.assertEqual(mixed[35], x*y)
            self.assertEqual(mixed[100], 66*x*y)
            # At 175 the next product 5²·7 has weight one.
            self.assertEqual(mixed[175], 141*x*y + row[25]*y)
            for n in (35, 175, 245, END):
                self.assertEqual(mixed[n], sum((n+1-m)*row[m] for m in range(35, n+1, 35)
                                                if inside(35)[m]))

    def test_restore_at_each_depth(self):
        for curve in (CURVE, (0, 1), (2, -1)):
            h = general["omitted"](*curve)
            rows = layers(curve)
            for p in PRIMES[:10]:
                for q in PRIMES[:10]:
                    t = 5*q*p
                    prior = t
                    while prior % p == 0:
                        prior //= p
                    for i, row in enumerate(rows):
                        key = curve, p, q, i
                        current = keep(t, cut_at(curve, i, p, i))
                        self.assertEqual(current, keep(prior, row), key)
                        for j in reversed(range(i)):
                            restored = restore(current, p)
                            self.assertEqual(restored, keep(t, cut_at(curve, i, p, j)), (*key, j))
                            sums = total(restored)
                            self.assertEqual(total(current), tuple(x-y for x, y in zip(sums, spaced(sums, p))),
                                             (*key, j))
                            current = restored
                        if h % p:
                            a = rows[0][p]
                            restored = restore(current, p, a)
                            self.assertEqual(restored, keep(t, row), key)
                            sums = total(restored)
                            self.assertEqual(total(current), tuple(x-a*y+p*z for x, y, z in
                                             zip(sums, spaced(sums, p), spaced(sums, p*p))), key)
                        else:
                            # A masked prime needs the i differences alone.
                            self.assertEqual(current, keep(t, row), key)
                            self.assertEqual((rows[0][p], row[p]), (0, i))

    def test_masked_motion(self):
        f, g = layers(CURVE)[:2]
        self.assertEqual(general["omitted"](*CURVE), 6*23**2)
        self.assertEqual(24-general["count"](*CURVE, 23), 1)
        self.assertEqual(keep(5, f), keep(5*23, f))
        self.assertEqual((g[23], g[115]), (1, -1))
        self.assertEqual(keep(5*23, g)[115], -1)
        self.assertEqual(keep(5, g)[115], 0)
        self.assertEqual(total(keep(5*23, g))[115] - total(keep(5, g))[115], 92)

    def test_both_transfers(self):
        # Form all three sums independently. At the same endpoint compare
        # 2m on the inside and either partner with m on the other partner.
        examples = {}
        for i, row in enumerate(layers(CURVE)):
            full = total(row)
            for p, q in combinations_with_replacement(PRIMES[:12], 2):
                t = 5*p*q
                left = total(keep(t, row))
                # Every prime exponent through END is below END.bit_length().
                # This second test uses divisibility by a single power of t.
                power = t**END.bit_length()
                right = total(x if n and gcd(n, power) != n else 0 for n, x in enumerate(row))
                self.assertEqual(tuple(u+v for u, v in zip(left, right)), full)
                for n, (x, u, v) in enumerate(zip(full, left, right)):
                    for m in (0, 1, 2, 5):
                        if 2*m*abs(u) > n*n:
                            continue
                        if 2*m*abs(x) <= n*n:
                            self.assertLessEqual(m*abs(v), n*n)
                            if (i, p, q, m, n) == (0, 5, 7, 5, 71):
                                self.assertGreater(2*m*abs(v), n*n)
                                examples["outside"] = x, u, v
                        if 2*m*abs(v) <= n*n:
                            self.assertLessEqual(m*abs(x), n*n)
                            if (i, p, q, m, n) == (0, 5, 7, 5, 38):
                                self.assertGreater(2*m*abs(x), n*n)
                                examples["full"] = x, u, v
        self.assertEqual(examples, {"full": (-256, -140, -116), "outside": (-481, 133, -614)})

    def test_restore_both_radii(self):
        rows = layers(CURVE)
        # Starting radii 2 and 1. At depth four the four differences
        # and the filter can take the larger radius to at most seven.
        mask = general["omitted"](*CURVE)
        many = [p for p in PRIMES if 7*(abs(rows[0][p])+1) <= p and mask % p]
        self.assertGreater(len(many), 50)
        for i, row in enumerate(rows):
            for q in (5, 7, 11, 13, 17, 19):
                current = keep(5*q, row)
                sums = total(current)
                b = 100
                self.assertTrue(all(2*abs(sums[n]) <= 2*n*n for n in range(1, END+1)))
                self.assertTrue(all(2*abs(sums[n]) <= n*n for n in range(b, END+1)))
                for p in many:
                    self.assertTrue(5*q % p)
                    restored = current
                    for j, trace in enumerate([None]*i+[rows[0][p]], start=1):
                        after = restore(restored, p, trace)
                        before_sums, after_sums = total(restored), total(after)
                        for n in range(1, END+1):
                            self.assertLessEqual(2*abs(after_sums[n]-before_sums[n]), n*n)
                            self.assertLessEqual(2*abs(after_sums[n]), (2+j)*n*n)
                            if n >= b:
                                self.assertLessEqual(2*abs(after_sums[n]), (1+j)*n*n)
                        restored = after
                    self.assertEqual(restored, keep(5*p*q, row))

    def test_uniform_pair_cutoff(self):
        # For each depth fix b before either prime. Check every pair
        # from 5 through 43 and each endpoint through END, at precision 4.
        for i, b in enumerate((27, 4, 4, 37, 72)):
            row = layers(CURVE)[i]
            earlier_fails = False
            for p, q in combinations_with_replacement(PRIMES[2:14], 2):
                sums = total(keep(5*p*q, row))
                for n in range(1, END+1):
                    self.assertLessEqual(4*abs(sums[n]), b*n*n)
                    if n >= b:
                        self.assertLessEqual(4*abs(sums[n]), n*n)
                    elif n == b-1 and 4*abs(sums[n]) > n*n:
                        earlier_fails = True
            self.assertTrue(earlier_fails, i)


if __name__ == "__main__":
    unittest.main()
