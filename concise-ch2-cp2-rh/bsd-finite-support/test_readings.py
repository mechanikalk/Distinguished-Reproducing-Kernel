"""Examples using the original rows. No numerical data are supplied to Lean."""
from math import gcd
from pathlib import Path
from runpy import run_path
import unittest

rows = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
layers, full, totals = (rows[name] for name in ("layers", "full", "totals"))


def inside(t, n):
    """Test all prime factors, allowing repeated powers."""
    while n > 1:
        d = gcd(t, n)
        if d == 1:
            return False
        n //= d
    return n == 1


def split(t, g):
    keep = tuple(x if inside(t, n) else 0 for n, x in enumerate(g))
    return keep, tuple(x-y for x, y in zip(g, keep))


class Support(unittest.TestCase):
    def test_mixed_index(self):
        f, h = layers(-1, 1)[:2]
        s, r = split(5, f)
        v, w = full(s), full(r)
        self.assertEqual([(i, x) for i, x in enumerate(s[:36]) if x],
                         [(1, 1), (5, -2), (25, -1)])
        self.assertEqual((f[7], f[35], r[35]), (-4, 8, 8))
        self.assertEqual((v[7], w[7], h[7]), (1, -4, -3))
        self.assertEqual((v[35], w[35], h[35]), (-1, 4, 3))
        self.assertEqual(totals(s)[35], -38)
        self.assertEqual((totals(v)[35], totals(w)[35], totals(h)[35]), (395, -387, 8))
        self.assertEqual(split(5, h)[1][7], -3)

    def test_same_layer(self):
        for a, b in rows["CURVES"]:
            table = layers(a, b)
            for i in rows["DEPTHS"]:
                for t in (1, 5, 25, 35, 385):
                    g = table[i]
                    v, w = split(t, g)
                    for j in range(4):
                        h = table[i+j]
                        key = a, b, i, t, j
                        self.assertEqual(tuple(x+y for x, y in zip(v, w)), h, key)
                        tv, tw = totals(v), totals(w)
                        self.assertEqual(tuple(x+y for x, y in zip(tv, tw)), totals(h), key)
                        for p in rows["PRIMES"]:
                            if t % p:
                                self.assertEqual((tv[p]-2*tv[p-1]+tv[p-2],
                                                  tw[p]-2*tw[p-1]+tw[p-2]),
                                                 (j, g[p]), (*key, p))
                        v, w = full(v), full(w)

    def test_covered_prefix(self):
        for a, b in rows["CURVES"]:
            for g in layers(a, b)[:3]:
                t = 1
                for n in range(1, 61):
                    t *= n
                    s, r = split(t, g[:n+1])
                    self.assertEqual(totals(s), totals(g[:n+1]))
                    self.assertFalse(any(totals(r)))


if __name__ == "__main__":
    unittest.main()
