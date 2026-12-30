"""Finite arithmetic controls. No tail estimate or rank conclusion is inferred."""

from pathlib import Path
from runpy import run_path
import unittest


HERE = Path(__file__).resolve().parent
read = run_path(str(HERE / "readings.py"))
corners = run_path(str(HERE / "corners.py"))
CURVES, PRIMES = read["CURVES"], read["PRIMES"]
LIMIT, DEPTHS, ORDERS = read["LIMIT"], read["DEPTHS"], read["ORDERS"]
layers, passes, totals = read["layers"], read["passes"], read["totals"]
faces, difference = read["faces"], read["difference"]
general = read["general"]


class Readings(unittest.TestCase):
    def test_signed_differences(self):
        for curve in CURVES:
            rows = layers(*curve)
            sums = tuple(map(totals, rows))
            for depth in DEPTHS:
                old = rows[depth]
                for j, g, h in passes(old):
                    with self.subTest(curve=curve, depth=depth, order=j):
                        self.assertEqual(g, difference(rows, depth, j))
                        self.assertEqual(totals(g), difference(sums, depth, j))
                        self.assertEqual(tuple(x+y for x, y in zip(old, g)), h)
                        self.assertEqual(totals(h), difference(sums, depth+1, j-1))
                        first = 2**j
                        for row in (g, totals(g)):
                            self.assertEqual(row[:first+1], (0,)*first+(1,))
                    old = g

    def test_last_weights(self):
        # Independent check using just the initial row and ordinary full scans.
        # Begin at p^i, then insert factors missing from the current index.
        from math import factorial
        for curve in CURVES:
            sums = tuple(map(totals, layers(*curve)))
            for depth in DEPTHS:
                diffs = {j: difference(sums, depth, j) for j in ORDERS}
                def verify(m, i, expected):
                    for j in range(i, max(ORDERS)+1):
                        s = diffs[j]
                        self.assertEqual(s[m] - 2*s[m-1] + s[m-2],
                                         expected if j == i else 0, (curve, depth, m, i, j))
                for p in PRIMES:
                    for i in ORDERS:
                        m = p**i
                        if m > LIMIT:
                            break
                        verify(m, i, 1)
                        if i == max(ORDERS):
                            continue
                        for q in PRIMES:
                            if m*q > LIMIT:
                                break
                            if q == p:
                                continue
                            verify(m*q, i+1, i+1)
                            if i+2 > max(ORDERS):
                                continue
                            for r in PRIMES:
                                if m*q*r > LIMIT:
                                    break
                                if r > q and r != p:
                                    verify(m*q*r, i+2, factorial(i+2)//factorial(i))
                # Four distinct factors, versus a repeated factor at the same depth.
                verify(2*3*5*7, 4, 24)
                verify(2*2*3*5, 4, 12)
                verify(2**4, 4, 1)

    def test_prime_pairs(self):
        for curve in CURVES:
            rows = layers(*curve)
            for depth in DEPTHS:
                g, h, k = rows[depth:depth+3]
                for p in PRIMES:
                    if p*p > LIMIT:
                        break
                    for q in PRIMES:
                        n = p*q
                        if n > LIMIT:
                            break
                        if q >= p:
                            self.assertEqual(g[n]-2*h[n]+k[n], 1 if p == q else 2,
                                             (curve, depth, p, q))

    def test_edges_and_faces(self):
        for curve in CURVES:
            mask = general["omitted"](*curve)
            for depth in DEPTHS:
                src = layers(*curve)[depth]
                for j, g, h in passes(src):
                    visible = set()
                    for p in PRIMES:
                        kept = mask % p != 0
                        a = p+1-general["count"](*curve, p) if kept else 0
                        self.assertEqual(src[p], a+depth)
                        for m in range(1, LIMIT//p+1):
                            if m % p:
                                self.assertEqual(g[p*m], src[p]*g[m]+j*h[m],
                                                 (curve, depth, j, p, m))
                        for m, N, x, y, z in faces(g, h, p):
                            self.assertEqual(z, p*(src[p]*x+j*y), (curve, depth, j, p, m, N))
                            if p != 2 and m == 2**(j-1):
                                self.assertEqual((x, y, z), (0, 1, p*j))
                                visible.add(kept)
                            if p != 2 and m == 2**j:
                                self.assertEqual(x, 1)
                                self.assertEqual(z//p-j*y, src[p])
                    self.assertEqual(visible, {False, True})

    def test_negative_sign_and_endpoint(self):
        src = layers(0, 8)[0]
        _, g, h = next(passes(src))
        self.assertEqual(src[7], -4)
        self.assertEqual(next((n, t) for n, t in enumerate(totals(g)) if t < 0), (145, -2))
        self.assertEqual(totals(g)[1000], -5886)
        rows = list(faces(g, h, 7))
        self.assertEqual(rows[2], (2, 20, 1, 3, -7))
        # Stopping at 7m instead of 7(m+1)−1 even reverses the sign.
        self.assertEqual(8*g[7]+g[14], 5)
        self.assertEqual(rows[7], (7, 55, 20, 27, -371))
        # Keeping a second copy of seven in the index also changes the sum.
        self.assertEqual(sum((56-n)*g[n] for n in range(7, 56, 7)), -392)
        self.assertNotEqual(g[49], src[7]*g[7]+h[7])

    def test_missing_hypotheses(self):
        src = layers(-1, 1)[0]
        self.assertEqual((src[23], 24-general["count"](-1, 1, 23)), (0, 1))
        first, second, *_ = passes(src)
        # The raw count at an omitted prime cannot replace its label.
        _, g, h = first
        _, _, x, y, z = list(faces(g, h, 23))[2]
        self.assertEqual(z, 23*y)
        self.assertNotEqual(z, 23*(x+y))
        # Removing multiples of two deletes the old threshold at order two.
        _, g, h = second
        self.assertEqual(list(faces(g, h, 2))[2], (2, 5, 0, 0, 0))
        # The coefficient at one fixes the first value of every proper pass.
        scaled = tuple(-2*v for v in src)
        for j, g, _ in passes(scaled):
            self.assertEqual(totals(g)[2**j], -2)

    def test_corners(self):
        self.assertEqual(corners["check"](), {
            "depths": (4, 16, 64, 256),
            "counts": ((1, 1), (3, 3), (7, 6), (15, 13)),
            "grids": {53: (38, 54, 0, 12), 61: (60, 76, -14, 9), 89: (74, 90, 0, 13)},
            "mixed": {5: ("collision", 2, 7), 7: (9, 13, -5, 3),
                      43: (44, 48, -4, 2), 83: "omitted"},
        })


if __name__ == "__main__":
    unittest.main()
