"""Finite checks of the layer estimates. They do not decide fading or rank.

Use the existing nonsingular cubic rows through 1000, including their mask,
then count the affine grid independently for the prime and square checks.
The small spacings below test the individual finite inequalities. They are
not the large common multiples constructed by the general tail proof.
"""

from itertools import accumulate
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from runpy import run_path
import unittest


CURVE = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
MODELS = ((-1, 0), (-1, 1), (2, -1))


def fee(m, p, cutoff, k, clearing):
    """The fee scan uses every positive divisor candidate, including composites."""
    j = isqrt(p)
    if j <= cutoff or clearing % j or m % p:
        return 0
    return k * (clearing // j) + (clearing if m % (p*p) == 0 else 0)


def double_total(row):
    return list(accumulate(accumulate(row)))


def positions(q, primes, limit):
    """All products q^a times one first or second power per source prime."""
    entries = set()
    u = 1
    while u <= limit:
        entries.add(u)
        u *= q
    for p in primes:
        entries = {b*h for b in entries for h in (p, p*p) if b*h <= limit}
    return entries


class Examples(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {model: tuple(CURVE["layers"](*model)) for model in MODELS}

    def test_retained_prime_and_square(self):
        for (a, b), layers in self.rows.items():
            h = 6*(4*a**3 + 27*b*b)**2
            self.assertGreater(h, 0)
            for p in CURVE["PRIMES"]:
                if p*p >= len(layers[0]):
                    break
                hits = sum((y*y - x**3 - a*x - b) % p == 0
                           for x in range(p) for y in range(p))
                r = isqrt(p)
                for i, row in enumerate(layers):
                    with self.subTest(model=(a, b), p=p, depth=i):
                        if h % p == 0:
                            self.assertEqual((row[p], row[p*p]), (i, i*(i+1)//2))
                            continue
                        trace = p - hits
                        self.assertEqual(row[p], trace+i)
                        self.assertEqual(row[p*p], trace*row[p] - p + i*(i+1)//2)
                        x, y = abs(row[p]), abs(row[p*p])
                        if x <= r:
                            self.assertLessEqual(p, (r+i)*x + i*i + y)
                        self.assertLessEqual(p, r*x + y + (i*i+i+1)*r)

    def test_one_reading_can_vanish(self):
        # Each row here uses an unmasked prime. At p=7 the same cubic
        # (2,-1) loses the square reading at two different depths.
        cases = (
            ((-1, 0), 0, 7, 0, -7),
            ((2, -1), 1, 5, 0, -4),
            ((-1, 1), 2, 5, 0, -2),
            ((2, -1), 3, 7, 0, -1),
            ((-1, 1), 4, 7, 0, 3),
            ((2, -1), 1, 7, -2, 0),
            ((-1, 1), 2, 11, 4, 0),
            ((2, -1), 4, 7, 1, 0),
        )
        for model, i, p, x, y in cases:
            self.assertNotEqual(CURVE["omitted"](*model) % p, 0)
            row = self.rows[model][i]
            self.assertEqual((row[p], row[p*p]), (x, y))

    def test_same_endpoint_in_readme(self):
        # A single endpoint can separate the two comparisons. It
        # says nothing about universal quantifiers on later endpoints.
        expected = ((2418816, 97752, 2321064), (4349517, 458363, 3891154),
                    (9174828, 2947454, 6227374), (19176039, 11883151, 7292888),
                    (45271197, 36449179, 8822018))
        n = 1000
        rows = self.rows[2, -1]
        self.assertEqual(len(rows), len(expected))
        for i, row in enumerate(rows):
            size = double_total(map(abs, row))[n]
            signed = double_total(row)[n]
            loss = size - abs(signed)
            self.assertEqual((size, signed, loss), expected[i])
            self.assertEqual(signed, sum((n+1-d)*row[d] for d in range(1, n+1)))
            self.assertGreater(loss, n*n)
            self.assertEqual(abs(signed) <= n*n, i < 2)

    def test_shift_at_fixed_product(self):
        # x is a p-power. The second argument can even contain a
        # different prime, and no division by a reading is required.
        for model, layers in self.rows.items():
            row = layers[0]
            for p in CURVE["PRIMES"]:
                if p*p >= len(row):
                    break
                if CURVE["omitted"](*model) % p == 0:
                    self.assertNotEqual(row[p]**2, row[p*p] + p)
                    continue
                x = 1
                while p*p*x < len(row):
                    for y in range(1, (len(row)-1)//(p*p*x)+1):
                        self.assertEqual(row[p*x]*row[p*y], row[p*p*x*y] + p*row[x]*row[y])
                    x *= p
        # The identity concerns the original coefficient.
        shifted = self.rows[-1, 0][1]
        self.assertNotEqual(shifted[5]**2, shifted[25]+5)

    def test_negative_powers_after_divisor_passes(self):
        # Extend just one prime column at a time through exponent 64.
        # The fixed test multiplier 100 is a finite illustration of
        # BYwRed. No bound for every multiplier is inferred here.
        for model, layers in self.rows.items():
            for p in CURVE["PRIMES"]:
                if p > 31:
                    break
                if not CURVE["omitted"](*model) % p:
                    continue
                trace = layers[0][p]
                col = [1, trace]
                for j in range(1, 64):
                    col.append(trace*col[j] - p*col[j-1])
                    self.assertEqual(col[j]**2 - col[j-1]*col[j+1], p**j)
                omitted = [1]+[0]*64
                for i, row in enumerate(layers):
                    with self.subTest(model=model, p=p, depth=i):
                        for j, value in enumerate(col):
                            if p**j >= len(row):
                                break
                            self.assertEqual(row[p**j], value)
                        self.assertTrue(any(value < -100*2**j for j, value in enumerate(col)))
                        # Divisors of p^j are the powers through j.
                        nxt = list(accumulate(col))
                        omitted = list(accumulate(omitted))
                        for j in range(1, 64):
                            self.assertEqual(p*col[j] + omitted[j+1],
                                             (p-trace)*nxt[j] + nxt[j+1])
                        col = nxt

    def test_disjoint_union_and_square_image(self):
        # q=5 is retained on all three cubics. For squarefree m the
        # square-divisibility test distinguishes the source even when
        # a first-power stride contributes zero to the measured sum.
        q, limit = 5, CURVE["LIMIT"]
        seen = set()
        for primes in ((), (7,), (11,), (13,), (11, 7), (13, 7), (11, 13)):
            m = prod(primes)
            image = positions(q, primes, limit)
            self.assertTrue(seen.isdisjoint(image))
            seen.update(image)
            for n in image:
                reduced = n
                while reduced % q == 0:
                    reduced //= q
                # Removing q is exactly the existential choice of a
                # q-power in n | u² q^i. Include u=0 and u=m.
                for u in range(2*m+1):
                    self.assertEqual(u % m == 0, u*u % reduced == 0)
            if not primes:
                continue
            p = primes[-1]
            before = positions(q, primes[:-1], limit)
            first = {p*x for x in before if p*x <= limit}
            second = {p*p*x for x in before if p*p*x <= limit}
            self.assertTrue(first)
            self.assertEqual(bool(second), m*p <= limit)
            self.assertTrue(first.isdisjoint(second))
            self.assertEqual(first | second, image)
            for rows in self.rows.values():
                for row in rows:
                    expected = sum(abs(row[t])*sum(abs(row[x]) for x in before if x*t <= limit)
                                   for t in (p, p*p))
                    self.assertEqual(sum(abs(row[x]) for x in image), expected)
        # A third power has the different source p².
        self.assertNotIn(7**3, seen)
        self.assertNotEqual(7**2 % 7**3, 0)

    def test_spacing_with_and_without_shared_factors(self):
        for s in range(1, 19):
            for a in range(1, 41):
                hits = []
                for n in range(101):
                    self.assertLessEqual(a*len(hits), n+a)
                    if (1+s*n) % a == 0:
                        if hits:
                            self.assertEqual(n-hits[-1], a)
                        hits.append(n)
                self.assertEqual(bool(hits), gcd(a, s) == 1)

    def test_charge_by_both_scans(self):
        # Here s*n=d^4. A small cutoff makes both square hits and
        # inactive columns frequent. The clearance can be partial.
        for d, s in ((2, 1), (3, 3), (4, 4), (5, 25)):
            r, u = d*d, d**4
            n = u//s
            sources = range(1, u+1, s)
            for k in (1, 3, 7, 13, 21):
                for cutoff, clearing in ((0, 6), (1, lcm(*range(1, r+1))), (r, 1)):
                    total = sum(fee(m, p, cutoff, k, clearing)
                                for m in sources for p in range(1, u+1))
                    a, b = (k+1)*clearing*n, (k+d)*clearing
                    transposed = 0
                    for p in range(1, u+1):
                        j = isqrt(p)
                        if j <= cutoff or clearing % j:
                            continue
                        h = sum(m % p == 0 for m in sources)
                        i = sum(m % (p*p) == 0 for m in sources)
                        self.assertLessEqual(j*j*h, n+j*j)
                        self.assertLessEqual(j**3*i, n+j*j*d)
                        z = (k*clearing//j)*h + clearing*i
                        self.assertLessEqual(j**3*z, a+j*j*b)
                        transposed += z
                    self.assertEqual(total, transposed)
                    self.assertLessEqual(cutoff*total, 3*a + 3*cutoff*r*b)
        # At 49 the hit at 7 and the hit at 7² both count for p=7.
        self.assertEqual(fee(49, 7, 1, 3, 6), 9+6)
        self.assertEqual(fee(49, 49, 1, 3, 6), 0)

    def test_residual_charge_excludes_repeated_prime(self):
        # On the short progression 30j+1, the first nontrivial
        # composite is 91, and 121 has the repeated factor 11.
        s, u, cutoff = 30, 240, 1
        clearing = lcm(*range(1, isqrt(u)+1))
        for k in (1, 3, 7, 13, 21):
            def debt(m):
                return sum(fee(m, p, cutoff, k, clearing) for p in range(1, u+1))

            for m in range(1, u+1, s):
                z = debt(m)
                for p in CURVE["PRIMES"]:
                    if m % p:
                        continue
                    self.assertGreater(isqrt(p), cutoff)
                    if m % (p*p) == 0:
                        self.assertGreaterEqual(z, clearing)
                    else:
                        self.assertGreaterEqual(z-debt(m//p), k*clearing//isqrt(p))
            self.assertGreaterEqual(debt(121), clearing)

    def test_average_with_active_square_hits(self):
        # These parameters satisfy the average lemma itself. Partial
        # clearing L=49 leaves just root 49 above J=48. With spacing
        # one the two exact hit counts are quotients of n.
        k, cutoff, d, clearing = 1, 48, 50, 49
        n = d**4
        self.assertLessEqual(24*(k+1), cutoff)
        self.assertGreaterEqual(d, 48)
        self.assertEqual([j for j in range(cutoff+1, d*d+1) if clearing % j == 0], [49])
        charges = [k*(n//p) + clearing*(n//(p*p)) for p in range(49**2, 50**2)]
        self.assertTrue(all(n//(p*p) for p in range(49**2, 50**2)))
        self.assertLessEqual(4*sum(charges), clearing*n)

    def test_negative_entry_and_loss(self):
        for rows in self.rows.values():
            for row in rows:
                for t in (1, 5, 30, 210):
                    filtered = [x if gcd(i, t) == 1 else 0 for i, x in enumerate(row)]
                    d = next(i for i, x in enumerate(filtered) if x < 0)
                    # Multiplicativity forces the first negative term
                    # to be a power of a single prime outside the cut.
                    factors = [p for p in CURVE["PRIMES"] if d % p == 0]
                    self.assertEqual(len(factors), 1)
                    self.assertNotEqual(t % factors[0], 0)
                    signed = double_total(filtered)
                    size = double_total(map(abs, filtered))
                    rough = double_total(abs(x) if gcd(i, t*d) == 1 else 0
                                         for i, x in enumerate(row))
                    for m in range(1, (len(row)-1)//d + 1):
                        n = d*m
                        self.assertLessEqual(rough[m], size[n]-abs(signed[n]))


if __name__ == "__main__":
    unittest.main()
