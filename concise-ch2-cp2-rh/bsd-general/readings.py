"""Exact finite checks of short cubic readings, independent of the Lean replay."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path
import unittest


LIMIT = 1000
PRIMES = [p for p in range(2, LIMIT+1) if all(p % i for i in range(2, isqrt(p)+1))]

# Double running sums at LIMIT, in increasing order of divisor depth.
SAMPLES = {
    (-1, 1): (6656, -1607, 783521, 5231298, 20382121),
    (2, -1): (97752, 458363, 2947454, 11883151, 36449179),
    (-1, 0): (2432, 441832, 2939628, 11685510, 35689146),
    (0, 1): (-1464, 346946, 2512878, 10484510, 33031868),
}


def error(a, b, x, y):
    return x**3 + a*x + b - y*y


def omitted(a, b):
    return 6*(4*a**3 + 27*b*b)**2


@lru_cache(None)
def count(a, b, p):
    squares = [0]*p
    for y in range(p):
        squares[y*y % p] += 1
    return 1 + sum(squares[(x*(x*x+a)+b) % p] for x in range(p))


@lru_cache(None)
def coefficients(a, b):
    """Apply NormStep with displacement minus the projective count.
    Multiply one contribution from each exact prime power in the index.
    """
    h = omitted(a, b)
    if not h:
        raise ValueError("Singular cubic")
    values = [0] + [1]*LIMIT
    for p in PRIMES:
        if h % p == 0:
            for n in range(p, LIMIT+1, p):
                values[n] = 0
            continue
        z = -count(a, b, p)
        u = v = 1
        power = p
        while power <= LIMIT:
            v += z*u
            u = p*u + v
            for n in range(power, LIMIT+1, power):
                if (n//power) % p:
                    values[n] *= u
            power *= p
    return tuple(values)


def layers(a, b):
    row = coefficients(a, b)
    yield row
    for _ in range(4):
        row = tuple(sum(row[m] for m in range(1, n+1) if n % m == 0)
                    for n in range(LIMIT+1))
        yield row


class Readings(unittest.TestCase):
    def test_grid_and_signed_difference(self):
        self.assertEqual(error(-1, 1, -2, 3), -14)
        self.assertEqual(error(2, -1, 2, -1), 10)
        for a, b in SAMPLES:
            for p in PRIMES[:17]:
                with self.subTest(a=a, b=b, p=p):
                    hits = 0
                    for t in range(1, p*p+1):
                        y, x = divmod(t-1, p)
                        z = error(a, b, x, y)
                        self.assertEqual(z*z % p == 0, (x**3+a*x+b) % p == y*y % p)
                        hits += z*z % p == 0
                    self.assertEqual(1+hits, count(a, b, p))
        # Squaring preserves this zero test at primes. Four is a counterexample.
        z = error(-1, 1, -2, 3)
        self.assertEqual(z*z % 4, 0)
        self.assertNotEqual(z % 4, 0)

    def test_same_pair(self):
        # A tangent point with a denominator, and a nearby miss that
        # still passes every prime test through 31.
        a, b = -1, 1
        x, y = F(1, 4), F(7, 8)
        self.assertEqual(error(a, b, x, y), 0)
        gap = 1
        for p in PRIMES:
            if p > 31:
                break
            gap *= p
        miss = error(a, b, x, y + gap)
        self.assertTrue(miss)
        self.assertTrue(all(miss.numerator % p == 0 for p in PRIMES if p <= 31 and p > 2))
        # The prime must retain the same input and have a nontrivial cube root of 1.
        found = next(p for p in PRIMES if omitted(a, b) % p and miss.denominator % p
                     and miss.numerator % p and any(pow(u, 3, p) == 1 for u in range(2, p)))
        self.assertGreater(found, 31)
        for k in (1, 2, 3, 12):
            self.assertNotEqual((k*miss.numerator)**2 % found, 0)
        # A different pair at this prime can still pass.
        self.assertGreater(count(a, b, found), 1)

    def test_omissions_and_prime_updates(self):
        self.assertEqual(omitted(-1, 1), 6*23**2)
        self.assertEqual(count(-1, 1, 23), 23)
        self.assertEqual(coefficients(-1, 1)[23], 0)
        with self.assertRaises(ValueError):
            coefficients(-3, 2)
        for a, b in SAMPLES:
            h, row = omitted(a, b), coefficients(a, b)
            self.assertEqual(row[1], 1)
            self.assertTrue(all(row[n] == 0 for n in range(1, LIMIT+1) if gcd(h, n) > 1))
            for p in PRIMES:
                if h % p:
                    trace = p+1-count(a, b, p)
                    for m in range(1, LIMIT//p+1):
                        correction = p*row[m//p] if m % p == 0 else 0
                        self.assertEqual(row[p*m], trace*row[m]-correction, (a, b, p, m))

    def test_double_sums_and_calibration(self):
        for (a, b), expected in SAMPLES.items():
            for j, row in enumerate(layers(a, b)):
                with self.subTest(a=a, b=b, j=j):
                    total = tuple(accumulate(accumulate(row)))
                    self.assertEqual(total[2], 2+j)
                    for p in PRIMES:
                        self.assertEqual(row[p], coefficients(a, b)[p]+j)
                    for n in (1, 2, 23, 100, LIMIT):
                        self.assertEqual(total[n], sum((n+1-i)*row[i] for i in range(1, n+1)))
                    self.assertEqual(total[LIMIT], expected[j])
        # Test the box at one endpoint only. BOThin quantifies over every tail.
        last = [sum(accumulate(row)) for row in layers(-1, 1)]
        self.assertEqual([100*abs(v) <= LIMIT**2 for v in last], [True, True, False, False, False])

    def test_cube_family(self):
        earlier = run_path(str(Path(__file__).resolve().parents[1] / "bsd-order" / "readings.py"))
        for d in (1, 2, 37, 217):
            with self.subTest(d=d):
                self.assertEqual(tuple(layers(0, d**3)), earlier["layers"](d, LIMIT))

    def test_rational_tangents(self):
        def abscissas(a, b, x, y):
            x, y = F(x), F(y)
            result = [x]
            for _ in range(3):
                self.assertEqual(error(a, b, x, y), 0)
                slope = (3*x*x+a)/(2*y)
                z = slope*slope-2*x
                # The tangent has double contact, including the triple-contact case.
                for t in (-2, -1, 0, 1):
                    self.assertEqual(error(a, b, t, y+slope*(t-x)), (t-x)**2*(t-z))
                x, y = z, y+slope*(z-x)
                self.assertEqual(error(a, b, x, y), 0)
                result.append(x)
            return result

        # A rational root of this monic integral cubic would be 1 or −1.
        self.assertTrue(all(error(-1, 1, x, 0) != 0 for x in (-1, 1)))
        self.assertEqual(abscissas(-1, 1, 0, 1),
                         [0, F(1, 4), F(-223, 784), F(1301099730561, 1906277262400)])
        self.assertEqual(abscissas(0, 1, 2, 3), [2, 0, 0, 0])
