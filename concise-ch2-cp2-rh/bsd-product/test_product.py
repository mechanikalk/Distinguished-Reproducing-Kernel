"""Finite cross-checks of the two readings and challenges to the saved evidence."""
from fractions import Fraction
from functools import lru_cache
import gzip
from itertools import permutations
import json
from math import gcd, isqrt, prod
import unittest

import check_product as audit
from check_product import BRANCH, NS, points
from test_local import PRIMES, scan


@lru_cache(None)
def trace(p):
    # Count by the multiplicity of each square, independently of the grid scan.
    roots = [0] * p
    for y in range(p):
        roots[y*y % p] += 1
    return p - sum(roots[(x*x*x+8) % p] for x in range(p))


def column(p, k):
    z = trace(p) - p - 1
    u = h = 1
    for _ in range(k):
        h += z*u
        u = p*u + h
    return u


def blocks(m):
    if m < 1:
        raise ValueError("index must be positive")
    for p in range(2, isqrt(m)+1):
        if m % p:
            continue
        k = 0
        while not m % p:
            k += 1
            m //= p
        yield p, k
    if m > 1:
        yield m, 1


def assemble(order):
    m = u = 1
    for p, k in order:
        if k <= 0 or m % p == 0:
            raise ValueError("expected a full positive power")
        m *= p**k
        u *= 0 if p in (2, 3) else column(p, k)
    return m, u


def advance(limit):
    # Use all primes and all predecessors. Do not decompose the target.
    primes = [p for p in range(2, limit+1) if all(p % d for d in range(2, isqrt(p)+1))]
    answers = [set() for _ in range(limit+1)]
    answers[1].add(1)
    for x in range(1, limit+1):
        for p in primes:
            if p*x > limit:
                break
            for v in answers[x]:
                if p in (2, 3):
                    answers[p*x].add(0)
                elif x % p:
                    answers[p*x].add(trace(p)*v)
                else:
                    for u in answers[x//p]:
                        answers[p*x].add(trace(p)*v-p*u)
    return answers


class Readings(unittest.TestCase):
    def test_scan(self):
        for p in PRIMES:
            self.assertEqual(trace(p), p-len(list(scan(p))))

    def test_critical_second(self):
        for p in (2, 3):
            self.assertEqual(column(p, 1), 0)
            self.assertEqual(column(p, 2), -p)
            self.assertEqual(assemble([(p, 2)]), (p*p, 0))

    def test_small_table(self):
        counts = {5: 5, 7: 11, 11: 11, 13: 15, 17: 17, 19: 27, 23: 23, 29: 29, 31: 35}
        for p, n in counts.items():
            self.assertEqual(len(list(scan(p))), n)
            self.assertEqual(trace(p), p-n)
        initial = {7: -4, 13: -2, 19: -8, 25: -5, 31: -4}
        for m in range(2, 37):
            self.assertEqual(assemble(blocks(m))[1], initial.get(m, 0))

    def test_derivative_bound(self):
        v = Fraction(4, 5)
        self.assertLess((Fraction(39, 37)*v)**2, Fraction(3, 4))
        self.assertLess(4*37**2*v**30, 7)
        self.assertEqual(4*(7*Fraction(1, 4)-1), 12*Fraction(1, 4))
        self.assertGreater(4*7, 12)

    def test_repetition(self):
        # The first value can vanish even at a good prime.
        self.assertEqual((trace(5), column(5, 2)), (0, -5))
        self.assertEqual(assemble([(7, 2)]), (49, 9))
        with self.assertRaises(ValueError):
            assemble([(7, 1), (7, 1)])
        with self.assertRaises(ValueError):
            assemble([(7, 0)])

    def test_two_descriptions(self):
        answers = advance(1024)
        self.assertEqual(answers[0], set())
        for m, seen in enumerate(answers[1:], 1):
            for order in permutations(blocks(m)):
                n, u = assemble(order)
                self.assertEqual(n, m)
                self.assertEqual(seen, {u})
                self.assertLessEqual(abs(u), m)
                if gcd(m, 6) > 1:
                    self.assertEqual(u, 0)

    def test_multiplication(self):
        for a in range(1, 65):
            for b in range(1, 65):
                if gcd(a, b) == 1:
                    self.assertEqual(assemble(blocks(a*b))[1],
                                     prod(assemble(blocks(n))[1] for n in (a, b)))
        self.assertEqual(assemble(blocks(5**2 * 7 * 13))[1], -40)


class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((audit.SAVED / "kernel.json.gz").read_bytes())
        cls.kinds = points.declarations(points.files(pkg=BRANCH), BRANCH)

    def setUp(self):
        self.kernel = json.loads(self.raw)
        self.data = {row[0]: row for row in self.kernel[0]}
        self.args = {row[0]: row[1] for row in self.kernel[1]}

    def rejected(self, error):
        with self.assertRaisesRegex(ValueError, error):
            points.inspect_kernel(self.kernel, self.kinds, BRANCH)

    def test_full(self):
        self.assertEqual(points.inventory(self.raw, BRANCH),
                         json.loads((audit.SAVED / "summary.json").read_text()))
        self.assertEqual(self.args[audit.ENTRY], self.args[points.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])

    def test_extra_premise(self):
        self.args[audit.ENTRY].append(["premise", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_dependent_measurements(self):
        for name, bad in (("BXProduct", "BXRule"), ("BXRule", "BQRepeat"),
                          ("BXRule", "BXProduct"), ("BXLocal", "BQTerms"),
                          ("BXBlock", "BQCount"), ("BXProduct", "CountCoprime"),
                          ("BXProduct", "Box"), ("BXRule", "Box")):
            with self.subTest(name=name,bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BXResult", "BQPrime"), ("BXResult", "BXCoefficients"),
                           ("BXResult", "BXSecond"), ("BXSecond", "BQRepeat"),
                           ("BXCoefficients", "Box"), ("BXCoefficients", "CountCoprime"),
                           ("BXLocal", "BQCount"), ("BXBlock", "CountDvd"),
                           ("BXRule", "BQCritical"), ("BXRule", "BQCount")):
            with self.subTest(name=name,part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"bq_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
