"""Independent integer calculations for the rotation and checks on the saved Lean inventory."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import isqrt, prod
import gzip
import json
import unittest

import check_rotation as audit
from check_rotation import BRANCH, NS, points
from check_217 import prime_count


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def samples(d, limit):
    for p in range(5, limit+1):
        if prime(p) and d % p and any(pow(h, 3, p) == 1 for h in range(2, p)):
            yield p


@lru_cache(None)
def coefficient(d, p):
    if 6*d % p == 0:
        return 0
    return p - prime_count(p, d)


def mark(d, p):
    if 6*d % p == 0:
        raise ValueError("Omitted index")
    return (1 + p - coefficient(d, p)) % 3 == 0


def shift(d, p, g):
    return mark(d, p) == mark(d*g, p)


def divisors(n):
    return sorted({a for i in range(1, isqrt(n)+1) if n % i == 0 for a in (i, n//i)})


def rows(d):
    """Find a prime for each distinct factor using the coefficient readings alone."""
    factors = [q for q in divisors(3*d) if prime(q)]
    return {q: next(p for p in samples(d, 500)
                    if [k for k in factors if not shift(d, p, k)] == [q])
            for q in factors}


def changes(d, g, original):
    return tuple(p for p in rows(d).values()
                 if (not original or mark(3,p)) and not shift(d,p,g))


def rotation_number(m):
    return m**4 - m*m + 1


def factors(n):
    """Return all prime factors with multiplicities for the ordinary comparison."""
    p = 2
    while p*p <= n:
        while n % p == 0:
            n //= p
            yield p
        p += 1 if p == 2 else 2
    if n > 1:
        yield n


def sign(g, p):
    a = pow(g, (p-1)//2, p)
    return -1 if a == p-1 else a


def at_index(d,n):
    value = 1
    for p, exponent in Counter(factors(n)).items():
        if 6*d % p == 0:
            return 0
        a = coefficient(d,p)
        prev, cur = 1,a
        for _ in range(1,exponent):
            prev,cur = cur,a*cur - p*prev
        value *= cur
    return value


class Readings(unittest.TestCase):
    def test_all_cells(self):
        for p in samples(1, 63):
            for d in range(1, p):
                hits = {(x,y) for x,y in product(range(p), repeat=2)
                        if (x**3+d**3-y*y) % p == 0}
                on = {(x,y) for x,y in hits if x == 0}
                self.assertEqual(len(on), 2*int(d in {x*x % p for x in range(p)}))
                for h in range(2,p):
                    if pow(h,3,p) != 1:
                        continue
                    off = hits-on
                    while off:
                        x,y = next(iter(off))
                        cycle = {(x*pow(h,i,p) % p, y) for i in range(3)}
                        self.assertEqual(len(cycle), 3)
                        self.assertTrue(cycle <= off)
                        off -= cycle
                self.assertEqual(len(hits)+1, 1+p-coefficient(d,p))
                self.assertIn((len(hits)+1) % 3, (0,1))
                self.assertNotEqual(coefficient(d,p) % 3, 0)

    def test_excluded(self):
        # At 5 cubing is bijective. There is no length-three rotation.
        self.assertEqual(mark(1,5), mark(2,5))
        self.assertNotIn(2, {x*x % 5 for x in range(5)})
        self.assertEqual(coefficient(1,5), 0)
        for p,d in [(2,1), (3,1), (7,7), (37,37)]:
            with self.assertRaisesRegex(ValueError, "Omitted"):
                mark(d,p)
            self.assertEqual(coefficient(d,p), 0)

    def test_supply(self):
        for d in range(1,51):
            t = 2*d
            h = 3*t*t
            p = next(a for a in divisors(h*h+h+1) if prime(a))
            self.assertNotEqual((6*d) % p, 0)
            self.assertNotEqual(h % p, 1)
            self.assertEqual(pow(h, 3, p), 1)
            self.assertEqual((h*h*pow(t,-1,p))**2 % p, 3)
            self.assertEqual(p % 3, 1)

    def test_two_distances(self):
        for r in filter(prime,range(5,400)):
            squares = {x*x % r for x in range(r)}
            def attained(c):
                return {y for y in range(r) if (y*y-c) % r in squares}
            for c in (3,4):
                values = attained(c)
                self.assertEqual(2*len(values), r - 1 + 2*(c in squares))
                if c in squares:
                    self.assertEqual((4*sum(y*y for y in values)-3*c) % r, 0)
            y = min(attained(4)-attained(3))
            x = next(x for x in range(1,r) if (x*x-y*x+1) % r == 0)
            self.assertNotIn(rotation_number(x) % r, squares)

    def test_separating_prime_factor(self):
        for d in (1,2,3,5,6,7,9,10,14,15,30,35,37,49,70,217):
            large = {r for r in factors(d) if r >= 5}
            for g in divisors(3*d):
                fs = list(factors(g))
                if g == 1 or len(set(fs)) != len(fs):
                    continue
                chosen = sorted(r for r in large if g % r == 0)
                if g == 3:
                    h = 6*prod(large)
                else:
                    if chosen:
                        r = chosen[0]
                        step = 4*prod(large-{r})
                        m = next(i*step for i in range(1,r)
                                 if sign(rotation_number(i*step),r) == -1)
                    else:
                        self.assertIn(g,(2,6))
                        m = 6*prod(large)
                    h = m*m-1
                    self.assertEqual(h*h+h+1,rotation_number(m))
                primes = list(factors(h*h+h+1))
                self.assertEqual(prod(primes), h*h+h+1)
                self.assertEqual(prod(sign(g,p) for p in primes), -1)
                for p in primes:
                    self.assertNotEqual(6*d % p, 0)
                    self.assertEqual(pow(h,3,p), 1)
                    self.assertNotEqual(h % p,1)
                    if g != 3:
                        self.assertEqual((m+pow(m,-1,p))**2 % p,3)
                    if p <= 500:
                        self.assertEqual(shift(d,p,g), sign(g,p) == 1)
                        if g != 3:
                            self.assertTrue(mark(3,p))

    def test_composite_coefficients(self):
        self.assertEqual([[at_index(217*g,n) for g in (1,7,31,3)]
                          for n in (6481,1261,703)],
                         [[82,-82,82,82],[-28,-28,28,-28],[-80,-80,-80,80]])
        self.assertEqual(list(factors(rotation_number(19))),[13,13,769])
        for n in [6481,1261,703,rotation_number(19),13**3,13**4*7]:
            primes = list(factors(n))
            for d in (1,2,3,5,6,7,14,37,217):
                if any(6*d % p == 0 for p in primes):
                    self.assertEqual(at_index(d,n),0)
                    continue
                a = at_index(d,n)
                self.assertNotEqual(a,0)
                for g in divisors(3*d*d):
                    neg = sum(not shift(d,p,g) for p in primes) % 2
                    self.assertEqual(at_index(d*g,n), -a if neg else a)
                    self.assertEqual(at_index(d*g,n), a*prod(sign(g,p) for p in primes))

    def test_two_halves(self):
        for p in filter(prime,range(2,80)):
            squares = [r*r % p for r in range(p)]
            for x in range(1,p):
                if x in squares:
                    continue
                hits = Counter(squares + [v*x % p for v in squares])
                self.assertEqual(hits, Counter({k: 2 for k in range(p)}))

    def test_product_and_shift(self):
        for p in samples(1, 50):
            for x,y in product(range(1,p),repeat=2):
                self.assertEqual(mark(x*y, p), mark(x,p) == mark(y,p))
                for d in [1,2,3,7,37,217]:
                    if d % p:
                        self.assertEqual(shift(d,p,x), mark(x,p))
                        self.assertEqual(shift(d,p,x*y), shift(d,p,x) == shift(d,p,y))

    def test_distinguishing_rows(self):
        for d in (1,2,3,5,6,7,9,12,21,37,49,217):
            table = rows(d)
            for q,p in table.items():
                self.assertEqual(mark(3,p), q != 3)
                squares = {x*x % p for x in range(p)}
                for g in divisors(3*d*d):
                    self.assertEqual(shift(d,p,g), g % p in squares)
                    b, odd = g, False
                    while b % q == 0:
                        b //= q
                        odd = not odd
                    self.assertEqual(shift(d,p,g), not odd)

    def test_every_pair(self):
        for d in (1,2,3,6,7,12,37,217):
            probes = rows(d)
            for g,k in product(divisors(3*d*d),repeat=2):
                a = g*k
                same = all(shift(d,p,g) == shift(d,p,k) for p in probes.values())
                self.assertEqual(same, isqrt(a)**2 == a)
                left = all(shift(d,p,g) == shift(d,p,k) for q,p in probes.items() if q != 3)
                self.assertEqual(left, same or isqrt(3*a)**2 == 3*a)

    def test_217(self):
        d = 217
        self.assertEqual(rows(d), {3:139, 7:97, 31:37})
        for x,y,g,r,p in [(-42,3185,7,5,97), (1302,47089,31,7,37)]:
            self.assertEqual(y*y, x**3+d**3)
            self.assertEqual(x+d, g*r*r)
            self.assertEqual(changes(d,g,True), (p,))
        self.assertEqual(changes(d,7*31,True), (97,37))
        self.assertEqual([coefficient(d*g,97) for g in (1,7,31)], [-14,14,-14])
        self.assertEqual([coefficient(d*g,37) for g in (1,7,31)], [10,10,-10])

    def test_chord_and_tangent(self):
        d = 217
        x, u, y, v = -42, 3185, 1302, 47089
        for a, b, g, k, rep in [(y, v, 31, 217, Fraction(1,3)),
                                 (y, -v, 31, 217, Fraction(41,32)),
                                 (x, u, 7, 1, None)]:
            slope = Fraction(b-u,a-x) if x != a else Fraction(3*x*x,2*u)
            z = slope*slope - x - a
            self.assertEqual((u+slope*(z-x))**2, z**3 + d**3)
            distance = z + d
            if rep is None:
                rep = Fraction(isqrt(distance.numerator),isqrt(distance.denominator))
            self.assertGreater(distance,0)
            self.assertEqual(distance,k*rep*rep)
            for p in samples(d,139):
                self.assertEqual(shift(d,p,k), shift(d,p,7) == shift(d,p,g))
                self.assertEqual(shift(d,p,7), shift(d,p,7*31**2))
                self.assertEqual(shift(d,p,g), shift(d,p,g*(7 if g==31 else 31)**2))

    def test_shared_divisor(self):
        d = 37
        x, y = Fraction(-3*d,4), Fraction(d*d,8)
        self.assertEqual(y*y, x**3+d**3)
        self.assertEqual(4*(x+d), d)
        v, b = x, 3*y
        for z in [v,-3*d*d/v]:
            self.assertEqual((z*b/v)**2, z*(z*z+6*d*z-3*d*d))
        self.assertEqual(-3*d*d/v, 4*d)
        self.assertEqual(changes(d,d,True), (13,))
        self.assertEqual(changes(d,d,False), (13,))
        self.assertEqual([coefficient(d*g,13) for g in (1,d)], [-2,2])

    def test_exchange(self):
        # At d=2 the negative companion point has positive partner 6.
        d, v, b = 2, -2, 8
        self.assertEqual(b*b,v*(v*v+6*d*v-3*d*d))
        self.assertEqual(-3*d*d//v,6)
        self.assertEqual(changes(2,6,False), (13,7))
        self.assertEqual(changes(2,3,True), ())
        self.assertEqual(changes(1,3,True), ())
        self.assertEqual(changes(1,1,False), ())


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
        for name, bad in (("BTSpin", "BTMark"), ("BTZero", "BQHit"),
                          ("BTAction", "BQPoint"), ("BTLabel", "BTRoot"),
                          ("BTRoot", "BTMark"), ("BTSample", "BTChange"),
                          ("BTMark", "BTRoot"), ("BTShift", "BTSpin"),
                          ("BTChange", "BNBase"), ("BTDifferent", "BNDistinct"),
                          ("bt_three", "BTAction"), ("bt_supply", "BTMark"),
                          ("bt_tally", "BTMark"), ("bt_full", "BTSpin"),
                          ("bt_original", "BTRoot"), ("bt_companion", "BTShift"),
                          ("bt_detect", "BNSeparate")):
            with self.subTest(name=name,bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BTResult", "BWResult"), ("BTResult", "BTLocal"),
                           ("BTResult", "BTLine"), ("BTLine", "BTShift"), ("BTLine", "BJThird"),
                           ("BTResult", "BTPoints"), ("BTPoints", "BNSeparate"),
                           ("BTPoints", "BWCover"), ("BTPoints", "BZPair"),
                           ("BTPoints", "BTChange"), ("BTPoints", "BTDifferent"),
                           ("BTLocal", "BTRoot"), ("BTLocal", "BXProduct"),
                           ("BTLocal", "BTShift"), ("BTMark", "BXProduct"),
                           ("BTShift", "BTMark"), ("BTSample", "BTSpin")):
            with self.subTest(name=name,part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"bw_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
