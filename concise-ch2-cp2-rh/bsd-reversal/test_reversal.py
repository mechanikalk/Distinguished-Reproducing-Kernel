"""Check rational chord readings, remainders and saved proof dependencies."""
from fractions import Fraction as F
from itertools import product
import gzip
import json
import unittest

import check_reversal as audit
from check_reversal import BRANCH, NS, points
from test_reflect import third, point
from test_companion import cubic, root, recover, measure


def second(d, v, b):
    if not v or cubic(d, v) != b*b:
        return None
    z = F(-3*d*d, v)
    slope = F(b, v)
    return (z, slope*z), (slope*slope/4-d, (b-slope*z)/8)


def backwards(d, x, y):
    slope = root(4*(x+d))
    if not slope:
        return None
    gap = 8*y/slope
    total = slope*slope-6*d
    v, z = (total+gap)/2, (total-gap)/2
    if not v or not z or v == z:
        return None
    if cubic(d, v) != (slope*v)**2 or cubic(d, z) != (slope*z)**2:
        return None
    return (v, slope*v), (z, slope*z)


def double_value(d, x):
    t = 4*(x+d)
    return t*((t-6*d)**2+12*d*d)


def local(d, x, y, modulus):
    return (double_value(d, x) - (8*y)**2) % modulus == 0


def prime(p):
    return p >= 2 and all(p % n for n in range(2, p))


def a_p(d, p, hit):
    return p-sum(hit(d, x, y, p) for x, y in product(range(p), repeat=2))


def word(d, n, hit, cache):
    if n == 1:
        return 1
    p = next(m for m in range(2, n+1) if n % m == 0)
    if 6*d % p == 0:
        return 0
    if p not in cache:
        cache[p] = a_p(d, p, hit)
    m = n//p
    return cache[p]*word(d, m, hit, cache) - (p*word(d, m//p, hit, cache) if m%p == 0 else 0)


def original(d, x, y, p):
    return (x**3+d**3-y*y) % p == 0


# The two rank-two examples have their distance classes distributed
# differently between the two curves.
SEEDS = [(1, 0, 1), (1, 2, 3), (2, 1, 3), (2, 2, 4), (7, 21, 98),
         (37, F(-111, 4), F(37**2, 8)), (37, 407, 8214),
         (217, -42, 3185), (217, 1302, 47089)]


class Readings(unittest.TestCase):
    def test_cycle(self):
        for d, a, b in SEEDS:
            for sign in (-1, 1):
                x, y = F(a), F(sign*b)
                for _ in range(5):
                    self.assertTrue(point(d, (x, y)))
                    r, s = x+d, 3*d*d/(x+d)
                    m = y/r
                    v, h = measure(d, (x, y), (s-d, m*s))
                    (z, u), (next_x, next_y) = second(d, v, h)
                    tangent = F(3*x*x, 2*y)
                    self.assertEqual(h/v, 2*(tangent-m))
                    self.assertEqual(v+z, (h/v)**2-6*d)
                    self.assertEqual(z*v, -3*d*d)
                    self.assertEqual(cubic(d, z), u*u)
                    self.assertTrue(point(d, (next_x, next_y)))
                    self.assertEqual(second(d, z, u)[1], (next_x, -next_y))
                    self.assertEqual(next_x, (tangent-m)**2-d)
                    x, y = third((x,y), (x,y))
                    self.assertEqual(x, next_x)
                    self.assertIn(y, (next_y, -next_y))

    def test_reverse_image(self):
        for d, x, y in SEEDS:
            r = x+d
            partner = F(3*d*d, r)
            for a in (r, partner):
                b = a*F(y, r)
                pair = backwards(d, a-d, b)
                self.assertEqual(pair is not None, root(a) is not None)
                if pair:
                    self.assertEqual(second(d, *pair[0]), (pair[1], (a-d, b)))
                self.assertIsNone(backwards(d, a-d, 2*b))
            self.assertEqual(root(r) is not None or root(3*r) is not None,
                             bool(backwards(d,x,y) or backwards(d,partner-d,partner*F(y,r))))
            self.assertIsNone(backwards(d,-d,0))

    def test_original_image(self):
        for d,v,b in [(2,-2,8), (1,1,2), (2,1,1), (37,F(-111,4),F(3*37**2,8)),
                      (37,148,2738)]:
            (z, u), out = second(d,v,b)
            self.assertNotEqual(v, z)
            self.assertEqual(v*z, -3*d*d)
            self.assertTrue(point(d,out))
            self.assertEqual(bool(recover(d,v,b) or recover(d,z,u)),
                             root(v) is not None or root(-3*v) is not None)
            self.assertIsNone(second(d,v,2*b))
        self.assertIsNone(second(1,0,0))

    def test_two_directions(self):
        d = 37
        x,y = F(-3*d,4),F(d*d,8)
        r = x+d
        s = 3*d*d/r
        self.assertIsNone(backwards(d,x,y))
        self.assertIsNone(backwards(d,s-d,s*y/r))
        (z,u), _ = second(d,x,3*y)
        self.assertIsNone(recover(d,x,3*y))
        self.assertIsNone(recover(d,z,u))
        for d,x,y in SEEDS[-2:]:
            v,h = measure(d,(x,y),third((x,y),(-d,0)))
            self.assertIsNotNone(recover(d,v,h))
            self.assertIsNone(backwards(d,x,y))

    def test_three_positions(self):
        def covered(d, pt):
            x, y = pt
            s = F(3*d*d, x+d)
            return bool(backwards(d, x, y) or backwards(d, s-d, s*F(y, x+d)))

        def base(r):
            return root(r) is not None or root(3*r) is not None

        seen = set()
        for (d,x,u),(e,y,v) in product(SEEDS, repeat=2):
            if d != e:
                continue
            for sign in (1, -1):
                left, right = (x,u), (y,sign*v)
                z, b = third(left, right)
                self.assertTrue(point(d, (z,b)))
                if z == -d:
                    self.assertTrue(base((x+d)*(y+d)))
                    continue
                for last in ((z,b),(z,-b)):
                    r, s = x+d, y+d
                    answers = [covered(d, pt) for pt in (left, right, last)]
                    self.assertEqual(answers, [base(r), base(s), base(r*s)])
                    if not any(answers):
                        seen.add(d)
        self.assertEqual(seen, {217})

    def test_scale_all_moduli(self):
        for d,x,y in product((1,2,4,7,37,217), range(12), range(11)):
            self.assertEqual(double_value(d,x), 64*(x**3+d**3))
            for m in range(1, 48):
                self.assertEqual(local(d,x,y,64*m), original(d,x,y,m))
                if m % 2:
                    self.assertEqual(local(d,x,y,m), original(d,x,y,m))

    def test_two(self):
        for d in range(1,50):
            self.assertEqual(a_p(d,2,original), 0)
            self.assertEqual(a_p(d,2,local), -2)
            self.assertTrue(all(local(d,x,y,2) for x,y in product(range(2), repeat=2)))

    def test_every_cell(self):
        for p in filter(prime,range(3,44)):
            for d in (1,2,3,5,7,11,25,37,217):
                hits = [(x,y) for x,y in product(range(p),repeat=2) if original(d,x,y,p)]
                self.assertEqual(hits, [(x,y) for x,y in product(range(p),repeat=2)
                                        if local(d,x,y,p)])
                self.assertEqual(len({((4*(x+d))%p,8*y%p) for x,y in hits}),len(hits))

    def test_companion_count(self):
        # Ordinary finite-field comparison in IDENTIFICATION.md.
        # Count all companion points, including nonsquare positions.
        for p in filter(prime,range(2,54)):
            squares = [0]*p
            for y in range(p):
                squares[y*y % p] += 1
            for d in range(p):
                direct = sum(squares[(x**3+d**3) % p] for x in range(p))
                other = sum(squares[cubic(d,v) % p] for v in range(p))
                self.assertEqual(direct, other)
                if 6*d % p == 0:
                    self.assertEqual(other, p)
                    continue
                fibres = [0]*p
                for r in range(1,p):
                    v = (r-3*d+3*d*d*pow(r,-1,p))%p
                    fibres[v] += 1
                for v,hits in enumerate(fibres):
                    self.assertEqual(hits, squares[((v+3*d)**2-12*d*d)%p])
                self.assertEqual(1+sum(a*b for a,b in zip(fibres,squares)),direct)

    def test_coefficients(self):
        for d in (1,2,5,7,25,37,217):
            base, back = {}, {}
            for n in range(1,151):
                self.assertEqual(word(d,n,original,base), word(d,n,local,back))
            self.assertEqual(base, back)
            self.assertNotIn(2,back)
            self.assertNotIn(3,back)
            self.assertFalse(any(d % p == 0 for p in back))
            for p in back:
                self.assertEqual(word(d,p*p,local,back), back[p]**2-p)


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
        for name, bad in (("BWChord", "BZLift"), ("BWFirst", "BPContact"),
                          ("BWStep", "BJThird"), ("BWVisit", "BRVisit"),
                          ("BWThree", "BNBase"), ("bw_product", "BWCover"),
                          ("BWFrom", "BPSquare"), ("BWMod", "BQPoint"),
                          ("BWRule", "BQCount"), ("bw_measure", "BJPoint"),
                          ("bw_observe", "BWImage"), ("bw_twice", "BWChord"),
                          ("bw_local", "bw_twice"), ("bw_scaled", "bw_cancel"),
                          ("bw_cycle", "BWImage"), ("bw_turn", "BPSquare")):
            with self.subTest(name=name,bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BWResult", "BNResult"), ("BWResult", "BWRemainders"),
                           ("BWResult", "BWTriple"), ("BWTriple", "BNDistinct"),
                           ("BWResult", "BWArithmetic"), ("BWResult", "BYCounts"),
                           ("BWArithmetic", "BWAgain"), ("BWArithmetic", "BWVisit"),
                           ("BWArithmetic", "BRVisit"), ("BWArithmetic", "BNBase"),
                           ("BWChord", "BZDual"), ("BWStep", "BWFirst"),
                           ("BWRemainders", "BQPoint"), ("BWRemainders", "BWCount"),
                           ("BWRemainders", "BXProduct"), ("BWRule", "BWCount")):
            with self.subTest(name=name,part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"bn_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
