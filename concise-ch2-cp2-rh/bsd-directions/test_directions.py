"""Independent checks of the numerical readings and the saved kernel."""
from fractions import Fraction as F
from itertools import product
import gzip
import json
import unittest

import check_directions as audit
from check_directions import BRANCH, NS, points
from check_217 import D, SCALE, coefficients, descent, prime_count, sign_test, split_example, upper
from test_reflect import point, third, scan, root


def base(x):
    return root(x) is not None or root(3*x) is not None


def span(p, x):
    return base(x) or base(p*x)


def distinct(r, t):
    return bool(r and t and not base(r) and not base(t) and not base(r*t))


P = (F(-42), F(3185))
Q = (F(1302), F(47089))
W = (F(-D), F(0))


class Readings(unittest.TestCase):
    def test_forced_relations(self):
        l = 6
        g, h = l+1, l*l-l+1
        self.assertEqual(g*h, l**3+1)
        self.assertEqual(g*h, D)
        self.assertEqual(h*h+l*h+l*l, g*(2*l+1)**2)
        self.assertEqual(P, (-l*g, g*g*(l-1)*(2*l+1)))
        self.assertEqual(Q, (l*D, D**2))
        for A in (P, Q, W):
            self.assertTrue(point(D, A))
        for a, x in ((2, g), (5, h), (14, D)):
            self.assertTrue(a*a < x < (a+1)**2)
            self.assertEqual(x % 3, 1)
        r, t = P[0]+D, Q[0]+D
        self.assertEqual((r, t), (g*25, h*49))
        self.assertTrue(distinct(r, t))

    def test_same_reference(self):
        for z, a, b in product(range(-12, 5), (F(1), F(-3, 5)), (F(4), F(-2))):
            for d, (x, y) in ((D, P), (D, Q), (2, (F(2), F(4))), (2, (F(1), F(3)))):
                slope = scan(d, x, z, a, b)
                self.assertEqual(slope, y/(x+d) if z == -3 else None)
        self.assertFalse(distinct(2+2, 1+2))

    def test_third(self):
        for d, A, B in ((D, P, Q), (2, (F(1), F(3)), (F(2), F(4)))):
            anchor = (-F(d), F(0))
            samples = [A, B, anchor, third(A, B), third(A, A), third(B, B),
                       third(A, anchor), third(B, anchor)]
            samples += [(x, -y) for x, y in samples]
            for left, right in product(samples, repeat=2):
                x, u = left
                y, v = right
                if x == y and not u:
                    continue
                m = F(3*x*x, 2*u) if x == y else F(v-u, y-x)
                out = third(left, right)
                self.assertTrue(point(d, out))
                r, s, t = x+d, y+d, out[0]+d
                self.assertEqual(r*s*t, (u-m*r)**2)
                if not r:
                    self.assertEqual(s*t, 3*d*d)
                if not s:
                    self.assertEqual(r*t, 3*d*d)
                for seed in (F(1), F(7), F(31), F(217), F(1, 7)):
                    if span(seed, r) and span(seed, s):
                        self.assertTrue(span(seed, t))

    def test_exclusion(self):
        r, s = P[0]+D, Q[0]+D
        for p, q in product(range(-250, 251), range(1, 19)):
            seed = F(p, q) or F(1)
            self.assertTrue(span(seed, seed))
            self.assertTrue(span(seed, 0))
            self.assertFalse(span(seed, r) and span(seed, s))
        # The second point on an anchor chord has the same class
        # after allowing the factor three.
        self.assertFalse(distinct(r, third(P, W)[0]+D))
        self.assertFalse(distinct(s, third(Q, W)[0]+D))

    def test_ordinary_descent(self):
        self.assertEqual(descent(), {**dict.fromkeys([-217,-93,-21,-1,3,7,31,651],16),
                                     **dict.fromkeys([-31,-7,21,93],9),
                                     **dict.fromkeys([-651,217],49)})

    def test_shared_abscissa(self):
        for d in (1, 2, 7, 37, 37*9, 217):
            for x in (F(-3*d, 4), -d, 0, d, F(2, 7)):
                defect = 9*(x**3+d**3) - x*(x*x+6*d*x-3*d*d)
                self.assertEqual(defect, (4*x+3*d)*(2*x*x-3*d*x+3*d*d))
                self.assertEqual(defect == 0, 4*x == -3*d)
        for r,t in product((1, 3, 37, 111), repeat=2):
            self.assertFalse(distinct(F(r), F(t)))
        a, parts = split_example()
        self.assertEqual(sum(bool(v) for v in a), 119)
        self.assertEqual(len(parts), 7)
        self.assertEqual(max(b for _,_,b in parts), F(-45342346847,62500000000))
        for p in (5, 7, 11, 13, 19, 37, 43):
            pairs = sum((y*y-x**3-37**3) % p == 0 for x,y in product(range(p), repeat=2))
            self.assertEqual(a[p], p-pairs)
        self.assertTrue(all(a[i] == 0 for p in (2,3,37) for i in range(p,len(a),p)))

    def test_rounding(self):
        for q in (F(19, 21), F(217, 218), F(1, 3), F(1)):
            for a in ([1,-5,2,-3], [-1,-8,9], [0,0,-8], [2,-9,0,3,0,1]):
                gap = upper(a,q) - sum(c*q**i for i,c in enumerate(a))
                self.assertTrue(0 <= gap < F(len(a), SCALE))

    def test_ordinary_order(self):
        a = coefficients()
        for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43):
            pairs = sum((y*y - x**3 - D**3) % p == 0 for x,y in product(range(p), repeat=2))
            self.assertEqual(pairs, prime_count(p,D))
            self.assertEqual(a[p], p-pairs)
        self.assertTrue(all(a[i] == 0 for p in (2,3,7,31) for i in range(p,len(a),p)))
        for m in range(2, len(a)):
            p = next((j for j in range(2, m+1) if m%j == 0))
            if p != m and 6*D % p:
                self.assertEqual(a[m], a[p]*a[m//p] - (0 if m%(p*p) else p*a[m//p//p]))
        sections = sign_test(a)
        self.assertEqual(len(sections), 20)
        self.assertLess(max(b for _,_,b in sections), F(-2,3))
        a[19] = -a[19]
        with self.assertRaises(ValueError):
            sign_test(a)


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
        for name, bad in (("BNRead", "BJPoint"), ("BNAreas", "BSDOrderOne"),
                          ("BNAreas", "BIOrderTwo"), ("BNAreas", "BNPoints"),
                          ("BNPoints", "BNSeparate"), ("BNPoints", "BHClosed"),
                          ("BNSeparate", "BNBase"), ("BNSeparate", "BRScan"),
                          ("BNDistinct", "BJPoint"), ("BNLaw", "BNLift"),
                          ("bn_witness", "BSDOrderOne"), ("bn_separate", "BNBase"),
                          ("bn_areas", "BNSeparate")):
            with self.subTest(name=name,bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BNResult", "BRResult"), ("BNResult", "BNCompare"),
                           ("BNResult", "BYFamily"), ("BNResult", "BNFamily"),
                           ("BNCompare", "BIOrderTwo"), ("BNCompare", "BNAreas"),
                           ("BNCompare", "BHOne"), ("BNCompare", "BNSeparate"),
                           ("BNFamily", "BNPoints"), ("BNFamily", "BNDistinct"),
                           ("BNSeparate", "BHClosed"), ("BNRead", "BRScan")):
            with self.subTest(name=name,part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"br_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
