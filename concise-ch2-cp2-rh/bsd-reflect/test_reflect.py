"""Exact rational-coordinate checks, followed by negative kernel tests."""
from fractions import Fraction as F
from itertools import product
import gzip
import json
import unittest

import check_reflect as audit
from check_reflect import BRANCH, NS, points
from test_twists import change
from test_companion import root, cubic


def point(d, pt):
    x, y = pt
    return y*y == x**3 + d**3


def image(m, pt):
    x, y = pt
    return m*m*x, m**3*y


def third(left, right):
    # BJThird uses the first point's tangent whenever the abscissas agree.
    x, u = left
    y, v = right
    slope = F(3*x*x, 2*u) if x == y else F(v-u, y-x)
    z = slope*slope - x - y
    return z, u+slope*(z-x)


def read(h, s, a, b, r):
    left = change(s, 2, a)/4
    right = change(s, 1, b)/3
    return left == right and left*h == r*r


def scan(d, X, s, a, b):
    # The partner is fixed by the distance product before reading the areas.
    h = F(d, 2)
    x = X/h
    r = x+2
    t = 12/r
    y = t-2
    left = change(s, x, a)/r
    right = change(s, y, b)/t
    if x != y and left == right:
        return root(h*left)
    return None


class Readings(unittest.TestCase):
    def test_graph(self):
        shifts = [F(1), F(-1), F(3, 7)]
        for d, s, a, b in product([F(-4), F(1), F(2), F(4), F(8), F(2, 9)],
                                  range(-10, 11), shifts, shifts):
            left = change(s, 2, a)/4
            right = change(s, 1, b)/3
            self.assertEqual(left == right, s == -3)
            for r in (F(0), F(1), F(-1), F(2), F(-2), F(1, 3), F(-1, 3)):
                self.assertEqual(read(d/2, s, a, b, r), s == -3 and point(d, (d, 2*d*r)))

    def test_reflected_ordinates(self):
        for q in range(1, 8):
            for p in range(-35, 36):
                d = F(p, q)
                for y in (F(0), F(1), F(4), F(-4), F(32), F(4, 27), F(3, 5)):
                    self.assertEqual(point(d, (d, y)), cubic(d, -d) == (2*y)**2)
                if d:
                    self.assertEqual(bool(root(2*d**3)), bool(root(d/2)))
                    self.assertEqual(bool(root(8*d**3)), bool(root(d/2)))

    def test_reflection_vs_chord(self):
        self.assertTrue(point(1, (0, 1)))
        self.assertTrue(point(1, (2, 3)))
        self.assertEqual(cubic(1, 1), 4)
        self.assertIsNone(root(2))
        self.assertTrue(point(2, (2, 4)))
        self.assertEqual(cubic(2, -2), 64)
        self.assertIsNone(root(-2))
        self.assertTrue(read(F(1), -3, F(7, 2), F(-4), F(1)))
        self.assertFalse(read(F(1, 2), -3, F(7, 2), F(-4), F(1)))

    def test_varying_rows(self):
        for d, num, den in product(range(1, 10), range(-27, 28), (1, 3, 5)):
            X = F(num, den)
            if X == -d:
                continue
            for s in (-15, -3, 0, 1):
                m = scan(d, X, s, F(5, 7), F(-2))
                Y = root(X**3+d**3)
                self.assertEqual(m is not None, s == -3 and Y is not None)
                if m is not None:
                    self.assertNotEqual(m, 0)
                    self.assertEqual(m, abs(Y/(X+d)))
                    self.assertTrue(point(d, (X, m*(X+d))))

    def test_product_matters(self):
        # Without rt = 12, different rows fit and give a rational slope
        # at a false reference. Their distances are 4 and 6.
        self.assertEqual(change(-15, 2, F(3))/4, 4)
        self.assertEqual(change(-15, 4, F(-1))/6, 4)
        self.assertFalse(point(2, (2, 8)))
        self.assertIsNone(scan(2, 2, -15, F(3), F(-1)))

    def test_seven(self):
        self.assertIsNone(root(2*7**3))
        self.assertIsNone(scan(7, 7, -3, F(2), F(-1)))
        self.assertEqual(scan(7, 21, -3, F(2), F(-1)), F(7, 2))
        pair = ((F(21), F(98)), (F(-7, 4), F(147, 8)))
        for x, y in pair:
            self.assertTrue(point(7, (x, y)))
            self.assertEqual(y/(x+7), F(7, 2))
        p = pair[0]
        for k in range(2, 8):
            p = third(p, p)
            x, y = p
            self.assertTrue(point(7, p))
            self.assertNotEqual(y, 0)
            self.assertEqual(x.numerator % 2, 1)
            self.assertEqual(x.denominator & -x.denominator, 2**(2*k))

    def test_growth(self):
        # The proof permits any whole constant c. Include negative
        # and singular examples and nonintegral starting rows.
        for a, b, v in product(range(-9, 10, 2), (1, 2, 3), (1, 2, 3, 5)):
            x, y = F(a, b*b), F(v, b**3)
            c = y*y-x**3
            if c.denominator != 1:
                continue
            for _ in range(4):
                old = x.denominator & -x.denominator
                x, y = third((x, y), (x, y))
                self.assertEqual(y*y, x**3+c)
                self.assertNotEqual(y, 0)
                self.assertEqual(x.numerator % 2, 1)
                self.assertGreater(x.denominator & -x.denominator, old)

    def test_incidence(self):
        start = (F(2), F(4))
        anchor = (F(-2), F(0))
        pts = [start, (F(1), F(3)), (F(1), F(-3)), anchor,
               third(start, start), third((1, 3), (1, 3))]
        for m in (F(1), F(-1), F(-2), F(3, 5), F(4, 3)):
            d = 2*m*m
            for p, q in product(pts, repeat=2):
                a = image(m, p)
                b = image(m, q)
                self.assertTrue(point(d, a) and point(d, b))
                self.assertEqual(image(1/m, a), p)
                if p == q == anchor:
                    with self.assertRaises(ZeroDivisionError):
                        third(a, b)
                    continue
                out = third(a, b)
                self.assertTrue(point(d, out))
                self.assertEqual(image(m, third(p, q)), out)
            self.assertEqual(third(image(m, anchor), image(m, start)), image(m, (1, 3)))
            self.assertEqual(third(image(m, (1, 3)), image(m, start)), image(m, anchor))

    def test_tangent_return(self):
        for m in (F(1), F(-2), F(3, 4)):
            d = 2*m*m
            for p in ((2, 4), (1, 3), (1, -3), third((2, 4), (2, 4))):
                a = image(m, p)
                z = third(a, a)
                self.assertTrue(point(d, z))
                self.assertEqual(third(a, z), a)
        self.assertEqual(third((0, 1), (0, 1)), (0, 1))

    def test_finite_lists(self):
        original = [(F(2), F(4))]
        for _ in range(6):
            p = original[-1]
            original.append(third(p, p))
        for m in (F(1), F(-1, 3), F(17, 9)):
            h = m*m
            pts = [image(m, p) for p in original]
            self.assertTrue(all(point(2*h, p) for p in pts))
            for stop in range(1, len(pts)):
                listed = [x for x, _ in pts[:stop]]*2
                self.assertEqual({x/h for x in listed}, {x for x, _ in original[:stop]})
                self.assertNotIn(pts[stop][0], listed)
                self.assertIsNotNone(root((pts[stop][0]/h-1)**2+3))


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
        for name, bad in (("BRScan", "BJPoint"), ("BRScan", "BSDOrderOne"),
                          ("BRScan", "BROdd"), ("BRVisit", "BPEven"),
                          ("BRRun", "BRScan"), ("BROdd", "BRVisit"),
                          ("br_pair", "BJPoint"), ("br_scan", "BROdd"),
                          ("br_run", "BRRead"), ("BRRead", "BJPoint"), ("BRRead", "BHOne"),
                          ("BRRead", "BSDOrderOne"), ("BRRead", "BZDual"),
                          ("BRScale", "BHOne"), ("BRLoop", "BRScale"),
                          ("br_generate", "BRRead"), ("br_list", "BJPoint"),
                          ("br_read", "br_generate"), ("br_dual", "br_value")):
            with self.subTest(name=name,bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BRResult", "BRFixed"), ("BRResult", "BRMove"),
                           ("BRResult", "BRSeven"), ("BRSeven", "BZClass"),
                           ("BRSeven", "BRRun"), ("BRSeven", "BRRead"),
                           ("BRSeven", "BRScan"), ("BRMove", "BJPoint"),
                           ("BRVisit", "BJThird"), ("BRRun", "IndexSum"),
                           ("BRFixed", "BZResult"), ("BRFixed", "BRMember"),
                           ("BRFixed", "BHOne"), ("BRFixed", "BYFamily"),
                           ("BRFixed", "BZLaw"), ("BRFixed", "BDLaw"),
                           ("BRLaw", "BHReach"), ("BRLaw", "BJGap"),
                           ("BRLaw", "BHOne"), ("BRLaw", "BZDual"),
                           ("BRMember", "BFBy"), ("BRRead", "BMFit")):
            with self.subTest(name=name,part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"bz_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
