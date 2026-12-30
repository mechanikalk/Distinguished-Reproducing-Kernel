"""Exact coordinate comparisons and rejection tests on the saved kernel."""
from fractions import Fraction as F
from math import isqrt
import gzip
import json
import unittest

import check_companion as audit
from check_companion import BRANCH, NS, points


def root(x):
    x = F(x)
    if x < 0:
        return None
    y = F(isqrt(x.numerator), isqrt(x.denominator))
    return y if y*y == x else None


def cubic(d, v):
    return v*(v*v+6*d*v-3*d*d)


def measure(d, left, right):
    (x, y), (z, w) = left, right
    assert x != z and (x+d)*(z+d) != 0
    assert y*y == x**3+d**3 and w*w == z**3+d**3
    m = F(y, x+d)
    assert m == F(w, z+d)
    return m*m, y-w


def recover(d, v, b):
    m = root(v)
    if not m or b*b != cubic(d, v):
        return None
    s, delta = v+3*d, b/m
    return tuple((r-d, m*r) for r in ((s+delta)/2, (s-delta)/2))


class Readings(unittest.TestCase):
    def test_same_slope(self):
        for d, left, right in ((1, (2, 3), (0, 1)), (2, (2, 4), (1, 3))):
            v, b = measure(d, left, right)
            self.assertEqual((v, b), (1, 3-d))
            self.assertEqual(recover(d, v, b), (left, right))
            self.assertEqual(recover(d, v, -b), (right, left))
            self.assertEqual(recover(d, v, b+1), None)

    def test_blank_and_negative(self):
        self.assertEqual(cubic(2, -2), 64)
        self.assertEqual(cubic(1, -2), 22)
        self.assertIsNone(root(22))
        self.assertIsNone(recover(2, -2, 8))
        for d in range(1, 40):
            self.assertEqual(cubic(d, 0), 0)
            self.assertIsNone(recover(d, 0, 0))

    def test_forward(self):
        # Construct the partner by the third intersection on the first cubic.
        for x in range(60):
            u = x**3+8
            d, a, y = 2*u, x*u, u**2
            m = F(y, a+d)
            t = m*m+d-a
            self.assertNotEqual(a, t)
            w = m*(t+d)
            v, b = measure(d, (a, y), (t, w))
            self.assertEqual(cubic(d, v), b*b)
            self.assertEqual(recover(d, v, b), ((a, y), (t, w)))
            self.assertEqual((a+d)*(t+d), 3*d*d)
            self.assertEqual((a+t+2*d)/u, v/u+6)

    def test_reverse(self):
        lifted, omitted = set(), set()
        for d in range(1, 26):
            for z in range(1, 7):
                for a in range(-120, 121):
                    v = F(a, z*z)
                    b = root(cubic(d, v))
                    if b is None or not v:
                        continue
                    pts = recover(d, v, b)
                    if root(v):
                        self.assertEqual(measure(d, *pts), (v, b))
                        lifted.add((d, v))
                    else:
                        self.assertIsNone(pts)
                        omitted.add((d, v))
                    if v < 0:
                        self.assertTrue(any(3*d*d % k == 0 and root(-v/k)
                                            for k in range(1, 3*d*d+1)))
                        if root(-v/2):
                            self.assertEqual(d % 2, 0)
                            self.assertFalse(root(d))
        self.assertTrue({(1, 1), (2, 1)} <= lifted)
        self.assertIn((2, -2), omitted)

    def test_reflection(self):
        for q in range(1, 11):
            for p in range(1, 100):
                d = F(p, q)
                y = root(d**3+d**3)
                b = root(cubic(d, -d))
                m = root(d/2)
                self.assertEqual(y is None, m is None)
                self.assertEqual(b is None, m is None)
                if m:
                    self.assertEqual(y, 2*d*m)
                    self.assertEqual(b, 2*y)
                    self.assertIsNone(recover(d, -d, b))

    def test_square_change(self):
        for d, v, b in ((1, 1, 2), (2, 1, 1), (2, -2, 8)):
            for i in range(-10, 11):
                if i:
                    r = F(i, 3)
                    f, V, B = r*r*d, r*r*v, r**3*b
                    self.assertEqual(cubic(f, V), B*B)
                    self.assertEqual(bool(root(V)), bool(root(v)))
                    self.assertEqual(bool(root(-V/2)), bool(root(F(-v, 2))))
                    self.assertEqual((V/r**2, B/r**3), (v, b))

    def test_square_and_twice_square(self):
        for a in range(1, 40):
            d = 2*a*a
            self.assertEqual(cubic(d, -d), (8*a**3)**2)
            self.assertIsNone(recover(d, -d, 8*a**3))
            for b in range(1, 35):
                self.assertIsNone(root(cubic(a*a, -2*F(b, a)**2)))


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
        for name, bad in (("BZPair", "BZDual"), ("BZPair", "BPTrace"),
                          ("BZDual", "BZPair"), ("BZDual", "BPSquare"),
                          ("BZClass", "CountDvd"), ("bz_classes", "bz_extra"),
                          ("bz_change", "bz_even"), ("bz_back", "bz_forward"),
                          ("bz_product", "bz_trace"), ("bz_trace", "bz_product")):
            with self.subTest(name=name,bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BZResult", "BYResult"), ("BZResult", "BZLaw"),
                           ("BZResult", "BHOne"), ("BZResult", "BYExample"),
                           ("BZResult", "BMFit"), ("BZResult", "BZClass"),
                           ("BZLaw", "BPSquare"), ("BZLaw", "BZPair"),
                           ("BZLaw", "BZDual"), ("BZDual", "BZDelta"),
                           ("BZClass", "BFBy")):
            with self.subTest(name=name,part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"by_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
