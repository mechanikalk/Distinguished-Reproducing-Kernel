"""Check descent in rational coordinates and challenge the saved kernel audit."""
from fractions import Fraction as Q
from math import gcd
import gzip
import json
import unittest

import check_height as audit
from check_height import NS, BRANCH, points
from test_sources import ANCHOR, G, bits, chord, expand, reconstruct, roots, tangent, trace


def size(point):
    x, y = point
    a = max(roots(x+2))
    b = a.denominator
    return a.numerator, b, abs(b*b*y/a)


def partner(point):
    x, y = point
    t = 12/(x+2)
    return t-2, t*y/(x+2)


def data(point):
    """Read the intermediate point, then choose the square-side source."""
    x, _ = point
    a, b, C = size(point)
    if bits(point)[1]:
        z, Z = point
        d = b
    else:
        (z, Z), _, _ = chord(point)
        d = abs(a*a-4*b*b)
    candidates = {(y, abs(v)) for y, v, _ in reconstruct(z) if roots(y+2)}
    source, = candidates
    return (z, Z), d, source


class Coordinates(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sample = expand()
        cls.side = {pt for pt in cls.sample if bits(pt)[0]}

    def test_cleared_trace_and_slope(self):
        for point in self.side:
            x, y = point
            a, b, C = size(point)
            self.assertEqual(C.denominator, 1)
            self.assertEqual(gcd(a,b), 1)
            self.assertNotEqual(a % 3, 0)
            self.assertEqual(C*C, b**4*trace(x))
            self.assertEqual(C*C, (a*a-3*b*b)**2 + 3*b**4)
            self.assertEqual(C, abs(a*b*y/(x+2)))
            self.assertLess(abs(a*a-3*b*b), C)
            self.assertLess(b*b, C)
            self.assertLess(abs(a*a-4*b*b), 2*C)

    def test_divisors_and_exception(self):
        cases = set()
        for point in self.side:
            a,b,C = size(point)
            N = abs(a**4-12*b**4)
            t = 2*a*b*C.numerator
            self.assertEqual(gcd(N,t), 4 if a % 2 == 0 else 1)
            z, _ = tangent(point)
            root = max(roots(z+2))
            self.assertEqual(root, Q(N,t))
            for d in (root.denominator, 3*root.denominator, 11*root.denominator):
                self.assertEqual(d*N % t, 0)
                self.assertEqual((4 if a%2 == 0 else 1)*d % t, 0)
                if d < 2*C:
                    self.assertEqual(point[0], 2)
                    cases.add('exception')
            cases.add(a%2)
        self.assertEqual(cases, {0, 1, 'exception'})

    def test_descent_and_reversal(self):
        kinds = set()
        for point in self.side:
            x,y = point
            if x == 2:
                continue
            a,b,C = size(point)
            (z,Z), d, source = data(point)
            self.assertEqual(Z*Z,z**3+8)
            self.assertEqual(tangent(source)[0], z)
            self.assertGreater(d,0)
            self.assertLess(d,2*C)
            for root in roots(z+2):
                self.assertEqual((d*root).denominator, 1)
            if x != z:
                self.assertEqual(chord((z,Z))[0], point)
                self.assertEqual((a*a-4*b*b)**2*(z+2), 4*(a*b-b*b*y/max(roots(x+2)))**2)
            kinds.add((x == z, y > 0))
            if source != G:
                self.assertLessEqual(2*size(source)[2],d)
                self.assertLess(size(source)[2],C)
        self.assertEqual(len(kinds),4)

    def test_terminate_on_the_entire_sample(self):
        for point in self.sample - {ANCHOR}:
            other = partner(point)
            self.assertEqual(partner(other), point)
            self.assertNotEqual(bits(point)[0], bits(other)[0])
            p = point if bits(point)[0] else other
            seen = set()
            while p[0] != 2:
                self.assertNotIn(p[0],seen)
                seen.add(p[0])
                p = data(p)[2]
            self.assertEqual(abs(p[1]),4)

    def test_no_single_seed(self):
        # Three proper closed families. Each input is in at least one.
        def patterns(p):
            t, h = bits(p)
            return t,h,t == h
        for pt in self.sample:
            self.assertTrue(any(patterns(pt)))
        self.assertFalse(any(x and y for x,y in zip(patterns(G), patterns(ANCHOR))))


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
        for name, bad in (("BHReach", "BJTrace"), ("BHClosed", "BHSize"),
                          ("BHOne", "BSDOrderOne"), ("BHSize", "BGStep"),
                          ("BHReach", "BHOne"), ("BHOne", "BFExact")):
            with self.subTest(name=name,bad=bad):
                deps = self.data[NS+name][3]
                deps.append(NS+bad)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_conclusions(self):
        for name, part in (("BHResult", "BHOne"), ("BHResult", "BJGap"),
                           ("BHResult", "BGClosed"), ("BHResult", "BDLaw"),
                           ("BHOne", "BHClosed"), ("BHOne", "BHReach"),
                           ("BHOne", "IndexSum")):
            with self.subTest(name=name,part=part):
                deps = self.data[NS+name][3]
                index = deps.index(NS+part)
                deps.pop(index)
                try:
                    self.rejected("Missing statement component")
                finally:
                    deps.insert(index,NS+part)

    def test_supplier_change(self):
        self.data[NS+"bd_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
