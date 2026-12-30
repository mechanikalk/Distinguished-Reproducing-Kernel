"""Exact rational diagnostics and negative controls for the tangent sources."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
import gzip
import json
import unittest

import check_sources as audit
from check_sources import BRANCH, NS, points
from test_four import ANCHOR, bits, expand, trace
from test_contact import roots, sources


G = Q(2), Q(4)


def quadratic(b, c):
    """All rational roots of X² + bX + c."""
    return {(-b + t)/2 for t in roots(b*b - 4*c)}


def reconstruct(z):
    """Recover the sources from z alone, without a trace or class test.

    Eliminating the tangent slope gives (r²−12)² = 4(z+2)r(r²−6r+12)
    for r = x+2. Divide by r² and solve first for p = r+12/r.
    """
    v = z + 2
    for p in quadratic(-4*v, 24*v - 48):
        for r in quadratic(-p, Q(12)):
            x = r - 2
            for y in roots(x**3 + 8):
                yield x, y, 3*x*x/(2*y)


def tangent(point):
    x, y = point
    h = 3*x*x/(2*y)
    z = h*h - 2*x
    return z, y + h*(z-x)


def chord(point):
    """The third intersection with the line from (2,4), retaining its sign."""
    x, y = point
    m = (y - G[1])/(x - G[0])
    d = G[1] - m*(G[0] + 2)
    z = m*m - G[0] - x
    return (z, m*(z+2) + d), m, d


class Coordinates(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sample = expand()
        cls.outputs = {tangent(p)[0] for p in cls.sample - {ANCHOR}}

    def test_reconstruction_from_residual(self):
        for z in self.outputs | {x for x, _ in self.sample}:
            restored = set(reconstruct(z))
            self.assertEqual(restored, set(sources(z)))
            for x, y, h in restored:
                self.assertEqual(y*y, x**3 + 8)
                self.assertEqual(2*h*y, 3*x*x)
                self.assertEqual(h*h, 2*x + z)
                self.assertEqual((y + h*(z-x))**2, z**3 + 8)
        for z in map(Q, (-2, 1, 2)):
            self.assertFalse(set(reconstruct(z)))
        self.assertEqual({(x,y) for x,y,_ in reconstruct(Q(-7,4))},
                         {(1,3), (1,-3), (2,4), (2,-4)})

    def test_unique_square_trace_abscissa(self):
        for z in self.outputs:
            restored = set(reconstruct(z))
            self.assertEqual(len(restored), 4)
            xs = {x for x,_,_ in restored}
            self.assertEqual(len(xs), 2)
            selected = {x for x in xs if roots(trace(x))}
            self.assertEqual(len(selected), 1)
            self.assertEqual(selected, {x for x in xs if roots(x+2)})
            for x, y, h in restored:
                self.assertNotEqual(y, 0)
                self.assertIn((x, -y, -h), restored)
                r = x + 2
                m, t = y/r, 12/r
                self.assertNotEqual(r, t)
                self.assertEqual({x, t-2}, xs)
                self.assertIn((t-2, m*t), {(u,v) for u,v,_ in restored})
                self.assertEqual(m*m, r+t-6)
                self.assertEqual((m-h)**2, z+2)
                self.assertEqual(2*m*(m-h), t-r)

    def test_link_in_both_directions(self):
        signs = set()
        for x, y in self.sample:
            if x == G[0] or bits((x,y)) != (True, False):
                continue
            (z, v), m, d = chord((x,y))
            self.assertNotEqual(z, G[0])
            self.assertEqual(v*v, z**3 + 8)
            self.assertEqual(bits((z,v)), (True, True))
            self.assertEqual(4*(x+2)*(z+2), d*d)
            self.assertEqual(chord((z,v)), ((x,y), m, d))
            self.assertNotEqual(chord((z,-v))[0], (x,y))
            signs.add(y > 0)
        self.assertEqual(signs, {False, True})

    def test_step_from_selected_source(self):
        seen = set()
        for point in self.sample:
            x, y = point
            square, even = bits(point)
            if not square or x == G[0]:
                continue
            z, v = point if even else chord(point)[0]
            chosen = {(u,r) for u,r,_ in reconstruct(z) if roots(trace(u))}
            self.assertEqual(len({u for u,_ in chosen}), 1)
            self.assertEqual({tangent(p) for p in chosen}, {(z,v), (z,-v)})
            # Closure uses the attained abscissa, allowing either output sign.
            self.assertEqual((z,v) if even else chord((z,v))[0], point)
            seen.add((even, y > 0))
        self.assertEqual(seen, {(True,True), (True,False), (False,True), (False,False)})

    def test_cover_from_the_square_side(self):
        for x, y in self.sample - {ANCHOR}:
            if roots(trace(x)):
                continue
            m = y/(x+2)
            z = m*m + 2 - x
            v = m*(z+2)
            self.assertEqual(v*v, z**3 + 8)
            self.assertTrue(roots(trace(z)))
            self.assertEqual((v/(z+2))**2 + 2 - z, x)

    def test_line_rule_on_six_signed_points(self):
        # Build the domain and the line constraints using incidence alone.
        z, v = tangent(G)
        self.assertEqual(chord((z,v))[0], G)
        third = chord((z,-v))[0]
        domain = [(x, y*sign) for x,y in (G, (z,v), third) for sign in (1,-1)]
        self.assertEqual(len(set(domain)), 6)
        lines = []
        for i, j in combinations_with_replacement(range(len(domain)), 2):
            (x, u), (y, t) = domain[i], domain[j]
            if i != j and x == y:
                continue
            m = 3*x*x/(2*u) if i == j else (t-u)/(y-x)
            lines.extend((i, j, k) for k,(r,_) in enumerate(domain) if r == m*m-x-y)
        allowed = {test for test in product((False, True), repeat=len(domain))
                   if all(test[k] == (test[i] == test[j]) for i,j,k in lines)}
        contact = tuple(bool(set(reconstruct(x))) for x,_ in domain)
        self.assertEqual(allowed, {contact, (True,)*len(domain)})
        self.assertFalse(contact[0])
        self.assertTrue(contact[2])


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

    def test_extra_hypothesis(self):
        self.args[audit.ENTRY].append(["premise", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_source_assumes_trace(self):
        self.data[NS + "BGSource"][3].append(NS + "BJTrace")
        self.rejected("Dependent measurements")

    def test_source_assumes_attainment(self):
        self.data[NS + "BGSource"][3].append(NS + "BPFromContact")
        self.rejected("Dependent measurements")

    def test_rule_on_an_arbitrary_subset(self):
        deps = self.data[NS + "BGRule"][3]
        for forbidden in ("BPFromContact", "BJTrace", "BFEven"):
            with self.subTest(dependency=forbidden):
                deps.append(NS + forbidden)
                try:
                    self.rejected("Dependent measurements")
                finally:
                    deps.pop()

    def test_missing_link(self):
        self.data[NS + "BGStep"][3].remove(NS + "BGLink")
        self.rejected("Missing statement component")

    def test_missing_both_signs(self):
        self.data[NS + "BGExact"][3].remove(NS + "BGBoth")
        self.rejected("Missing statement component")

    def test_missing_public_step(self):
        self.data[audit.RESULT][3].remove(NS + "BGStep")
        self.rejected("Missing statement component")

    def test_missing_public_source_classification(self):
        self.data[audit.RESULT][3].remove(NS + "BGExact")
        self.rejected("Missing statement component")

    def test_missing_public_line_character(self):
        self.data[audit.RESULT][3].remove(NS + "BGOne")
        self.rejected("Missing statement component")

    def test_changed_supplier(self):
        self.data[NS + "bj_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
