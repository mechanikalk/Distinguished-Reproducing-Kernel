"""Exact sanity checks and dependency mutations for the radial response."""
from fractions import Fraction as F
import gzip
import json
import unittest

import check_response as check


def coordinates(a, b, c, d):
    return a, a + b/3, a + (2*b+c)/3, a+b+c+d


def evaluate(coeff, q):
    return sum(value*q**j for j, value in enumerate(coeff))


def blend(weights, q):
    s = 1-q
    return sum(w*v for w, v in zip(weights, [s**3, 3*q*s*s, 3*q*q*s, q**3], strict=True))


def action(coeff, u=1, v=-1):
    # Multiply by the measured contraction between formal derivatives.
    return tuple(-(j+2)*(u*(j+1)*b + v*j*a)
                 for j, (a, b) in enumerate(zip(coeff, (*coeff[1:], 0), strict=True)))


class ResponseChecks(unittest.TestCase):
    def test_weight(self):
        for a in (0, 1, 2, 3, 4, F(3, 5), F(11, 7)):
            q = F(a, 1+a)
            s = 1-q
            contraction = a*(1+a)**2 * s**4
            self.assertEqual(contraction, q*s)
            self.assertEqual(q*contraction, q**2-q**3)
            self.assertEqual(3*q*contraction, blend((0, 0, 1, 0), q))
            self.assertEqual(2*s == 1, a == 1)

    def test_both_presentations(self):
        for coeff in [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0),
                      (0, 0, 0, 1), (-1, 2, F(-3, 2), F(7, 9))]:
            coeff = tuple(map(F, coeff))
            weights = coordinates(*coeff)
            a, b, c, d = weights
            self.assertEqual(coordinates(*action(coeff)),
                             (6*(a-b), 3*(b-a)+6*(b-c), 4*(c-b)+4*(c-d), 3*(d-c)))
            for q in (F(0), F(1, 2), F(2, 3), F(3, 4), F(3, 19)):
                self.assertEqual(blend(weights, q), evaluate(coeff, q))

    def test_fourth_coefficient(self):
        for label in [0, 3, 8, 15, 24, F(-1), F(5, 3)]:
            coeff = [F(1)]
            for j in range(4):
                coeff.append(coeff[-1]*F(j*(j+2)-label, (j+1)*(j+2)))
            tail = coeff.pop()
            self.assertEqual(tail == 0, label in [0, 3, 8, 15])
            self.assertEqual(action(coeff) == tuple(label*a for a in coeff), tail == 0)
            if not tail and label:
                self.assertNotEqual(action(coeff, 2, -2), action(coeff))

    def test_profile_table(self):
        rows = [(0, (1, 0, 0, 0)), (3, (1, F(-3, 2), 0, 0)),
                (8, (1, -4, F(10, 3), 0)), (15, (1, F(-15, 2), 15, F(-35, 4)))]
        for label, coeff in rows:
            self.assertEqual(action(coeff), tuple(label*x for x in coeff))
            self.assertEqual(coeff[0], 1)
        self.assertEqual(len({coeff[1] for _, coeff in rows}), len(rows))

    def test_shell_alias(self):
        # q(q-1/2)(q-2/3) survives three tests but fails the fourth.
        trial = (0, F(1, 3), F(-7, 6), 1)
        for j in range(4):
            self.assertEqual(evaluate(trial, F(j, j+1)) == 0, j < 3)


class AuditChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_input(self):
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "external law"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_no_assumed_spectrum(self):
        for name, target in [("RadialMode", "ZLabel"), ("ContractionLaw", "ZFlux"),
                             ("FluxAction", "SectionOrder"), ("DegreeRow", "RadialMode")]:
            n = check.NS + name
            data = {**self.data, n: list(self.data[n])}
            data[n][3] = [*data[n][3], check.NS + target]
            with self.assertRaisesRegex(ValueError, "Unexpected premise"):
                check.selection(data)

    def test_missing_links(self):
        for name, target in [("particle_metric", "zonal_symbol"),
                             ("particle_identify", "particle_triangular"),
                             ("particle_channels", "particle_truncate"),
                             ("particle_mode_normal", "particle_origin_scale"),
                             ("particle_response_return", "particle_comparison")]:
            n = check.NS + name
            data = {**self.data, n: list(self.data[n])}
            data[n][3] = [v for v in data[n][3] if not v.endswith("." + target)]
            with self.assertRaisesRegex(ValueError, "Missing dependency"):
                check.selection(data)


if __name__ == "__main__":
    unittest.main()
