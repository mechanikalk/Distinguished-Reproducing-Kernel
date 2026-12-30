"""Independent exact calculations and negative controls for the section lines."""
from fractions import Fraction as F
import gzip
import json
import unittest

import check_lines as check
from test_partners import Scalar, I, partner, evaluate, rotate


def key(z):
    return z.real, z.imag


def basis(j, n):
    return tuple(Scalar(int(k == n)) for k in range(j+1))


def transverse(x, a):
    return x[0], a*x[1]


class LineTests(unittest.TestCase):
    phases = (Scalar(1), Scalar(-1), I, -I, Scalar(F(3, 5), F(4, 5)))
    points = ((0, 0), (1, 0), (0, 1), (1, 1), (I, -1), (Scalar(1, 2), Scalar(-3, 1)))

    def test_two_turns_are_jointly_needed(self):
        for turn in (I, -I):
            labels = set()
            for j in range(4):
                for n in range(j+1):
                    labels.add((key(turn**j), key(turn**n)))
            self.assertEqual(len({u for u, _ in labels}), 4)
            self.assertEqual(len({h for _, h in labels}), 4)
            self.assertEqual(len(labels), 10)
        # A half turn cannot see the distinction between positions 0 and 2.
        self.assertEqual((-1)**0, (-1)**2)
        self.assertNotEqual(I**0, I**2)

    def test_live_but_mixed(self):
        c = Scalar(1), Scalar(0), Scalar(1)
        for x in self.points:
            self.assertEqual(evaluate(c, (I*x[0], I*x[1])), -evaluate(c, x))
            self.assertEqual(evaluate(c, transverse(x, -1)), evaluate(c, x))
        # A multiplier on the first axis would have to equal 1.
        self.assertEqual(evaluate(c, transverse((1, 0), I)), 1)
        self.assertEqual(evaluate(c, transverse((0, 1), I)), -1)
        # Even a pure coordinate line need not survive changes of the admitted axis.
        self.assertNotEqual(evaluate(basis(1, 0), (0, 1)), evaluate(basis(1, 0), (1, 0)))

    def test_partner_motion_and_weights(self):
        for s in self.phases:
            for a in self.phases:
                for x in self.points:
                    self.assertEqual(transverse(rotate(x, a), s),
                                     tuple(s*z for z in rotate(transverse(x, s), a)))
                for j in range(4):
                    for n in range(j+1):
                        c = basis(j, n)
                        d = partner(c, a)
                        m = j-n
                        self.assertEqual([k for k, z in enumerate(d) if z], [m])
                        for x in self.points:
                            bx = transverse(x, s)
                            self.assertEqual(evaluate(c, bx), s**n*evaluate(c, x))
                            self.assertEqual(evaluate(d, bx), s**m*evaluate(d, x))

    def test_common_reading_and_product_routes(self):
        for j in range(4):
            for n in range(j+1):
                self.assertEqual(evaluate(basis(j, n), (1, 1)), 1)
                for k in range(4-j):
                    for m in range(k+1):
                        for x in self.points:
                            self.assertEqual(evaluate(basis(j, n), x)*evaluate(basis(k, m), x),
                                             evaluate(basis(j+k, n+m), x))

    def test_two_fixed_lines(self):
        fixed, pairs = [], []
        for j in range(4):
            b = F(2-j, 2)
            for n in range(j+1):
                m = j-n
                self.assertEqual(b+n+b+m, 2)
                self.assertEqual(b+n == 1, n == m)
                if n == m:
                    fixed.append((j, n))
                elif n < m:
                    pairs.append((j, n, m))
        self.assertEqual(fixed, [(0, 0), (2, 1)])
        self.assertEqual(pairs, [(1, 0, 1), (2, 0, 2), (3, 0, 3), (3, 1, 2)])


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "chosen weight"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (("partner", "particle_reverse_pin"), ("pair", "particle_line_ratio"),
                            ("mirror", "particle_line_complement"), ("fixed", "particle_partner_odd"),
                            ("axis", "particle_primitive_perp"), ("support", "particle_line_turn"),
                            ("reports", "particle_slot_iff"), ("ten", "particle_line_products"),
                            ("return", "particle_grade_spectrum"), ("return", "particle_line_pair")):
            with self.subTest(start=start, lost=lost):
                n, target = check.NS + "particle_line_" + start, check.NS + lost
                self.assertIn(target, self.data[n][3])
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != target]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_missing_critical_comparison(self):
        n = check.PUBLIC
        comparison = check.NS + "particle_calibration"
        self.assertIn(comparison, self.data[n][3])
        reached = {v.rsplit(".", 1)[-1] for v in check.lock.closure(self.data, comparison)}
        self.assertTrue({"graph_null_line", "graph_line_witness"} <= reached)
        data = {**self.data, n: list(self.data[n])}
        data[n][3] = [v for v in data[n][3] if v != comparison]
        with self.assertRaisesRegex(ValueError, "Missing dependency"):
            check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("UnitLine", "AxisWeight"), ("AxisPhase", "MotionGain"),
                              ("AxisWeight", "ShellProjection"), ("MotionGain", "SectionRatio"),
                              ("particle_line_pair", "particle_line_products"),
                              ("particle_line_partner", "PartnerRead"),
                              ("particle_line_balance", "AxisWeight")):
            with self.subTest(component=start, injected=target):
                n, bad = check.NS + start, check.NS + target
                self.assertIn(bad, self.data)
                self.assertNotIn(bad, check.lock.closure(self.data, n))
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [*data[n][3], bad]
                with self.assertRaises(ValueError):
                    check.selection(data)


if __name__ == "__main__":
    unittest.main()
