"""Exact examples and negative controls for the shared motion comparison."""
from fractions import Fraction as F
import gzip
import json
import unittest

import check_orbits as check
from test_lines import basis
from test_partners import Scalar, I, partner, evaluate, pair, compact, partner_denominator


def mix(x):
    a, b = F(3, 5), F(4, 5)
    u, v = x
    return a*u + b*I*v, b*I*u + a*v


class OrbitTests(unittest.TestCase):
    points = ((0, 0), (1, 0), (0, 1), (I, -1), (1, 1), (Scalar(1, 2), Scalar(-3, 1)))

    def test_two_tables(self):
        for move in (mix, lambda x: x[::-1]):
            for x in self.points:
                for y in self.points:
                    self.assertEqual(pair(move(x), move(y)), pair(x, y))
                    self.assertEqual(compact(move(x), move(y)), compact(x, y))
                    self.assertEqual(partner_denominator(move(x), move(y)), partner_denominator(x, y))

    def test_exact_swap_and_phase(self):
        for j in range(4):
            for n in range(j+1):
                c, d = basis(j, n), basis(j, j-n)
                for x in self.points:
                    self.assertEqual(evaluate(c, x), evaluate(d, x[::-1]))
                for phase in (I, -I, Scalar(F(3, 5), F(4, 5))):
                    image = partner(c, phase)
                    scale = evaluate(image, (1, 1))
                    self.assertTrue(scale)
                    for x in self.points:
                        self.assertEqual(evaluate(image, x), scale*evaluate(d, x))

    def test_six_classes(self):
        groups = {}
        for j in range(4):
            for n in range(j+1):
                c = basis(j, n)
                zeros = not evaluate(c, (1, 0)) and not evaluate(c, (0, 1))
                groups.setdefault((F(2-j, 2), zeros), []).append((j, n))
        self.assertEqual(len(groups), 6)
        self.assertEqual(sorted(map(len, groups.values())), [1, 1, 2, 2, 2, 2])
        for lines in groups.values():
            j, n = lines[0]
            self.assertEqual(set(lines), {(j, n), (j, j-n)})

    def test_moving_label(self):
        # Moving a mixed line preserves its two perpendicular blank
        # directions even when neither coordinate label reads zero.
        a, b = mix((1, 0)), mix((0, 1))
        self.assertEqual(pair(a, b), 0)
        self.assertEqual(pair(a, a), 1)
        self.assertEqual(pair(b, b), 1)

        def moved(x):
            return pair(x, a)*pair(x, b)

        self.assertTrue(moved((1, 0)))
        self.assertTrue(moved((0, 1)))
        self.assertFalse(moved(a))
        self.assertFalse(moved(b))
        for x in self.points:
            self.assertEqual(moved(mix(x)), evaluate(basis(2, 1), x))

    def test_oblique(self):
        c = (Scalar(1), Scalar(1), Scalar(0))
        u, v = (0, 1), (1, -1)
        self.assertTrue(pair(u, v))
        self.assertFalse(evaluate(c, u))
        self.assertFalse(evaluate(c, v))
        self.assertTrue(evaluate(c, tuple(x+y for x, y in zip(u, v))))
        for x in self.points:
            self.assertEqual(evaluate(c, x), x[0]*(x[0]+x[1]))
            self.assertEqual(evaluate(c, tuple(I*z for z in x)), -evaluate(c, x))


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
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "chosen frame"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (("class", "particle_orbit_split"), ("cover", "particle_line_ten"),
                            ("swap", "particle_primitive_swap"), ("patterns", "particle_orbit_axis"),
                            ("partners", "particle_orbit_conjugate"), ("index", "particle_line_reports"),
                            ("outside", "particle_orbit_oblique"), ("outside", "particle_orbit_additive"),
                            ("return", "particle_grade_spectrum"), ("return", "particle_orbit_outside")):
            with self.subTest(start=start, lost=lost):
                n, target = check.NS + "particle_orbit_" + start, check.NS + lost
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
        for start, target in (("ResolvedLine", "FrameZeros"), ("ResolvedLine", "AxisWeight"),
                              ("LineAt", "ShellProjection"), ("SharedRay", "AdditiveZeros"),
                              ("FrameZeros", "PowerSpace"), ("AdditiveZeros", "OperatorGain"),
                              ("particle_orbit_cover", "particle_orbit_distinct"),
                              ("particle_orbit_oblique", "ResolvedLine")):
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
