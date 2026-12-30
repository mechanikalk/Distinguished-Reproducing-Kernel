"""Exact examples on the two-coordinate plane. No proof data enter Lean."""
import gzip
import json
from itertools import product
from pathlib import Path
import sys
import unittest

import check_turns as check

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "closure"))
from test_closure import E, F, ORIENTATIONS, pull
from test_tripod import (
    HALF, IDENTITY, ONE, Q, THIRD, U, V, ZERO, adjoint, matmul, matrix, read, scale, seed,
)

POINTS = ((ZERO, ZERO), E, F, (-ONE, ZERO), (ONE, ONE), (U, Q), (Q+V, U))


def cycle(h, a, b):
    """Pull back twice and use the common scale fixed by the phase gap."""
    g = pull(h, a, b)
    axes = h, g, pull(g, a, b)
    d = THIRD*(b+(-a))
    return axes, tuple(scale(d, matrix(k)) for k in axes)


def examples():
    for c, (a, b) in product((Q, -Q), ORIENTATIONS):
        yield cycle(seed(c), a, b)


def move(m, x):
    return tuple(u*x[0]+v*x[1] for u, v in m)


def wedge(x, y):
    return x[0]*y[1] + (-(x[1]*y[0]))


def inner(x, y):
    return x[0]*y[0].star() + x[1]*y[1].star()


def faces(x, y):
    # The partner denominator determines its reciprocal and the blank at a pole.
    z = inner(x, y)
    p, q = ONE+z, ONE+(-z)
    return p*p*p, q*q*q


class TurnsTests(unittest.TestCase):
    def test_area_and_both_faces(self):
        self.assertEqual(faces(E, E)[1], ZERO)
        self.assertEqual(faces(E, (-ONE, ZERO))[0], ZERO)
        for _, turns in examples():
            for m in turns:
                self.assertEqual(adjoint(m), scale(-ONE, m))
                self.assertEqual(matmul(adjoint(m), m), IDENTITY)
                moved = {x: move(m, x) for x in POINTS}
                for x, y in product(POINTS, repeat=2):
                    u, v = moved[x], moved[y]
                    self.assertEqual(wedge(u, v), wedge(x, y))
                    self.assertEqual(inner(u, v), inner(x, y))
                    self.assertEqual(faces(u, v), faces(x, y))

    def test_eight_maps_and_four_sign_patterns(self):
        for axes, turns in examples():
            group = set()
            for i, m in enumerate((*turns, IDENTITY)):
                for s in (ONE, -ONE):
                    signed = scale(s, m)
                    group.add(signed)
                    for x in POINTS:
                        y = move(signed, x)
                        for j, h in enumerate(axes):
                            value = read(h, *x)
                            self.assertEqual(read(h, *y), value if i == j or i == 3 else -value)
            # Every axis is visible at the same input, even before comparing maps.
            self.assertTrue(all(read(h, *E) != ZERO for h in axes))
            self.assertEqual(len(group), 8)
            self.assertEqual({matmul(a, b) for a, b in product(group, repeat=2)}, group)
            for a, b, c in (turns, turns[1:]+turns[:1], turns[2:]+turns[:2]):
                self.assertEqual(matmul(a, b), c)
                self.assertEqual(matmul(b, a), scale(-ONE, c))
                self.assertEqual(matmul(a, a), scale(-ONE, IDENTITY))

    def test_opposite_scale_keeps_signs_but_reverses_product(self):
        for _, turns in examples():
            p, q, t = (scale(-ONE, m) for m in turns)
            self.assertNotEqual(matmul(p, q), t)
            self.assertEqual(matmul(q, p), t)

    def test_closure_without_exchange_can_lose_both_faces(self):
        # Unequal pure coefficients give a closed triple preserving area.
        # The unit cell at E detects the failure of the inner product.
        for a, b in ORIENTATIONS:
            axes, (p, q, t) = cycle((ONE, ONE, -HALF), a, b)
            self.assertEqual(matmul(p, q), t)
            self.assertEqual(matmul(p, p), scale(-ONE, IDENTITY))
            u = move(p, E)
            self.assertEqual(wedge(u, move(p, F)), ONE)
            for i, h in enumerate(axes):
                value = read(h, *E)
                self.assertEqual(read(h, *u), value if i == 0 else -value)
            self.assertNotEqual(inner(u, u), ONE)
            for before, after in zip(faces(E, E), faces(u, u)):
                self.assertNotEqual(before, after)

    def test_phase_preserves_both_faces_but_changes_area(self):
        for _, turns in examples():
            for m in turns:
                phase = scale(U, m)
                u, v = move(phase, E), move(phase, F)
                self.assertEqual(matmul(adjoint(phase), phase), IDENTITY)
                self.assertEqual(wedge(u, v), U*U)
                self.assertNotEqual(wedge(u, v), ONE)

    def test_same_thirds_on_both_inputs(self):
        for _, turns in examples():
            for m in turns:
                s, i = move(m, E)
                j, k = move(m, F)
                self.assertEqual(s, -k)
                self.assertEqual(s.star(), k)
                for z in (s, k):
                    self.assertEqual(z*z, -THIRD)
                    self.assertEqual(z*z.star(), THIRD)
                for z in (i, j):
                    self.assertEqual(z*z.star(), THIRD+THIRD)
                    self.assertNotEqual(z, ZERO)

    def test_relative_gains_at_nonunit_determinant(self):
        for axes, turns in examples():
            for choice, m in enumerate((*turns, IDENTITY)):
                for phase in (U, V):
                    matrix_ = scale(phase, m)
                    det = wedge(move(matrix_, E), move(matrix_, F))
                    self.assertEqual(det, phase*phase)
                    self.assertNotEqual(det, ONE)
                    signs = tuple(ONE if choice in (i, 3) else -ONE for i in range(3))
                    self.assertEqual(signs[0]*signs[1], signs[2])
                    for x in POINTS:
                        for h, sign in zip(axes, signs):
                            self.assertEqual(read(h, *move(matrix_, x)), det*sign*read(h, *x))


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(check.PUBLIC, check.NS + "particle_turns_return")
        self.assertEqual(check.MODEL, check.NS + "particle_turns_model")
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "prescribed phase"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_host_dependency(self):
        n, bad = check.NS + "particle_turns_product", "Classical.choice"
        self.assertNotIn(bad, self.data)
        data = {**self.data, n: list(self.data[n]), bad: [bad, "axiom", "", []]}
        data[n][3] = [*data[n][3], bad]
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            check.lock.no_new_foundation(data, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (("conjugate", "particle_turns_pair"),
                            ("partner", "residual_line"),
                            ("area", "particle_closure_polar"),
                            ("seed", "particle_turns_reverse"),
                            ("gain", "particle_closure_diagonal"),
                            ("necessary", "particle_turns_product"),
                            ("patterns", "an_order_two"),
                            ("phase", "rr_root"),
                            ("signed", "particle_closure_gap"),
                            ("mix", "particle_turns_complement"),
                            ("joint", "particle_turns_cycle"),
                            ("frame", "particle_closure_frame"),
                            ("model", "particle_turns_return")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_turns_" + start
                matches = [v for v in self.data[n][3] if v.rsplit(".", 1)[-1] == lost]
                self.assertEqual(len(matches), 1)
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != matches[0]]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("particle_turns_pair", "AreaOutput"),
                              ("particle_turns_partner", "particle_turns_patterns"),
                              ("particle_turns_necessary", "particle_turns_patterns"),
                              ("particle_turns_signed", "particle_turns_norm"),
                              ("particle_turns_mix", "particle_turns_classify")):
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
