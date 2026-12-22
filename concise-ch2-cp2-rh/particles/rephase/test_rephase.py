"""Exact plane examples for the joint test without a fixed exchange."""
import gzip
import json
from itertools import product
from pathlib import Path
import sys
import unittest

import check_rephase as check

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "turns"))
from test_turns import (
    E, F, HALF, IDENTITY, ONE, ORIENTATIONS, POINTS, Q, THIRD, U, V, ZERO,
    adjoint, cycle, faces, inner, matmul, matrix, move, pull, read, scale, seed, wedge,
)
from test_closure import recover
from test_tripod import TWO, Scalar


# The square of this phase moves the endpoints outside either original triple.
PHASE = THIRD*(ONE + Scalar(4)*Q)
PHASES = (ONE, U, V, PHASE, PHASE.star())
SWAP = ((ZERO, ONE), (ONE, ZERO))


def diagonal(u):
    return ((u, ZERO), (ZERO, u.star()))


def conjugate(m, d):
    return matmul(adjoint(d), matmul(m, d))


class RephaseTests(unittest.TestCase):
    def assert_isometry(self, m):
        self.assertEqual(matmul(adjoint(m), m), IDENTITY)
        # Include a zero row, the pole of the partner, and the compact blank.
        for x, y in ((E, E), (E, (-ONE, ZERO)), (E, F), ((ZERO, ZERO), E), POINTS[-2:]):
            u, v = move(m, x), move(m, y)
            self.assertEqual(inner(u, v), inner(x, y))
            self.assertEqual(faces(u, v), faces(x, y))

    def test_independent_endpoints(self):
        # Start with i and k independent. A scalar Gram matrix is necessary
        # for any live multiple of the area output to preserve the pairing.
        values = (ZERO, ONE, -HALF, Q, -Q, U, V, TWO*Q, Q*PHASE, Q*PHASE.star())
        for i, k in product(values, repeat=2):
            h = i, ONE, k
            m = matrix(h)
            gram = matmul(adjoint(m), m)
            scalar = gram == scale(gram[0][0], IDENTITY)
            self.assertEqual(scalar, k == -i.star())
            for a, b in ORIENTATIONS:
                g = pull(h, a, b)
                closes = recover(matmul(m, matrix(g))) is not None
                self.assertEqual(closes, TWO*i*k == -ONE)
                self.assertEqual(closes and scalar, k == -i.star() and i*i.star() == HALF)

    def test_one_frame_for_all_three_turns(self):
        for c, u, (a, b) in product((Q, -Q), PHASES, ORIENTATIONS):
            d = diagonal(u)
            self.assert_isometry(d)
            self.assertEqual(wedge(move(d, E), move(d, F)), ONE)
            h = pull(seed(c), u, u.star())
            self.assertEqual(pull(h, u.star(), u), seed(c))
            self.assertEqual(pull(seed(c), -u, -u.star()), h)
            original, base = cycle(seed(c), a, b)
            axes, turns = cycle(h, a, b)
            self.assertEqual(axes, tuple(pull(g, u, u.star()) for g in original))
            self.assertEqual(turns, tuple(conjugate(m, d) for m in base))
            for m, n, p in zip(turns, turns[1:]+turns[:1], turns[2:]+turns[:2]):
                self.assertEqual(matmul(m, n), p)
                self.assertEqual(matmul(n, m), scale(-ONE, p))
                self.assertEqual(matmul(m, m), scale(-ONE, IDENTITY))
                self.assert_isometry(m)
                s, i = move(m, E)
                j, k = move(m, F)
                self.assertEqual(k, -s)
                self.assertEqual(k, s.star())
                for z in (s, k):
                    self.assertEqual((z*z, z*z.star()), (-THIRD, THIRD))
                for z in (i, j):
                    self.assertEqual(z*z.star(), TWO*THIRD)

    def test_exchange_in_the_moved_frame(self):
        for c, u, (a, b) in product((Q, -Q), PHASES, ORIENTATIONS):
            d = diagonal(u)
            swap = conjugate(SWAP, d)
            self.assert_isometry(swap)
            self.assertEqual(matmul(swap, swap), IDENTITY)
            self.assertEqual(move(swap, E), (ZERO, u*u))
            self.assertEqual(move(swap, F), (u.star()*u.star(), ZERO))
            h = pull(seed(c), u, u.star())
            (h, g, k), _ = cycle(h, a, b)
            for x in POINTS:
                y = move(swap, x)
                self.assertEqual(read(h, *y), read(h, *x))
                self.assertEqual(read(g, *y), read(k, *x))
                self.assertEqual(read(k, *y), read(g, *x))
            if u in (PHASE, PHASE.star()):
                self.assertNotEqual(read(h, *E), read(h, *move(SWAP, E)))
                for root in (Q, -Q):
                    self.assertNotIn(h, cycle(seed(root), a, b)[0])

    def test_closure_without_any_isometric_scale(self):
        for a, b in ORIENTATIONS:
            _, (p, q, t) = cycle((ONE, ONE, -HALF), a, b)
            self.assertEqual(matmul(p, q), t)
            self.assertIsNotNone(recover(matmul(p, q)))
            x, y = move(p, E), move(p, F)
            # Multiplying both unequal norms by one nonzero norm cannot equalize them.
            self.assertNotEqual(inner(x, x), inner(y, y))
            for before, after in zip(faces(E, E), faces(x, x)):
                self.assertNotEqual(before, after)

    def test_common_isometric_scale_without_closure(self):
        # Each raw column has squared norm nine. A common scalar of one
        # third gives isometries but leaves the product outside the area maps.
        h = pull(seed(TWO*Q), PHASE, PHASE.star())
        self.assertNotEqual(h[0], h[2])
        for a, b in ORIENTATIONS:
            axes, _ = cycle(h, a, b)
            motions = tuple(scale(THIRD, matrix(g)) for g in axes)
            for m, n in zip(motions, motions[1:]+motions[:1]):
                self.assert_isometry(m)
                self.assertIsNone(recover(matmul(m, n)))


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(check.PUBLIC, check.NS + "particle_rephase_return")
        self.assertEqual(check.MODEL, check.NS + "particle_rephase_model")
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "prescribed phase"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_host_dependency(self):
        n, bad = check.NS + "particle_rephase_product", "Classical.choice"
        self.assertNotIn(bad, self.data)
        data = {**self.data, n: list(self.data[n]), bad: [bad, "axiom", "", []]}
        data[n][3] = [*data[n][3], bad]
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            check.lock.no_new_foundation(data, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (("length", "particle_turns_complement"),
                            ("balance", "particle_rephase_cancel"),
                            ("half", "particle_rephase_ratio"),
                            ("root", "rr_root"),
                            ("motion", "particle_square_motion"),
                            ("fit", "particle_tripod_block"),
                            ("align", "particle_rephase_half"),
                            ("align", "particle_rephase_product"),
                            ("present", "particle_rephase_match"),
                            ("compare", "particle_rephase_endpoints"),
                            ("compare", "particle_rephase_from_seed"),
                            ("graph", "particle_block_realize"),
                            ("unequal", "particle_factor_six"),
                            ("cycle", "particle_rephase_neighbor"),
                            ("joint", "particle_turns_mix"),
                            ("joint", "particle_rephase_cycle"),
                            ("frame", "particle_turns_frame"),
                            ("return", "polar_select"),
                            ("model", "particle_rephase_return")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_rephase_" + start
                matches = [v for v in self.data[n][3] if v.rsplit(".", 1)[-1] == lost]
                self.assertEqual(len(matches), 1)
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != matches[0]]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("particle_rephase_balance", "CyclicAxis"),
                              ("particle_rephase_half", "AreaOutput"),
                              ("particle_rephase_fit", "CyclicMean"),
                              ("particle_rephase_align", "particle_rephase_present"),
                              ("particle_rephase_present", "particle_rephase_balance"),
                              ("particle_rephase_graph", "particle_rephase_compare"),
                              ("particle_rephase_cycle", "particle_turns_joint")):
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
