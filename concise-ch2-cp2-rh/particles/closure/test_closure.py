"""Exact examples of the pullback cycle and closure under composition."""
import gzip
import json
from itertools import product
from pathlib import Path
import sys
import unittest

import check_closure as check

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tripod"))
from test_tripod import (
    BLANK, HALF, IDENTITY, ONE, Q, SAMPLES, THIRD, TWO, U, V, ZERO, Scalar,
    add, adjoint, matmul, matrix, negate, perpendicular, read, scale, seed,
)

THREE = Scalar(3)
E, F = (ONE, ZERO), (ZERO, ONE)
ORIENTATIONS = ((U, V), (V, U))


def pull(h, a, b):
    """I(x) = H(Rx) with R = diag(a,b)."""
    i, j, k = h
    return i*a*a, j*a*b, k*b*b


def area_pair(m, x, y):
    """Signed area of Mx and y."""
    p, q = (u*x[0]+v*x[1] for u, v in m)
    return p*y[1] + (-(q*y[0]))


def recover(m):
    """Read the only possible quadratic on the diagonal, then test the full map."""
    def value(x):
        return HALF*area_pair(m, x, x)

    i, k = value(E), value(F)
    h = i, value((ONE, ONE))+(-i)+(-k), k
    return h if matrix(h) == m else None


class ClosureTests(unittest.TestCase):
    def test_product_without_prescribing_a_target(self):
        for a, b in ORIENTATIONS:
            accepted = set()
            for t in SAMPLES:
                h = seed(t)
                u, v = matrix(h), matrix(pull(h, a, b))
                uv, vu = matmul(u, v), matmul(v, u)
                result = recover(uv)
                self.assertEqual(result is not None, area_pair(uv, E, F) == area_pair(uv, F, E))
                self.assertEqual(result is not None, add(uv, vu) == BLANK)
                self.assertEqual(result is not None, adjoint(u) == u and perpendicular(h))
                if result is not None:
                    accepted.add(t)
                    self.assertEqual(recover(vu), negate(result))
            self.assertEqual(accepted, {Q, -Q})

    def test_product_at_every_start_and_orientation(self):
        for t, (a, b) in product((Q, -Q), ORIENTATIONS):
            z = a+(-b)
            h = seed(t)
            self.assertEqual(z*z, -THREE)
            for _ in range(3):
                g = pull(h, a, b)
                k = pull(g, a, b)
                for x, y in (E, F, (ONE, ONE), (U, Q)):
                    self.assertEqual(read(g, x, y), read(h, a*x, b*y))
                u, v, w = map(matrix, (h, g, k))
                uv = matmul(u, v)
                i, j, l = recover(uv)
                # The third member has mixed coefficient one. This fixes the multiplier.
                self.assertEqual(k[1], ONE)
                self.assertEqual(j, z)
                self.assertEqual((i, j, l), tuple(j*c for c in k))
                self.assertEqual(matmul(v, u), scale(-z, w))
                self.assertEqual(matmul(uv, w), scale(THREE*z, IDENTITY))
                candidates = SAMPLES | {-s for s in SAMPLES}
                self.assertEqual({s for s in candidates if scale(s, w) == uv}, {z})
                h = g
            self.assertEqual(h, seed(t))

    def test_composition_before_selection(self):
        for a, b in ORIENTATIONS:
            r, s = ((a, ZERO), (ZERO, b)), ((b, ZERO), (ZERO, a))
            for h in product((ZERO, ONE, -HALF, U, Q), repeat=3):
                i, j, k = h
                u, v, w = map(matrix, (h, pull(h, a, b), pull(h, b, a)))
                d = (a+(-b))*j
                self.assertEqual(matmul(u, r), add(matmul(s, u), scale(d, IDENTITY)))
                # The defect in the product comes from the defect in the square.
                defect = add(matmul(u, u), scale(d*d, IDENTITY))
                uv = matmul(u, v)
                self.assertEqual(uv, add(scale(d, w), matmul(r, matmul(defect, r))))
                self.assertEqual(recover(uv) is not None, j*j+TWO*i*k == ZERO)

    def test_without_exchange(self):
        # Both examples close. Only the phase pair retains perpendicularity.
        phase = THIRD*(ONE+Scalar(4)*Q)
        for h, metric in (((ONE, ONE, -HALF), False), ((Q*phase, ONE, Q*phase.star()), True)):
            self.assertNotEqual(h, h[::-1])
            self.assertEqual(perpendicular(h), metric)
            u = matrix(h)
            self.assertEqual(adjoint(u) == u, metric)
            for a, b in ORIENTATIONS:
                v = matrix(pull(h, a, b))
                self.assertEqual(matmul(u, v), scale(a+(-b), matrix(pull(h, b, a))))

    def test_scaling_for_exact_return(self):
        for a, b in ORIENTATIONS:
            gap = a+(-b)
            d = THIRD*(-gap)
            self.assertEqual(d*gap, ONE)
            for t in (Q, -Q):
                h = seed(t)
                for _ in range(3):
                    g, k = pull(h, a, b), pull(h, b, a)
                    u, v, w = map(matrix, (h, g, k))
                    raw = matmul(u, v)
                    self.assertNotEqual(raw, w)
                    # Zero passes vacuously. There is only one live scale.
                    self.assertEqual({s for s in SAMPLES | {ZERO, d, -d}
                                      if scale(s*s, raw) == scale(s, w)}, {ZERO, d})
                    p, q, r = (scale(d, m) for m in (u, v, w))
                    self.assertEqual(matmul(p, q), r)
                    self.assertEqual(matmul(q, p), scale(-ONE, r))
                    twice = matmul(p, p)
                    self.assertEqual(twice, scale(-ONE, IDENTITY))
                    self.assertEqual(matmul(twice, twice), IDENTITY)
                    h = g

    def test_scale_and_zero_mean(self):
        # Rescaling preserves closure but changes the multiplier.
        for t in (TWO, -ONE, Q):
            h = tuple(t*c for c in seed(Q))
            uv = matmul(matrix(h), matrix(pull(h, U, V)))
            w = matrix(pull(h, V, U))
            self.assertIsNotNone(recover(uv))
            self.assertEqual(uv, scale((U+(-V))*t, w))
            self.assertNotEqual(uv, scale(U+(-V), w))
        for h in ((ONE, ZERO, ZERO), (ZERO, ZERO, ONE), (ZERO, ZERO, ZERO)):
            uv = matmul(matrix(h), matrix(pull(h, U, V)))
            self.assertEqual(uv, BLANK)
            self.assertEqual(recover(uv), (ZERO, ZERO, ZERO))
        h = ONE, ZERO, ONE
        self.assertIsNone(recover(matmul(matrix(h), matrix(pull(h, U, V)))))


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(check.PUBLIC, check.NS + "particle_closure_return")
        self.assertEqual(check.MODEL, check.NS + "particle_closure_model")
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "prescribed product"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_host_dependency(self):
        n, bad = check.NS + "particle_closure_product", "Classical.choice"
        self.assertNotIn(bad, self.data)
        data = {**self.data, n: list(self.data[n]), bad: [bad, "axiom", "", []]}
        data[n][3] = [*data[n][3], bad]
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            check.lock.no_new_foundation(data, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (("symmetry", "particle_closure_polar"),
                            ("product", "particle_closure_gap"),
                            ("gap", "residual_line"),
                            ("table", "particle_closure_unique"),
                            ("orbit", "particle_closure_rotate"),
                            ("select", "particle_closure_symmetry"),
                            ("normalize", "particle_closure_exact"),
                            ("four", "an_fixed"),
                            ("frame", "particle_area_frame"),
                            ("model", "particle_closure_return")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_closure_" + start
                matches = [v for v in self.data[n][3] if v.rsplit(".", 1)[-1] == lost]
                self.assertEqual(len(matches), 1)
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != matches[0]]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("particle_closure_symmetry", "CyclicAxis"),
                              ("particle_closure_symmetry", "particle_closure_table"),
                              ("particle_closure_shift", "particle_area_square"),
                              ("particle_closure_product", "particle_area_scale"),
                              ("particle_closure_orbit", "particle_area_sum")):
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
