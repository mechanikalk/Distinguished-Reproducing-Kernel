"""Exact examples of a single motion acting on both inputs of all six tables."""
from itertools import product
from pathlib import Path
import gzip
import json
import sys
import unittest

import check_shared as check

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "mean"))
from test_mean import (
    E, F, IDENTITY, ONE, ORIENTATIONS, PHASE, Q, U, V, ZERO, faces, gram, images,
    inverse, matmul, matrix, move, read, scale,
)
from test_rephase import SWAP


ROOTS = (ONE, U*U, V*V)
PHASES = (*ROOTS, -ONE, U, V, PHASE, PHASE.star())
CENTRAL = {scale(z, IDENTITY) for z in ROOTS}
EXCHANGING = {scale(z, SWAP) for z in ROOTS}


def cube(z):
    return z*z*z


def diagonal(u, v):
    return ((u, ZERO), (ZERO, v))


def pair(h, first=IDENTITY, second=IDENTITY):
    # For each linear factor, the values at x=e,f and y=e,f,e+f
    # recover all coefficients of the polynomial in independent inputs.
    quad = tuple(read(h, *move(second, y)) for y in (E, F, (ONE, ONE)))
    return tuple(tuple(a*b for a in row for b in quad) for row in first)


def tables(orbit, m=IDENTITY):
    return tuple(pair(h, m, m) for h in orbit)


def unordered(triple):
    return {table for two in triple for table in two}


def exact(i, a, b):
    return images((i, inverse(a+(-b)), i.star()), a, b)


def motions(orbit):
    # Include mixtures that preserve the pairing and cubic faces.
    turn = matrix(orbit[0])
    return {matmul(diagonal(u, v), shape)
            for u, v, shape in product(PHASES, PHASES, (IDENTITY, SWAP))} | {
        matmul(turn, diagonal(u, u.star())) for u in PHASES
    }


class SharedTests(unittest.TestCase):
    def test_joint_probe_and_all_six(self):
        for a, b in ORIENTATIONS:
            root = Q*inverse(a+(-b))
            # Compare the transformed triple with every candidate in the sample,
            # including rotations, the opposite sign and the conjugate triple.
            target = exact(root*PHASE, a, b)
            starts = (root*p*z for z, p in product(ROOTS, (ONE, PHASE, PHASE.star(), -PHASE)))
            sources = {i: tables(exact(i, a, b)) for i in starts}
            c = target[0][0]
            endpoints = {h[0] for h in target}
            conjugates = {v.star() for v in endpoints}
            self.assertTrue(endpoints.isdisjoint(conjugates))
            for m in motions(target):
                self.assertEqual(gram(m), IDENTITY)
                moved = tables(target, m)
                self.assertEqual(len(unordered(moved)), 6)
                for i, source in sources.items():
                    self.assertEqual(moved[0] == source[0], m in CENTRAL and i == c)
                    self.assertEqual(moved[0] == source[0][::-1], m in EXCHANGING and i == c.star())
                    self.assertEqual(unordered(moved) == unordered(source),
                                     (m in CENTRAL and i in endpoints)
                                     or (m in EXCHANGING and i in conjugates))

    def test_exchange_reverses_the_two_neighbors(self):
        for (a, b), phase in product(ORIENTATIONS, (ONE, U, PHASE)):
            i = Q*inverse(a+(-b))*phase
            source = tables(exact(i, a, b))
            reflected = exact(i.star(), a, b)
            for z in ROOTS:
                self.assertEqual(cube(z), ONE)
                self.assertEqual(tables(exact(i, a, b), scale(z, IDENTITY)), source)
                moved = tables(reflected, scale(z, SWAP))
                self.assertEqual(moved, tuple(source[k][::-1] for k in (0, 2, 1)))
                self.assertNotEqual(moved, tuple(p[::-1] for p in source))
            for z in (-ONE, U, V, PHASE):
                self.assertNotEqual(cube(z), ONE)
                self.assertNotEqual(unordered(tables(reflected, scale(z, SWAP))), unordered(source))

    def test_exceptional_self_exchange(self):
        for (a, b), phase in product(ORIENTATIONS, PHASES):
            i = Q*inverse(a+(-b))*phase
            orbit = exact(i, a, b)
            endpoints = {h[0] for h in orbit}
            conjugates = {v.star() for v in endpoints}
            exceptional = cube(i) == cube(i.star())
            self.assertEqual(exceptional, phase in (*ROOTS, -ONE, U, V))
            self.assertEqual(i.star() in endpoints, exceptional)
            self.assertEqual(endpoints == conjugates, exceptional)
            self.assertEqual(sum(v == v.star() for v in endpoints), int(exceptional))
            original = unordered(tables(orbit))
            for m in EXCHANGING:
                self.assertEqual(unordered(tables(orbit, m)) == original, exceptional)

    def test_second_input_alone(self):
        # A free opposite phase on the second slot can change the endpoint.
        u = PHASE
        d = diagonal(u, u.star())
        self.assertEqual(gram(d), IDENTITY)
        for a, b in ORIENTATIONS:
            i = Q*inverse(a+(-b))
            c = u.star()*u.star()*i
            self.assertNotEqual(c, i)
            target = exact(c, a, b)
            source = tables(exact(i, a, b))
            self.assertEqual(tuple(pair(h, second=d) for h in target), source)
            self.assertNotEqual(unordered(tables(target, d)), unordered(source))

    def test_different_motions_for_each_linear_factor(self):
        # One common target works separately for A and B. Neither motion
        # carries both readings, even when both kernel faces agree.
        u = PHASE
        ma = diagonal(u, u.star()*u.star())
        mb = diagonal(u*u, u.star())
        self.assertNotEqual(ma, mb)
        for m in (ma, mb):
            self.assertEqual(gram(m), IDENTITY)
            for x, y in ((E, E), (E, (-ONE, ZERO)), (F, E), ((Q, U), (V, PHASE))):
                self.assertEqual(faces(move(m, x), move(m, y)), faces(x, y))
        for a, b in ORIENTATIONS:
            i = Q*inverse(a+(-b))
            c = cube(u.star())*i
            self.assertNotEqual(i, c)
            source = tables(exact(i, a, b))
            target = exact(c, a, b)
            for (left, right), moved_a, moved_b in zip(source, tables(target, ma), tables(target, mb)):
                self.assertEqual(left, moved_a[0])
                self.assertNotEqual(right, moved_a[1])
                self.assertNotEqual(left, moved_b[0])
                self.assertEqual(right, moved_b[1])


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(check.PUBLIC, check.NS + "particle_shared_return")
        self.assertEqual(check.MODEL, check.NS + "particle_shared_model")
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "prescribed common gain"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_host_dependency(self):
        n, bad = check.NS + "particle_shared_direct", "Classical.choice"
        self.assertNotIn(bad, self.data)
        data = {**self.data, n: list(self.data[n]), bad: [bad, "axiom", "", []]}
        data[n][3] = [*data[n][3], bad]
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            check.lock.no_new_foundation(data, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (("gain", "particle_action_cancel"),
                            ("gain", "particle_section_single"),
                            ("gain", "am_compose"),
                            ("balance", "particle_action_cancel"),
                            ("balance", "particle_power_space"),
                            ("scalar", "frame_separates"),
                            ("scalar", "ap_linear"),
                            ("scalar", "hs_point_rows"),
                            ("cube", "particle_shared_balance"),
                            ("cube", "particle_power_gain"),
                            ("cube", "particle_mean_identity"),
                            ("direct", "particle_shared_gain"),
                            ("direct", "particle_shared_balance"),
                            ("direct", "particle_shared_scalar"),
                            ("direct", "particle_shared_cube"),
                            ("direct", "particle_center_suffices"),
                            ("fit", "particle_block_complete"),
                            ("fit", "particle_tripod_ends"),
                            ("fit", "particle_blend_move"),
                            ("flip", "particle_tripod_point"),
                            ("flip", "particle_tripod_block"),
                            ("flip", "particle_blend_same"),
                            ("mirror", "particle_shared_flip"),
                            ("mirror", "particle_shared_fit"),
                            ("mirror", "am_star_congr"),
                            ("exchange", "OuterReading"),
                            ("exchange", "SectionMove"),
                            ("pair", "particle_shared_exchange"),
                            ("pair", "action_chain"),
                            ("pair", "hs_action_reverse"),
                            ("actions", "particle_center_suffices"),
                            ("actions", "action_chain"),
                            ("actions", "hs_action_linear"),
                            ("clash", "particle_primitive_basis"),
                            ("clash", "particle_section_single"),
                            ("clash", "am_zero"),
                            ("ratio", "hs_cube_product"),
                            ("ratio", "hs_cube_zero"),
                            ("ratio", "particle_action_cancel"),
                            ("three", "particle_shared_ratio"),
                            ("three", "ap_divide"),
                            ("three", "particle_action_cancel"),
                            ("orbit", "particle_shared_three"),
                            ("orbit", "particle_section_single"),
                            ("orbit", "am_star_move"),
                            ("order", "particle_mean_next"),
                            ("order", "particle_reassociate"),
                            ("order", "ac_star_product"),
                            ("cases", "particle_shared_ratio"),
                            ("cases", "particle_rephase_half"),
                            ("cases", "an_quarter"),
                            ("cases", "sign_unit"),
                            ("six", "OuterReading"),
                            ("six", "TableAction"),
                            ("six", "hs_cube"),
                            ("frame", "particle_shared_six"),
                            ("frame", "particle_mean_frame"),
                            ("frame", "particle_cyclic_mean"),
                            ("frame", "particle_cyclic_mixed"),
                            ("frame", "particle_primitive_swap"),
                            ("frame", "particle_shared_mirror"),
                            ("frame", "particle_shared_direct"),
                            ("frame", "particle_shared_pair"),
                            ("frame", "particle_shared_actions"),
                            ("frame", "particle_shared_clash"),
                            ("frame", "particle_shared_orbit"),
                            ("frame", "particle_shared_order"),
                            ("frame", "particle_shared_cases"),
                            ("return", "polar_select"),
                            ("return", "hs_member_rule"),
                            ("return", "particle_shared_frame"),
                            ("return", "particle_third_balance"),
                            ("return", "particle_factor_gap"),
                            ("return", "particle_center_roots"),
                            ("model", "particle_shared_return"),
                            ("model", "polar_recover"),
                            ("model", "polar_closed")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_shared_" + start
                matches = [v for v in self.data[n][3] if v.rsplit(".", 1)[-1] == lost]
                self.assertEqual(len(matches), 1)
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != matches[0]]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("particle_shared_gain", "CyclicMean"),
                              ("particle_shared_balance", "particle_shared_gain"),
                              ("particle_shared_scalar", "particle_shared_balance"),
                              ("particle_shared_cube", "particle_center_suffices"),
                              ("particle_shared_flip", "CyclicMean"),
                              ("particle_shared_direct", "particle_shared_mirror"),
                              ("particle_shared_pair", "particle_shared_order"),
                              ("particle_shared_six", "particle_shared_pair"),
                              ("particle_shared_clash", "particle_shared_gain"),
                              ("particle_shared_ratio", "particle_center_roots"),
                              ("particle_shared_order", "particle_shared_three"),
                              ("particle_shared_orbit", "particle_shared_cases"),
                              ("particle_shared_cases", "particle_shared_mirror")):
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
