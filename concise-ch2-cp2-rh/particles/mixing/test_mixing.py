"""Exact finite comparisons of the linear spans of the six tables."""
from itertools import product
from pathlib import Path
import gzip
import json
import sys
import unittest

import check_mixing as check

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "shared"))
from test_shared import (
    IDENTITY, ONE, ORIENTATIONS, PHASE, PHASES, Q, U, V, ZERO, cube,
    diagonal, exact, gram, inverse, motions, tables,
)
from test_mean import THIRD, multiply


BLANK = ZERO, ZERO, ZERO
AXES = ((ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE))


def combine(orbit, weights):
    """Add the three polynomials coefficient by coefficient."""
    return tuple(sum((s*v for s, v in zip(weights, column)), ZERO)
                 for column in zip(*orbit))


def coordinates(h, base, m, n):
    """Invert the three evaluations, using the observed units at the endpoints and mean."""
    p, t, s = (v*inverse(d) for v, d in zip(h, base))
    return THIRD*(t+p+s), THIRD*(t+n*p+m*s), THIRD*(t+m*p+n*s)


def slices(row):
    # The first three probes fix x=e, the last three fix x=f.
    # At either x the y probes e, f, e+f recover the quadratic coefficients.
    def coefficients(i, k, total):
        return i, total+(-i)+(-k), k

    return coefficients(*row[:3]), coefficients(*row[3:])


def orbit_for(a, b, phase=ONE):
    return exact(Q*inverse(a+(-b))*phase, a, b)


class MixingTests(unittest.TestCase):
    def test_three_independent_coefficients(self):
        examples = (BLANK, *AXES, (ONE, ONE, ONE), (U, V, PHASE), (-Q, ZERO, V+Q))
        for (a, b), phase in product(ORIENTATIONS, PHASES):
            orbit = orbit_for(a, b, phase)
            i, j, k = orbit[0]
            m, n = a*a, b*b
            self.assertNotIn(ZERO, orbit[0])
            self.assertEqual(k, i.star())
            for u, v, w in examples:
                h = combine(orbit, (u, v, w))
                self.assertEqual(h, (i*(u+m*v+n*w), j*(u+v+w), k*(u+n*v+m*w)))
                self.assertEqual(coordinates(h, orbit[0], m, n), (u, v, w))
            # In the reverse direction include every single monomial as target.
            for target in examples:
                self.assertEqual(combine(orbit, coordinates(target, orbit[0], m, n)), target)

    def test_same_motion_on_both_inputs(self):
        for a, b in ORIENTATIONS:
            orbit = orbit_for(a, b, PHASE)
            m, n = a*a, b*b
            for motion in motions(orbit):
                self.assertEqual(gram(motion), IDENTITY)
                (u, p), (q, v) = motion
                moved = tuple((slices(left), slices(right))
                              for left, right in tables(orbit, motion))
                # Membership of the first span means a blank second slice.
                # Membership of the second means a blank first slice.
                first = all(left[1] == BLANK for left, _ in moved)
                second = all(right[0] == BLANK for _, right in moved)
                self.assertEqual(first and second, p == q == ZERO)
                common = first and second and all(left[0] == right[1] for left, right in moved)
                self.assertEqual(common, p == q == ZERO and u == v)
                if not (first and second):
                    continue
                for h, (left, right) in zip(orbit, moved):
                    # The second input gains u², uv, v². The first also gains u or v.
                    pulled = u*u*h[0], u*v*h[1], v*v*h[2]
                    for gain, image in ((u, left[0]), (v, right[1])):
                        self.assertEqual(image, multiply(gain, pulled))
                        coeffs = coordinates(image, orbit[0], m, n)
                        self.assertEqual(combine(orbit, coeffs), image)
                    if common:
                        self.assertEqual(left[0], multiply(cube(u), h))

    def test_cyclic_motion_retains_two_factors(self):
        for (a, b), phase in product(ORIENTATIONS, PHASES):
            orbit = orbit_for(a, b, phase)
            original = tables(orbit)
            moved = tables(orbit, diagonal(a, b))
            for (left, right), (next_a, next_b) in zip(moved, original[1:] + original[:1]):
                self.assertEqual(left, multiply(a, next_a))
                self.assertEqual(right, multiply(b, next_b))
                self.assertNotEqual(slices(left)[0], slices(right)[1])
                self.assertNotEqual((left, right), (next_a, next_b))

    def test_transverse_involution(self):
        motion = diagonal(ONE, -ONE)
        self.assertEqual(gram(motion), IDENTITY)
        for (a, b), phase in product(ORIENTATIONS, PHASES):
            orbit = orbit_for(a, b, phase)
            target = exact(-orbit[0][0], a, b)
            moved = tables(orbit, motion)
            self.assertTrue(set(orbit).isdisjoint(target))
            for k, ((left, right), (x, y)) in enumerate(zip(moved, tables(target))):
                weights = tuple(-THIRD if j == k else THIRD+THIRD for j in range(3))
                self.assertEqual(coordinates(slices(right)[1], orbit[0], a*a, b*b), weights)
                self.assertEqual(coordinates(slices(left)[0], orbit[0], a*a, b*b),
                                 multiply(-ONE, weights))
                self.assertEqual(target[k], combine(orbit, weights))
                self.assertEqual(cube(target[k][0]), -cube(orbit[k][0]))
                self.assertEqual((left, right), (multiply(-ONE, x), y))
                # The second half-turn undoes both the mixing and the row signs.
                self.assertEqual(combine(target, weights), orbit[k])
            self.assertEqual(tables(target, motion),
                             tuple((multiply(-ONE, x), y) for x, y in tables(orbit)))

    def test_genuine_mixture_in_each_span(self):
        motion = diagonal(ONE, PHASE)
        self.assertEqual(gram(motion), IDENTITY)
        for a, b in ORIENTATIONS:
            orbit = orbit_for(a, b)
            for left, right in tables(orbit, motion):
                for image in (slices(left)[0], slices(right)[1]):
                    weights = coordinates(image, orbit[0], a*a, b*b)
                    self.assertEqual(combine(orbit, weights), image)
                    self.assertNotIn(ZERO, weights)
                    # Compare after dividing out the common nonzero middle entry.
                    for candidate in orbit:
                        factor = image[1]*inverse(candidate[1])
                        self.assertNotEqual(image, multiply(factor, candidate))

    def test_different_cycles_after_label_dependent_factors(self):
        for (a, b), u, v in product(ORIENTATIONS, PHASES, PHASES):
            motion = diagonal(u, v)
            self.assertEqual(gram(motion), IDENTITY)
            orbit = orbit_for(a, b)
            i = orbit[0][0]
            target = exact(u*v.star()*i, a, b)
            moved = tables(orbit, motion)
            other = tables(target)
            for (left, right), (x, y) in zip(moved, other):
                self.assertEqual(left, multiply(u*u*v, x))
                self.assertEqual(right, multiply(u*v*v, y))
            if (u, v) == (ONE, PHASE):
                self.assertNotEqual(cube(i), cube(target[0][0]))
                self.assertNotEqual(u*u*v, u*v*v)
                self.assertNotEqual(moved, other)

    def test_exact_pair_without_assumed_period(self):
        for (a, b), phase, s in product(ORIENTATIONS, PHASES, PHASES):
            orbit = orbit_for(a, b, phase)
            for left, right in tables(orbit, diagonal(ONE, s)):
                for observed, expected in ((slices(left)[0], s == ONE),
                                           (slices(right)[1], s == ONE or s == -ONE)):
                    # Compare the whole polynomial with the unique exact graph
                    # at that endpoint. Its norm is unchanged here.
                    candidate = exact(observed[0], a, b)[0]
                    self.assertEqual(observed == candidate, expected)


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(check.PUBLIC, check.NS + "particle_mixing_return")
        self.assertEqual(check.MODEL, check.NS + "particle_mixing_model")
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "prescribed transverse sign"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_host_dependency(self):
        n, bad = check.NS + "particle_mixing_select", "Classical.choice"
        self.assertNotIn(bad, self.data)
        data = {**self.data, n: list(self.data[n]), bad: [bad, "axiom", "", []]}
        data[n][3] = [*data[n][3], bad]
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            check.lock.no_new_foundation(data, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (("column", "particle_blend_scale"),
                            ("column", "particle_blend_swap"),
                            ("column", "an_swap"),
                            ("chart", "particle_mixing_column"),
                            ("chart", "particle_cyclic_read"),
                            ("chart", "particle_chart_scale"),
                            ("chart", "particle_chart_add"),
                            ("chart", "particle_power_space"),
                            ("basis", "particle_mixing_chart"),
                            ("basis", "particle_block_complete"),
                            ("basis", "particle_block_realize"),
                            ("basis", "ap_divide"),
                            ("basis", "particle_chart_unique"),
                            ("basis", "particle_coupling_chart"),
                            ("basis", "am_cancel"),
                            ("thirds", "az_rotate"),
                            ("thirds", "ad_right"),
                            ("thirds", "sign_mul"),
                            ("gains", "particle_frame_at"),
                            ("gains", "ap_coordinates"),
                            ("gains", "ap_unique"),
                            ("chain", "particle_span"),
                            ("chain", "am_compose"),
                            ("turn", "particle_mixing_chain"),
                            ("turn", "particle_mixing_gains"),
                            ("turn", "particle_transverse"),
                            ("turn", "particle_line_motion"),
                            ("turn", "an_order_two"),
                            ("turn", "particle_factor_unique"),
                            ("turn", "frame_separates"),
                            ("pull", "particle_dilate"),
                            ("pull", "particle_space_pull"),
                            ("pull", "particle_coupling_chart"),
                            ("signs", "aq_quad"),
                            ("signs", "particle_reassociate"),
                            ("signs", "sign_unit"),
                            ("axes", "particle_shared_gain"),
                            ("axes", "particle_center_axis"),
                            ("axes", "particle_primitive_perp"),
                            ("axes", "hs_action_linear"),
                            ("axes", "ah_anisotropic"),
                            ("compensate", "particle_power_space"),
                            ("compensate", "aq_quad"),
                            ("compensate", "particle_reassociate"),
                            ("rows", "particle_mixing_axes"),
                            ("rows", "particle_mixing_compensate"),
                            ("rows", "particle_shared_gain"),
                            ("rows", "particle_shared_scalar"),
                            ("rows", "particle_joint_scalar_gain"),
                            ("rows", "particle_action_cancel"),
                            ("commute", "particle_factor_unique"),
                            ("commute", "particle_factor_scale"),
                            ("commute", "particle_square_motion"),
                            ("commute", "particle_mixing_chain"),
                            ("commute", "action_chain"),
                            ("commute", "aq_comm"),
                            ("measured", "particle_mixing_chart"),
                            ("measured", "particle_block_realize"),
                            ("measured", "particle_blend_same"),
                            ("separate", "particle_shared_ratio"),
                            ("separate", "sign_unit"),
                            ("separate", "an_not_two"),
                            ("opposite", "particle_chart_unique"),
                            ("opposite", "particle_blend_move"),
                            ("opposite", "ac_star_product"),
                            ("opposite", "particle_rephase_negative"),
                            ("cycle", "particle_shared_fit"),
                            ("cycle", "particle_rephase_fit"),
                            ("cycle", "particle_mixing_basis"),
                            ("cycle", "particle_mixing_measured"),
                            ("cycle", "particle_mixing_opposite"),
                            ("cycle", "particle_mixing_pull"),
                            ("cycle", "particle_mixing_signs"),
                            ("cycle", "particle_mixing_separate"),
                            ("six", "particle_coupling_realize"),
                            ("six", "particle_coupling_unique"),
                            ("capture", "particle_shared_fit"),
                            ("capture", "particle_shared_gain"),
                            ("capture", "particle_chart_scale"),
                            ("capture", "particle_dilate"),
                            ("capture", "particle_chart_unique"),
                            ("capture", "particle_action_cancel"),
                            ("select", "particle_line_motion"),
                            ("select", "particle_mixing_gains"),
                            ("select", "particle_factor_unique"),
                            ("select", "particle_shared_scalar"),
                            ("select", "particle_center_suffices"),
                            ("select", "an_order_two"),
                            ("frame", "particle_mean_frame"),
                            ("frame", "particle_cyclic_mixed"),
                            ("frame", "particle_cyclic_synthesis"),
                            ("frame", "particle_cyclic_seed"),
                            ("frame", "particle_cyclic_unique"),
                            ("frame", "particle_cyclic_rotate"),
                            ("frame", "particle_center_classify"),
                            ("frame", "particle_coupling_shift"),
                            ("frame", "particle_coupling_select"),
                            ("frame", "particle_mixing_rows"),
                            ("frame", "particle_mixing_commute"),
                            ("frame", "particle_mixing_turn"),
                            ("frame", "particle_mixing_thirds"),
                            ("frame", "particle_mixing_cycle"),
                            ("frame", "particle_mixing_capture"),
                            ("frame", "particle_mixing_select"),
                            ("frame", "particle_mixing_six"),
                            ("return", "polar_select"),
                            ("return", "hs_member_rule"),
                            ("return", "particle_mixing_frame"),
                            ("return", "particle_third_balance"),
                            ("return", "particle_factor_gap"),
                            ("return", "particle_center_roots"),
                            ("model", "particle_mixing_return"),
                            ("model", "polar_recover"),
                            ("model", "polar_closed")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_mixing_" + start
                matches = [v for v in self.data[n][3] if v.rsplit(".", 1)[-1] == lost]
                self.assertEqual(len(matches), 1)
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != matches[0]]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("particle_mixing_column", "CyclicMean"),
                              ("particle_mixing_basis", "particle_mixing_thirds"),
                              ("particle_mixing_thirds", "particle_mixing_basis"),
                              ("particle_mixing_turn", "particle_mixing_capture"),
                              ("particle_mixing_pull", "particle_mixing_turn"),
                              ("particle_mixing_axes", "particle_mixing_compensate"),
                              ("particle_mixing_rows", "particle_mixing_basis"),
                              ("particle_mixing_commute", "particle_mixing_axes"),
                              ("particle_mixing_measured", "particle_mixing_thirds"),
                              ("particle_mixing_cycle", "particle_mixing_turn"),
                              ("particle_mixing_six", "particle_mixing_cycle"),
                              ("particle_mixing_capture", "particle_mixing_measured"),
                              ("particle_mixing_select", "particle_mixing_capture")):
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
