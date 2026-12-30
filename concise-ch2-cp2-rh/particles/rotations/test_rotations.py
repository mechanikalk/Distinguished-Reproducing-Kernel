"""Compare both the locked input and the mathematical suppliers."""
import gzip
import json
import unittest

import check_rotations as check
from examples import RotationTests


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(check.PUBLIC, check.NS + "particle_rotation_return")
        self.assertEqual(check.MODEL, check.NS + "particle_rotation_model")
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "prescribed determinant"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_host_dependency(self):
        n, bad = check.NS + "particle_rotation_product", "Classical.choice"
        self.assertNotIn(bad, self.data)
        data = {**self.data, n: list(self.data[n]), bad: [bad, "axiom", "", []]}
        data[n][3] = [*data[n][3], bad]
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            check.lock.no_new_foundation(data, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (
                ("transport", "hs_action_linear"),
                ("transport", "am_total"),
                ("transport", "ag_distrib"),
                ("det", "particle_rotation_transport"),
                ("det", "particle_alternating_area"),
                ("det", "particle_area_total"),
                ("det", "particle_closure_twice"),
                ("det", "particle_closure_scale"),
                ("det", "particle_area_unique"),
                ("det", "particle_power_space"),
                ("det", "am_cancel"),
                ("area", "particle_rotation_det"),
                ("area", "particle_rephase_carry"),
                ("area", "particle_turns_cycle"),
                ("area", "hs_action_reverse"),
                ("kernel", "section_add"),
                ("kernel", "section_scale"),
                ("kernel", "particle_center_axis"),
                ("kernel", "particle_factor_unique"),
                ("kernel", "particle_joint_scalar_gain"),
                ("kernel", "particle_orbit_product_zero"),
                ("kernel", "particle_resolution_labels"),
                ("kernel", "am_cancel"),
                ("kernel", "particle_factor_read"),
                ("lift", "action_chain"),
                ("lift", "hs_action_reverse"),
                ("lift", "hs_action_linear"),
                ("lift", "an_order_two"),
                ("lift", "an_unique"),
                ("lift", "sign_unit"),
                ("lift", "hs_point_rows"),
                ("opposite", "sign_unit"),
                ("opposite", "hs_phase_central"),
                ("opposite", "action_chain"),
                ("opposite", "hs_same_group"),
                ("opposite", "an_not_two"),
                ("signs", "particle_closure_symmetry"),
                ("signs", "particle_area_unique"),
                ("signs", "particle_turns_area"),
                ("signs", "particle_turns_gain"),
                ("signs", "sign_mul"),
                ("scale", "particle_reassociate"),
                ("scale", "am_compose"),
                ("scale", "aq_comm"),
                ("pick", "particle_rotation_scale"),
                ("pick", "particle_space_pull"),
                ("pick", "particle_power_space"),
                ("pick", "particle_linear_pair"),
                ("pick", "particle_tripod_equal"),
                ("pick", "am_inverse"),
                ("pick", "ag_distrib"),
                ("shift", "az_rotate"),
                ("shift", "an_swap"),
                ("span", "particle_rotation_shift"),
                ("span", "particle_rotation_pick"),
                ("span", "ro_cases"),
                ("span", "am_zero"),
                ("order", "an_distinct"),
                ("order", "particle_action_cancel"),
                ("order", "particle_section_rows"),
                ("row", "OuterReading"),
                ("row", "SectionMove"),
                ("zero", "particle_factor_eigen"),
                ("zero", "particle_factor_six"),
                ("zero", "hs_action_linear"),
                ("zero", "particle_action_cancel"),
                ("zero", "ad_right"),
                ("axes", "particle_rotation_zero"),
                ("axes", "particle_primitive_basis"),
                ("axes", "particle_center_axis"),
                ("axes", "sixth_reverse"),
                ("intertwine", "SectionMove"),
                ("intertwine", "Chain"),
                ("cycle", "particle_rotation_axes"),
                ("cycle", "particle_rotation_intertwine"),
                ("cycle", "particle_factor_unique"),
                ("cycle", "particle_mixing_chain"),
                ("cycle", "action_chain"),
                ("reciprocal", "particle_factor_eigen"),
                ("reciprocal", "area_scale_right"),
                ("reciprocal", "wa_scale"),
                ("reciprocal", "wa_unique"),
                ("reciprocal", "particle_closure_area"),
                ("product", "particle_rotation_area"),
                ("product", "particle_rotation_cycle"),
                ("product", "particle_rotation_reciprocal"),
                ("product", "particle_rephase_carry"),
                ("witness", "particle_rotation_order"),
                ("witness", "particle_space_pull"),
                ("witness", "particle_rotation_area"),
                ("witness", "particle_rotation_intertwine"),
                ("witness", "particle_rephase_carry"),
                ("frame", "particle_mixing_frame"),
                ("frame", "particle_rotation_row"),
                ("frame", "particle_rotation_opposite"),
                ("frame", "particle_closure_area"),
                ("frame", "particle_rotation_signs"),
                ("frame", "particle_rotation_witness"),
                ("frame", "particle_rotation_kernel"),
                ("frame", "particle_rotation_lift"),
                ("frame", "particle_rotation_span"),
                ("frame", "particle_rotation_product"),
                ("return", "polar_select"),
                ("return", "hs_member_rule"),
                ("return", "particle_rotation_frame"),
                ("return", "particle_third_balance"),
                ("return", "particle_factor_gap"),
                ("return", "particle_center_roots"),
                ("model", "particle_rotation_return"),
                ("model", "polar_recover"),
                ("model", "polar_closed"),
        ):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_rotation_" + start
                matches = [v for v in self.data[n][3] if v.rsplit(".", 1)[-1] == lost]
                self.assertEqual(len(matches), 1)
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != matches[0]]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (
                ("particle_rotation_transport", "particle_rotation_det"),
                ("particle_rotation_det", "particle_rotation_axes"),
                ("particle_rotation_area", "particle_rotation_kernel"),
                ("particle_rotation_kernel", "particle_rotation_axes"),
                ("particle_rotation_lift", "particle_rotation_kernel"),
                ("particle_rotation_signs", "particle_rotation_kernel"),
                ("particle_rotation_pick", "particle_rotation_signs"),
                ("particle_rotation_shift", "particle_rotation_pick"),
                ("particle_rotation_span", "particle_rotation_signs"),
                ("particle_rotation_order", "particle_rotation_kernel"),
                ("particle_rotation_zero", "particle_rotation_lift"),
                ("particle_rotation_cycle", "particle_rotation_kernel"),
                ("particle_rotation_reciprocal", "particle_rotation_area"),
                ("particle_rotation_product", "particle_rotation_kernel"),
                ("particle_rotation_witness", "particle_rotation_product"),
        ):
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
