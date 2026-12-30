"""Compare both the locked input and the mathematical suppliers."""
import gzip
import json
import unittest

import check_covariance as check
from cases import CovarianceTests


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(check.PUBLIC, check.NS + "particle_covariance_return")
        self.assertEqual(check.MODEL, check.NS + "particle_covariance_model")
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "prescribed complementary motion"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_host_dependency(self):
        n, bad = check.NS + "particle_covariance_select", "Classical.choice"
        self.assertNotIn(bad, self.data)
        data = {**self.data, n: list(self.data[n]), bad: [bad, "axiom", "", []]}
        data[n][3] = [*data[n][3], bad]
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            check.lock.no_new_foundation(data, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (
                ("sign", "particle_factor_inverse"),
                ("sign", "hs_action_linear"),
                ("sign", "hs_action_reverse"),
                ("sign", "sign_unit"),
                ("sign", "ag_distrib"),
                ("sign", "an_distinct"),
                ("pair", "particle_resolution_labels"),
                ("pair", "particle_primitive_move"),
                ("pair", "particle_power_space"),
                ("pair", "particle_space_pull"),
                ("pair", "particle_primitive_label"),
                ("pair", "hs_action_linear"),
                ("shift", "particle_blend_scale"),
                ("shift", "particle_power_space"),
                ("shift", "particle_closure_shift"),
                ("shift", "hs_action_linear"),
                ("shift", "particle_reassociate"),
                ("shift", "ag_distrib"),
                ("formula", "an_unique"),
                ("formula", "hs_action_linear"),
                ("formula", "hs_point_rows"),
                ("formula", "raq_neg_add"),
                ("formula", "raq_medial"),
                ("formula", "ro_back"),
                ("formula", "az_rotate"),
                ("change", "action_chain"),
                ("change", "hs_action_reverse"),
                ("change", "hs_action_linear"),
                ("change", "hs_point_rows"),
                ("change", "hs_same_group"),
                ("sum", "hs_action_linear"),
                ("sum", "hs_action_reverse"),
                ("sum", "IntrinsicSum"),
                ("move", "TableAction"),
                ("move", "SectionMove"),
                ("gain", "TableAction"),
                ("gain", "MotionGain"),
                ("gain", "SectionMove"),
                ("census", "CensusGain"),
                ("census", "particle_power_space"),
                ("census", "hs_same_group"),
                ("census", "hs_action_reverse"),
                ("equal", "Equivalent"),
                ("equal", "TableAction"),
                ("select", "particle_covariance_change"),
                ("select", "particle_covariance_equal"),
                ("select", "particle_covariance_move"),
                ("select", "particle_covariance_sign"),
                ("select", "particle_rotation_opposite"),
                ("select", "hs_action_linear"),
                ("compute", "particle_covariance_formula"),
                ("compute", "particle_covariance_shift"),
                ("compute", "particle_closure_symmetry"),
                ("compute", "particle_closure_move"),
                ("compute", "particle_area_total"),
                ("compute", "hs_action_linear"),
                ("compute", "az_rotate"),
                ("recover", "particle_closure_move"),
                ("recover", "particle_area_total"),
                ("recover", "hs_action_linear"),
                ("recover", "ri_half_unique"),
                ("weights", "particle_covariance_pair"),
                ("weights", "particle_covariance_gain"),
                ("weights", "particle_covariance_census"),
                ("weights", "particle_covariance_move"),
                ("weights", "particle_factor_complete"),
                ("weights", "particle_factor_unique"),
                ("frame", "particle_rotation_frame"),
                ("frame", "particle_covariance_select"),
                ("frame", "particle_covariance_compute"),
                ("frame", "particle_covariance_recover"),
                ("frame", "particle_covariance_weights"),
                ("frame", "particle_covariance_change"),
                ("frame", "particle_covariance_sum"),
                ("frame", "particle_cyclic_mixed"),
                ("frame", "particle_cyclic_mean"),
                ("frame", "particle_shared_fit"),
                ("frame", "particle_factor_inverse"),
                ("frame", "particle_covariance_necessary"),
                ("frame", "particle_factor_six"),
                ("return", "polar_select"),
                ("return", "hs_member_rule"),
                ("return", "particle_covariance_frame"),
                ("return", "particle_third_balance"),
                ("return", "particle_factor_gap"),
                ("return", "particle_center_roots"),
                ("model", "particle_covariance_return"),
                ("model", "polar_recover"),
                ("model", "polar_closed"),
                ("necessary", "particle_alternating_area"),
                ("necessary", "particle_rotation_transport"),
                ("necessary", "particle_area_total"),
                ("necessary", "particle_closure_scale"),
                ("necessary", "particle_area_unique"),
                ("necessary", "particle_power_space"),
                ("necessary", "hs_action_linear"),
                ("necessary", "ag_distrib"),
                ("necessary", "particle_action_cancel"),
        ):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_covariance_" + start
                matches = [v for v in self.data[n][3] if v.rsplit(".", 1)[-1] == lost]
                self.assertEqual(len(matches), 1)
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != matches[0]]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (
                ("particle_covariance_sign", "particle_covariance_formula"),
                ("particle_covariance_pair", "particle_covariance_change"),
                ("particle_covariance_shift", "particle_covariance_formula"),
                ("particle_covariance_formula", "particle_covariance_shift"),
                ("particle_covariance_change", "particle_covariance_move"),
                ("particle_covariance_sum", "particle_covariance_equal"),
                ("particle_covariance_census", "particle_covariance_gain"),
                ("particle_covariance_select", "particle_covariance_formula"),
                ("particle_covariance_compute", "particle_covariance_sign"),
                ("particle_covariance_recover", "particle_covariance_change"),
                ("particle_covariance_weights", "particle_covariance_select"),
                ("particle_covariance_necessary", "particle_covariance_recover"),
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
