"""Compare both the locked input and the mathematical suppliers."""
import gzip
import json
import unittest

from pathlib import Path
import sys

from cases import ProbeTests
# The upstream test loaders add audit/check_probe.py to the search path.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_probe as check


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(check.PUBLIC, check.NS + "particle_probe_return")
        self.assertEqual(check.MODEL, check.NS + "particle_probe_model")
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "prescribed first ratio"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_host_dependency(self):
        n, bad = check.NS + "particle_probe_classify", "Classical.choice"
        self.assertNotIn(bad, self.data)
        data = {**self.data, n: list(self.data[n]), bad: [bad, "axiom", "", []]}
        data[n][3] = [*data[n][3], bad]
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            check.lock.no_new_foundation(data, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (
                ("slice", "particle_product_make"),
                ("slice", "particle_coupling_expand"),
                ("slice", "particle_power_space"),
                ("slice", "particle_primitive_label"),
                ("slice", "raq_cross"),
                ("slice", "ag_distrib"),
                ("split", "particle_trace_cancel"),
                ("split", "raq_medial"),
                ("split", "particle_section_single"),
                ("split", "particle_section_rows"),
                ("scale", "particle_trace_commute"),
                ("scale", "particle_merge"),
                ("zero", "particle_section_single"),
                ("zero", "am_zero_left"),
                ("zero", "am_one_right"),
                ("count", "thermal_census_shape"),
                ("count", "rc_succ"),
                ("count", "CensusGain"),
                ("pure", "particle_coupling_outer"),
                ("pure", "particle_coupling_unique"),
                ("pure", "particle_primitive_basis"),
                ("pure", "particle_section_rows"),
                ("collision", "particle_coupling_distinct"),
                ("collision", "particle_primitive_basis"),
                ("collision", "am_compose"),
                ("collision", "particle_reassociate"),
                ("decide", "particle_probe_scale"),
                ("decide", "particle_probe_split"),
                ("decide", "particle_probe_zero"),
                ("decide", "particle_probe_count"),
                ("decide", "particle_space_blank"),
                ("decide", "particle_space_test"),
                ("decide", "particle_third_census"),
                ("decide", "particle_trace_choice"),
                ("decide", "particle_trace_row"),
                ("classify", "particle_probe_slice"),
                ("classify", "particle_probe_decide"),
                ("classify", "particle_product_power"),
                ("classify", "particle_coupling_expand"),
                ("classify", "particle_section_single"),
                ("gain", "particle_span"),
                ("gain", "particle_trace_commute"),
                ("axis", "particle_probe_gain"),
                ("axis", "particle_primitive_perp"),
                ("axis", "particle_resolution_labels"),
                ("axis", "particle_factor_axis"),
                ("axis", "particle_factor_unique"),
                ("axis", "particle_factor_eigen"),
                ("axis", "particle_action_cancel"),
                ("outer", "particle_power_space"),
                ("outer", "particle_section_aligned"),
                ("outer", "particle_section_rows"),
                ("motion", "particle_factor_flip"),
                ("motion", "particle_probe_axis"),
                ("motion", "particle_probe_outer"),
                ("motion", "particle_resolution_labels"),
                ("mix", "particle_area_total"),
                ("mix", "particle_mean_entry"),
                ("mix", "particle_closure_polar"),
                ("mix", "particle_closure_diagonal"),
                ("mix", "norm_zero"),
                ("mix", "ri_two_live"),
                ("phase", "particle_reassociate"),
                ("phase", "particle_factor_six"),
                ("phase", "particle_factor_eigen"),
                ("phase", "particle_primitive_label"),
                ("phase", "particle_action_cancel"),
                ("phase", "particle_probe_pure"),
                ("diagonal", "particle_coupling_diagonal"),
                ("diagonal", "particle_chart_unique"),
                ("diagonal", "particle_chart_equiv"),
                ("diagonal", "particle_coupling_recover"),
                ("diagonal", "particle_chart_rows"),
                ("read", "particle_probe_outer"),
                ("read", "particle_probe_pure"),
                ("read", "particle_probe_phase"),
                ("read", "particle_probe_diagonal"),
                ("read", "particle_probe_collision"),
                ("pull", "particle_space_pull"),
                ("pull", "particle_power_space"),
                ("pull", "particle_covariance_census"),
                ("transport", "particle_probe_pull"),
                ("transport", "hs_action_reverse"),
                ("table", "OuterReading"),
                ("table", "SectionMove"),
                ("restore", "particle_space_pull"),
                ("restore", "particle_power_space"),
                ("restore", "particle_probe_table"),
                ("restore", "particle_probe_transport"),
                ("frame", "particle_coupling_basis"),
                ("frame", "particle_coupling_select"),
                ("frame", "particle_covariance_frame"),
                ("frame", "particle_trace_gain_add"),
                ("frame", "particle_trace_gain_product"),
                ("frame", "particle_joint_peak"),
                ("frame", "particle_probe_classify"),
                ("frame", "particle_probe_read"),
                ("frame", "particle_probe_motion"),
                ("frame", "particle_probe_restore"),
                ("frame", "particle_primitive_swap"),
                ("frame", "particle_cyclic_mean"),
                ("frame", "particle_cyclic_mixed"),
                ("frame", "particle_shared_fit"),
                ("frame", "particle_probe_mix"),
                ("frame", "particle_probe_shift"),
                ("return", "polar_select"),
                ("return", "hs_member_rule"),
                ("return", "particle_probe_frame"),
                ("return", "particle_third_balance"),
                ("return", "particle_factor_gap"),
                ("return", "particle_center_roots"),
                ("model", "particle_probe_return"),
                ("model", "polar_recover"),
                ("model", "polar_closed"),
                ("parts", "particle_trace_cancel"),
                ("parts", "particle_factor_six"),
                ("parts", "particle_primitive_label"),
                ("parts", "ap_add"),
                ("parts", "particle_coupling_expand"),
                ("parts", "particle_reassociate"),
                ("parts", "particle_section_single"),
                ("parts", "particle_section_rows"),
                ("shift", "particle_probe_parts"),
                ("shift", "particle_probe_diagonal"),
                ("shift", "particle_coupling_outer"),
                ("shift", "particle_coupling_unique"),
                ("shift", "particle_primitive_basis"),
        ):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_probe_" + start
                matches = [v for v in self.data[n][3] if v.rsplit(".", 1)[-1] == lost]
                self.assertEqual(len(matches), 1)
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != matches[0]]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (
                ("particle_probe_slice", "particle_probe_decide"),
                ("particle_probe_split", "particle_probe_slice"),
                ("particle_probe_count", "particle_probe_classify"),
                ("particle_probe_pure", "particle_probe_phase"),
                ("particle_probe_collision", "particle_probe_classify"),
                ("particle_probe_decide", "particle_probe_slice"),
                ("particle_probe_classify", "particle_probe_pure"),
                ("particle_probe_axis", "particle_probe_classify"),
                ("particle_probe_motion", "particle_probe_classify"),
                ("particle_probe_mix", "particle_probe_axis"),
                ("particle_probe_phase", "particle_probe_classify"),
                ("particle_probe_diagonal", "particle_probe_classify"),
                ("particle_probe_read", "particle_probe_decide"),
                ("particle_probe_pull", "particle_probe_decide"),
                ("particle_probe_restore", "particle_probe_motion"),
                ("particle_probe_parts", "particle_probe_decide"),
                ("particle_probe_shift", "particle_probe_decide"),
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
