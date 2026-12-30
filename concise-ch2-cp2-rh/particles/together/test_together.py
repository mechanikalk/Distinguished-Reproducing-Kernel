"""Compare both the locked input and the mathematical suppliers."""
import gzip
import json
import unittest

from examples import TogetherTests
import check_together as check


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(check.PUBLIC, check.NS + "particle_together_return")
        self.assertEqual(check.MODEL, check.NS + "particle_together_model")
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "prescribed common gain"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_host_dependency(self):
        n, bad = check.NS + "particle_together_select", "Classical.choice"
        self.assertNotIn(bad, self.data)
        data = {**self.data, n: list(self.data[n]), bad: [bad, "axiom", "", []]}
        data[n][3] = [*data[n][3], bad]
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            check.lock.no_new_foundation(data, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (
                ("row", "CoupledTrace"),
                ("row", "am_move"),
                ("axis", "CoupledTrace"),
                ("axis", "particle_span"),
                ("axis", "particle_alternating_order"),
                ("axis", "sixth_cube"),
                ("axis", "particle_factor_six"),
                ("axis", "particle_factor_eigen"),
                ("axis", "particle_trace_twice"),
                ("axis", "sixth_reverse"),
                ("axis", "particle_section_rows"),
                ("axis", "particle_trace_distinct"),
                ("axis", "particle_action_cancel"),
                ("divide", "particle_factor_divide"),
                ("divide", "particle_primitive_swap"),
                ("divide", "particle_primitive_basis"),
                ("divide", "particle_space_pull"),
                ("divide", "particle_power_space"),
                ("divide", "particle_primitive_move"),
                ("four", "particle_together_divide"),
                ("four", "particle_coupling_expand"),
                ("four", "particle_merge"),
                ("four", "frame_separates"),
                ("four", "particle_span"),
                ("four", "particle_section_rows"),
                ("single", "CoupledTrace"),
                ("single", "particle_together_axis"),
                ("single", "sixth_reverse"),
                ("single", "particle_together_divide"),
                ("single", "particle_coupling_expand"),
                ("single", "particle_together_term"),
                ("pull", "CouplingMove"),
                ("pull", "hs_same_group"),
                ("pull", "particle_coupling_pull"),
                ("pull", "particle_power_space"),
                ("pull", "particle_space_pull"),
                ("move", "CouplingMove"),
                ("odd", "particle_alternating_order"),
                ("cancel", "particle_merge"),
                ("cancel", "particle_action_cancel"),
                ("minus", "CoupledTrace"),
                ("minus", "particle_factor_inverse"),
                ("minus", "particle_factor_three"),
                ("minus", "particle_span"),
                ("minus", "particle_together_cancel"),
                ("minus", "particle_together_odd"),
                ("exclude", "CouplingMove"),
                ("exclude", "CoupledTrace"),
                ("exclude", "particle_together_minus"),
                ("exclude", "particle_closure_move"),
                ("exclude", "particle_span"),
                ("exclude", "particle_together_odd"),
                ("rotate", "particle_turns_cycle"),
                ("rotate", "particle_closure_move"),
                ("gain", "CouplingMove"),
                ("gain", "CoupledTrace"),
                ("gain", "particle_closure_area"),
                ("gain", "particle_together_rotate"),
                ("gain", "particle_rotation_signs"),
                ("gain", "particle_together_exclude"),
                ("cycle", "CouplingMove"),
                ("cycle", "CoupledTrace"),
                ("cycle", "particle_closure_move"),
                ("cycle", "hs_action_linear"),
                ("cycle", "hs_point_rows"),
                ("cycle", "particle_span"),
                ("cycle", "particle_section_rows"),
                ("next", "particle_closure_move"),
                ("next", "particle_span"),
                ("close", "ri_double"),
                ("close", "roc_live"),
                ("free", "CouplingMove"),
                ("free", "CoupledTrace"),
                ("free", "particle_together_minus"),
                ("free", "particle_together_odd"),
                ("free", "particle_together_cycle"),
                ("free", "particle_together_next"),
                ("free", "particle_span"),
                ("free", "particle_together_close"),
                ("double", "CouplingMove"),
                ("double", "CoupledTrace"),
                ("double", "particle_together_odd"),
                ("double", "particle_span"),
                ("double", "particle_trace_commute"),
                ("compare", "CoupledTrace"),
                ("compare", "CouplingMove"),
                ("compare", "particle_primitive_basis"),
                ("compare", "hs_action_linear"),
                ("compare", "particle_together_four"),
                ("compare", "particle_together_move"),
                ("all", "CoupledTrace"),
                ("all", "CouplingMove"),
                ("all", "particle_together_row"),
                ("all", "particle_together_move"),
                ("pair", "CoupledTrace"),
                ("pair", "CouplingMove"),
                ("pair", "particle_together_row"),
                ("pair", "particle_together_all"),
                ("separate", "CoupledTrace"),
                ("separate", "CouplingMove"),
                ("separate", "particle_section_single"),
                ("separate", "particle_together_pull"),
                ("separate", "hs_action_reverse"),
                ("separate", "particle_together_move"),
                ("rows", "particle_power_space"),
                ("rows", "particle_space_blank"),
                ("rows", "particle_primitive_label"),
                ("rows", "particle_section_aligned"),
                ("rows", "particle_coupling_realize"),
                ("rows", "particle_section_rows"),
                ("rows", "particle_section_single"),
                ("rows", "particle_probe_diagonal"),
                ("rows", "particle_space_test"),
                ("point", "particle_product_unit_label"),
                ("point", "particle_primitive_orbit"),
                ("point", "particle_primitive_basis"),
                ("point", "particle_together_pull"),
                ("point", "particle_together_move"),
                ("point", "particle_primitive_label"),
                ("both", "particle_section_single"),
                ("both", "particle_coupling_expand"),
                ("transport", "particle_together_pull"),
                ("transport", "hs_action_reverse"),
                ("transport", "particle_together_move"),
                ("transport", "particle_probe_transport"),
                ("families", "particle_together_rows"),
                ("families", "particle_together_both"),
                ("families", "particle_alternating_lift"),
                ("families", "particle_line_quarter"),
                ("families", "particle_alternating_pair"),
                ("families", "particle_alternating_iff"),
                ("families", "particle_together_point"),
                ("families", "particle_together_transport"),
                ("families", "particle_alternating_indices"),
                ("families", "particle_alternating_detect"),
                ("witness", "CoupledTrace"),
                ("witness", "particle_line_unit_product"),
                ("witness", "particle_probe_collision"),
                ("witness", "particle_primitive_basis"),
                ("witness", "particle_span"),
                ("witness", "particle_section_rows"),
                ("independent", "CouplingMove"),
                ("independent", "CoupledTrace"),
                ("independent", "particle_closure_area"),
                ("independent", "particle_together_rotate"),
                ("independent", "particle_rotation_signs"),
                ("independent", "particle_together_move"),
                ("independent", "particle_together_pull"),
                ("independent", "particle_together_double"),
                ("independent", "particle_together_free"),
                ("block", "CoupledTrace"),
                ("block", "CouplingMove"),
                ("block", "particle_together_compare"),
                ("block", "particle_together_pair"),
                ("block", "particle_together_gain"),
                ("block", "particle_together_independent"),
                ("select", "CoupledTrace"),
                ("select", "CouplingMove"),
                ("select", "particle_together_pull"),
                ("select", "particle_together_move"),
                ("frame", "hs_cube"),
                ("frame", "CoupledTrace"),
                ("frame", "CouplingMove"),
                ("frame", "particle_coupling_basis"),
                ("frame", "particle_coupling_select"),
                ("frame", "particle_probe_frame"),
                ("frame", "particle_line_unit_product"),
                ("frame", "particle_together_single"),
                ("frame", "particle_together_block"),
                ("frame", "particle_together_pull"),
                ("frame", "particle_together_compare"),
                ("frame", "particle_together_select"),
                ("frame", "particle_together_witness"),
                ("frame", "particle_together_separate"),
                ("frame", "particle_together_families"),
                ("return", "hs_cube"),
                ("return", "CoupledTrace"),
                ("return", "CouplingMove"),
                ("return", "hs_member"),
                ("return", "polar_select"),
                ("return", "hs_member_rule"),
                ("return", "particle_third_balance"),
                ("return", "particle_four_atoms"),
                ("return", "particle_composition_obstruction"),
                ("return", "particle_primitive_basis"),
                ("return", "sixth_pair"),
                ("return", "particle_factor_six"),
                ("return", "particle_factor_gap"),
                ("return", "particle_trace_phase"),
                ("return", "sixth_reverse"),
                ("return", "particle_center_roots"),
                ("return", "particle_together_frame"),
                ("model", "hs_cube"),
                ("model", "CoupledTrace"),
                ("model", "CouplingMove"),
                ("model", "polar_closed"),
                ("model", "particle_together_return"),
                ("model", "polar_recover"),
                ("term", "aq_quad"),
                ("term", "ag_distrib"),
                ("term", "am_compose"),
                ("term", "ap_add"),
        ):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_together_" + start
                matches = [v for v in self.data[n][3] if v.rsplit(".", 1)[-1] == lost]
                self.assertEqual(len(matches), 1)
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != matches[0]]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (
                ("particle_together_row", "particle_together_single"),
                ("particle_together_axis", "particle_together_four"),
                ("particle_together_divide", "particle_together_axis"),
                ("particle_together_term", "particle_together_axis"),
                ("particle_together_four", "particle_together_single"),
                ("particle_together_single", "particle_together_four"),
                ("particle_together_pull", "particle_together_single"),
                ("particle_together_odd", "particle_together_single"),
                ("particle_together_minus", "particle_together_single"),
                ("particle_together_exclude", "particle_together_free"),
                ("particle_together_rotate", "particle_together_minus"),
                ("particle_together_gain", "particle_together_free"),
                ("particle_together_cycle", "particle_together_exclude"),
                ("particle_together_close", "particle_together_free"),
                ("particle_together_free", "particle_together_gain"),
                ("particle_together_double", "particle_together_gain"),
                ("particle_together_compare", "particle_together_single"),
                ("particle_together_pair", "particle_together_gain"),
                ("particle_together_separate", "particle_together_gain"),
                ("particle_together_rows", "particle_together_single"),
                ("particle_together_point", "particle_together_compare"),
                ("particle_together_both", "particle_together_single"),
                ("particle_together_transport", "particle_together_single"),
                ("particle_together_families", "particle_together_free"),
                ("particle_together_witness", "particle_together_free"),
                ("particle_together_independent", "particle_together_gain"),
                ("particle_together_select", "particle_together_free"),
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
