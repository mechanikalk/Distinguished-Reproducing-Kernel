"""Regression tests for the boundary between a datum theorem and its model."""
import gzip
import json
import re
import unittest

import check_complexity as check


class Boundary(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        rows, records, *_ = json.loads(cls.raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}
        cls.names = check.local_names()

    def change(self, key, column, value):
        row = list(self.data[key])
        row[column] = value
        return {**self.data, key: row}

    def test_inventory(self):
        summary, report = check.inventory(self.raw)
        self.assertEqual(summary, json.loads((check.SAVED / "summary.json").read_text()))
        self.assertEqual(report, (check.SAVED / "premises.md").read_text())

    def test_new_argument(self):
        for key in (check.ENTRY, check.MODEL):
            args = {**self.args, key: self.args[key] + [["h", True, "False", ["False"]]]}
            with self.assertRaisesRegex(ValueError, "Changed input|new premise"):
                check.validate(self.data, args, self.names)

    def test_mutated_projection(self):
        key = check.ENTRY
        sig = self.data[key][2].replace("Q k t ↔", "Q t k ↔", 1)
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.validate(self.change(key, 2, sig), self.args, self.names)

    def test_hidden_conclusion(self):
        key = check.ENTRY
        sig = self.data[key][2].replace("SameRow Q", "Origin Q", 1)
        with self.assertRaisesRegex(ValueError, "Changed conclusion"):
            check.validate(self.change(key, 2, sig), self.args, self.names)

    def test_foreign_arithmetic(self):
        data = self.change(check.ENTRY, 3, self.data[check.ENTRY][3] + ["Nat"])
        with self.assertRaisesRegex(ValueError, "Nat bypassed"):
            check.arithmetic_boundary(data)

    def test_model_bypass(self):
        data = self.change(check.MODEL, 3, self.data[check.MODEL][3] + ["Nat"])
        with self.assertRaisesRegex(ValueError, "Nat bypassed"):
            check.arithmetic_boundary(data)

    def test_extra_import(self):
        for name in ["Init", "Std", "Lean", "Mathlib", "SectorTree"]:
            source = f"import {name}\nset_option autoImplicit false"
            with self.assertRaisesRegex(ValueError, "Unapproved"):
                check.lock.local_header(source, {"RHPolarSelection"})

    def test_unlisted_local_dependency(self):
        key = check.NS + "newPremise"
        data = self.change(check.ENTRY, 3, self.data[check.ENTRY][3] + [key])
        data[key] = [key, "theorem", "False", [], []]
        with self.assertRaisesRegex(ValueError, "Unlisted selection"):
            check.validate(data, self.args, self.names)

    def test_branch_match_needs_construction(self):
        key = check.NS + "branch_match"
        edges = [n for n in self.data[key][3] if n != check.NS + "branch_normal"]
        with self.assertRaisesRegex(ValueError, "Check proof of branch_match"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_new_primitive_in_general_tree(self):
        data = self.change(check.ENTRY, 3, self.data[check.ENTRY][3] + ["Nat"])
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            check.validate(data, self.args, self.names)

    def test_lost_second_table(self):
        key = check.NS + "branch_alternatives"
        edges = [n for n in self.data[key][3] if n != check.NS + "branch_other"]
        with self.assertRaisesRegex(ValueError, "Check proof of branch_alternatives"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_face_condition_changed(self):
        key = check.ENTRY
        sig = self.data[key][2].replace("K i j)", "L i j)", 1)
        self.assertTrue(sig != self.data[key][2])
        with self.assertRaisesRegex(ValueError, "Changed conclusion"):
            check.validate(self.change(key, 2, sig), self.args, self.names)

    def test_interval_needs_both_halves(self):
        key = check.NS + "branch_join"
        edges = [n for n in self.data[key][3] if n != check.NS + "branch_cut"]
        with self.assertRaisesRegex(ValueError, "Unreachable|Check proof"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_table_count_needs_realization(self):
        key = check.NS + "branch_tables"
        edges = [n for n in self.data[key][3] if n != check.NS + "branch_realize"]
        with self.assertRaisesRegex(ValueError, "Unreachable|Check proof"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_diagonal_needs_opposite_case(self):
        key = check.NS + "branch_diag_step"
        edges = [n for n in self.data[key][3] if not n.endswith(".ro_proper")]
        with self.assertRaisesRegex(ValueError, "Check proof of branch_diag_step"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_lost_mixed_comparison(self):
        key = check.NS + "branch_composition"
        edges = [n for n in self.data[key][3] if n != check.NS + "branch_mixed"]
        with self.assertRaisesRegex(ValueError, "Unreachable|Check proof"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_path_independent_of_count(self):
        key = check.NS + "branch_path"
        for theorem in ("branch_join", "branch_tables", "branch_other"):
            edges = self.data[key][3] + [check.NS + theorem]
            with self.assertRaisesRegex(ValueError, "Witness construction depends"):
                check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_abbreviated_statement(self):
        key = check.NS + "branch_growth"
        sig = self.data[key][2] + " ⋯"
        with self.assertRaisesRegex(ValueError, "Abbreviated local statement"):
            check.validate(self.change(key, 2, sig), self.args, self.names)

    def test_reversed_cut(self):
        sig = self.data[check.ENTRY][2]
        altered = re.sub(r"(\bro_less\s+Q\s+e\s+o\s+)i(\s+)d\b", r"\1d\2i", sig, count=1)
        self.assertNotEqual(sig, altered)
        with self.assertRaisesRegex(ValueError, "Changed conclusion"):
            check.validate(self.change(check.ENTRY, 2, altered), self.args, self.names)

    def test_same_table_constrained_on_both_faces(self):
        key = check.NS + "branch_turn_graph"
        edges = [n for n in self.data[key][3] if not n.endswith(".hs_selected_both")]
        with self.assertRaisesRegex(ValueError, "Check proof of branch_turn_graph"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_mirror_avoids_direct_host_pairs_and_flags(self):
        key = check.NS + "branch_mirror"
        for name in ("Prod.mk", "Bool"):
            self.assertIn(name, check.lock.closure(self.data, check.lock.ANCHOR))
            edges = self.data[key][3] + [name]
            with self.assertRaisesRegex(ValueError, "Additional direct host dependency"):
                check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_mirror_must_act_on_all_views(self):
        key = check.NS + "branch_mirror"
        edges = [n for n in self.data[key][3] if n != check.NS + "branch_level"]
        with self.assertRaisesRegex(ValueError, "Check proof of branch_mirror"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_symmetric_family_needs_minimality(self):
        key = check.NS + "branch_minimal"
        edges = [n for n in self.data[key][3] if n != check.NS + "branch_family"]
        with self.assertRaisesRegex(ValueError, "Unreachable|Check proof"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_selector_needs_reverse_witness(self):
        key = check.NS + "branch_separation"
        edges = [n for n in self.data[key][3] if n != check.NS + "branch_reverse_root"]
        with self.assertRaisesRegex(ValueError, "Unreachable|Check proof"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_diagonal_choice_independent_of_enumeration(self):
        key = check.NS + "branch_continue"
        for theorem in ("branch_count", "branch_path", "branch_tables"):
            edges = self.data[key][3] + [check.NS + theorem]
            with self.assertRaisesRegex(ValueError, "Diagonal selection depends"):
                check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_weakened_symmetric_closure(self):
        sig = self.data[check.ENTRY][2]
        altered = re.sub(r"\bfixed\s+R\s*∧\s*∃", "∃", sig, count=1)
        self.assertNotEqual(sig, altered)
        with self.assertRaisesRegex(ValueError, "Changed conclusion"):
            check.validate(self.change(check.ENTRY, 2, altered), self.args, self.names)

    def test_balance_requires_both_product_identities(self):
        key = check.NS + "branch_balance"
        for term in ("ag_distrib", "ad_right", "ro_quot"):
            edges = [n for n in self.data[key][3] if not n.endswith("." + term)]
            with self.assertRaisesRegex(ValueError, "Check proof of branch_balance"):
                check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_build_needs_independence_of_names(self):
        key = check.NS + "branch_build"
        edges = [n for n in self.data[key][3] if n != check.NS + "branch_direction"]
        with self.assertRaisesRegex(ValueError, "Check proof of branch_build"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_nonzero_denominator_and_exception(self):
        for theorem, term in (("branch_normalize", "ro_cases"),
                              ("branch_normalized_square", "am_cancel"),
                              ("branch_normalized_square", "branch_regular")):
            key = check.NS + theorem
            edges = [n for n in self.data[key][3] if not n.endswith("." + term)]
            with self.assertRaisesRegex(ValueError, "Check proof of " + theorem):
                check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_route_does_not_call_enumeration_or_another_path(self):
        key = check.NS + "branch_route"
        for name in ("branch_count", "branch_path", "branch_tables", "branch_turn"):
            edges = self.data[key][3] + [check.NS + name]
            with self.assertRaisesRegex(ValueError, "Orientation proof depends"):
                check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_trace_needs_a_common_successor(self):
        key = check.NS + "branch_iterate"
        edges = [n for n in self.data[key][3] if n != check.NS + "branch_successor"]
        with self.assertRaisesRegex(ValueError, "Check proof of branch_iterate"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_consensus_needs_the_same_cell(self):
        key = check.NS + "branch_consensus"
        edges = [n for n in self.data[key][3] if n != check.NS + "branch_identify"]
        with self.assertRaisesRegex(ValueError, "Check proof of branch_consensus"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_orientation_free_tail_in_conclusion(self):
        sig = self.data[check.ENTRY][2]
        altered = re.sub(r"\bnext\s+U\b", "build I U", sig, count=1)
        self.assertNotEqual(sig, altered)
        with self.assertRaisesRegex(ValueError, "Changed conclusion"):
            check.validate(self.change(check.ENTRY, 2, altered), self.args, self.names)

    def test_scale_must_move_both_arguments(self):
        key = check.NS + "branch_pair_move"
        for rule in ("ah_right", "ap_linear"):
            edges = [n for n in self.data[key][3] if not n.endswith("." + rule)]
            with self.assertRaisesRegex(ValueError, "Check proof of branch_pair_move"):
                check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_reading_covers_every_power(self):
        for theorem, rule in (("branch_read_power", "rpow_induct"),
                              ("branch_power_cancel", "rpow_add_iff"),
                              ("branch_edge_depth", "branch_positive_unique")):
            key = check.NS + theorem
            edges = [n for n in self.data[key][3] if not n.endswith("." + rule)]
            with self.assertRaisesRegex(ValueError, "Check proof of " + theorem):
                check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_extraction_needs_existence_and_verification(self):
        key = check.NS + "branch_extract"
        for rule in ("branch_path", "branch_feedback", "branch_positive_unique"):
            edges = [n for n in self.data[key][3] if n != check.NS + rule]
            with self.assertRaisesRegex(ValueError, "Check proof of branch_extract"):
                check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_magnitude_has_a_calibrated_example(self):
        key = check.NS + "branch_different"
        for rule in ("branch_interface", "branch_reverse_scale"):
            edges = [n for n in self.data[key][3] if n != check.NS + rule]
            with self.assertRaisesRegex(ValueError, "Check proof of branch_different"):
                check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_orientation_independence_of_transport(self):
        for theorem, rule in (("branch_extract", "branch_build"), ("branch_factor", "branch_count"),
                              ("branch_edge_depth", "branch_path"), ("branch_different", "branch_route")):
            key = check.NS + theorem
            edges = self.data[key][3] + [check.NS + rule]
            with self.assertRaisesRegex(ValueError, "Transport proof uses"):
                check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_no_hidden_symmetry_on_measurements(self):
        sig = self.data[check.ENTRY][2]
        altered = re.sub(r"\brespects\s+F\s*→", "respects F → (∀ A, equal (F A) (F (flip A))) →",
                         sig, count=1)
        self.assertNotEqual(sig, altered)
        with self.assertRaisesRegex(ValueError, "Changed conclusion"):
            check.validate(self.change(check.ENTRY, 2, altered), self.args, self.names)

    def test_both_directions_and_both_faces(self):
        for theorem, rule in (("branch_edge", "views_inverse"),
                              ("branch_reverse_scale", "branch_edge_measure"),
                              ("branch_unit_scale", "branch_compact")):
            key = check.NS + theorem
            edges = [n for n in self.data[key][3] if not n.endswith("." + rule)]
            with self.assertRaisesRegex(ValueError, "Check proof of " + theorem):
                check.validate(self.change(key, 3, edges), self.args, self.names)

    def check_missing_link(self, theorem, rule):
        key = check.NS + theorem
        edges = [n for n in self.data[key][3] if not n.endswith("." + rule)]
        self.assertLess(len(edges), len(self.data[key][3]))
        with self.assertRaisesRegex(ValueError, "Check proof of " + theorem + "|Unreachable"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_terminal_product_detects_the_first_split(self):
        for theorem, rule in (("branch_compare", "branch_terminal_product"),
                              ("branch_switch", "branch_mixed"),
                              ("branch_relative", "branch_binary"),
                              ("branch_relative_join", "branch_edge")):
            self.check_missing_link(theorem, rule)

    def test_both_subtrees_come_from_return(self):
        for rule in ("branch_path", "branch_alternatives", "branch_front", "branch_leaf"):
            self.check_missing_link("branch_subtree", rule)

    def test_direct_entry_test_recovers_its_own_candidate(self):
        for theorem, rule in (("branch_cell", "am_inverse"), ("branch_cell", "ap_linear"),
                              ("branch_occurs", "branch_row_cases"), ("branch_occurs", "rpow_total")):
            self.check_missing_link(theorem, rule)

    def test_split_requires_actual_disjointness(self):
        for rule in ("branch_cover", "branch_identify", "branch_exclusive_sum"):
            self.check_missing_link("branch_additive", rule)

    def test_leaf_sum_in_both_directions(self):
        for theorem, rule in (("branch_fold_sound", "branch_bottom"), ("branch_fold", "rpow_induct"),
                              ("branch_fold", "branch_weight"), ("branch_fold", "branch_subtree"),
                              ("branch_fold", "branch_fold_sound")):
            self.check_missing_link(theorem, rule)

    def test_opposite_answers_are_realized(self):
        for rule in ("branch_subtree", "branch_identify", "branch_fold", "ap_compat"):
            self.check_missing_link("branch_two_questions", rule)

    def test_entry_does_not_enumerate_terminals(self):
        for theorem, rule in (("branch_cell", "branch_count"), ("branch_occurs", "branch_front"),
                              ("branch_additive", "branch_route"), ("branch_fold_sound", "branch_path")):
            key = check.NS + theorem
            edges = self.data[key][3] + [check.NS + rule]
            with self.assertRaisesRegex(ValueError, "Entry proof depends"):
                check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_witness_reconstruction_and_coverage(self):
        for rule in ("branch_fold", "branch_level", "branch_identify", "ap_compat"):
            self.check_missing_link("branch_witness", rule)

    def test_comparing_terminals_uses_return_to_the_unit(self):
        for theorem, rule in (("branch_transitive", "branch_displacement"),
                              ("branch_period", "branch_involution"),
                              ("branch_context", "branch_transitive")):
            self.check_missing_link(theorem, rule)

    def test_comparisons_descend_in_both_directions(self):
        for rule in ("branch_level_lift", "branch_product_square", "branch_terminal_product"):
            self.check_missing_link("branch_descent", rule)

    def test_depth_is_selected_by_an_actual_exchange_test(self):
        for rule in ("branch_exchange_test", "branch_faithful", "branch_raise_cut", "rpow_induct"):
            self.check_missing_link("branch_cutoff", rule)

    def test_count_and_lifts_have_suppliers(self):
        for rule in ("branch_tables", "branch_path", "branch_lift"):
            self.check_missing_link("branch_context_count", rule)

    def test_coordinate_match_and_contact_exception(self):
        for theorem, rule in (("branch_two_coordinates", "hs_negate_pair"),
                              ("branch_reciprocal", "ac_recip_zero"),
                              ("branch_reciprocal", "act_reciprocal"),
                              ("branch_reciprocal", "am_one_live")):
            self.check_missing_link(theorem, rule)

    def test_crossing_returns_and_separates_siblings(self):
        for theorem, rule in (("branch_crossing", "branch_two_coordinates"),
                              ("branch_crossing", "branch_exchange"),
                              ("branch_paired_reading", "branch_cover"),
                              ("branch_factor_test", "branch_erasure")):
            self.check_missing_link(theorem, rule)

    def test_same_return_gives_both_depths(self):
        for theorem, rule in (("branch_visible_entry", "branch_factor_test"),
                              ("branch_visible_entry", "branch_distinguish"),
                              ("branch_exact_return", "branch_single_context"),
                              ("branch_exact_return", "branch_direct_return"),
                              ("branch_exact_return", "branch_cancel_table")):
            self.check_missing_link(theorem, rule)

    def test_projection_is_independent_of_enumeration(self):
        for theorem, rule in (("branch_factor_test", "branch_path"),
                              ("branch_cross_product", "branch_subtree"),
                              ("branch_cutoff", "branch_tables"),
                              ("branch_exact_return", "branch_count")):
            key = check.NS + theorem
            edges = self.data[key][3] + [check.NS + rule]
            with self.assertRaisesRegex(ValueError, "Branch projection uses|Entry proof depends"):
                check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_earlier_contexts_cover_exactly_the_predicted_subtree(self):
        for theorem, rule in (("branch_nested", "branch_project"),
                              ("branch_section", "branch_route"),
                              ("branch_solve_depth", "branch_transitive"),
                              ("branch_fill", "branch_transitive"),
                              ("branch_fill_test", "branch_fill")):
            self.check_missing_link(theorem, rule)

    def test_one_rule_requires_both_a_lift_and_a_target(self):
        for rule in ("branch_section", "branch_fill_test", "branch_solve", "branch_solve_depth"):
            self.check_missing_link("branch_common_witness", rule)

    def test_preserving_all_checks_and_obtaining_one_witness(self):
        for rule in ("branch_common_witness", "branch_fill", "branch_reparent"):
            self.check_missing_link("branch_check_support", rule)
        self.check_missing_link("branch_context_choice", "branch_solve_depth")

    def test_failure_constructs_a_rejecting_continuation(self):
        for rule in ("branch_decision", "branch_negate", "branch_fill_test", "branch_common_witness"):
            self.check_missing_link("branch_choice_decision", rule)

    def test_opposite_answers_on_the_same_entry(self):
        for theorem, rule in (("branch_choice_pin", "branch_cancel_table"),
                              ("branch_choice_pin", "branch_identify"),
                              ("branch_first_choice", "branch_choice_pin"),
                              ("branch_first_choice", "branch_subtree"),
                              ("branch_first_choice", "branch_common_witness")):
            self.check_missing_link(theorem, rule)

    def test_common_witness_for_the_two_sided_return(self):
        for theorem, rule in (("branch_single_block", "branch_cancel_table"),
                              ("branch_single_block", "branch_check_support"),
                              ("branch_return_choice", "branch_single_block"),
                              ("branch_return_choice", "branch_paired_reading"),
                              ("branch_return_choice", "branch_cross_product"),
                              ("complexity_return", "branch_return_choice")):
            self.check_missing_link(theorem, rule)

    def test_requested_entry_constructs_an_answer_without_a_known_hit(self):
        for theorem, rule in (("branch_query", "ap_unique"),
                              ("branch_query", "branch_level"),
                              ("branch_query", "branch_cross_product"),
                              ("branch_query_test", "branch_occurs"),
                              ("branch_query_choice", "branch_query_test"),
                              ("branch_query_choice", "branch_section")):
            self.check_missing_link(theorem, rule)

    def test_choice_criteria_do_not_use_the_decision_search(self):
        for theorem, rule in (("branch_fill_test", "branch_route"),
                              ("branch_common_witness", "branch_subtree"),
                              ("branch_choice_pin", "branch_count"),
                              ("branch_first_choice", "branch_decision"),
                              ("branch_return_choice", "branch_context_count"),
                              ("branch_query_test", "branch_route"),
                              ("branch_query_choice", "branch_decision")):
            key = check.NS + theorem
            edges = self.data[key][3] + [check.NS + rule]
            with self.assertRaisesRegex(ValueError, "Choice proof uses"):
                check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_choice_is_a_conclusion_on_both_paths(self):
        for key in (check.ENTRY, check.MODEL):
            sig = self.data[key][2]
            changed, count = re.subn(r"∃\s+W,\s+picks\s+d\s+q\s+h\s+R\s+F\s+W\b",
                                     "False → ∃ W, picks d q h R F W", sig, count=1)
            self.assertEqual(count, 1)
            with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                check.validate(self.change(key, 2, changed), self.args, self.names)

    def test_requested_parent_uses_the_original_column(self):
        for key in (check.ENTRY, check.MODEL):
            sig = self.data[key][2]
            changed, count = re.subn(r"\btarget\s+S\s+i\s+j\b", "target S i i", sig, count=1)
            self.assertEqual(count, 1)
            with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                check.validate(self.change(key, 2, changed), self.args, self.names)

    def test_negative_columns_recover_every_earlier_question(self):
        for theorem, rule in (("branch_target_cover", "branch_identify"),
                              ("branch_exclusions", "branch_target_cover"),
                              ("branch_exclusions", "branch_query_test"),
                              ("branch_single_answer", "branch_query"),
                              ("branch_negative_form", "branch_single_answer"),
                              ("branch_negative_form", "branch_factor_test"),
                              ("branch_negative_form", "branch_crossing")):
            self.check_missing_link(theorem, rule)

    def test_choice_rule_is_constructed_uniformly(self):
        for theorem, rule in (("branch_orientation", "branch_section"),
                              ("branch_root_choice", "branch_gate"),
                              ("branch_root_choice", "branch_paired_reading"),
                              ("branch_uniform_choice", "rpow_induct"),
                              ("branch_uniform_choice", "branch_root_choice"),
                              ("branch_uniform_choice", "branch_leaf_row")):
            self.check_missing_link(theorem, rule)

    def test_observing_one_parent_and_deciding_existence(self):
        for theorem, rule in (("branch_table_test", "branch_binary_entry"),
                              ("branch_one_survivor", "branch_table_test"),
                              ("branch_one_survivor", "branch_single_answer"),
                              ("branch_answer_support", "branch_earlier_answers"),
                              ("branch_answer_support", "branch_one_survivor")):
            self.check_missing_link(theorem, rule)

    def test_two_positive_inputs_force_the_choice_bound(self):
        for theorem, rule in (("branch_restricted_choice", "branch_restrict"),
                              ("branch_restricted_choice", "branch_uniform_choice"),
                              ("branch_choice_support", "branch_one_survivor"),
                              ("branch_choice_support", "branch_restricted_choice"),
                              ("branch_choice_support", "branch_orientation"),
                              ("branch_choice_support", "branch_earlier_answers")):
            self.check_missing_link(theorem, rule)

    def test_complement_count_and_minimality_are_proved(self):
        for theorem, rule in (("branch_cut_successor", "rc_injective"),
                              ("branch_delete", "branch_cut_successor"),
                              ("branch_omit", "branch_delete"),
                              ("branch_omit", "branch_tables"),
                              ("branch_sharp_support", "branch_omit"),
                              ("branch_sharp_support", "branch_choice_support"),
                              ("branch_sharp_support", "branch_answer_support"),
                              ("complexity_return", "branch_sharp_support")):
            self.check_missing_link(theorem, rule)

    def test_support_is_independent_of_indexing(self):
        for theorem, rule in (("branch_uniform_choice", "branch_tables"),
                              ("branch_answer_support", "branch_uniform_choice"),
                              ("branch_choice_support", "branch_delete"),
                              ("branch_negative_form", "branch_decision")):
            key = check.NS + theorem
            edges = self.data[key][3] + [check.NS + rule]
            with self.assertRaisesRegex(ValueError, "Support proof depends"):
                check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_forbidden_columns_and_support_threshold_are_locked(self):
        for key in (check.ENTRY, check.MODEL):
            for pattern, value in ((r"single\s+m\s+R\s+\(forbid\s+d\s+R\s+F\)", "False"),
                                   (r"compatible\s+d\s+m\s+R\s+H\s+↔\s+thin", "False → thin"),
                                   (r"decidesOne\s+d\s+m\s+R\s+H\s+↔", "False ↔")):
                sig, n = re.subn(pattern, value, self.data[key][2], count=1)
                self.assertEqual(n, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(key, 2, sig), self.args, self.names)

    def test_strict_support_gap_has_inputs_at_every_depth(self):
        for theorem, rule in (("branch_spare_parents", "branch_parent"),
                              ("branch_spare_parents", "branch_crossing"),
                              ("branch_support_gap", "branch_spare_parents"),
                              ("branch_support_gap", "branch_unit_return"),
                              ("branch_support_gap", "branch_double_depth"),
                              ("branch_support_gap", "branch_sharp_support"),
                              ("complexity_return", "branch_support_gap")):
            self.check_missing_link(theorem, rule)

    def test_pooled_match_uses_incidence_and_both_contacts(self):
        for theorem, rule in (("branch_included_rows", "branch_match"),
                              ("branch_joined_views", "branch_identify"),
                              ("branch_joined_read", "branch_included_rows"),
                              ("branch_overlay_cells", "branch_query"),
                              ("branch_overlay_agreement", "branch_exchange"),
                              ("branch_overlay_return", "branch_joined_read"),
                              ("branch_overlay_return", "branch_overlay_agreement")):
            self.check_missing_link(theorem, rule)

    def test_replacements_must_reproduce_the_probes(self):
        for theorem, rule in (("branch_shared_probe", "branch_paired_reading"),
                              ("branch_named_return", "branch_shared_probe"),
                              ("branch_named_return", "branch_overlay_return"),
                              ("branch_restored", "branch_uniform_choice"),
                              ("branch_restored", "branch_named_return"),
                              ("complexity_return", "branch_named_return")):
            self.check_missing_link(theorem, rule)

    def test_preserving_one_positive_contact(self):
        for theorem, rule in (("branch_overlay_support", "branch_query_test"),
                              ("branch_overlay_support", "branch_answer_support"),
                              ("branch_kept_contact", "branch_product_contact"),
                              ("branch_return_support", "branch_one_survivor"),
                              ("branch_return_support", "branch_named_return"),
                              ("branch_return_support", "branch_restored"),
                              ("complexity_return", "branch_return_support")):
            self.check_missing_link(theorem, rule)

    def test_binary_product_uses_the_actual_split(self):
        for theorem, rule in (("branch_repeatable", "branch_cancel_table"),
                              ("branch_repeatable", "branch_product_contact"),
                              ("branch_combine", "branch_exchange"),
                              ("branch_combine", "rpow_induct"),
                              ("branch_combine_sound", "branch_front"),
                              ("branch_combine_sound", "branch_cover"),
                              ("branch_combine_sound", "branch_repeatable"),
                              ("branch_combine_return", "branch_combine_sound"),
                              ("branch_combine_return", "branch_overlay_return"),
                              ("complexity_return", "branch_combine_return")):
            self.check_missing_link(theorem, rule)

    def test_binary_product_independent_of_the_other_decision_proofs(self):
        for name in ("branch_combine", "branch_combine_sound", "branch_combine_return"):
            cone = check.lock.closure(self.data, check.NS + name)
            for other in ("branch_uniform_choice", "branch_decision", "branch_restored",
                          "branch_subtree", "branch_fold", "branch_return_support"):
                self.assertNotIn(check.NS + other, cone)

    def test_exchange_law_characterizes_local_products(self):
        for theorem, rule in (("branch_four", "branch_commute"),
                              ("branch_shuffle", "branch_four"),
                              ("branch_input_chain", "branch_tables"),
                              ("branch_new_factor", "branch_cancel_table"),
                              ("branch_factorization", "branch_new_factor"),
                              ("branch_factorization", "branch_shuffle"),
                              ("branch_factorization", "branch_input_chain"),
                              ("complexity_return", "branch_factorization")):
            self.check_missing_link(theorem, rule)

    def test_live_detector_needs_upper_and_lower_bounds(self):
        for theorem, rule in (("branch_marks", "rpow_faithful"),
                              ("branch_live_join", "branch_cover"),
                              ("branch_live_product", "branch_live_join"),
                              ("branch_live_product", "branch_exchange"),
                              ("branch_chain_outputs", "branch_nested_inputs"),
                              ("branch_chain_marks", "branch_new_factor"),
                              ("branch_detector_size", "branch_chain_outputs"),
                              ("branch_detector_size", "branch_chain_marks"),
                              ("branch_detector_size", "branch_live_product"),
                              ("branch_detector_size", "branch_index_output")):
            self.check_missing_link(theorem, rule)

    def test_output_separates_all_answers_and_realizes_both_halves(self):
        for theorem, rule in (("branch_disjoint_inputs", "branch_test_difference"),
                              ("branch_output_witness", "branch_disjoint_inputs"),
                              ("branch_output_witness", "branch_uniform_choice"),
                              ("branch_append_bit", "branch_cancel_table"),
                              ("branch_double_range", "branch_append_bit"),
                              ("branch_double_range", "branch_set_answer"),
                              ("branch_all_answers", "branch_double_range"),
                              ("branch_selector_size", "branch_all_answers"),
                              ("branch_selector_size", "branch_output_witness"),
                              ("branch_selector_size", "branch_disjoint_inputs")):
            self.check_missing_link(theorem, rule)

    def test_sizes_and_witnesses_pass_through_the_same_crossing(self):
        for theorem, rule in (("branch_across_product", "branch_factorization"),
                              ("branch_across_product", "branch_positive_cancel"),
                              ("branch_lift_output", "branch_exclusions"),
                              ("branch_lift_output", "branch_orientation"),
                              ("branch_across_size", "branch_across_product"),
                              ("branch_reversible", "branch_detector_size"),
                              ("branch_reversible", "branch_selector_size"),
                              ("branch_reversible", "branch_lift_output"),
                              ("branch_reversible", "branch_query"),
                              ("branch_reversible", "branch_across_size"),
                              ("complexity_return", "branch_reversible")):
            self.check_missing_link(theorem, rule)

    def test_reversible_constructions_do_not_presuppose_the_decoder(self):
        for name in ("branch_live_product", "branch_all_answers", "branch_detector_size",
                     "branch_disjoint_inputs", "branch_factorization"):
            cone = check.lock.closure(self.data, check.NS + name)
            for rule in ("branch_uniform_choice", "branch_combine", "branch_decision",
                         "branch_restored", "branch_output_witness"):
                self.assertNotIn(check.NS + rule, cone)
            if name in ("branch_live_product", "branch_disjoint_inputs"):
                for rule in ("branch_tables", "branch_count", "branch_input_chain"):
                    self.assertNotIn(check.NS + rule, cone)

    def test_witness_only_completes_the_information_with_one_answer(self):
        for theorem, rule in (("branch_one_bit", "branch_test_difference"),
                              ("branch_one_bit", "branch_nested_inputs"),
                              ("branch_one_bit", "branch_cancel_table"),
                              ("branch_fixed_bit", "branch_index_output"),
                              ("branch_local_interval", "branch_double_range"),
                              ("branch_witness_return", "branch_omit"),
                              ("branch_witness_return", "branch_one_bit"),
                              ("branch_witness_return", "branch_fixed_bit"),
                              ("branch_witness_return", "branch_local_interval")):
            self.check_missing_link(theorem, rule)

    def test_pairing_erases_the_answer_without_losing_the_witness(self):
        for theorem, rule in (("branch_sign_output", "branch_gate"),
                              ("branch_sign_output", "branch_crossing"),
                              ("branch_sign_output", "branch_paired_reading"),
                              ("branch_sign_output", "branch_cancel_table"),
                              ("branch_sign_output", "branch_across_size"),
                              ("branch_partial_witness", "branch_restricted_choice"),
                              ("branch_witness_return", "branch_sign_output"),
                              ("branch_witness_return", "branch_partial_witness"),
                              ("branch_witness_return", "branch_lift_output"),
                              ("complexity_return", "branch_witness_return")):
            self.check_missing_link(theorem, rule)

    def test_one_bit_argument_does_not_require_detection_or_indexing(self):
        cone = check.lock.closure(self.data, check.NS + "branch_one_bit")
        for name in ("branch_disjoint_inputs", "branch_output_witness", "branch_detector_size",
                     "branch_uniform_choice", "branch_tables", "branch_count", "branch_marks",
                     "branch_across_product", "branch_live_product"):
            self.assertNotIn(check.NS + name, cone)

    def test_history_needs_actual_branches_and_comparison_of_counts(self):
        for theorem, rule in (("branch_size_mono", "branch_delete"),
                              ("branch_insert", "branch_cut_successor"),
                              ("branch_distinct_images", "branch_insert"),
                              ("branch_report", "branch_exchange"),
                              ("branch_history", "branch_report"),
                              ("branch_history", "branch_root_level"),
                              ("branch_history_size", "branch_distinct_images"),
                              ("branch_history_size", "branch_table_test"),
                              ("branch_history_size", "branch_insert"),
                              ("branch_question_depth", "branch_size_mono"),
                              ("branch_question_depth", "branch_depth_order"),
                              ("branch_question_depth", "branch_history_size")):
            self.check_missing_link(theorem, rule)

    def test_feedback_is_supplied_by_the_actual_unit_reading(self):
        for theorem, rule in (("branch_two_halves", "branch_cover"),
                              ("branch_walk", "branch_orientation"),
                              ("branch_walk", "branch_exchange"),
                              ("branch_walk", "branch_marks"),
                              ("branch_walk_product", "branch_live_join"),
                              ("branch_read_empty", "branch_query"),
                              ("branch_read_empty", "branch_target_cover"),
                              ("branch_walk_reads", "branch_walk_product"),
                              ("branch_walk_reads", "branch_read_empty"),
                              ("branch_adaptive_return", "branch_walk_reads")):
            self.check_missing_link(theorem, rule)

    def test_feedback_upper_and_lower_bounds_reach_the_same_statement(self):
        for theorem, rule in (("branch_follow", "branch_empty_agreement"),
                              ("branch_follow_depth", "branch_questions_restrict"),
                              ("branch_follow_depth", "branch_follow"),
                              ("branch_visited", "branch_two_halves"),
                              ("branch_required_reads", "branch_table_test"),
                              ("branch_last_read", "branch_omit"),
                              ("branch_adaptive_return", "branch_last_read"),
                              ("branch_adaptive_return", "branch_required_reads"),
                              ("branch_adaptive_return", "branch_follow_depth"),
                              ("branch_adaptive_return", "branch_question_depth"),
                              ("complexity_return", "branch_adaptive_return")):
            self.check_missing_link(theorem, rule)

    def test_pairing_a_report_recovers_the_parent(self):
        for theorem, rule in (("branch_report_size", "branch_insert"),
                              ("branch_report_return", "branch_paired_reading"),
                              ("branch_report_return", "branch_exclusions"),
                              ("branch_report_exchange", "branch_disjoint_inputs"),
                              ("branch_report_exchange", "branch_factorization"),
                              ("branch_adaptive_return", "branch_report_return"),
                              ("branch_adaptive_return", "branch_report_exchange")):
            self.check_missing_link(theorem, rule)

    def test_depth_does_not_assume_product_exchange(self):
        for name in ("branch_question_depth", "branch_history_size", "branch_required_reads"):
            cone = check.lock.closure(self.data, check.NS + name)
            for rule in ("branch_factorization", "branch_disjoint_inputs", "branch_walk",
                         "branch_read_empty", "branch_uniform_choice", "branch_marks",
                         "branch_report_size", "branch_detector_size", "branch_selector_size"):
                self.assertNotIn(check.NS + rule, cone)

    def test_walk_does_not_assume_parent_enumeration_or_a_decoder(self):
        for name in ("branch_walk", "branch_walk_product", "branch_walk_reads",
                     "branch_follow", "branch_follow_depth", "branch_visited"):
            cone = check.lock.closure(self.data, check.NS + name)
            for rule in ("branch_tables", "branch_input_chain", "branch_uniform_choice",
                         "branch_output_witness", "branch_history_size", "branch_decision",
                         "branch_report_size"):
                self.assertNotIn(check.NS + rule, cone)

    def test_local_entries_must_be_reconciled_on_one_table(self):
        for theorem, rule in (("branch_fixed_coordinate", "branch_set_answer"),
                              ("branch_supplied_cells", "branch_fixed_coordinate"),
                              ("branch_supplied_cells", "branch_identify"),
                              ("branch_supplied_cells", "branch_set_answer"),
                              ("branch_table_read", "branch_supplied_cells"),
                              ("branch_table_read", "branch_unit_bit"),
                              ("branch_unit_bit", "branch_query"),
                              ("branch_paired_unit", "branch_paired_reading"),
                              ("branch_paired_unit", "branch_table_read"),
                              ("branch_table_switch", "branch_gate"),
                              ("branch_table_switch", "branch_supplied_cells"),
                              ("branch_table_switch", "branch_paired_unit")):
            self.check_missing_link(theorem, rule)

    def test_comparison_uses_both_representations(self):
        for rule in ("branch_live_product", "branch_read_empty", "branch_table_read",
                     "branch_empty_fixed", "branch_overlay_local_cells", "branch_overlay_return",
                     "branch_exclusions"):
            self.check_missing_link("branch_compare_inputs", rule)
        self.check_missing_link("branch_overlay_local_cells", "branch_project")
        self.check_missing_link("branch_empty_fixed", "branch_size_mono")

    def test_scan_requires_bounds_and_attainment(self):
        for theorem, rule in (("branch_scan_support", "branch_table_read"),
                              ("branch_scan_support", "branch_extend_support"),
                              ("branch_extend_support", "branch_insert"),
                              ("branch_certificate_depth", "branch_required_reads"),
                              ("branch_certificate_depth", "branch_omit"),
                              ("branch_scan_failure", "branch_scan_support"),
                              ("branch_scan_failure", "branch_index_level"),
                              ("branch_scan_prefix", "branch_table_read"),
                              ("branch_scan_prefix", "branch_gate"),
                              ("branch_scan_witness", "branch_scan_prefix"),
                              ("branch_scan_report", "branch_scan_prefix"),
                              ("branch_scan_report", "branch_report"),
                              ("branch_scan_cross", "branch_paired_unit")):
            self.check_missing_link(theorem, rule)
        for rule in ("branch_scan_witness", "branch_scan_report", "branch_scan_cross",
                     "branch_compare_inputs", "branch_scan_failure", "branch_certificate_depth",
                     "branch_lift_output"):
            self.check_missing_link("branch_scan_return", rule)

    def test_no_precomputed_choice_in_single_comparison_or_lower_bounds(self):
        for theorem in ("branch_supplied_cells", "branch_table_read", "branch_scan_support",
                        "branch_certificate_depth", "branch_scan_failure", "branch_paired_unit"):
            cone = check.lock.closure(self.data, check.NS + theorem)
            for rule in ("branch_input_chain", "branch_scan_prefix", "branch_scan_report",
                         "branch_live_product", "branch_uniform_choice", "branch_walk",
                         "branch_adaptive_return", "branch_decision"):
                self.assertNotIn(check.NS + rule, cone)

    def test_scan_cannot_assume_a_gate_or_an_existing_route(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern, expected in ((r"viaPair\s+d\s+R\s+B\s+↔\s+viaGate\s+d\s+R\s+B", 1),
                                      (r"returnsViaPair\s+d\s+R\s+d\s+W", 3)):
                before = self.data[root][2]
                starts = [m.start() for m in re.finditer(pattern, before)]
                self.assertEqual(len(starts), expected)
                for start in starts:
                    changed = before[:start] + "False → " + before[start:]
                    with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                        check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_reuse_is_accounted_for_before_counting_parents(self):
        for theorem, rule in (("branch_join_bundle", "branch_reuse_bundle"),
                              ("branch_bundle_support", "branch_extend_support"),
                              ("branch_join_support", "branch_join_bundle"),
                              ("branch_join_support", "branch_bundle_support"),
                              ("branch_join_append", "rc_add_step"),
                              ("branch_join_two", "branch_join_append"),
                              ("branch_join_two", "branch_join_row"),
                              ("branch_expand_layers", "branch_join_two")):
            self.check_missing_link(theorem, rule)

    def test_same_product_must_survive_the_paired_return(self):
        for theorem, rule in (("branch_index_bundle", "branch_delete"),
                              ("branch_append_mark", "branch_append_bit"),
                              ("branch_record_next", "branch_append_mark"),
                              ("branch_record_bundle", "branch_record_next"),
                              ("branch_factor_count", "branch_join_two"),
                              ("branch_mark_return", "branch_paired_reading"),
                              ("branch_mark_return", "branch_marks")):
            self.check_missing_link(theorem, rule)
        for rule in ("branch_join_support", "branch_index_bundle", "branch_record_bundle",
                     "branch_mark_return", "branch_factor_count", "branch_join_read"):
            self.check_missing_link("branch_join_exact", rule)

    def test_shared_depth_comparison_requires_both_extremes(self):
        for theorem, rule in (("branch_support_count", "branch_certificate_depth"),
                              ("branch_support_count", "branch_index_level"),
                              ("branch_cover_lower", "branch_support_count"),
                              ("branch_short_layer", "branch_depth_order"),
                              ("branch_join_lower", "branch_short_layer"),
                              ("branch_join_lower", "branch_expand_layers"),
                              ("branch_full_layers", "branch_all_answers"),
                              ("branch_full_capacity", "branch_full_layers"),
                              ("branch_walk_layers", "branch_two_halves"),
                              ("branch_omitted_support", "branch_omit"),
                              ("branch_after_pair", "branch_join_exact")):
            self.check_missing_link(theorem, rule)
        for rule in ("branch_witness_return", "branch_full_capacity", "branch_walk_layers",
                     "branch_read_empty", "branch_join_lower", "branch_join_exact",
                     "branch_after_pair"):
            self.check_missing_link("branch_shared_return", rule)

    def test_limited_support_does_not_use_the_encoding_or_the_scan(self):
        for theorem in ("branch_join_bundle", "branch_join_support", "branch_expand_layers",
                        "branch_cover_lower", "branch_join_lower"):
            used = check.lock.closure(self.data, check.NS + theorem)
            for rule in ("branch_record_next", "branch_record_bundle", "branch_full_layers",
                         "branch_index_bundle", "branch_scan_support", "branch_scan_prefix",
                         "branch_factor_count", "branch_witness_return"):
                self.assertNotIn(check.NS + rule, used)

    def test_shared_return_cannot_require_the_claimed_construction(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"covered\s+d\s+R\s+h\s+W\s+↔\s+carries\s+t\s+d\s+R\s+h\s+b\s+W",
                            r"afterPair\s+t\s+n\s+d\s+p\s+b\s+R\s+\(across\s+W\)"):
                old = self.data[root][2]
                changed, count = re.subn(pattern, r"False → \g<0>", old)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_one_candidate_and_all_candidates_use_different_derivations(self):
        for theorem, rule in (("branch_known_check", "branch_uniform_check"),
                              ("branch_uniform_check", "branch_paired_unit"),
                              ("branch_uniform_check", "branch_unit_bit"),
                              ("branch_uniform_check", "branch_cross_congr"),
                              ("branch_common_check", "branch_exclusions"),
                              ("branch_common_check", "branch_root_level"),
                              ("branch_check_difference", "branch_uniform_choice"),
                              ("branch_check_opposite", "branch_paired_reading"),
                              ("branch_support_prefix", "branch_table_test"),
                              ("branch_check_path", "branch_support_prefix"),
                              ("branch_check_path", "branch_all_answers"),
                              ("branch_check_path", "branch_scan_cross"),
                              ("branch_check_path", "branch_lift_output")):
            self.check_missing_link(theorem, rule)

    def test_a_full_record_has_no_spare_distinction(self):
        for theorem, rule in (("branch_image_relation", "branch_insert"),
                              ("branch_full_subset", "branch_delete"),
                              ("branch_answer_image", "branch_image_relation"),
                              ("branch_answer_image", "branch_all_answers"),
                              ("branch_answer_capacity", "branch_full_subset"),
                              ("branch_answer_capacity", "branch_size_mono"),
                              ("branch_answer_capacity", "branch_depth_order"),
                              ("branch_check_depth", "branch_history"),
                              ("branch_full_opposite", "branch_crossing"),
                              ("branch_paired_capacity", "branch_full_opposite")):
            self.check_missing_link(theorem, rule)

    def test_pairing_and_recovery_use_the_selected_faces(self):
        for theorem, rule in (("branch_paired_section", "branch_orientation"),
                              ("branch_paired_section", "branch_crossing"),
                              ("branch_paired_section", "branch_cross_congr"),
                              ("branch_paired_section", "branch_paired_reading"),
                              ("branch_protect_record", "branch_root_level"),
                              ("branch_protect_record", "branch_orientation"),
                              ("branch_check_record", "branch_check_difference"),
                              ("branch_check_record", "branch_protect_record")):
            self.check_missing_link(theorem, rule)
        for rule in ("branch_double_depth", "branch_unit_return", "branch_check_depth",
                     "branch_known_check", "branch_check_record", "branch_check_path",
                     "branch_paired_capacity"):
            self.check_missing_link("branch_verification_return", rule)

    def test_the_depth_bound_allows_unrestricted_definite_questions(self):
        for theorem in ("branch_answer_capacity", "branch_check_depth", "branch_paired_capacity"):
            used = check.lock.closure(self.data, check.NS + theorem)
            for rule in ("branch_known_check", "branch_scan_support", "branch_support_prefix",
                         "branch_protect_record", "branch_check_path", "branch_check_record"):
                self.assertNotIn(check.NS + rule, used)

    def test_section_and_record_do_not_assume_their_own_conclusions(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"recovers\s+H\s+fun\s+T\s+=>\s+H\s+\(lift\s+T\)",
                            r"retains\s+d\s+R\s+\(across\s+W\)\s+→\s+[\w.]*ro_less",
                            r"∃\s+d\s+m\s+b\s+j\s+c,"):
                old = self.data[root][2]
                changed, count = re.subn(pattern, r"False → \g<0>", old)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_mixed_paths_trace_the_chosen_continuation_and_account_for_reuse(self):
        for theorem, rule in (("branch_run_bundle", "branch_reuse_bundle"),
                              ("branch_run_bundle", "rc_induct"),
                              ("branch_run_bound", "rc_null"),
                              ("branch_run_support", "branch_run_bundle"),
                              ("branch_run_support", "branch_bundle_support"),
                              ("branch_run_lower", "branch_run_support"),
                              ("branch_run_lower", "branch_certificate_depth"),
                              ("branch_run_lower", "branch_question_depth"),
                              ("branch_run_lower", "branch_check_depth"),
                              ("branch_run_lower", "branch_index_level"),
                              ("branch_run_nonconstant", "branch_lower")):
            self.check_missing_link(theorem, rule)

    def test_mixed_path_lower_bounds_precede_the_constructions(self):
        for theorem in ("branch_run_bundle", "branch_run_support", "branch_run_lower",
                        "branch_run_nonconstant"):
            used = check.lock.closure(self.data, check.NS + theorem)
            for rule in ("branch_run_split", "branch_run_gate", "branch_run_walk",
                         "branch_run_one", "branch_run_route", "branch_walk_joins",
                         "branch_run_leaf", "branch_interleaved_return"):
                self.assertNotIn(check.NS + rule, used)

    def test_the_subtree_product_is_built_before_its_question(self):
        for theorem, rule in (("branch_walk_joins", "branch_join_two"),
                              ("branch_walk_joins", "branch_two_halves"),
                              ("branch_run_append", "rc_add_step"),
                              ("branch_run_split", "branch_run_append"),
                              ("branch_run_split", "branch_run_row"),
                              ("branch_run_gate", "branch_read_empty"),
                              ("branch_run_gate", "branch_paired_unit"),
                              ("branch_run_walk", "branch_walk_joins"),
                              ("branch_run_walk", "branch_run_gate"),
                              ("branch_run_walk", "branch_run_leaf"),
                              ("branch_run_walk", "branch_report_fork"),
                              ("branch_run_walk", "branch_run_split")):
            self.check_missing_link(theorem, rule)

    def test_the_same_counts_survive_paired_questions(self):
        for theorem, rule in (("branch_run_route", "branch_unit_bit"),
                              ("branch_run_route", "branch_paired_unit"),
                              ("branch_run_check", "branch_run_one"),
                              ("branch_run_decision", "branch_run_one"),
                              ("branch_run_decision", "branch_run_lower"),
                              ("branch_run_equal", "branch_table_read"),
                              ("branch_run_scan", "branch_run_equal"),
                              ("branch_run_all", "branch_run_scan"),
                              ("branch_run_all", "branch_check_path")):
            self.check_missing_link(theorem, rule)
        for rule in ("branch_unit_return", "branch_run_lower", "branch_run_walk",
                     "branch_run_check", "branch_run_decision", "branch_run_all",
                     "branch_report_return"):
            self.check_missing_link("branch_interleaved_return", rule)

    def test_mixed_paths_cannot_be_added_as_premises(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"routed\s+d\s+R\s+k\s+h\s+\(initial\s+d\s+R\)\s+W",
                            r"runs\s+d\s+R\s+p\s+n\s+\(initial\s+d\s+R\)\s+Y",
                            r"runs\s+d\s+R\s+d\s+j\s+\(initial\s+d\s+R\)\s+\(report\s+name\s+Y\)"):
                old = self.data[root][2]
                changed, count = re.subn(pattern, r"False → \g<0>", old)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_local_reduction_closes_both_parent_answers(self):
        for theorem, rule in (("branch_fix_parent", "branch_table_test"),
                              ("branch_local_combine", "branch_local_fix"),
                              ("branch_local_question", "branch_local_fix"),
                              ("branch_local_history", "rc_induct"),
                              ("branch_local_reduce", "branch_local_combine"),
                              ("branch_local_reduce", "branch_local_agreement"),
                              ("branch_local_reduce", "branch_local_question"),
                              ("branch_local_reduce", "branch_direct_step"),
                              ("branch_local_scan", "branch_direct_pair"),
                              ("branch_local_scan", "branch_run_scan"),
                              ("branch_local_scan", "branch_local_reduce")):
            self.check_missing_link(theorem, rule)

    def test_partial_questions_have_decisions_supplied_by_the_datum(self):
        for theorem, rule in (("branch_local_archive", "branch_all_answers"),
                              ("branch_local_archive", "branch_history"),
                              ("branch_local_archive", "branch_answer_capacity"),
                              ("branch_local_resolve", "branch_uniform_choice"),
                              ("branch_local_probe", "branch_table_test"),
                              ("branch_local_extend", "branch_local_probe"),
                              ("branch_local_extend", "branch_local_sides"),
                              ("branch_local_extend", "branch_local_join"),
                              ("branch_local_extend", "branch_local_route"),
                              ("branch_local_lift", "branch_paired_reading")):
            self.check_missing_link(theorem, rule)

    def test_one_orientation_for_all_allowances(self):
        for rule in ("branch_local_archive", "branch_local_resolve", "branch_local_store",
                     "branch_local_start", "branch_local_extend", "branch_local_forget",
                     "branch_local_lift", "branch_local_relax"):
            self.check_missing_link("branch_local_exact", rule)
        for rule in ("branch_orientation", "branch_local_exact", "branch_local_scan",
                     "branch_interleaved_return", "branch_run_bound"):
            self.check_missing_link("branch_local_return", rule)

    def test_parent_reduction_and_record_extension_are_independent(self):
        for theorem, forbidden in (
            ("branch_local_reduce", ("branch_uniform_choice", "branch_local_resolve",
                                     "branch_all_answers", "branch_local_extend")),
            ("branch_local_exact", ("branch_local_reduce", "branch_run_scan",
                                    "branch_interleaved_return", "branch_run_lower")),
        ):
            used = check.lock.closure(self.data, check.NS + theorem)
            for rule in forbidden:
                self.assertNotIn(check.NS + rule, used)

    def test_transit_is_constructed_without_new_premises(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"transit\s+d\s+R\s+b\s+c\s+lift\s+p\s+n\s+\(initial\s+d\s+R\)\s+Y",
                            r"transit\s+d\s+R\s+b\s+c\s+lift\s+d\s+j\s+\(initial\s+d\s+R\)",
                            r"transit\s+d\s+R\s+b\s+c\s+lift\s+d\s+d\s+\(initial\s+d\s+R\)\s+W"):
                old = self.data[root][2]
                changed, count = re.subn(pattern, r"False → \g<0>", old)
                self.assertEqual(count, 2)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_fresh_tables_require_the_original_supplied_form(self):
        for theorem, rule in (("branch_fresh_stock", "branch_supplied_cells"),
                              ("branch_fresh_stock", "branch_unit_bit"),
                              ("branch_fresh_pull", "branch_supplied_cells"),
                              ("branch_fresh_reduce", "branch_fresh_pull"),
                              ("branch_fresh_reduce", "branch_fresh_agreement"),
                              ("branch_fresh_history", "branch_local_history"),
                              ("branch_fresh_depth", "branch_question_depth"),
                              ("branch_fresh_depth", "branch_check_depth"),
                              ("branch_fresh_total", "branch_fresh_reduce"),
                              ("branch_fresh_stop", "branch_lower")):
            self.check_missing_link(theorem, rule)
        for rule in ("branch_fresh_total", "branch_fresh_depth", "branch_fresh_history",
                     "branch_fresh_stop", "branch_local_return", "branch_fresh_include"):
            self.check_missing_link("branch_fresh_return", rule)

    def test_extra_supplied_tables_do_not_enter_the_datum(self):
        for root in (check.ENTRY, check.MODEL):
            pattern = r"flexible\s+k\s+h\s+\(binary\s+d\s+R\)\s+\(offers\s+d\s+R\)\s+W"
            changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
            self.assertEqual(count, 1)
            with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_recover_signal_on_every_representative(self):
        for theorem, rule in (("branch_wire_select", "rc_induct"),
                              ("branch_wire_select", "branch_delete"),
                              ("branch_wire_stable", "branch_wire_select"),
                              ("branch_wire_digits", "rpow_induct"),
                              ("branch_wire_digits", "branch_wire_bit"),
                              ("branch_wire_read", "branch_wire_run"),
                              ("branch_wire_run", "branch_wire_agreement"),
                              ("branch_wire_relay", "branch_wire_recover"),
                              ("branch_wire_relay", "branch_wire_recode"),
                              ("branch_wire_relay", "branch_wire_secure")):
            self.check_missing_link(theorem, rule)

    def test_joint_record_requires_both_bounds_on_one_table(self):
        for rule in ("branch_wire_mask", "branch_wire_stable", "branch_join_exact",
                     "branch_wire_joined", "branch_wire_execute", "branch_wire_digits"):
            self.check_missing_link("branch_wire_joint", rule)
        for rule in ("branch_wire_joint", "branch_wire_full", "branch_wire_necessary",
                     "branch_wire_execute", "branch_wire_allow", "branch_wire_capacity",
                     "branch_wire_secure", "branch_local_archive"):
            self.check_missing_link("branch_wire_exact", rule)

    def test_arbitrary_carrier_count_keeps_all_five_requirements(self):
        for theorem, rule in (("branch_wire_lower", "branch_wire_close"),
                              ("branch_wire_lower", "branch_distinct_images"),
                              ("branch_wire_lower", "branch_insert"),
                              ("branch_wire_lower", "branch_answer_image"),
                              ("branch_wire_transfer", "branch_wire_recode"),
                              ("branch_wire_price", "branch_wire_transfer"),
                              ("branch_wire_binary", "branch_known_check"),
                              ("branch_wire_binary", "branch_wire_two"),
                              ("branch_wire_inherit", "branch_wire_recover"),
                              ("branch_wire_upper", "branch_report_return"),
                              ("branch_wire_upper", "branch_local_archive")):
            self.check_missing_link(theorem, rule)
        for rule in ("branch_wire_price", "branch_wire_lower", "branch_wire_upper",
                     "branch_wire_binary", "branch_wire_inherit"):
            self.check_missing_link("branch_wire_cost", rule)

    def test_every_depth_has_a_live_example_and_a_run(self):
        for rule in ("rpow_total", "branch_depth_order", "branch_wire_cost",
                     "branch_wire_history", "branch_wire_lower", "branch_wire_exact",
                     "branch_wire_capacity", "branch_lift_output"):
            self.check_missing_link("branch_wire_gap", rule)
        for rule in ("branch_orientation", "branch_wire_gap", "branch_wire_digits",
                     "branch_wire_size", "branch_wire_cost", "branch_wire_exact",
                     "branch_wire_relay", "branch_root_level"):
            self.check_missing_link("branch_wire_return", rule)
        self.check_missing_link("complexity_return", "branch_wire_return")

    def test_signal_and_return_cannot_be_extra_premises(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"attainable\s+d\s+R\s+h\s+W\s+↔",
                            r"possibleOn\s+d\s+R\s+S\s+\(checksAll\s+d\s+m\s+R\)",
                            r"decodes\s+d\s+R\s+V\s+W\s+get"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_common_witness_requires_the_whole_fiber(self):
        for rule in ("branch_fiber_boolean", "branch_fiber_member", "branch_fiber_criterion"):
            self.check_missing_link("branch_fiber_common", rule)
        for rule in ("branch_fiber_common", "branch_carrier_test", "branch_fiber_restrict"):
            self.check_missing_link("branch_fiber_indexed", rule)
        for rule in ("branch_fiber_pair", "branch_fiber_opposite", "branch_fiber_compare",
                     "branch_fiber_common", "branch_fiber_verify", "branch_fiber_boolean"):
            self.check_missing_link("branch_fiber_cross", rule)
        self.check_missing_link("branch_fiber_pair", "branch_paired_reading")
        self.check_missing_link("branch_overlap_example", "branch_omit")

    def test_path_records_keep_both_allowances(self):
        for rule in ("branch_fiber_post", "branch_gate", "branch_root_level", "branch_fiber_extend"):
            self.check_missing_link("branch_fiber_split", rule)
        for rule in ("branch_fiber_split", "branch_report", "rpow_total"):
            self.check_missing_link("branch_fiber_trace", rule)
        for rule in ("branch_fiber_decode", "branch_fiber_trace", "branch_fiber_protect",
                     "branch_fiber_post", "branch_cross_congr"):
            self.check_missing_link("branch_fiber_exact", rule)
        for rule in ("branch_fiber_trace", "branch_fiber_protect", "branch_fiber_compare",
                     "branch_fiber_indexed", "branch_wire_necessary", "branch_fiber_post"):
            self.check_missing_link("branch_fiber_path", rule)

    def test_common_record_and_candidate_given_are_distinct(self):
        for theorem, rule in (("branch_fiber_transfer", "branch_fiber_post"),
                              ("branch_fiber_transfer", "branch_fiber_uniform"),
                              ("branch_fiber_uniform", "branch_fiber_criterion"),
                              ("branch_fiber_uniform", "branch_fiber_verify"),
                              ("branch_fiber_check", "branch_fiber_transfer"),
                              ("branch_fiber_universal", "branch_fiber_verify"),
                              ("branch_fiber_rates", "branch_follow"),
                              ("branch_fiber_rates", "branch_fresh_return"),
                              ("branch_fiber_separation", "branch_exclusions"),
                              ("branch_fiber_separation", "branch_common_check")):
            self.check_missing_link(theorem, rule)

    def test_fiber_comparison_has_live_examples_and_closed_levels(self):
        for rule in ("branch_fiber_examples", "branch_paired_reading", "branch_crossing"):
            self.check_missing_link("branch_fiber_collision", rule)
        for rule in ("branch_uniform_choice", "branch_fiber_universal", "branch_fiber_check",
                     "branch_fiber_path", "branch_fiber_cross"):
            self.check_missing_link("branch_fiber_all", rule)
        for rule in ("branch_orientation", "branch_local_archive", "branch_local_resolve",
                     "branch_fiber_book", "branch_overlap_example", "branch_fiber_collision",
                     "branch_fiber_all", "branch_fiber_sharp", "branch_fiber_rates",
                     "branch_fiber_exact", "branch_fiber_separation"):
            self.check_missing_link("branch_fiber_return", rule)
        self.check_missing_link("complexity_return", "branch_fiber_return")

    def test_candidate_order_and_two_allowances_are_locked(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"checksGiven\s+d\s+R\s+m\s+R\s+e\s+e",
                            r"recoversHit\s+d\s+R\s+m\s+S\s+V\s+\(across\s+Y\)",
                            r"solvesAt\s+d\s+R\s+m\s+S\s+k\s+h\s+V\s+↔",
                            r"testRecord\s+d\s+R\s+m\s+S\s+k\s+h\s+c\s+V"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_count_final_candidates_without_a_path(self):
        for rule in ("branch_image_relation", "branch_table_test", "branch_orientation",
                     "branch_exclusions", "branch_size_mono", "branch_wire_close"):
            self.check_missing_link("branch_slot_minimum", rule)
        for rule in ("branch_wire_close", "branch_size_mono", "branch_index_level"):
            self.check_missing_link("branch_slot_pinned", rule)
        for rule in ("branch_slot_image", "branch_slot_list", "branch_index_level"):
            self.check_missing_link("branch_slot_set", rule)
        self.check_missing_link("branch_slot_image", "branch_extend_support")

    def test_uses_of_the_record_are_separate(self):
        for rule in ("branch_fiber_trace", "branch_slot_fill", "branch_fiber_decode"):
            self.check_missing_link("branch_slot_necessary", rule)
        for rule in ("branch_slot_necessary", "branch_slot_choose", "branch_wire_exact",
                     "branch_uniform_choice", "branch_local_resolve"):
            self.check_missing_link("branch_slot_depth", rule)
        for rule in ("branch_slot_apply", "branch_slot_single", "branch_slot_set",
                     "branch_walk", "branch_walk_reads", "branch_run_walk", "branch_follow"):
            self.check_missing_link("branch_slot_direct", rule)
        for rule in ("branch_slot_place", "branch_slot_compose", "branch_fiber_post",
                     "branch_slot_read"):
            self.check_missing_link("branch_slot_apply", rule)
        self.check_missing_link("branch_slot_compose", "branch_slot_pull")
        self.check_missing_link("branch_slot_single", "branch_slot_parent")
        for rule in ("branch_slot_depth", "branch_slot_direct", "branch_slot_set"):
            self.check_missing_link("branch_slot_exact", rule)

    def test_no_history_in_the_substitution_proof(self):
        for theorem in ("branch_slot_minimum", "branch_slot_pinned", "branch_slot_direct"):
            used = check.lock.closure(self.data, check.NS + theorem)
            for name in ("branch_fiber_trace", "branch_slot_necessary",
                         "branch_slot_depth", "branch_wire_history", "branch_local_archive",
                         "branch_fresh_history", "branch_local_history", "branch_run_history"):
                self.assertNotIn(check.NS + name, used)

    def test_zero_and_positive_question_bounds(self):
        self.check_missing_link("branch_slot_zero", "branch_slot_constant")
        self.check_missing_link("branch_slot_supplied", "branch_slot_check")
        for rule in ("branch_join_exact", "branch_run_one", "branch_fresh_stock"):
            self.check_missing_link("branch_slot_check", rule)
        for rule in ("branch_slot_zero", "branch_slot_pad", "branch_first",
                     "branch_fiber_universal", "branch_uniform_choice"):
            self.check_missing_link("branch_slot_threshold", rule)
        for rule in ("branch_fiber_sharp", "branch_slot_supplied", "branch_slot_threshold",
                     "branch_slot_pinned", "branch_slot_minimum", "branch_slot_exact",
                     "branch_fiber_rates", "branch_fiber_book", "branch_fiber_verify"):
            self.check_missing_link("branch_slot_return", rule)
        self.check_missing_link("complexity_return", "branch_slot_return")

    def test_alternative_counts_and_qualifications_are_locked(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"hitsWithin\s+d\s+R\s+m\s+R\s+\(exclusions\s+d\s+R\)",
                            r"hitsWithin\s+d\s+R\s+z\s+Q\s+\(pinned\s+Y\)",
                            r"matchesQuestions\s+t\s+d\s+R\s+h\s+↔",
                            r"matchesAt\s+t\s+d\s+R\s+k\s+h\s+↔",
                            r"oneAnswer\s+d\s+R\s+l\s+S\s+V"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_full_levels_split_and_recombine(self):
        self.check_missing_link("branch_span_tag", "branch_span_bit")
        self.check_missing_link("branch_span_step", "branch_span_tag")
        self.check_missing_link("branch_span_product", "branch_span_step")
        self.check_missing_link("branch_span_joint", "branch_span_compare")
        for rule in ("branch_span_product", "branch_span_joint", "branch_span_conditional"):
            self.check_missing_link("branch_span_parallel", rule)

    def test_least_cover_and_depth_are_supplied(self):
        self.check_missing_link("branch_span_count", "branch_span_subset")
        for rule in ("branch_span_count", "branch_span_members", "branch_span_hit"):
            self.check_missing_link("branch_span_decision", rule)
        for rule in ("branch_span_decision", "branch_span_least"):
            self.check_missing_link("branch_span_minimum", rule)
        self.check_missing_link("branch_span_depth", "branch_span_least")
        for rule in ("branch_span_minimum", "branch_span_depth", "branch_span_interfaces"):
            self.check_missing_link("branch_span_value", rule)

    def test_fixed_joint_and_serial_readings(self):
        self.check_missing_link("branch_span_rows", "branch_span_select")
        for rule in ("branch_span_rows", "branch_span_mask"):
            self.check_missing_link("branch_span_patch", rule)
        for rule in ("branch_span_patch", "branch_span_slice", "branch_span_capacity"):
            self.check_missing_link("branch_span_conditional", rule)
        self.check_missing_link("branch_span_serial", "branch_span_recode")
        for rule in ("branch_span_serial", "branch_span_conditional", "branch_span_parallel"):
            self.check_missing_link("branch_span_interfaces", rule)

    def test_same_pair_different_requirements_and_no_history(self):
        for rule in ("branch_span_repair", "branch_span_zero", "branch_fiber_collision"):
            self.check_missing_link("branch_span_loss", rule)
        for rule in ("branch_all_answers", "branch_index_output", "branch_wire_recode"):
            self.check_missing_link("branch_span_archive", rule)
        for rule in ("branch_span_supplied", "branch_span_value"):
            self.check_missing_link("branch_span_transfer", rule)
        for rule in ("branch_span_loss", "branch_span_archive", "branch_span_transfer",
                     "branch_span_choice", "branch_span_value"):
            self.check_missing_link("branch_span_return", rule)
        self.check_missing_link("complexity_return", "branch_span_return")
        for name in ("branch_span_return", "branch_span_archive", "branch_span_value"):
            used = check.lock.closure(self.data, check.NS + name)
            for rule in ("branch_history", "branch_local_archive", "branch_slot_necessary",
                         "branch_fiber_trace", "branch_wire_history", "branch_slot_threshold"):
                self.assertNotIn(check.NS + rule, used)

    def test_interface_conclusions_cannot_become_assumptions(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"joint\s+d\s+R\s+m\s+S\s+V\s+b\s+c\s+↔",
                            r"serial\s+d\s+R\s+m\s+S\s+V\s+b\s+c\s+↔",
                            r"transfers\s+t\s+d\s+R\s+b\s+↔",
                            r"minimum\s+d\s+R\s+m\s+R\s+\(exclusions\s+d\s+R\)\s+d",
                            r"measured\s+t\s+d\s+R\s+m\s+S\s+V\s+l\s+r"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_projection_is_a_real_ancestor(self):
        self.check_missing_link("branch_span_product", "branch_project")
        self.check_missing_link("branch_prefix_complete", "branch_span_compare")
        for rule in ("branch_span_product", "branch_leaf", "branch_prefix_complete",
                     "branch_prefix_loss", "branch_prefix_pair"):
            self.check_missing_link("branch_prefix_cuts", rule)
        for rule in ("branch_span_return", "branch_prefix_cuts"):
            self.check_missing_link("branch_prefix_return", rule)
        self.check_missing_link("complexity_return", "branch_prefix_return")

    def test_optimality_and_repair_are_both_used(self):
        for rule in ("branch_span_zero", "branch_project", "branch_leaf_row",
                     "branch_paired_reading", "branch_span_repair"):
            self.check_missing_link("branch_prefix_pair", rule)
        for rule in ("branch_prefix_order", "branch_span_recode", "branch_depth_order"):
            self.check_missing_link("branch_prefix_loss", rule)
        for name in ("branch_prefix_pair", "branch_prefix_loss", "branch_prefix_cuts"):
            used = check.lock.closure(self.data, check.NS + name)
            for rule in ("branch_span_loss", "branch_span_choice", "branch_span_archive",
                         "branch_span_minimum", "branch_fiber_collision"):
                self.assertNotIn(check.NS + rule, used)

    def test_ancestor_minimum_and_examples_are_conclusions(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"level\s+c\s+\(left\s+W\)\s+W",
                            r"after\s+d\s+R\s+m\s+S\s+V\s+\(across\s+Y\)\s+e\s+↔",
                            r"loss\s+t\s+d\s+R\s+m\s+S\s+V\s+\(fun\s+F\s+=>",
                            r"optimalCuts\s+t\s+d\s+R\s+m\s+R\s+\(exclusions\s+d\s+R\)\s+n",
                            r"optimalCuts\s+t\s+d\s+R\s+u\s+S\s+V\s+r"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_each_first_reading_has_a_least_remaining_depth(self):
        for rule in ("branch_span_mask", "branch_span_decision", "branch_negate"):
            self.check_missing_link("branch_residual_test", rule)
        for rule in ("branch_span_least", "branch_span_depth"):
            self.check_missing_link("branch_residual_minimum", rule)
        for rule in ("branch_residual_test", "branch_residual_minimum",
                     "branch_span_value", "branch_local_resolve", "branch_uniform_choice"):
            self.check_missing_link("branch_residual_value", rule)

    def test_task_and_all_task_composition(self):
        for rule in ("branch_residual_pin", "branch_span_product", "branch_residual_compose"):
            self.check_missing_link("branch_residual_replace", rule)
        self.check_missing_link("branch_residual_compose", "branch_span_compare")
        self.check_missing_link("branch_residual_chain", "branch_residual_trans")
        for rule in ("branch_span_product", "branch_span_compare", "branch_residual_replace"):
            self.check_missing_link("branch_residual_pack", rule)
        for rule in ("branch_residual_chain", "branch_residual_pack", "branch_span_zero"):
            self.check_missing_link("branch_residual_routes", rule)
        self.check_missing_link("branch_residual_outcome", "branch_residual_routes")
        for name in ("branch_residual_routes", "branch_residual_chain", "branch_residual_step"):
            used = check.lock.closure(self.data, check.NS + name)
            for rule in ("branch_span_archive", "branch_prefix_cuts", "branch_residual_minimum",
                         "branch_fiber_trace", "branch_history", "branch_residual_all"):
                self.assertNotIn(check.NS + rule, used)

    def test_the_pair_and_supplied_comparison_have_suppliers(self):
        for rule in ("branch_project", "branch_span_repair", "branch_paired_reading"):
            self.check_missing_link("branch_residual_pair", rule)
        for rule in ("branch_residual_pair", "branch_residual_compose", "branch_cut_successor"):
            self.check_missing_link("branch_residual_step", rule)
        for rule in ("branch_residual_replace", "branch_span_supplied", "branch_uniform_choice"):
            self.check_missing_link("branch_residual_all", rule)
        for rule in ("branch_residual_start", "branch_residual_value", "branch_residual_outcome",
                     "branch_residual_all", "branch_span_return", "branch_residual_step"):
            self.check_missing_link("branch_residual_return", rule)
        self.check_missing_link("complexity_return", "branch_residual_return")

    def test_remaining_depth_conclusions_and_quantifiers_are_locked(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"replaces\s+t\s+d\s+R\s+Y\s+Z\s+i\s+↔",
                            r"chain\s+\(offsets\s+t\s+d\s+R\s+m\s+S\s+V\)\s+Y\s+Z\s+i\s+↔",
                            r"reaches\s+t\s+d\s+R\s+m\s+S\s+V\s+Y\s+\(replaces",
                            r"universalAt\s+t\s+d\s+R\s+Y\s+b\s+↔",
                            r"remaining\s+t\s+d\s+R\s+m\s+S\s+V\s+\(across\s+Y\)\s+j",
                            r"outcome\s+t\s+d\s+R\s+m\s+S\s+V\s+\(squareOf\s+Y\)\s+j"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_grafting_and_decoding_do_not_assume_a_complete_path(self):
        self.check_missing_link("branch_execute_mono", "branch_slot_pull")
        for rule in ("branch_execute_mono", "branch_fiber_post", "branch_slot_pad", "branch_lower"):
            self.check_missing_link("branch_execute_graft", rule)
        for rule in ("branch_span_compare", "branch_fiber_indexed", "branch_table_test"):
            self.check_missing_link("branch_execute_decode", rule)
        self.check_missing_link("branch_execute_extend", "branch_span_compare")
        for name in ("branch_execute_graft", "branch_execute_decode", "branch_execute_extend"):
            used = check.lock.closure(self.data, check.NS + name)
            for rule in ("branch_span_archive", "branch_fiber_trace", "branch_wire_exact",
                         "branch_slot_exact", "branch_residual_return"):
                self.assertNotIn(check.NS + rule, used)

    def test_one_supplement_and_all_restrictions_have_suppliers(self):
        for rule in ("branch_wire_exact", "branch_local_relax", "branch_fresh_include"):
            self.check_missing_link("branch_execute_level", rule)
        for rule in ("branch_fiber_trace", "branch_wire_necessary"):
            self.check_missing_link("branch_execute_trace", rule)
        for rule in ("branch_span_mask", "branch_slot_exact", "branch_slot_pad"):
            self.check_missing_link("branch_execute_restricted", rule)
        for rule in ("branch_execute_level", "branch_execute_trace", "branch_slot_pad"):
            self.check_missing_link("branch_execute_suffices", rule)
        for rule in ("branch_execute_suffices", "branch_execute_normal", "branch_execute_restricted"):
            self.check_missing_link("branch_execute_exact", rule)
        for rule in ("branch_residual_return", "branch_orientation", "branch_execute_level",
                     "branch_execute_exact"):
            self.check_missing_link("branch_execute_return", rule)
        self.check_missing_link("complexity_return", "branch_execute_return")

    def test_same_supplement_is_used_for_both_realizations(self):
        self.check_missing_link("branch_execute_change", "branch_change")
        for rule in ("branch_execute_graft", "branch_execute_change"):
            self.check_missing_link("branch_execute_combine", rule)
        for rule in ("branch_span_compare", "branch_execute_level", "branch_fiber_post",
                     "branch_execute_change"):
            self.check_missing_link("branch_execute_joint", rule)
        for rule in ("branch_execute_trace", "branch_span_product", "branch_span_archive",
                     "branch_local_resolve", "branch_uniform_choice", "branch_execute_decode",
                     "branch_execute_extend", "branch_fiber_protect", "branch_cross_congr",
                     "branch_execute_combine", "branch_execute_joint"):
            self.check_missing_link("branch_execute_normal", rule)

    def test_fixed_readings_can_be_used_without_a_history(self):
        for rule in ("branch_execute_decode", "branch_execute_extend", "branch_execute_change",
                     "branch_execute_graft", "branch_local_resolve", "branch_uniform_choice"):
            self.check_missing_link("branch_execute_direct", rule)
        self.check_missing_link("branch_execute_return", "branch_execute_direct")
        used = check.lock.closure(self.data, check.NS + "branch_execute_direct")
        for rule in ("branch_execute_trace", "branch_fiber_trace", "branch_wire_exact",
                     "branch_slot_exact", "branch_fresh_history", "branch_run_history"):
            self.assertNotIn(check.NS + rule, used)

    def test_execution_conclusions_and_quantifiers_are_locked(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"directAnswer\s+d\s+R\s+m\s+S\s+V\s+Y\s+W",
                            r"follows\s+d\s+R\s+m\s+S\s+V\s+Y\s+l\s+h\)\s+↔",
                            r"built\s+d\s+R\s+m\s+S\s+V\s+Y\s+k\s+j\s+c\s+v\s+p\s+s",
                            r"combined\s+d\s+R\s+m\s+S\s+V\s+Y\s+W\s+p\s+s",
                            r"solvesAt\s+d\s+R\s+m\s+S\s+k\s+h\s+\(restricted\s+V\s+Y\s+A\)",
                            r"comparison\s+d\s+R\s+m\s+S\s+V\s+Y\s+j\s+b\s+k\s+h\s+c\s+v\s+p\s+s",
                            r"solvesAt\s+d\s+R\s+m\s+S\s+x\s+s\s+V"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_one_selector_is_built_across_depths(self):
        for rule in ("branch_root_choice", "branch_leaf_row", "branch_root_level", "branch_change"):
            self.check_missing_link("branch_rate_selector", rule)
        self.check_missing_link("branch_rate_return", "branch_rate_selector")
        for name in ("branch_rate_selector", "branch_rate_cover", "branch_rate_reduce", "branch_rate_upper"):
            used = check.lock.closure(self.data, check.NS + name)
            for rule in ("branch_fiber_trace", "branch_local_archive", "branch_span_archive",
                         "branch_slot_exact", "branch_span_minimum", "branch_rate_pattern"):
                self.assertNotIn(check.NS + rule, used)

    def test_one_parent_per_supplied_check_and_shared_candidate_bound(self):
        for rule in ("branch_table_test", "branch_negate"):
            self.check_missing_link("branch_rate_corners", rule)
        self.check_missing_link("branch_rate_sides", "branch_rate_corners")
        for name in ("branch_rate_split", "branch_rate_cover"):
            for rule in ("branch_rate_sides", "branch_rate_compare"):
                self.check_missing_link(name, rule)
        for rule in ("branch_extend_support", "branch_cut_successor"):
            self.check_missing_link("branch_rate_image", rule)
        self.check_missing_link("branch_rate_two", "branch_gate")
        for rule in ("branch_slot_single", "branch_rate_two", "branch_rate_cover",
                     "branch_rate_split", "branch_rate_image", "branch_index_level"):
            self.check_missing_link("branch_rate_reduce", rule)
        for rule in ("branch_rate_reduce", "branch_slot_pad", "branch_slot_direct"):
            self.check_missing_link("branch_rate_upper", rule)
        for rule in ("branch_rate_upper", "branch_span_choice", "branch_rate_pad"):
            self.check_missing_link("branch_rate_sharp", rule)

    def test_half_pattern_is_a_real_retraction(self):
        for rule in ("branch_root_level", "branch_project", "branch_product_congr"):
            self.check_missing_link("branch_rate_half", rule)
        self.check_missing_link("branch_rate_pull", "branch_slot_compose")
        for rule in ("branch_rate_half", "branch_rate_pull"):
            self.check_missing_link("branch_rate_section", rule)
        for rule in ("branch_span_archive", "branch_fiber_sharp", "branch_slot_supplied"):
            self.check_missing_link("branch_rate_pattern", rule)
        for rule in ("branch_level_move", "branch_fresh_stock", "branch_execute_mono"):
            self.check_missing_link("branch_rate_move", rule)
        for rule in ("branch_rate_move", "branch_fiber_sharp", "branch_fiber_universal"):
            self.check_missing_link("branch_rate_full", rule)

    def test_two_transfers_force_room_for_the_full_pattern(self):
        self.check_missing_link("branch_rate_pad", "branch_slot_pad")
        self.check_missing_link("branch_rate_sum", "branch_shift")
        for rule in ("branch_rate_sharp", "branch_rate_pattern", "branch_slot_pad"):
            self.check_missing_link("branch_rate_first", rule)
        for rule in ("branch_rate_first", "branch_rate_pattern", "branch_rate_section",
                     "branch_rate_sum", "branch_orientation", "branch_cut_successor"):
            self.check_missing_link("branch_rate_next", rule)
        for rule in ("branch_rate_families", "branch_rate_next", "branch_rate_full"):
            self.check_missing_link("branch_rate_criterion", rule)
        for rule in ("branch_rate_criterion", "branch_rate_first", "branch_span_choice"):
            self.check_missing_link("branch_rate_fixed", rule)
        for rule in ("branch_rate_criterion", "branch_rate_full", "branch_slot_supplied"):
            self.check_missing_link("branch_rate_equality", rule)
        for rule in ("branch_rate_equality", "branch_rate_criterion", "branch_rate_fixed",
                     "branch_rate_sharp", "branch_fiber_rates", "branch_rate_reduce"):
            self.check_missing_link("branch_rate_return", rule)
        self.check_missing_link("complexity_return", "branch_rate_return")

    def test_family_scale_and_candidate_quantifiers_are_locked(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"selects\s+t\s+choose\s+∧\s+rates\s+t",
                            r"fromOne\s+t\s+d\s+R\s+B\s+↔\s+room\s+B\s+p\s+n",
                            r"covered\s+d\s+R\s+l\s+S\s+V\s+\(chosen",
                            r"enough\s+t\s+\(combinedBudget\s+C\s+C\)",
                            r"accommodates\s+t\s+oneBudget\s+B\s+∧",
                            r"passesFamilies\s+t\s+L\s+↔\s+completeScale\s+t\s+L",
                            r"sameFamilies\s+t\s+L\s+↔\s+completeScale\s+t\s+L",
                            r"works\s+t\s+P\s+solveIn\s+B\s+∧\s+works\s+t\s+P\s+checkIn\s+B",
                            r"sameFamilies\s+t\s+small\s+∧\s+sameFamilies\s+t\s+\(whole\s+t\)"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_decision_does_not_assume_a_returned_pattern(self):
        self.check_missing_link("branch_scale_prefix", "branch_cut_successor")
        for rule in ("branch_fresh_stock", "branch_scale_prefix"):
            self.check_missing_link("branch_scale_fold", rule)
        for rule in ("branch_index_level", "branch_scale_fold", "branch_fresh_stock"):
            self.check_missing_link("branch_scale_reading", rule)
        for rule in ("branch_scale_reading", "branch_fiber_restrict", "branch_fiber_boolean",
                     "branch_slot_pad"):
            self.check_missing_link("branch_scale_verdict", rule)
        used = check.lock.closure(self.data, check.NS + "branch_scale_verdict")
        for rule in ("branch_scale_record", "branch_scale_later", "branch_fiber_rates",
                     "branch_scale_measure", "branch_scale_separate", "branch_rate_return"):
            self.assertNotIn(check.NS + rule, used)

    def test_total_and_question_thresholds_have_different_suppliers(self):
        for rule in ("branch_fresh_return", "branch_span_choice"):
            self.check_missing_link("branch_scale_need", rule)
        for rule in ("branch_scale_check", "branch_scale_need", "branch_scale_verdict"):
            self.check_missing_link("branch_scale_decisions", rule)
        for rule in ("branch_scale_bound", "branch_scale_gap", "branch_scale_whole"):
            self.check_missing_link("branch_scale_widths", rule)
        for rule in ("branch_scale_contrast", "branch_scale_later", "branch_rate_return",
                     "branch_scale_decisions", "branch_scale_widths", "branch_scale_separate"):
            self.check_missing_link("branch_scale_decision", rule)
        self.check_missing_link("complexity_return", "branch_scale_decision")

    def test_two_binary_widths_and_one_step(self):
        for rule in ("branch_index_level", "branch_distinct_images", "branch_size_mono",
                     "branch_wire_recode", "branch_depth_order"):
            self.check_missing_link("branch_scale_encode", rule)
        for rule in ("branch_scale_encode", "branch_answer_capacity", "branch_span_archive"):
            self.check_missing_link("branch_scale_marks", rule)
        for rule in ("branch_scale_encode", "branch_scale_marks", "branch_scale_unique"):
            self.check_missing_link("branch_scale_measure", rule)
        for rule in ("branch_scale_measure", "branch_double_depth"):
            self.check_missing_link("branch_scale_step", rule)

    def test_late_choice_uses_one_return_for_all_parents(self):
        for rule in ("branch_rate_move", "branch_slot_pad"):
            self.check_missing_link("branch_scale_record", rule)
        self.check_missing_link("branch_scale_later", "branch_scale_record")
        self.check_missing_link("branch_scale_return", "branch_scale_later")

    def test_fixed_offsets_survive_sums_products_and_restriction(self):
        for rule in ("ro_dilate", "am_zero", "aq_comm"):
            self.check_missing_link("branch_scale_product", rule)
        self.check_missing_link("branch_scale_widen", "ro_total")
        self.check_missing_link("branch_scale_tower", "branch_depth_order")
        self.check_missing_link("branch_scale_square", "rpow_add_iff")
        self.check_missing_link("branch_scale_square", "branch_first")
        for rule in ("branch_scale_product", "branch_scale_square", "branch_bound_add"):
            self.check_missing_link("branch_scale_pair", rule)
        for rule in ("branch_scale_pair", "branch_scale_promote", "branch_scale_tower"):
            self.check_missing_link("branch_scale_combine", rule)
        for rule in ("branch_scale_start", "branch_scale_combine", "branch_scale_widen"):
            self.check_missing_link("branch_scale_bound", rule)
        for rule in ("branch_scale_tower", "branch_scale_rise", "branch_cut_successor"):
            self.check_missing_link("branch_scale_gap", rule)
        for name in ("branch_scale_measure", "branch_scale_bound", "branch_scale_gap"):
            used = check.lock.closure(self.data, check.NS + name)
            for rule in ("branch_fiber_rates", "branch_rate_criterion", "branch_rate_equality"):
                self.assertNotIn(check.NS + rule, used)

    def test_same_exclusions_and_two_measured_schedules(self):
        for rule in ("branch_level_move", "branch_fresh_stock", "branch_execute_mono"):
            self.check_missing_link("branch_scale_check", rule)
        for rule in ("branch_scale_check", "branch_scale_gap", "branch_scale_bound",
                     "branch_span_choice"):
            self.check_missing_link("branch_scale_separate", rule)
        self.check_missing_link("branch_scale_whole", "branch_scale_measure")
        for rule in ("branch_rate_return", "branch_scale_later", "branch_scale_separate",
                     "branch_scale_whole", "branch_scale_step", "branch_scale_measure"):
            self.check_missing_link("branch_scale_return", rule)
        self.check_missing_link("complexity_return", "branch_scale_return")

    def test_size_and_late_choice_quantifiers_are_locked(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"passesDecisions\s+t\s+L\s+↔\s+verdictScale\s+t\s+L",
                            r"passesDecisions\s+t\s+\(singleQuestion\s+t\)",
                            r"passesFamilies\s+t\s+\(singleQuestion\s+t\)",
                            r"works\s+t\s+exclusionFamily\s+verdictIn\s+B",
                            r"parentSize\s+t\s+R\s+n\s+r\s+↔\s+(?:\w+\.)*SameRow\s+Q\s+r\s+n",
                            r"inputSize\s+t\s+R\s+n\s+r\s+↔\s+(?:\w+\.)*SameRow\s+Q\s+r\s+d",
                            r"laterAt\s+d\s+R\s+k\s+h\s+↔\s+completeAt",
                            r"sameFamilies\s+t\s+L\s+↔\s+laterEverywhere\s+t\s+L",
                            r"works\s+t\s+exclusionFamily\s+checkIn\s+oneBudget",
                            r"works\s+t\s+exclusionFamily\s+solveIn\s+B",
                            r"sameFamilies\s+t\s+\(computed\s+\(parentSize\s+t\s+R\)\)",
                            r"sameFamilies\s+t\s+\(computed\s+\(inputSize\s+t\s+R\)\)"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_zero_and_successor_are_derived_from_the_path(self):
        for rule in ("branch_count_row", "rc_injective", "roc_live"):
            self.check_missing_link("branch_height_top", rule)
        for name in ("branch_height_zero", "branch_height_step"):
            for rule in ("branch_height_top", "branch_change"):
                self.check_missing_link(name, rule)
        for rule in ("branch_height_zero", "branch_height_step", "branch_height_sides", "rc_induct"):
            self.check_missing_link("branch_height_law", rule)
        for name in ("branch_height_law", "branch_height_balance"):
            used = check.lock.closure(self.data, check.NS + name)
            for rule in ("branch_fresh_total", "branch_rate_return", "branch_height_minimum",
                         "branch_height_bit", "branch_height_families", "branch_fiber_rates"):
                self.assertNotIn(check.NS + rule, used)

    def test_attainment_and_the_two_sides_of_a_minimum(self):
        for rule in ("branch_fiber_boolean", "branch_fiber_restrict"):
            self.check_missing_link("branch_height_common", rule)
        for rule in ("branch_height_common", "branch_height_step", "branch_height_sides"):
            self.check_missing_link("branch_height_test", rule)
        for rule in ("branch_fresh_total", "branch_run_scan", "branch_fresh_stock"):
            self.check_missing_link("branch_height_normalize", rule)
        for rule in ("branch_height_paths", "branch_height_test", "branch_span_least",
                     "branch_fiber_universal", "branch_scale_record", "branch_local_resolve"):
            self.check_missing_link("branch_height_minimum", rule)
        self.check_missing_link("branch_height_cut", "branch_height_step")
        self.check_missing_link("branch_height_balance", "branch_height_cut")
        for rule in ("branch_height_balance", "branch_height_unique", "branch_height_minimum",
                     "branch_height_law", "branch_height_three"):
            self.check_missing_link("branch_height_task", rule)

    def test_all_three_heights_use_recovered_bits(self):
        self.check_missing_link("branch_height_tags", "branch_index_level")
        self.check_missing_link("branch_height_bit", "branch_table_test")
        for rule in ("branch_height_bit", "branch_fiber_post", "branch_height_normalize"):
            self.check_missing_link("branch_height_report", rule)
        for rule in ("branch_height_tags", "branch_height_report", "branch_height_test"):
            self.check_missing_link("branch_height_question", rule)
        for rule in ("branch_height_question", "branch_height_all", "branch_height_least",
                     "branch_height_definite", "branch_height_minimum"):
            self.check_missing_link("branch_height_three", rule)

    def test_expanded_height_uses_the_full_input_width(self):
        self.check_missing_link("branch_height_equal", "branch_height_normalize")
        self.check_missing_link("branch_height_cover", "branch_scale_measure")
        self.check_missing_link("branch_height_supply", "branch_height_three")
        for rule in ("branch_scale_need", "branch_scale_check", "branch_span_choice",
                     "branch_height_equal"):
            self.check_missing_link("branch_height_require", rule)
        for rule in ("branch_height_supply", "branch_height_require"):
            self.check_missing_link("branch_height_families", rule)
        for rule in ("branch_rate_return", "branch_height_families", "branch_height_cover",
                     "branch_scale_contrast", "branch_scale_widths", "branch_height_task"):
            self.check_missing_link("branch_height_return", rule)
        self.check_missing_link("complexity_return", "branch_height_return")

    def test_height_equations_and_family_tests_are_locked(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"branchLaw\s+d\s+R\s+m\s+S\s+V\s+\(canGive",
                            r"J\s+C\s+k\s+↔\s+canGive\s+d\s+R\s+m\s+S\s+V\s+C\s+k",
                            r"returnsViaPair\s+d\s+R\s+j\s+W\s+∧\s+accepted",
                            r"triple\s+d\s+R\s+m\s+S\s+V\s+i\s+j\s+k",
                            r"primitivePass\s+t\s+L\s+answerable\s+↔\s+coversWidth",
                            r"primitivePass\s+t\s+L\s+existsAt\s+↔\s+coversWidth",
                            r"primitiveSame\s+t\s+L\s+↔\s+passesDecisions",
                            r"primitiveSame\s+t\s+\(singleQuestion\s+t\)"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_single_entry_and_collision_do_not_presuppose_a_search(self):
        for name in ("branch_sparse_target", "branch_sparse_cells",
                     "branch_sparse_collision", "branch_sparse_read"):
            closure = check.lock.closure(self.data, check.NS + name)
            for rule in ("branch_uniform_choice", "branch_sparse_bound", "branch_scan_support",
                         "branch_sparse_omit", "branch_sparse_native", "branch_sparse_decision"):
                self.assertNotIn(check.NS + rule, closure)
        for rule in ("branch_query", "branch_root_level", "branch_project"):
            self.check_missing_link("branch_sparse_target", rule)
        for rule in ("branch_sparse_target", "branch_query_test", "branch_index_level"):
            self.check_missing_link("branch_sparse_cells", rule)
        for rule in ("branch_crossing", "branch_included_rows"):
            self.check_missing_link("branch_sparse_collision", rule)
        for rule in ("branch_paired_reading", "branch_sparse_collision"):
            self.check_missing_link("branch_sparse_read", rule)

    def test_supplied_markings_and_necessity_for_decision(self):
        self.check_missing_link("branch_sparse_native", "branch_identify")
        self.check_missing_link("branch_sparse_block", "branch_table_test")
        for rule in ("branch_sparse_native", "branch_sparse_read", "branch_query"):
            self.check_missing_link("branch_sparse_form", rule)
        for rule in ("branch_sparse_block", "branch_sparse_form", "branch_sparse_cells",
                     "branch_orientation"):
            self.check_missing_link("branch_sparse_decision", rule)

    def test_fallback_is_forced_and_suffices_for_an_actual_child(self):
        self.check_missing_link("branch_sparse_omit", "branch_uniform_choice")
        self.check_missing_link("branch_sparse_skip", "branch_table_test")
        self.check_missing_link("branch_sparse_default", "branch_sparse_native")
        for rule in ("branch_sparse_skip", "branch_sparse_default", "branch_sparse_cells",
                     "branch_sparse_form", "branch_exclusions"):
            self.check_missing_link("branch_sparse_child", rule)
        for rule in ("branch_sparse_omit", "branch_sparse_child", "branch_exclusions"):
            self.check_missing_link("branch_sparse_witness", rule)
        self.check_missing_link("branch_sparse_index", "branch_first")
        self.check_missing_link("branch_sparse_domain", "branch_sparse_native")
        for rule in ("branch_sparse_domain", "branch_sparse_witness", "branch_sparse_decision",
                     "branch_sparse_index", "branch_omit"):
            self.check_missing_link("branch_sparse_limits", rule)

    def test_reproducing_only_the_answer_on_the_contact_inputs(self):
        for rule in ("branch_scan_support", "branch_uniform_choice", "branch_size_mono",
                     "branch_omit", "branch_table_test"):
            self.check_missing_link("branch_sparse_bound", rule)
        for rule in ("branch_sparse_bound", "branch_direct_pair", "branch_scan_cross",
                     "branch_scan_report", "branch_scan_witness"):
            self.check_missing_link("branch_sparse_sharp", rule)
        for rule in ("branch_sparse_domain", "branch_sparse_read", "branch_sparse_sharp"):
            self.check_missing_link("branch_sparse_price", rule)
        for rule in ("branch_sparse_read", "branch_sparse_decision", "branch_exclusions"):
            self.check_missing_link("branch_sparse_together", rule)
        for rule in ("branch_orientation", "branch_count", "branch_sparse_price",
                     "branch_sparse_together", "branch_sparse_limits", "branch_sparse_decision",
                     "branch_sparse_witness", "branch_sparse_native"):
            self.check_missing_link("branch_sparse_return", rule)
        self.check_missing_link("complexity_return", "branch_sparse_return")

    def test_single_table_domain_and_conclusions_reject_added_conditions(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"oneSource\s+d\s+R\s+F\s+↔\s+unitInput\s+m\s+R\s+F",
                            r"oneSource\s+d\s+R\s+F\s+↔\s+oneProbe\s+m\s+R\s+F",
                            r"literalAt\s+m\s+R\s+\(point\s+\(target",
                            r"localCells\s+d\s+R\s+C\s+W",
                            r"oneSource\s+d\s+R\s+F",
                            r"appears\s+d\s+R\s+F\s+T",
                            r"canDecide\s+d\s+R\s+C\s+↔",
                            r"canPick\s+d\s+m\s+R\s+C\s+↔",
                            r"withReserve\s+d\s+R\s+A\s+F",
                            r"sendsChild\s+d\s+m\s+R\s+\(oneSource",
                            r"agreesThere\s+\(oneSource\s+d\s+R\)\s+W"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_arbitrary_probe_reduces_to_the_original_unit_axis(self):
        for name in ("branch_sparse_probe", "branch_sparse_axis", "branch_sparse_literal",
                     "branch_sparse_pin", "branch_sparse_input"):
            cone = check.lock.closure(self.data, check.NS + name)
            for rule in ("branch_uniform_choice", "branch_scan_support", "branch_sparse_native",
                         "branch_sparse_decision", "branch_sparse_witness"):
                self.assertNotIn(check.NS + rule, cone)
        for rule in ("branch_query", "branch_query_test", "branch_sparse_read"):
            self.check_missing_link("branch_sparse_probe", rule)
        for rule in ("branch_level", "ap_swap", "am_star_rev"):
            self.check_missing_link("branch_sparse_axis", rule)
        for rule in ("branch_orientation", "branch_sparse_axis", "branch_sparse_probe"):
            self.check_missing_link("branch_sparse_literal", rule)
        self.check_missing_link("branch_sparse_pin", "branch_sparse_read")
        self.check_missing_link("branch_sparse_input", "branch_project")
        for rule in ("branch_sparse_decision", "branch_sparse_witness", "branch_sparse_literal"):
            self.check_missing_link("branch_sparse_criteria", rule)
        for rule in ("branch_sparse_input", "branch_sparse_probe", "branch_sparse_literal",
                     "branch_sparse_pin", "branch_sparse_criteria", "branch_sparse_together"):
            self.check_missing_link("branch_sparse_crossing", rule)
        self.check_missing_link("complexity_return", "branch_sparse_crossing")

    def test_repeated_power_and_fibers_precede_any_marking_bound(self):
        for name in ("branch_repeat_step", "branch_repeat_normal", "branch_repeat_index",
                     "branch_repeat_intrinsic", "branch_repeat_forget", "branch_repeat_cross"):
            cone = check.lock.closure(self.data, check.NS + name)
            for rule in ("branch_uniform_choice", "branch_scan_support", "branch_sparse_native",
                         "branch_sparse_block", "branch_repeat_raw", "branch_repeat_bound"):
                self.assertNotIn(check.NS + rule, cone)
        for rule in ("branch_four", "branch_project", "branch_terminal_product"):
            self.check_missing_link("branch_repeat_product", rule)
        for rule in ("branch_commute", "branch_repeat_product", "branch_product_congr"):
            self.check_missing_link("branch_repeat_step", rule)
        for rule in ("branch_leaf_row", "branch_repeat_step", "rpow_total"):
            self.check_missing_link("branch_repeat_normal", rule)
        self.check_missing_link("branch_repeat_canonical", "branch_repeat_step")
        self.check_missing_link("branch_repeat_cross", "branch_paired_reading")

    def test_history_free_reading_and_number_of_returns(self):
        self.check_missing_link("branch_repeat_read", "branch_leaf")
        for rule in ("branch_repeat_read", "branch_cancel_table", "branch_identify"):
            self.check_missing_link("branch_repeat_fiber", rule)
        for rule in ("branch_repeat_normal", "branch_repeat_fiber", "branch_index_level"):
            self.check_missing_link("branch_repeat_index", rule)
        for rule in ("branch_repeat_index", "branch_size_mono", "branch_depth_order"):
            self.check_missing_link("branch_repeat_intrinsic", rule)
        for rule in ("branch_repeat_normal", "branch_repeat_read", "branch_repeat_fiber"):
            self.check_missing_link("branch_repeat_forget", rule)

    def test_one_cell_bound_and_both_signs(self):
        self.check_missing_link("branch_repeat_points", "branch_identify")
        for rule in ("branch_index_level", "branch_distinct_images", "branch_depth_order"):
            self.check_missing_link("branch_repeat_bound", rule)
        self.check_missing_link("branch_repeat_reverse", "branch_sparse_index")
        for rule in ("branch_repeat_reverse", "branch_repeat_normal", "branch_repeat_read"):
            self.check_missing_link("branch_repeat_negative", rule)
        self.check_missing_link("branch_repeat_positive", "branch_repeat_fiber")
        for rule in ("branch_sparse_block", "branch_repeat_positive", "branch_repeat_points",
                     "branch_repeat_fiber", "branch_repeat_bound", "branch_sparse_index"):
            self.check_missing_link("branch_repeat_necessary", rule)

    def test_same_table_for_row_cell_and_parent(self):
        self.check_missing_link("branch_repeat_axis", "branch_level")
        for rule in ("branch_query", "branch_query_test", "branch_sparse_form"):
            self.check_missing_link("branch_repeat_raw", rule)
        for rule in ("branch_repeat_axis", "branch_repeat_normal", "branch_repeat_read"):
            self.check_missing_link("branch_repeat_row", rule)
        self.check_missing_link("branch_repeat_output", "branch_repeat_read")
        for rule in ("branch_repeat_raw", "branch_repeat_output", "branch_repeat_necessary"):
            self.check_missing_link("branch_repeat_sharp", rule)
        for rule in ("branch_repeat_necessary", "branch_sparse_index", "branch_sparse_domain"):
            self.check_missing_link("branch_repeat_witness", rule)
        for rule in ("branch_repeat_canonical", "branch_repeat_index", "branch_repeat_forget",
                     "branch_repeat_sharp", "branch_repeat_witness", "branch_repeat_row",
                     "branch_repeat_output", "branch_repeat_negative"):
            self.check_missing_link("branch_repeat_return", rule)
        self.check_missing_link("complexity_return", "branch_repeat_return")

    def test_return_count_and_readings_cannot_be_promoted_to_premises(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"cycles\s+n\s+J\s+∧\s+normalized\s+d\s+Q\s+J",
                            r"merged\s+J\s+U\s+V\s+↔\s+merged\s+G\s+U\s+V",
                            r"indexed\s+d\s+\(merged\s+J\s+U\)",
                            r"survives\s+J\s+F\s+↔",
                            r"rowHit\s+\(raw\s+d\s+R\s+F\)\s+↔",
                            r"atSomeDepth\s+d\s+R\s+C\s+↔",
                            r"passAt\s+d\s+R\s+\(oneSource",
                            r"emptyAt\s+d\s+R\s+\(oneSource",
                            r"getMarked\s+d\s+R\s+\(oneSource"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_matching_rows_are_derived_before_the_upper_construction(self):
        for name in ("branch_trace_common", "branch_trace_control", "branch_trace_points",
                     "branch_trace_sparse", "branch_trace_match", "branch_trace_count",
                     "branch_trace_recover", "branch_trace_loss", "branch_trace_obstruction",
                     "branch_trace_presence", "branch_trace_empty", "branch_trace_sign"):
            cone = check.lock.closure(self.data, check.NS + name)
            for rule in ("branch_uniform_choice", "branch_scan_support", "branch_height_law",
                         "branch_sparse_native", "branch_repeat_raw", "branch_repeat_bound",
                         "branch_walk", "branch_walk_reads", "branch_trace_walk", "branch_trace_sharp",
                         "branch_trace_decision"):
                self.assertNotIn(check.NS + rule, cone)
        for rule in ("branch_count", "branch_diagonal_product", "branch_edge_depth",
                     "branch_index_level", "branch_last", "branch_repeat_axis", "branch_transport",
                     "roc_gap"):
            self.check_missing_link("branch_trace_common", rule)
        self.check_missing_link("branch_trace_local", "branch_identify")
        for rule in ("branch_cancel_table", "branch_commute", "branch_identify",
                     "branch_product_congr", "branch_product_contact"):
            self.check_missing_link("branch_trace_factors", rule)
        for rule in ("branch_product_congr", "branch_trace_factors", "branch_trace_local"):
            self.check_missing_link("branch_trace_control", rule)
        for rule in ("branch_product_contact", "branch_trace_factors"):
            self.check_missing_link("branch_trace_points", rule)
        for rule in ("branch_trace_control", "branch_trace_points"):
            self.check_missing_link("branch_trace_sparse", rule)

    def test_a_middle_row_recovers_the_parent(self):
        for rule in ("branch_identify", "branch_product_contact", "branch_trace_control",
                     "branch_trace_factors", "branch_trace_points"):
            self.check_missing_link("branch_trace_match", rule)
        for rule in ("branch_index_level", "branch_trace_match"):
            self.check_missing_link("branch_trace_count", rule)
        for rule in ("branch_change", "branch_trace_match"):
            self.check_missing_link("branch_trace_recover", rule)

    def test_the_two_orders_use_the_same_input(self):
        self.check_missing_link("branch_trace_flip", "branch_transport")
        for rule in ("branch_transport", "views_through", "views_through_column"):
            self.check_missing_link("branch_trace_reverse", rule)
        for rule in ("branch_product_congr", "branch_sparse_native"):
            self.check_missing_link("branch_trace_diagonal", rule)
        for rule in ("branch_repeat_raw", "branch_sparse_native", "branch_trace_common",
                     "branch_trace_diagonal", "branch_trace_flip", "branch_trace_sparse"):
            self.check_missing_link("branch_trace_sharp", rule)

    def test_a_fixed_positive_product_loses_the_parent(self):
        for rule in ("branch_count", "branch_index_level", "branch_power_cancel",
                     "branch_sparse_index", "branch_trace_count", "branch_trace_factors",
                     "branch_trace_recover", "roc_gap"):
            self.check_missing_link("branch_trace_loss", rule)
        for rule in ("branch_count", "branch_index_level", "branch_power_cancel",
                     "branch_sparse_index"):
            self.check_missing_link("branch_trace_zero", rule)

    def test_the_pair_obstruction_survives_composition(self):
        self.check_missing_link("branch_trace_corner", "branch_identify")
        for rule in ("branch_commute", "branch_identify", "branch_product_congr",
                     "branch_trace_corner", "branch_trace_local"):
            self.check_missing_link("branch_trace_pair", rule)
        for rule in ("branch_identify", "branch_product_contact", "branch_transport"):
            self.check_missing_link("branch_trace_named", rule)
        for rule in ("branch_commute", "branch_four", "branch_product_congr", "branch_trace_reverse",
                     "branch_transport"):
            self.check_missing_link("branch_trace_join", rule)
        for rule in ("branch_trace_join", "branch_trace_named", "branch_trace_pair"):
            self.check_missing_link("branch_trace_tree", rule)
        for rule in ("branch_cancel_table", "branch_commute", "branch_identify",
                     "branch_product_congr", "branch_trace_tree"):
            self.check_missing_link("branch_trace_obstruction", rule)

    def test_product_height_uses_the_internal_count(self):
        for rule in ("branch_gate", "branch_leaf_row", "branch_two_halves"):
            self.check_missing_link("branch_trace_walk", rule)
        for rule in ("branch_add", "rc_add_step", "rc_add_zero", "rc_induct"):
            self.check_missing_link("branch_trace_height", rule)
        for rule in ("branch_identify", "branch_product_congr", "branch_trace_named"):
            self.check_missing_link("branch_trace_shadow", rule)
        for rule in ("branch_depth_order", "branch_expand_layers", "branch_index_level",
                     "branch_join_support", "branch_power_cancel", "branch_size_mono",
                     "branch_table_test", "branch_trace_shadow", "ro_total", "rpow_total"):
            self.check_missing_link("branch_trace_empty", rule)
        for rule in ("branch_follow", "branch_marks", "branch_row_cases", "branch_trace_walk",
                     "branch_walk", "branch_walk_product", "branch_walk_reads"):
            self.check_missing_link("branch_trace_dual", rule)

    def test_a_short_decision_forces_its_sign_and_domain(self):
        for rule in ("ap_compat", "ap_total", "ap_unique", "branch_entry", "branch_row_cases",
                     "branch_trace_named"):
            self.check_missing_link("branch_trace_definite", rule)
        self.check_missing_link("branch_trace_sign", "branch_trace_definite")
        for rule in ("branch_identify", "branch_sparse_block", "branch_trace_named"):
            self.check_missing_link("branch_trace_presence", rule)
        self.check_missing_link("branch_trace_start", "branch_trace_flip")
        for rule in ("branch_depth_order", "branch_first", "branch_sparse_domain",
                     "branch_sparse_native", "branch_trace_definite", "branch_trace_empty",
                     "branch_trace_height", "branch_trace_presence", "branch_trace_sign",
                     "branch_trace_start", "branch_trace_zero"):
            self.check_missing_link("branch_trace_short", rule)

    def test_the_same_product_bound_has_two_directions(self):
        for rule in ("branch_trace_dual", "branch_trace_sharp", "branch_trace_short",
                     "branch_trace_start", "ro_total"):
            self.check_missing_link("branch_trace_decision", rule)
        for rule in ("branch_depth_order", "branch_index_level", "branch_lower", "branch_power_cancel",
                     "branch_sparse_domain", "branch_sparse_index", "branch_trace_decision",
                     "branch_trace_obstruction", "branch_trace_zero"):
            self.check_missing_link("branch_trace_full", rule)
        for rule in ("branch_identify", "branch_sparse_domain", "branch_trace_sharp"):
            self.check_missing_link("branch_trace_unit", rule)
        for rule in ("branch_diagonal_product", "branch_sparse_domain", "branch_trace_decision",
                     "branch_trace_dual", "branch_trace_full", "branch_trace_loss",
                     "branch_trace_sharp", "branch_trace_unit", "branch_trace_zero"):
            self.check_missing_link("branch_trace_return", rule)
        self.check_missing_link("complexity_return", "branch_trace_return")

    def test_product_height_and_recovery_cannot_be_added_as_premises(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"oneProduct\s+d\s+R\s+C\s+↔", r"decidesBy\s+d\s+R\s+C\s+h\s+↔",
                            r"recoverAt\s+d\s+R\s+C\s+W\s+Y", r"indexedRows\s+d\s+\(matched",
                            r"throughTree\s+d\s+R\s+\(binary", r"directCell\s+d\s+R\s+C\s+↔",
                            r"signalsEmpty\s+d\s+R\s+C\s+M", r"bothOrders\s+d\s+Q\s+\(oneSource"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_proposed_names_reduce_to_marks_before_witness_choice(self):
        for name in ("branch_inquiry_control", "branch_inquiry_literal", "branch_inquiry_rows",
                     "branch_inquiry_cells", "branch_inquiry_support", "branch_inquiry_supply",
                     "branch_inquiry_exact", "branch_inquiry_middle"):
            cone = check.lock.closure(self.data, check.NS + name)
            for rule in ("branch_uniform_choice", "branch_scan_support", "branch_height_law",
                         "branch_sparse_native", "branch_trace_sharp", "branch_trace_decision",
                         "branch_inquiry_prices", "branch_inquiry_families", "branch_height_return"):
                self.assertNotIn(check.NS + rule, cone)
        for rule in ("branch_trace_definite", "views_reverse", "views_row", "views_through_column",
                     "views_transpose"):
            self.check_missing_link("branch_inquiry_control", rule)
        for rule in ("branch_inquiry_control", "branch_row_cases", "branch_trace_control",
                     "views_through"):
            self.check_missing_link("branch_inquiry_literal", rule)
        self.check_missing_link("branch_inquiry_rows", "branch_inquiry_literal")
        for rule in ("branch_product_contact", "branch_trace_control", "branch_trace_definite"):
            self.check_missing_link("branch_inquiry_cells", rule)

    def test_fixed_support_and_adaptive_paths_agree_on_every_request(self):
        for rule in ("branch_bounds", "branch_cut_successor", "branch_delete", "branch_gate",
                     "branch_table_test", "rc_cases", "rc_induct", "ro_total"):
            self.check_missing_link("branch_inquiry_supply", rule)
        for rule in ("branch_bounds", "branch_change", "branch_extend_support",
                     "branch_inquiry_agreement"):
            self.check_missing_link("branch_inquiry_support", rule)
        for rule in ("branch_inquiry_supply", "branch_inquiry_support"):
            self.check_missing_link("branch_inquiry_exact", rule)

    def test_width_comparison_removes_exactly_one_parent(self):
        for rule in ("branch_change", "branch_negate", "branch_table_test"):
            self.check_missing_link("branch_inquiry_level", rule)
        for rule in ("branch_index_level", "branch_inquiry_level", "branch_power_cancel"):
            self.check_missing_link("branch_inquiry_full", rule)
        for rule in ("branch_inquiry_level", "branch_omit", "rc_injective"):
            self.check_missing_link("branch_inquiry_omit", rule)
        for rule in ("branch_index_level", "branch_negate", "branch_omit", "branch_size_mono",
                     "branch_uniform_choice", "rc_injective", "ro_total"):
            self.check_missing_link("branch_inquiry_lower", rule)

    def test_answer_only_and_failure_reporting_have_distinct_requirements(self):
        for rule in ("branch_product_contact", "branch_trace_control", "branch_trace_match"):
            self.check_missing_link("branch_inquiry_middle", rule)
        for rule in ("branch_inquiry_bit", "branch_inquiry_exact", "branch_inquiry_full",
                     "branch_inquiry_lower", "branch_inquiry_middle", "branch_inquiry_omit",
                     "branch_sparse_domain", "branch_trace_sparse"):
            self.check_missing_link("branch_inquiry_prices", rule)

    def test_an_empty_input_witness_supplies_its_own_cover(self):
        for rule in ("branch_change", "branch_fiber_restrict", "branch_height_definite",
                     "branch_uniform_choice"):
            self.check_missing_link("branch_inquiry_answers", rule)
        for rule in ("branch_inquiry_answers", "branch_inquiry_full", "branch_inquiry_labels",
                     "branch_inquiry_supply"):
            self.check_missing_link("branch_inquiry_universal", rule)
        for rule in ("branch_change", "branch_inquiry_supply", "branch_inquiry_support"):
            self.check_missing_link("branch_inquiry_default", rule)
        for rule in ("branch_height_definite", "branch_inquiry_answers", "branch_inquiry_default",
                     "branch_inquiry_labels", "branch_inquiry_omit", "branch_inquiry_supply",
                     "branch_sparse_domain", "branch_uniform_choice"):
            self.check_missing_link("branch_inquiry_transfer", rule)

    def test_constant_checks_and_the_two_internal_tasks(self):
        for rule in ("branch_inquiry_answers", "roc_live"):
            self.check_missing_link("branch_inquiry_zero", rule)
        for rule in ("branch_inquiry_bit", "rc_cases"):
            self.check_missing_link("branch_inquiry_identity", rule)
        for rule in ("branch_change", "branch_height_definite", "branch_height_tags",
                     "branch_table_test", "branch_uniform_choice"):
            self.check_missing_link("branch_inquiry_extra", rule)

    def test_the_two_implications_have_separate_proofs(self):
        for rule in ("branch_inquiry_exact", "branch_inquiry_identity", "branch_inquiry_lower",
                     "branch_inquiry_transfer", "branch_inquiry_universal", "branch_inquiry_zero",
                     "rc_cases"):
            self.check_missing_link("branch_inquiry_forward", rule)
        for rule in ("branch_inquiry_exact", "branch_inquiry_extra", "branch_inquiry_lower",
                     "branch_inquiry_universal", "rpow_one"):
            self.check_missing_link("branch_inquiry_reverse", rule)
        for rule in ("branch_inquiry_cells", "branch_inquiry_exact", "branch_inquiry_forward",
                     "branch_inquiry_parents", "branch_inquiry_prices", "branch_inquiry_reverse",
                     "branch_inquiry_rows", "branch_trace_sparse"):
            self.check_missing_link("branch_inquiry_joint", rule)

    def test_a_fresh_product_at_each_question_preserves_every_split(self):
        for rule in ("branch_inquiry_cells", "branch_inquiry_rows", "branch_sparse_domain",
                     "branch_trace_sharp"):
            self.check_missing_link("branch_inquiry_range", rule)
        for rule in ("branch_count", "rc_cases"):
            self.check_missing_link("branch_inquiry_predecessor", rule)
        for rule in ("branch_inquiry_range", "branch_inquiry_universal"):
            self.check_missing_link("branch_inquiry_width", rule)
        for rule in ("ra_origin", "rc_null", "rc_succ"):
            self.check_missing_link("branch_inquiry_unit", rule)

    def test_the_unit_family_forces_one_schedule_at_all_levels(self):
        for rule in ("branch_inquiry_exact", "branch_inquiry_extra", "branch_inquiry_identity",
                     "branch_inquiry_lower", "branch_inquiry_predecessor", "branch_inquiry_range",
                     "branch_inquiry_unit", "branch_prefix_order", "rpow_one"):
            self.check_missing_link("branch_inquiry_necessary", rule)
        for rule in ("branch_inquiry_necessary", "branch_inquiry_width"):
            self.check_missing_link("branch_inquiry_families", rule)
        for rule in ("branch_height_cover", "branch_height_return", "branch_inquiry_exact",
                     "branch_inquiry_families", "branch_inquiry_forward", "branch_inquiry_joint",
                     "branch_inquiry_predecessor", "branch_inquiry_prices", "branch_inquiry_range",
                     "branch_inquiry_reverse", "branch_trace_sharp"):
            self.check_missing_link("branch_inquiry_return", rule)

    def test_contact_size_counts_one_blank_and_all_distinct_parents(self):
        for rule in ("branch_change", "branch_count", "branch_identify", "branch_index_level",
                     "branch_inquiry_range", "branch_insert", "branch_last", "branch_sparse_native"):
            self.check_missing_link("branch_inquiry_records", rule)
        for rule in ("branch_cut_successor", "ro_total", "roc_next"):
            self.check_missing_link("branch_inquiry_next", rule)
        for rule in ("branch_change", "branch_count", "branch_depth_order", "branch_distinct_images",
                     "branch_index_level", "branch_inquiry_next", "branch_inquiry_records",
                     "branch_scale_unique", "branch_size_mono", "branch_wire_recode"):
            self.check_missing_link("branch_inquiry_size", rule)

    def test_the_failing_level_uses_the_measured_record_width(self):
        for rule in ("branch_inquiry_size", "branch_scale_measure", "ro_strict", "rpow_total"):
            self.check_missing_link("branch_inquiry_polynomial", rule)
        for rule in ("branch_inquiry_exact", "branch_inquiry_identity", "branch_inquiry_lower",
                     "branch_inquiry_polynomial", "branch_inquiry_predecessor", "branch_inquiry_range",
                     "branch_inquiry_size", "branch_scale_bound", "branch_scale_gap", "rpow_total"):
            self.check_missing_link("branch_inquiry_gap", rule)
        for rule in ("branch_inquiry_gap", "ra_origin", "rc_null", "rc_succ"):
            self.check_missing_link("branch_inquiry_separation", rule)
        for rule in ("branch_inquiry_gap", "branch_inquiry_records", "branch_inquiry_separation",
                     "branch_inquiry_size", "branch_scale_measure"):
            self.check_missing_link("branch_inquiry_measured", rule)

    def test_the_two_orders_are_available_on_each_recovered_part(self):
        for rule in ("branch_inquiry_range", "branch_restrict", "branch_sparse_native",
                     "branch_trace_definite", "branch_trace_flip", "branch_trace_sharp"):
            self.check_missing_link("branch_inquiry_filter", rule)
        self.check_missing_link("branch_inquiry_halves", "branch_inquiry_level")
        self.check_missing_link("branch_inquiry_join", "branch_gate")

    def test_the_path_uses_one_definite_product_entry_per_split(self):
        for rule in ("branch_exchange", "branch_inquiry_filter", "branch_inquiry_halves",
                     "branch_inquiry_join", "branch_leaf_row", "branch_orientation",
                     "branch_power_cancel", "branch_two_halves"):
            self.check_missing_link("branch_inquiry_descend", rule)
        for rule in ("branch_inquiry_descend", "branch_inquiry_filter", "branch_inquiry_join",
                     "branch_inquiry_labels", "branch_inquiry_level", "branch_inquiry_range"):
            self.check_missing_link("branch_inquiry_complete", rule)
        for rule in ("branch_inquiry_answers", "branch_inquiry_complete"):
            self.check_missing_link("branch_inquiry_products", rule)

    def test_both_limits_hold_for_the_same_measurement(self):
        for rule in ("branch_inquiry_products", "branch_inquiry_separation", "branch_inquiry_size"):
            self.check_missing_link("branch_inquiry_choice", rule)

    def test_the_unit_supplies_a_triangle_and_excludes_a_fourth_row(self):
        for rule in ("am_inverse", "ap_add", "ap_coordinates", "ap_linear", "ap_swap", "ap_total",
                     "branch_add", "branch_entry", "branch_unique"):
            self.check_missing_link("branch_inquiry_encounter", rule)
        for rule in ("branch_inquiry_encounter", "branch_unique"):
            self.check_missing_link("branch_inquiry_triangle", rule)
        for name in ("branch_inquiry_parents", "branch_inquiry_bit",
                     "branch_inquiry_labels", "branch_inquiry_return", "branch_inquiry_measured",
                     "branch_inquiry_choice", "branch_inquiry_triangle"):
            self.check_missing_link("complexity_return", name)

    def test_inquiry_conclusions_cannot_be_promoted_to_premises(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"readsParents\s+d\s+R\s+C\s+\(rowTests",
                            r"readsParents\s+d\s+R\s+C\s+\(cellTests",
                            r"delivers\s+C\s+J\s+h\s+L\s+↔\s+plan",
                            r"apartPoints\s+d\s+R\s+\(returnRow",
                            r"rowLaw\s+d\s+R\s+C\s+W\s+Y",
                            r"verificationLaw\s+t\s+d\s+R\s+C",
                            r"comparisonLaw\s+t\s+d\s+R\s+C",
                            r"contactSame\s+t\s+L\s+↔\s+primitiveScale",
                            r"contactSame\s+t\s+L\s+↔\s+primitiveSame",
                            r"contactSize\s+t\s+R\s+n\s+\w+\s+↔\s+Concise\.NativeIncidenceDiagram\.LocalBook\.SameRow",
                            r"exceeds\s+t\s+R\s+B",
                            r"productTests\s+d\s+R\s+fun\s+F\s+=>\s+∃",
                            r"byDepth\s+productMake",
                            r"byDepth\s+productDecide",
                            r"triangle\s+x\s+y\s+z",
                            r"passesTo\s+t\s+L\s+contactMake\s+contactCheck\s+↔"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_the_source_chain_starts_at_the_supplied_table(self):
        for name in ("branch_source_record", "branch_source_chain", "branch_source_axis",
                     "branch_source_probe", "branch_source_classify", "branch_source_lift",
                     "branch_source_descend", "branch_source_sign", "branch_source_height",
                     "branch_source_capacity", "branch_source_equivalence"):
            cone = check.lock.closure(self.data, check.NS + name)
            for rule in ("branch_inquiry_filter", "branch_inquiry_products", "branch_inquiry_choice",
                         "branch_trace_sharp", "branch_repeat_raw", "branch_repeat_output",
                         "branch_sparse_native", "branch_uniform_choice", "branch_inquiry_answers",
                         "branch_height_law"):
                self.assertNotIn(check.NS + rule, cone)
        for rule in ("branch_binary_entry", "branch_identify", "branch_last"):
            self.check_missing_link("branch_source_record", rule)
        for rule in ("branch_level_move", "branch_repeat_read", "rpow_congr", "views_through"):
            self.check_missing_link("branch_source_read", rule)
        for rule in ("branch_repeat_canonical", "branch_source_read"):
            self.check_missing_link("branch_source_normal", rule)
        for rule in ("branch_leaf_row", "branch_power_cancel", "branch_product_congr",
                     "branch_repeat_read", "branch_repeat_step", "branch_source_normal",
                     "branch_source_read", "rpow_succ", "rpow_total", "rpow_zero", "views_right_unit"):
            self.check_missing_link("branch_source_chain", rule)

    def test_the_same_column_works_at_every_stage(self):
        for rule in ("branch_identify", "branch_level_move", "branch_repeat_axis"):
            self.check_missing_link("branch_source_axis", rule)
        for rule in ("branch_cell", "branch_repeat_normal", "branch_repeat_read", "branch_row"):
            self.check_missing_link("branch_source_probe", rule)
        for rule in ("branch_change", "branch_source_record"):
            self.check_missing_link("branch_source_part", rule)

    def test_binary_observations_respect_input_agreement(self):
        for rule in ("branch_change", "branch_count", "branch_exchange", "branch_gate",
                     "branch_index_level", "branch_orientation", "branch_power_cancel",
                     "branch_two_halves", "roc_gap", "rpow_congr", "rpow_succ", "rpow_total"):
            self.check_missing_link("branch_source_capacity", rule)
        for rule in ("branch_cases", "branch_row"):
            self.check_missing_link("branch_source_entry", rule)
        for rule in ("branch_cases", "branch_row", "branch_source_axis", "branch_source_chain",
                     "branch_source_entry"):
            self.check_missing_link("branch_source_certain", rule)

    def test_a_live_nonmember_agrees_with_the_blank_source(self):
        for rule in ("branch_change", "branch_source_certain", "branch_source_record"):
            self.check_missing_link("branch_source_outside", rule)
        for rule in ("branch_count", "branch_depth_order", "branch_index_level", "branch_last",
                     "branch_repeat_normal", "branch_size_mono", "branch_source_axis",
                     "branch_source_outside", "branch_source_part", "branch_source_probe"):
            self.check_missing_link("branch_source_classify", rule)
        for rule in ("branch_source_axis", "branch_source_part"):
            self.check_missing_link("branch_source_lift", rule)

    def test_no_prepared_filter_is_needed_to_read_the_two_halves(self):
        for rule in ("branch_gate", "branch_source_certain"):
            self.check_missing_link("branch_source_join", rule)
        for rule in ("branch_exchange", "branch_leaf_row", "branch_orientation", "branch_power_cancel",
                     "branch_source_join", "branch_source_lift", "branch_two_halves"):
            self.check_missing_link("branch_source_descend", rule)
        self.check_missing_link("branch_source_labels", "branch_sparse_domain")
        for rule in ("branch_source_descend", "branch_source_join", "branch_source_labels",
                     "branch_source_lift"):
            self.check_missing_link("branch_source_supply", rule)

    def test_a_common_label_is_necessary_and_sufficient_for_each_class(self):
        for rule in ("branch_source_capacity", "rpow_total"):
            self.check_missing_link("branch_source_need", rule)
        for rule in ("branch_source_certain", "branch_source_need", "branch_source_path",
                     "branch_source_supply"):
            self.check_missing_link("branch_source_exact", rule)

    def test_all_binary_paths_obey_the_contact_width_bound(self):
        for rule in ("branch_last", "branch_source_record"):
            self.check_missing_link("branch_source_reflect", rule)
        for rule in ("branch_inquiry_size", "branch_level_move", "branch_source_capacity",
                     "branch_source_record", "branch_source_reflect", "rpow_congr", "rpow_total"):
            self.check_missing_link("branch_source_lower", rule)
        for rule in ("branch_source_lower", "branch_source_supply"):
            self.check_missing_link("branch_source_width", rule)

    def test_one_cell_forces_the_sign_and_exact_return_count(self):
        for rule in ("branch_cases", "branch_count", "branch_identify", "branch_index_level",
                     "branch_last", "branch_repeat_normal", "branch_repeat_read", "branch_row",
                     "rpow_total"):
            self.check_missing_link("branch_source_sign", rule)
        for rule in ("branch_count", "branch_depth_order", "branch_index_level", "branch_last",
                     "branch_repeat_normal", "branch_size_mono", "branch_source_axis",
                     "branch_source_normal", "branch_source_part", "branch_source_probe",
                     "branch_source_sign", "ro_total", "rpow_move", "rpow_total"):
            self.check_missing_link("branch_source_height", rule)

    def test_arbitrary_fixed_probes_collapse_to_the_unit_chain(self):
        for rule in ("am_null", "branch_row", "branch_source_axis", "branch_source_normal",
                     "branch_source_probe", "ra_origin"):
            self.check_missing_link("branch_source_equivalence", rule)

    def test_one_stage_order_suffices_for_all_three_contact_requests(self):
        for rule in ("branch_inquiry_answers", "branch_source_supply"):
            self.check_missing_link("branch_source_tasks", rule)
        for rule in ("branch_inquiry_size", "branch_source_tasks"):
            self.check_missing_link("branch_source_families", rule)
        for rule in ("branch_inquiry_separation", "branch_inquiry_size", "branch_source_chain",
                     "branch_source_exact", "branch_source_families", "branch_source_height",
                     "branch_source_width"):
            self.check_missing_link("branch_source_return", rule)
        for name in ("branch_source_record", "branch_source_path", "branch_source_normal",
                     "branch_source_classify", "branch_source_exact", "branch_source_capacity",
                     "branch_source_lower", "branch_source_equivalence", "branch_source_return"):
            self.check_missing_link("complexity_return", name)

    def test_source_conclusions_remain_on_the_proof_side(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"equal\s+\(atStage\s+t\s+o\s+U\)\s+U",
                            r"equal\s+\(atStage\s+t\s+j\s+U\)\s+\(tie\s+Q",
                            r"observes\s+d\s+R\s+\(atStage\s+t\s+n\)",
                            r"settles\s+d\s+R\s+J\s+i\s+j\)\s+↔",
                            r"labelsHere\s+d\s+R\s+L\s+↔\s+returnsFrom",
                            r"returnsFrom\s+t\s+d\s+R\s+j\s+\(appears",
                            r"byDepth\s+\(sourceCheck\s+t\)",
                            r"byDepth\s+\(sourceMake\s+t\)",
                            r"byDepth\s+\(sourceDecide\s+t\)"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_every_transported_cell_reads_one_original_position(self):
        for rule in ("branch_identify", "branch_last", "branch_occurs"):
            self.check_missing_link("branch_pool_cell", rule)
        for rule in ("branch_cancel_table", "branch_product_congr", "views_product", "views_through"):
            self.check_missing_link("branch_pool_shift", rule)
        self.check_missing_link("branch_pool_flip", "branch_transport")
        for rule in ("views_row", "views_transpose"):
            self.check_missing_link("branch_pool_row", rule)

    def test_arbitrary_products_cannot_restore_a_collapsed_pool(self):
        self.check_missing_link("branch_pool_collision", "branch_included_rows")
        for rule in ("branch_pool_collision", "branch_pool_row", "branch_pool_shift",
                     "branch_product_congr", "views_product"):
            self.check_missing_link("branch_pool_product", rule)
        for rule in ("branch_last", "branch_pool_flip", "branch_pool_product"):
            self.check_missing_link("branch_pool_normal", rule)

    def test_the_diagonal_detects_a_single_mark_on_unrestricted_inputs(self):
        for rule in ("branch_sparse_skip", "branch_table_test", "branch_uniform_choice"):
            self.check_missing_link("branch_pool_count", rule)
        for rule in ("branch_last", "branch_pool_collision", "branch_pool_row", "branch_sparse_native",
                     "branch_trace_common", "branch_trace_diagonal", "branch_transport"):
            self.check_missing_link("branch_pool_signal", rule)
        for rule in ("branch_identify", "branch_last", "branch_pool_count", "branch_pool_signal"):
            self.check_missing_link("branch_pool_tests", rule)

    def test_adaptive_paths_retain_a_strict_count_for_blind_questions(self):
        for rule in ("branch_cases", "branch_count", "branch_pool_cell", "branch_pool_normal",
                     "branch_row"):
            self.check_missing_link("branch_pool_split", rule)
        for rule in ("branch_bounds", "branch_change", "branch_cut_successor", "branch_extend_support",
                     "rc_cases", "ro_total"):
            self.check_missing_link("branch_pool_support", rule)

    def test_the_complement_forces_full_width_on_independent_markings(self):
        for rule in ("branch_cut_successor", "branch_negate", "branch_omit", "branch_size_mono",
                     "branch_uniform_choice"):
            self.check_missing_link("branch_pool_full", rule)
        for rule in ("branch_count", "branch_index_level", "branch_pool_count", "branch_pool_split",
                     "branch_pool_support", "branch_size_mono"):
            self.check_missing_link("branch_pool_need", rule)

    def test_the_multiple_marking_bound_is_attained_on_the_unmodified_input(self):
        self.check_missing_link("branch_pool_include", "branch_pool_tests")
        for rule in ("branch_bounds", "branch_cut_successor", "branch_gate", "branch_inquiry_bit",
                     "branch_inquiry_full", "branch_inquiry_parents", "branch_inquiry_supply",
                     "branch_pool_include", "branch_pool_tests"):
            self.check_missing_link("branch_pool_supply", rule)
        for rule in ("branch_pool_full", "branch_pool_need", "branch_pool_supply",
                     "branch_scale_measure", "branch_sparse_domain"):
            self.check_missing_link("branch_pool_exact", rule)

    def test_both_roots_retain_the_original_mark(self):
        for rule in ("branch_change", "branch_cover", "branch_exchange", "branch_last",
                     "branch_orientation", "branch_product_congr", "branch_project"):
            self.check_missing_link("branch_pool_children", rule)
        for rule in ("branch_change", "branch_identify", "branch_last", "branch_product_congr",
                     "branch_project", "branch_repeat_axis"):
            self.check_missing_link("branch_pool_index", rule)
        for rule in ("branch_pool_children", "branch_pool_index", "branch_project"):
            self.check_missing_link("branch_pool_preserve", rule)

    def test_child_observations_reduce_to_individual_parent_tests(self):
        for rule in ("branch_add", "branch_cases", "branch_pool_cell", "branch_pool_children",
                     "branch_pool_normal", "branch_project", "branch_row"):
            self.check_missing_link("branch_pool_literal", rule)
        for rule in ("branch_count", "branch_pool_children", "branch_pool_index",
                     "branch_pool_literal", "branch_sparse_domain"):
            self.check_missing_link("branch_pool_parents", rule)

    def test_reassignment_of_cells_need_not_be_a_product(self):
        for rule in ("branch_add", "branch_pool_cell", "branch_pool_children", "branch_pool_index",
                     "branch_project"):
            self.check_missing_link("branch_pool_reindex", rule)
        for rule in ("branch_identify", "branch_pool_children", "branch_pool_collision",
                     "branch_pool_normal", "branch_pool_row", "views_right_unit"):
            self.check_missing_link("branch_pool_live", rule)
        for rule in ("branch_count", "branch_identify", "branch_last", "branch_pool_live",
                     "branch_sparse_domain", "branch_sparse_native"):
            self.check_missing_link("branch_pool_obstruction", rule)

    def test_the_original_stage_questions_survive_on_the_parent_union(self):
        for rule in ("branch_pool_cycle", "branch_source_normal", "branch_sparse_native",
                     "rpow_total"):
            self.check_missing_link("branch_pool_stage", rule)
        self.check_missing_link("branch_pool_path", "branch_pool_stage")

    def test_both_presentations_use_the_same_contact_size_and_family(self):
        for rule in ("branch_inquiry_exact", "branch_inquiry_range", "branch_pool_parents"):
            self.check_missing_link("branch_pool_compare", rule)
        for rule in ("branch_pool_compare", "branch_pool_path", "branch_source_tasks"):
            self.check_missing_link("branch_pool_tasks", rule)
        for rule in ("branch_inquiry_separation", "branch_pool_compare", "branch_pool_path",
                     "branch_source_families"):
            self.check_missing_link("branch_pool_families", rule)
        for rule in ("branch_count", "branch_inquiry_size", "branch_pool_exact",
                     "branch_pool_families", "branch_pool_literal", "branch_pool_obstruction",
                     "branch_pool_preserve", "branch_pool_reindex", "branch_pool_tasks"):
            self.check_missing_link("branch_pool_return", rule)

    def test_the_member_square_respects_and_is_forced_on_live_unions(self):
        for rule in ("branch_identify", "branch_product_congr"):
            self.check_missing_link("branch_pool_union", rule)
        for rule in ("branch_last", "branch_project", "branch_root_level"):
            self.check_missing_link("branch_pool_lower", rule)
        for rule in ("branch_pool_children", "branch_pool_lower"):
            self.check_missing_link("branch_pool_undo", rule)
        for rule in ("branch_add", "branch_erasure", "branch_pool_children", "branch_pool_lower",
                     "branch_pool_preserve", "branch_root_choice"):
            self.check_missing_link("branch_pool_symmetry", rule)

    def test_the_two_child_disjunction_cannot_be_one_product_entry(self):
        for rule in ("branch_identify", "branch_last", "branch_lower_stable", "branch_pool_children",
                     "branch_pool_lower", "branch_repeat_axis"):
            self.check_missing_link("branch_pool_entry", rule)
        for rule in ("branch_add", "branch_pool_cell", "branch_pool_children", "branch_pool_normal",
                     "branch_table_test"):
            self.check_missing_link("branch_pool_two", rule)

    def test_repeated_member_return_has_sharp_depth_on_arbitrary_marks(self):
        for rule in ("ad_right", "branch_leaf_row", "branch_pool_lower", "branch_power_cancel",
                     "branch_project", "branch_root_level", "rpow_induct"):
            self.check_missing_link("branch_pool_iterate", rule)
        for rule in ("branch_change", "branch_leaf", "branch_power_cancel", "branch_project",
                     "rpow_move", "rpow_succ", "views_product"):
            self.check_missing_link("branch_pool_follow", rule)
        for rule in ("branch_count", "branch_identify", "branch_index_level", "branch_last",
                     "branch_pool_follow", "branch_reparent", "branch_repeat_bound"):
            self.check_missing_link("branch_pool_minimum", rule)
        for rule in ("branch_pool_entry", "branch_pool_iterate", "branch_pool_minimum",
                     "branch_pool_symmetry", "branch_pool_two", "branch_pool_undo",
                     "branch_pool_union", "branch_repeat_axis"):
            self.check_missing_link("branch_pool_extension", rule)
        for name in ("branch_pool_normal", "branch_pool_cycle", "branch_pool_support",
                     "branch_pool_exact", "branch_pool_preserve", "branch_pool_literal",
                     "branch_pool_obstruction", "branch_pool_families", "branch_pool_return",
                     "branch_pool_two", "branch_pool_iterate", "branch_pool_extension"):
            self.check_missing_link("complexity_return", name)

    def test_pooled_observations_do_not_assume_selection(self):
        for name in ("branch_pool_normal", "branch_pool_literal", "branch_pool_live",
                     "branch_pool_reindex", "branch_pool_preserve"):
            key = check.NS + name
            for rule in ("branch_inquiry_filter", "branch_uniform_choice", "branch_source_supply"):
                edges = self.data[key][3] + [check.NS + rule]
                with self.assertRaisesRegex(ValueError, "Pooled observation"):
                    check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_pooled_results_remain_conclusions(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"respectsPools\s+memberSquare",
                            r"memberSteps\s+H\s+n\s+J",
                            r"lowerMarks\s+F\s+A\s+↔\s+raw",
                            r"invariantMarks\s+m\s+R\s+F",
                            r"poolTerm\s+d\s+R\s+W\s+→\s+poolForm",
                            r"poolBound\s+d\s+R\s+\(binary\s+d\s+R\)\s+h",
                            r"equal\s+\(bothChildren\s+m\s+R\s+F\)\s+\(bothChildren",
                            r"readsParents\s+d\s+R\s+C\s+\(childTests",
                            r"fixedLive\s+W\s+∨\s+∀",
                            r"poolTerm\s+m\s+R\s+W\s+∧\s+∀\s+\(F\s+:\s+\(X\s+→\s+X\s+→\s+Prop\)\s+→\s+Prop\),\s+oneSource",
                            r"parentCheck\s+d\s+R\s+m\s+S\s+V\s+j",
                            r"childDecide\s+d\s+R\s+m\s+S\s+V\s+h"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1, pattern)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_a_live_move_preserves_the_origin(self):
        for rule in ("ag_classify", "views_row", "views_transpose"):
            self.check_missing_link("branch_match_kind", rule)
        for rule in ("branch_examples",):
            self.check_missing_link("branch_match_thin", rule)
        for rule in ("branch_row_cases", "branch_second"):
            self.check_missing_link("branch_match_base", rule)

    def test_a_live_shift_preserves_the_two_static_cases(self):
        for rule in ("branch_match_kind", "views_reverse", "views_row", "views_transpose"):
            self.check_missing_link("branch_match_shift", rule)
        for rule in ("branch_match_kind",):
            self.check_missing_link("branch_match_transport", rule)
        for rule in ("branch_transport",):
            self.check_missing_link("branch_match_flip", rule)

    def test_two_distinct_members_leave_only_origin_matches(self):
        for rule in ("branch_included_rows",):
            self.check_missing_link("branch_match_image", rule)
        for rule in ("branch_match_image", "branch_match_thin"):
            self.check_missing_link("branch_match_left", rule)
        for rule in ("branch_pool_row",):
            self.check_missing_link("branch_match_right", rule)

    def test_products_close_before_asking_a_question(self):
        for rule in ("branch_match_left", "branch_match_right", "branch_match_shift",
                     "branch_match_transport", "branch_pool_shift", "branch_product_congr",
                     "views_product"):
            self.check_missing_link("branch_match_product", rule)
        for rule in ("branch_last", "branch_match_base", "branch_match_flip",
                     "branch_match_product"):
            self.check_missing_link("branch_match_form", rule)

    def test_the_middle_graph_and_its_uniqueness_test(self):
        for rule in ("ra_origin",):
            self.check_missing_link("branch_match_graph", rule)
        for rule in ("am_refl",):
            self.check_missing_link("branch_match_probe", rule)

    def test_a_repeated_row_match_distinguishes_multiple_parents(self):
        for rule in ("branch_identify", "branch_included_rows", "branch_last", "branch_match_graph"):
            self.check_missing_link("branch_match_signal", rule)
        for rule in ("branch_match_graph", "branch_match_signal", "branch_pool_children"):
            self.check_missing_link("branch_match_window", rule)

    def test_the_row_and_direction_tests_distinguish_absence(self):
        for rule in ("branch_add", "branch_cases", "branch_match_form", "branch_pool_cell",
                     "branch_pool_children", "branch_project", "branch_row"):
            self.check_missing_link("branch_match_literal", rule)
        for rule in ("branch_count", "branch_match_signal", "branch_pool_children",
                     "branch_uniform_choice"):
            self.check_missing_link("branch_match_presence", rule)

    def test_a_positive_route_has_a_common_leaf(self):
        for rule in ("branch_bounds", "branch_change", "branch_extend_support", "ro_trans",
                     "roc_next"):
            self.check_missing_link("branch_match_support", rule)
        for rule in ("branch_count", "branch_inquiry_range", "branch_match_literal",
                     "branch_match_support"):
            self.check_missing_link("branch_match_hidden", rule)

    def test_the_two_contained_levels_really_split_the_input(self):
        for rule in ("branch_change", "branch_identify", "branch_inquiry_level", "branch_last",
                     "branch_occurs"):
            self.check_missing_link("branch_match_half", rule)
        for rule in ("ad_right", "branch_exchange", "branch_orientation", "branch_power_cancel",
                     "branch_two_halves", "rpow_induct"):
            self.check_missing_link("branch_match_divide", rule)

    def test_a_supplied_answer_on_the_half_costs_one_test(self):
        for rule in ("branch_pool_children", "branch_pool_index"):
            self.check_missing_link("branch_match_mark", rule)
        for rule in ("branch_match_half", "branch_match_mark", "branch_match_unit"):
            self.check_missing_link("branch_match_check", rule)

    def test_the_upper_bounds_run_on_the_unaltered_input(self):
        for rule in ("branch_inquiry_parents", "branch_inquiry_supply", "branch_match_mark"):
            self.check_missing_link("branch_match_plan", rule)
        for rule in ("branch_change", "branch_count", "branch_inquiry_full", "branch_inquiry_omit",
                     "branch_match_plan", "branch_sparse_domain"):
            self.check_missing_link("branch_match_upper", rule)

    def test_the_lower_bounds_apply_to_adaptive_positive_paths(self):
        for rule in ("branch_match_hidden", "branch_match_upper", "branch_negate", "branch_omit",
                     "branch_size_mono", "branch_uniform_choice"):
            self.check_missing_link("branch_match_make", rule)
        for rule in ("branch_change", "branch_count", "branch_index_level", "branch_match_hidden",
                     "branch_match_upper", "branch_size_mono"):
            self.check_missing_link("branch_match_decide", rule)

    def test_doubling_the_successor_uses_the_same_budget_generators(self):
        for rule in ("branch_cut_successor", "branch_prefix_order", "branch_shift", "ro_total",
                     "ro_trans"):
            self.check_missing_link("branch_match_double", rule)
        for rule in ("branch_add", "rc_succ"):
            self.check_missing_link("branch_match_offer", rule)

    def test_the_level_and_family_comparisons_have_suppliers(self):
        for rule in ("branch_count", "branch_inquiry_predecessor", "branch_match_check",
                     "branch_match_decide", "branch_match_divide", "branch_match_make",
                     "branch_match_presence", "branch_match_unit"):
            self.check_missing_link("branch_match_law", rule)
        for rule in ("branch_bounds", "branch_count", "branch_inquiry_gap", "branch_match_check",
                     "branch_match_double", "branch_match_law", "branch_match_offer",
                     "branch_row_cases", "rc_injective", "rpow_congr"):
            self.check_missing_link("branch_match_gap", rule)
        for rule in ("branch_match_gap",):
            self.check_missing_link("branch_match_families", rule)
        for rule in ("branch_count", "branch_match_families", "branch_match_law",
                     "branch_match_literal", "branch_match_presence", "branch_pool_families"):
            self.check_missing_link("branch_match_return", rule)

    def test_all_row_matching_conclusions_reach_the_same_root(self):
        for rule in ("branch_match_base", "branch_match_check", "branch_match_decide",
                     "branch_match_divide", "branch_match_double", "branch_match_families",
                     "branch_match_flip", "branch_match_form", "branch_match_gap",
                     "branch_match_graph", "branch_match_half", "branch_match_hidden",
                     "branch_match_image", "branch_match_include", "branch_match_kind",
                     "branch_match_law", "branch_match_left", "branch_match_literal",
                     "branch_match_make", "branch_match_mark", "branch_match_offer",
                     "branch_match_plan", "branch_match_presence", "branch_match_probe",
                     "branch_match_product", "branch_match_return", "branch_match_right",
                     "branch_match_shift", "branch_match_signal", "branch_match_support",
                     "branch_match_thin", "branch_match_transport", "branch_match_unit",
                     "branch_match_upper", "branch_match_window"):
            self.check_missing_link("complexity_return", rule)

    def test_the_middle_graph_cannot_use_prior_search(self):
        for name in ("branch_match_image", "branch_match_shift", "branch_match_form",
                     "branch_match_graph", "branch_match_signal", "branch_match_literal",
                     "branch_match_window"):
            key = check.NS + name
            for rule in ("branch_inquiry_filter", "branch_uniform_choice", "branch_source_supply"):
                edges = self.data[key][3] + [check.NS + rule]
                with self.assertRaisesRegex(ValueError, "Row matching"):
                    check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_the_row_test_and_both_half_thresholds_are_conclusions(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"matchTerm\s+d\s+R\s+W\s+→\s+matchForm",
                            r"splitTests\s+d\s+R\s+\(binary\s+d\s+R\)",
                            r"matchTests\s+d\s+R\s+\(finds\s+d\s+R\)",
                            r"matchDecide\s+d\s+R\s+d\s+R\s+identityTask\s+e",
                            r"halves\s+d\s+R\s+b\s+S\s+T\s+∧\s+legal",
                            r"matchCheck\s+d\s+R\s+d\s+R\s+\(portion\s+b\s+S\)\s+e",
                            r"matchMake\s+d\s+R\s+d\s+R\s+\(portion\s+b\s+S\)\s+h\s+↔",
                            r"matchDecide\s+d\s+R\s+d\s+R\s+\(portion\s+b\s+S\)\s+h\s+↔",
                            r"move\s+\(bothChildren\s+m\s+R\s+F\)\s+e\s+z\s+↔",
                            r"P\s+matchCheck\s+∧",
                            r"P\s+matchMake\s+∧",
                            r"P\s+matchDecide\s*[\)∧]"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1, pattern)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_three_distinct_contacts_force_the_paired_row(self):
        for rule in ("an_fixed", "an_group", "branch_difference", "branch_entry", "branch_second"):
            self.check_missing_link("branch_twin_triple", rule)
        for rule in ("an_group", "branch_row_cases", "branch_unique"):
            self.check_missing_link("branch_twin_force", rule)
        for rule in ("branch_twin_force", "branch_twin_triple"):
            self.check_missing_link("branch_twin_include", rule)
        for rule in ("ag_classify", "branch_compact", "branch_twin_include", "views_equal"):
            self.check_missing_link("branch_twin_rows", rule)

    def test_forgetting_signs_preserves_directions(self):
        for rule in ("an_map", "branch_row_cases", "branch_twin_rows", "frame_direction"):
            self.check_missing_link("branch_twin_axis", rule)
        for rule in ("branch_compact", "views_through"):
            self.check_missing_link("branch_twin_symmetry", rule)
        for rule in ("an_fixed", "branch_compact", "branch_identify"):
            self.check_missing_link("branch_twin_apart", rule)
        for rule in ("branch_twin_rows",):
            self.check_missing_link("branch_twin_align", rule)

    def test_a_third_positive_column_is_necessary_and_sufficient(self):
        for rule in ("an_map", "branch_single", "branch_twin_align", "branch_twin_apart",
                     "branch_twin_rows", "branch_twin_symmetry", "frame_direction"):
            self.check_missing_link("branch_twin_pair", rule)
        for rule in ("branch_twin_align", "branch_twin_force", "branch_twin_rows",
                     "branch_twin_symmetry"):
            self.check_missing_link("branch_twin_three", rule)
        for rule in ("branch_twin_align", "branch_twin_apart", "branch_twin_pair",
                     "branch_twin_rows", "branch_twin_triple"):
            self.check_missing_link("branch_twin_extend", rule)
        for rule in ("branch_twin_extend", "branch_twin_three", "views_row", "views_transpose"):
            self.check_missing_link("branch_twin_witness", rule)

    def test_the_joint_reference_is_forced_by_views_and_inclusion(self):
        for rule in ("branch_compact", "views_through"):
            self.check_missing_link("branch_twin_transport", rule)
        for rule in ("branch_commute", "branch_compact", "branch_twin_axis", "branch_twin_symmetry",
                     "branch_twin_transport", "views_commute_iff", "views_paired", "views_table"):
            self.check_missing_link("branch_twin_views", rule)
        for rule in ("branch_compact", "branch_twin_include", "branch_twin_rows",
                     "branch_twin_views", "views_congr", "views_row"):
            self.check_missing_link("branch_twin_reference", rule)

    def test_the_input_correspondence_respects_both_products_and_reversal(self):
        for rule in ("branch_twin_transport", "branch_twin_views", "views_through"):
            self.check_missing_link("branch_twin_product", rule)
        for rule in ("branch_product_congr", "branch_product_square", "branch_twin_product",
                     "branch_twin_views", "views_product"):
            self.check_missing_link("branch_twin_multiply", rule)
        for rule in ("branch_commute", "branch_compact", "branch_product_congr",
                     "branch_trace_reverse", "branch_transport"):
            self.check_missing_link("branch_twin_flip", rule)

    def test_the_copied_input_already_represents_the_parent(self):
        for rule in ("branch_cover", "branch_exchange", "branch_identify", "branch_orientation",
                     "views_product"):
            self.check_missing_link("branch_twin_members", rule)
        for rule in ("branch_change", "branch_count", "branch_identify", "branch_project",
                     "branch_sparse_native", "branch_twin_members"):
            self.check_missing_link("branch_twin_input", rule)
        for rule in ("branch_identify", "branch_product_congr", "branch_twin_members"):
            self.check_missing_link("branch_twin_pin", rule)
        for rule in ("branch_cell", "branch_identify", "branch_orientation", "branch_repeat_axis",
                     "branch_twin_members", "branch_twin_pin"):
            self.check_missing_link("branch_twin_cells", rule)
        for rule in ("branch_twin_cells", "branch_twin_members"):
            self.check_missing_link("branch_twin_total", rule)

    def test_each_recovered_count_gives_the_correct_iteration(self):
        for rule in ("rc_induct", "rc_null", "rc_succ"):
            self.check_missing_link("branch_twin_steps", rule)
        for rule in ("branch_product_congr", "branch_source_chain", "branch_twin_change",
                     "branch_twin_members", "branch_twin_multiply", "rpow_move", "views_through"):
            self.check_missing_link("branch_twin_chain", rule)
        for rule in ("branch_sparse_native", "branch_twin_cells", "branch_twin_chain",
                     "branch_twin_input", "branch_twin_steps"):
            self.check_missing_link("branch_twin_stage", rule)
        for rule in ("branch_twin_stage",):
            self.check_missing_link("branch_twin_path", rule)

    def test_a_single_cell_for_an_entire_level_has_a_forced_height(self):
        for rule in ("branch_source_axis", "branch_source_height", "branch_source_normal",
                     "branch_source_sign", "branch_twin_cells", "branch_twin_chain",
                     "branch_twin_steps", "branch_twin_total", "rpow_count", "rpow_move",
                     "rpow_total"):
            self.check_missing_link("branch_twin_height", rule)

    def test_all_record_questions_are_definite_and_the_width_is_sharp(self):
        for rule in ("branch_cases", "branch_change", "branch_source_chain", "branch_sparse_native",
                     "branch_twin_cells", "branch_twin_chain", "branch_twin_input",
                     "branch_twin_steps"):
            self.check_missing_link("branch_twin_certain", rule)
        for rule in ("branch_source_need", "branch_source_supply", "branch_source_width",
                     "branch_twin_certain", "branch_twin_forget", "branch_twin_path", "rc_succ",
                     "rpow_count"):
            self.check_missing_link("branch_twin_exact", rule)

    def test_a_half_has_a_direct_reading_on_the_copied_input(self):
        for rule in ("branch_source_axis", "branch_source_part", "branch_twin_stage"):
            self.check_missing_link("branch_twin_part", rule)
        for rule in ("branch_match_law", "branch_match_unit", "branch_twin_part"):
            self.check_missing_link("branch_twin_half", rule)

    def test_both_family_results_concern_the_same_copied_records(self):
        for rule in ("branch_source_tasks", "branch_twin_path"):
            self.check_missing_link("branch_twin_tasks", rule)
        for rule in ("branch_inquiry_size", "branch_twin_tasks", "rc_succ", "rpow_count"):
            self.check_missing_link("branch_twin_families", rule)
        for rule in ("branch_identify", "branch_inquiry_size", "branch_match_families",
                     "branch_sparse_native", "branch_twin_exact", "branch_twin_families",
                     "branch_twin_input", "branch_twin_reference", "branch_twin_tasks"):
            self.check_missing_link("branch_twin_return", rule)

    def test_all_paired_reference_conclusions_reach_the_same_root(self):
        for rule in ("branch_twin_align", "branch_twin_apart", "branch_twin_axis",
                     "branch_twin_cells", "branch_twin_certain", "branch_twin_chain",
                     "branch_twin_change", "branch_twin_exact", "branch_twin_extend",
                     "branch_twin_families", "branch_twin_flip", "branch_twin_force",
                     "branch_twin_forget", "branch_twin_half", "branch_twin_height",
                     "branch_twin_include", "branch_twin_input", "branch_twin_members",
                     "branch_twin_multiply", "branch_twin_pair", "branch_twin_part",
                     "branch_twin_path", "branch_twin_pin", "branch_twin_product",
                     "branch_twin_reference", "branch_twin_return", "branch_twin_rows",
                     "branch_twin_stage", "branch_twin_steps", "branch_twin_symmetry",
                     "branch_twin_tasks", "branch_twin_three", "branch_twin_total",
                     "branch_twin_transport", "branch_twin_triple", "branch_twin_views",
                     "branch_twin_witness"):
            self.check_missing_link("complexity_return", rule)

    def test_joint_reference_and_three_contacts_do_not_consume_a_search(self):
        for name in ("branch_twin_reference", "branch_twin_witness", "branch_twin_product",
                     "branch_twin_chain", "branch_twin_cells", "branch_twin_total"):
            key = check.NS + name
            for rule in ("branch_uniform_choice", "branch_pool_undo", "branch_twin_tasks"):
                edges = self.data[key][3] + [check.NS + rule]
                with self.assertRaisesRegex(ValueError, "Paired reference"):
                    check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_paired_comparisons_are_conclusions_of_both_roots(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"SameRow\s+gate\s+x\s+y\s+↔",
                            r"SameViews\s+B\s+\(twin\s+U\)\s+↔\s+equal\s+B\s+gate",
                            r"ReadThrough\s+gate\s+A\s+B\s+i\s+j\s+↔",
                            r"represents\s+\(raw\s+d\s+R\s+F\)\s+\(bothChildren",
                            r"represents\s+\(atStage\s+t\s+h\s+A\)\s+\(J\s+B\)",
                            r"twinSteps\s+h\s+J\s+∧",
                            r"labelsHere\s+d\s+R\s+L\s+↔\s+twinRoute",
                            r"twinRoute\s+d\s+R\s+j\s+\(appears\s+d\s+R\)",
                            r"twinReading\s+d\s+R\s+j\s+fun\s+F\s+=>\s+finds\s+d\s+R\s+\(portion",
                            r"byDepth\s+twinCheck",
                            r"byDepth\s+twinMake",
                            r"byDepth\s+twinDecide"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1, pattern)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_each_stage_is_the_union_of_its_marked_parts(self):
        for rule in ("branch_change", "branch_identify", "branch_last", "branch_leaf",
                     "branch_level_move", "branch_nested", "branch_sparse_native", "rpow_congr"):
            self.check_missing_link("branch_reach_projection", rule)
        for rule in ("branch_last", "branch_nested", "branch_twin_part"):
            self.check_missing_link("branch_reach_mark", rule)
        for rule in ("branch_count", "branch_pool_cell", "branch_reach_mark",
                     "branch_reach_projection", "branch_reparent", "branch_twin_cells",
                     "branch_twin_chain", "branch_twin_input"):
            self.check_missing_link("branch_reach_cell", rule)

    def test_earlier_questions_can_only_detect_one_fixed_part(self):
        for rule in ("rc_add_zero", "rc_cases", "rc_distance", "roc_gap", "roc_live"):
            self.check_missing_link("branch_reach_distance", rule)
        for rule in ("an_group", "branch_count", "branch_index_level", "rc_null", "roc_gap"):
            self.check_missing_link("branch_reach_inhabited", rule)
        for rule in ("an_group", "branch_add", "branch_nested", "branch_reach_cell",
                     "branch_reach_distance", "branch_reach_inhabited", "rpow_count", "rpow_total"):
            self.check_missing_link("branch_reach_local", rule)
        for rule in ("branch_twin_certain",):
            self.check_missing_link("branch_reach_certain", rule)

    def test_a_negative_prefix_leaves_a_single_common_continuation(self):
        for rule in ("an_group", "branch_bounds", "branch_change", "branch_extend_support",
                     "rc_add_step", "rc_add_zero", "rc_cases", "rc_injective"):
            self.check_missing_link("branch_reach_residual", rule)
        for rule in ("branch_count", "branch_index_level", "branch_negate", "branch_size_mono",
                     "branch_uniform_choice", "ro_total"):
            self.check_missing_link("branch_reach_avoid", rule)
        for rule in ("branch_leaf", "branch_reach_avoid", "branch_reach_local",
                     "branch_reach_residual", "branch_source_record", "branch_source_reflect"):
            self.check_missing_link("branch_reach_late", rule)
        for rule in ("roc_live",):
            self.check_missing_link("branch_reach_constant", rule)

    def test_lower_bounds_apply_to_adaptive_paths_in_any_order(self):
        for rule in ("an_group", "branch_last", "branch_nested", "branch_reach_constant",
                     "branch_reach_inhabited", "branch_reach_late", "branch_source_record",
                     "rc_null"):
            self.check_missing_link("branch_reach_need", rule)
        for rule in ("an_group", "branch_count", "branch_inquiry_next", "branch_inquiry_size",
                     "branch_last", "branch_level_move", "branch_lower", "branch_nested",
                     "branch_prefix_order", "branch_reach_certain", "branch_reach_distance",
                     "branch_reach_late", "branch_source_capacity", "branch_source_lower",
                     "branch_source_record", "branch_source_reflect", "roc_next", "rpow_congr",
                     "rpow_count", "views_self"):
            self.check_missing_link("branch_reach_lower", rule)

    def test_one_scan_covers_every_part_and_the_blank_case(self):
        for rule in ("branch_bounds", "branch_cut_successor", "branch_inquiry_next", "rc_cases",
                     "ro_strict"):
            self.check_missing_link("branch_reach_pad", rule)
        for rule in ("branch_gate", "branch_reach_certain"):
            self.check_missing_link("branch_reach_join", rule)
        for rule in ("an_group", "branch_add", "branch_bounds", "branch_count_row", "branch_delete",
                     "branch_lower", "branch_reach_join", "branch_reach_mark", "branch_reach_pad",
                     "branch_reparent", "branch_table_test", "rc_add_step", "rc_induct",
                     "rc_injective", "rc_null", "rc_succ", "ro_strict", "roc_next", "rpow_count"):
            self.check_missing_link("branch_reach_scan", rule)
        for rule in ("branch_count", "branch_index_level", "branch_inquiry_next", "branch_last",
                     "branch_nested", "branch_reach_scan", "branch_source_descend",
                     "branch_source_labels", "branch_twin_path", "ro_strict", "rpow_count"):
            self.check_missing_link("branch_reach_upper", rule)

    def test_the_presence_and_recovery_bounds_are_attained(self):
        for rule in ("an_group", "branch_count", "branch_index_level", "branch_nested",
                     "branch_reach_need", "branch_reach_scan", "rc_null"):
            self.check_missing_link("branch_reach_presence", rule)
        for rule in ("an_group", "branch_add", "branch_count", "branch_reach_certain",
                     "branch_reach_lower", "branch_reach_upper", "branch_source_need",
                     "branch_twin_exact", "rpow_count"):
            self.check_missing_link("branch_reach_exact", rule)

    def test_one_question_checks_a_parent_at_any_cut(self):
        for rule in ("an_group", "branch_bounds", "branch_last", "branch_leaf", "branch_reach_mark",
                     "rpow_zero"):
            self.check_missing_link("branch_reach_single", rule)
        for rule in ("an_group", "branch_reach_join", "branch_reach_single", "rc_null"):
            self.check_missing_link("branch_reach_check", rule)

    def test_a_default_candidate_saves_exactly_one_question(self):
        for rule in ("branch_change", "branch_last", "branch_reach_certain", "branch_reach_join",
                     "branch_reach_single", "branch_source_capacity", "branch_source_record",
                     "branch_sparse_domain", "rpow_total", "views_self"):
            self.check_missing_link("branch_reach_extra", rule)
        for rule in ("an_group", "branch_exchange", "branch_inquiry_next", "branch_leaf_row",
                     "branch_orientation", "branch_power_cancel", "branch_reach_join",
                     "branch_twin_part", "branch_two_halves", "rc_null", "ro_strict", "rpow_count",
                     "rpow_induct"):
            self.check_missing_link("branch_reach_pick", rule)
        for rule in ("branch_last", "branch_nested", "branch_omit", "branch_reach_inhabited",
                     "branch_reach_pick", "branch_reach_scan", "branch_reparent",
                     "branch_table_test", "rc_injective", "rpow_count"):
            self.check_missing_link("branch_reach_make", rule)
        for rule in ("an_group", "branch_add", "branch_prefix_order", "branch_reach_exact",
                     "branch_reach_extra", "branch_reach_make", "branch_reach_pad",
                     "branch_reach_presence", "rc_add_step", "rc_null", "rc_succ", "rpow_count"):
            self.check_missing_link("branch_reach_sharp", rule)

    def test_the_bounds_cover_all_requests_and_the_reverse_transfer(self):
        for rule in ("branch_inquiry_answers", "branch_reach_upper"):
            self.check_missing_link("branch_reach_tasks", rule)
        for rule in ("branch_reach_need", "branch_uniform_choice"):
            self.check_missing_link("branch_reach_dual", rule)

    def test_one_polynomial_must_cover_the_remaining_parts(self):
        for rule in ("branch_bounds", "branch_depth_order", "branch_reach_distance",
                     "branch_scale_widen", "ro_strict", "rpow_count", "rpow_total"):
            self.check_missing_link("branch_reach_cut", rule)
        for rule in ("an_group", "rc_null", "rc_succ"):
            self.check_missing_link("branch_reach_unit", rule)
        for rule in ("an_group", "branch_add", "branch_count", "branch_inquiry_extra",
                     "branch_inquiry_unit", "branch_lower", "branch_reach_check",
                     "branch_reach_cut", "branch_reach_dual", "branch_reach_extra",
                     "branch_reach_lower", "branch_reach_need", "branch_scale_widen", "rc_null",
                     "rc_succ", "rpow_count", "views_self"):
            self.check_missing_link("branch_reach_necessary", rule)
        for rule in ("an_group", "branch_add", "branch_count", "branch_inquiry_size",
                     "branch_prefix_order", "branch_reach_pad", "branch_reach_tasks",
                     "branch_scale_widen", "rc_succ", "roc_next", "rpow_count"):
            self.check_missing_link("branch_reach_allowance", rule)
        for rule in ("branch_reach_allowance", "branch_reach_necessary", "branch_reach_unit"):
            self.check_missing_link("branch_reach_families", rule)

    def test_the_first_half_and_the_entire_height_give_different_transfers(self):
        for rule in ("branch_bounds", "branch_count", "branch_depth_order",
                     "branch_inquiry_polynomial", "branch_inquiry_predecessor",
                     "branch_scale_bound", "branch_scale_combine", "branch_scale_gap",
                     "branch_scale_widen", "rc_succ", "roc_next", "rpow_add_iff", "rpow_count",
                     "rpow_total"):
            self.check_missing_link("branch_reach_half", rule)
        for rule in ("an_group", "branch_bounds", "branch_reach_cut", "rc_null", "rc_succ",
                     "ro_strict", "rpow_count", "rpow_zero"):
            self.check_missing_link("branch_reach_full", rule)
        for rule in ("branch_reach_allowance", "branch_reach_families", "branch_reach_full",
                     "branch_reach_half", "branch_reach_necessary", "branch_reach_unit"):
            self.check_missing_link("branch_reach_return", rule)

    def test_all_stage_cost_conclusions_reach_the_same_root(self):
        for rule in ("branch_reach_allowance", "branch_reach_avoid", "branch_reach_cell",
                     "branch_reach_certain", "branch_reach_check", "branch_reach_constant",
                     "branch_reach_cut", "branch_reach_distance", "branch_reach_dual",
                     "branch_reach_exact", "branch_reach_extra", "branch_reach_families",
                     "branch_reach_full", "branch_reach_half", "branch_reach_inhabited",
                     "branch_reach_join", "branch_reach_late", "branch_reach_local",
                     "branch_reach_lower", "branch_reach_make", "branch_reach_mark",
                     "branch_reach_necessary", "branch_reach_need", "branch_reach_pad",
                     "branch_reach_pick", "branch_reach_presence", "branch_reach_projection",
                     "branch_reach_residual", "branch_reach_return", "branch_reach_scan",
                     "branch_reach_sharp", "branch_reach_single", "branch_reach_tasks",
                     "branch_reach_unit", "branch_reach_upper"):
            self.check_missing_link("complexity_return", rule)

    def test_stage_lower_bounds_do_not_consume_the_scanning_route(self):
        for name in ("branch_reach_local", "branch_reach_residual", "branch_reach_late",
                     "branch_reach_need", "branch_reach_lower", "branch_reach_half"):
            key = check.NS + name
            for rule in ("branch_reach_scan", "branch_reach_upper", "branch_reach_make"):
                edges = self.data[key][3] + [check.NS + rule]
                with self.assertRaisesRegex(ValueError, "Stage lower bound"):
                    check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_stage_thresholds_are_conclusions_of_both_roots(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"partMark\s+d\s+R\s+b\s+F",
                            r"throughStage\s+d\s+R\s+h\s+B",
                            r"residue\s+b\s+H\s+F",
                            r"stageCost\s+d\s+R\s+h\s+q\s+\(markedBit",
                            r"stageCost\s+d\s+R\s+h\s+i\s+\(appears",
                            r"stagedMake\s+h\s+d\s+R\s+d\s+R\s+identityTask\s+k",
                            r"stagedDecide\s+h\s+d\s+R\s+d\s+R\s+identityTask\s+k",
                            r"stageRoom\s+t\s+C\s+\(computed",
                            r"stageSame\s+t\s+\(firstHalf",
                            r"stageSame\s+t\s+everyStage"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1, pattern)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_small_adaptive_routes_at_every_cut(self):
        # Independent finite check of the group interpretation, outside the Lean tree.
        # Each bit denotes one possible record. The last bit represents the blank.
        from functools import lru_cache

        for n in range(4):
            parents = 1 << n
            blank = 1 << parents
            questions = []
            for h in range(n + 1):
                width = 1 << h
                questions.extend(((1 << width) - 1) << start
                                 for start in range(0, parents, width))

                @lru_cache(None)
                def depth(records, task):
                    live = records & (blank - 1)
                    if task == "presence" and (not live or not records & blank):
                        return 0
                    if task == "candidate" and not live & (live - 1):
                        return 0
                    if not records & (records - 1):
                        return 0
                    return 1 + min(max(depth(records & q, task), depth(records & ~q, task))
                                   for q in questions if records & q and records & ~q)

                groups = parents // width
                actual = tuple(depth(2 * blank - 1, task)
                               for task in ("presence", "candidate", "record"))
                self.assertEqual(actual, (groups, groups + h - 1, groups + h), (n, h))


    def test_represented_contacts_fix_the_original_and_respect_row_names(self):
        for rule in ("branch_twin_change", "branch_twin_members", "branch_twin_pin"):
            self.check_missing_link("branch_relay_cell", rule)
        for rule in ("branch_twin_cells",):
            self.check_missing_link("branch_relay_same", rule)
        for rule in ("branch_twin_views",):
            self.check_missing_link("branch_relay_shift", rule)
        for rule in ("branch_relay_shift",):
            self.check_missing_link("branch_relay_rows", rule)

    def test_two_intermediate_rows_are_forced_by_one_active_entry(self):
        for rule in ("branch_relay_cell", "branch_relay_same"):
            self.check_missing_link("branch_relay_test", rule)
        for rule in ("branch_relay_cell", "branch_relay_same", "branch_relay_shift",
                     "branch_relay_test", "branch_twin_multiply", "branch_twin_total"):
            self.check_missing_link("branch_relay_step", rule)
        for rule in ("branch_cover", "branch_exchange", "branch_orientation", "branch_relay_cell",
                     "branch_relay_shift", "branch_relay_step", "branch_relay_test"):
            self.check_missing_link("branch_relay_two", rule)

    def test_walks_recover_the_level_and_read_each_active_entry(self):
        for rule in ("branch_front", "branch_leaf", "branch_leaf_row", "branch_power_cancel",
                     "branch_relay_cell", "branch_relay_rows", "branch_relay_step"):
            self.check_missing_link("branch_relay_walk", rule)
        for rule in ("branch_orientation", "branch_repeat_axis"):
            self.check_missing_link("branch_relay_active", rule)
        for rule in ("branch_leaf", "branch_level_move", "branch_relay_cell", "branch_relay_same",
                     "branch_source_axis", "branch_twin_chain"):
            self.check_missing_link("branch_relay_read", rule)

    def test_the_endpoint_count_and_cover_follow_from_the_walk_and_contacts(self):
        for rule in ("branch_index_level", "branch_relay_cell", "branch_relay_walk"):
            self.check_missing_link("branch_relay_count", rule)
        for rule in ("branch_count", "branch_distinct_images", "branch_index_level", "branch_last",
                     "branch_relay_cell", "branch_relay_read", "branch_size_mono",
                     "branch_table_test", "branch_twin_total", "branch_wire_select"):
            self.check_missing_link("branch_relay_cover", rule)
        for rule in ("branch_change", "branch_relay_cell", "branch_relay_read", "branch_relay_same",
                     "branch_relay_walk"):
            self.check_missing_link("branch_relay_unfold", rule)

    def test_the_root_and_three_contacts_prepare_both_row_tests(self):
        for rule in ("branch_relay_test", "branch_twin_extend", "branch_twin_views"):
            self.check_missing_link("branch_relay_triple", rule)
        for rule in ("branch_relay_same", "branch_twin_multiply", "branch_twin_transport",
                     "branch_twin_views"):
            self.check_missing_link("branch_relay_root", rule)
        for rule in ("branch_relay_shift", "branch_relay_test", "branch_relay_two",
                     "branch_twin_multiply"):
            self.check_missing_link("branch_relay_pair", rule)
        for rule in ("branch_cell", "branch_exchange", "branch_orientation", "branch_relay_pair",
                     "branch_relay_root", "branch_relay_step", "branch_twin_members",
                     "branch_twin_multiply"):
            self.check_missing_link("branch_relay_prepare", rule)

    def test_endpoint_width_and_the_supplied_column_use_the_same_rows(self):
        for rule in ("branch_relay_count", "branch_scale_encode"):
            self.check_missing_link("branch_relay_width", rule)
        for rule in ("branch_cases", "branch_relay_same", "branch_twin_cells",
                     "branch_twin_members"):
            self.check_missing_link("branch_relay_literal", rule)
        for rule in ("branch_relay_count", "branch_relay_literal", "branch_relay_rows",
                     "branch_relay_unfold"):
            self.check_missing_link("branch_relay_supply", rule)

    def test_a_blank_answer_requires_a_definite_cover_of_all_contacts(self):
        for rule in ("branch_bounds", "branch_cut_successor", "branch_relay_literal"):
            self.check_missing_link("branch_relay_definite", rule)
        for rule in ("branch_relay_cover", "branch_relay_definite"):
            self.check_missing_link("branch_relay_silent", rule)
        for rule in ("branch_product_congr", "branch_relay_active", "branch_relay_cell",
                     "branch_relay_literal", "branch_relay_same"):
            self.check_missing_link("branch_relay_stable", rule)
        for rule in ("branch_relay_blank", "branch_relay_silent", "branch_relay_steps",
                     "branch_relay_supply"):
            self.check_missing_link("branch_relay_exact", rule)

    def test_all_structural_row_contact_results_reach_the_same_root(self):
        for rule in ("branch_relay_active", "branch_relay_blank", "branch_relay_cell",
                     "branch_relay_count", "branch_relay_cover", "branch_relay_definite",
                     "branch_relay_exact", "branch_relay_literal", "branch_relay_pair",
                     "branch_relay_prepare", "branch_relay_read", "branch_relay_root",
                     "branch_relay_rows", "branch_relay_same", "branch_relay_shift",
                     "branch_relay_silent", "branch_relay_stable", "branch_relay_step",
                     "branch_relay_steps", "branch_relay_supply", "branch_relay_test",
                     "branch_relay_triple", "branch_relay_two", "branch_relay_unfold",
                     "branch_relay_walk", "branch_relay_width"):
            self.check_missing_link("complexity_return", rule)

    def test_row_contact_lower_bounds_do_not_consume_the_supplied_list(self):
        supplied = check.NS + "branch_relay_supply"
        for name in ("branch_relay_step", "branch_relay_test", "branch_relay_prepare",
                     "branch_relay_walk", "branch_relay_count", "branch_relay_cover",
                     "branch_relay_silent"):
            with self.subTest(theorem=name):
                key = check.NS + name
                self.assertNotIn(supplied, self.data[key][3])
                edges = self.data[key][3] + [supplied]
                with self.assertRaisesRegex(ValueError, r"Row contact bound uses a supplied list in branch_relay_\w+$"):
                    check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_row_contacts_and_the_blank_bound_remain_conclusions_of_both_roots(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"atGate\s+A\s+i\s+j\s+↔\s+equal\s+R\s+A",
                            r"gateMatch\s+B\s+i\s+j\s+z\s+↔\s+B\s+z\s+j",
                            r"gateStep\s+i\s+j\s+z\s+↔\s+[\w.]*SameRow\s+gate\s+x\s+z",
                            r"endRows\s+d\s+R\s+W\s+i\s+j",
                            r"indexedGate\s+d\s+\(W\s+i\s+j\)",
                            r"W\s+i\s+j\s+z\s+∧\s+B\s+z\s+j",
                            r"width\s+t\s+\(injects\s+\(gateNames\s+W\s+i\s+j\)\)\s+n",
                            r"J\s+B\s+i\s+j\s+↔\s+rawHit\s+d\s+H\s+B",
                            r"quietAt\s+k\s+H\s+J\s+i\s+j\s+↔\s+fixesCell",
                            r"fixesCell\s+d\s+H\s+J\s+i\s+j\s+B",
                            r"fixesCell\s+k\s+H\s+J\s+i\s+j\s+repBlank\s+→\s+¬\s*[\w.]*ro_less"):
                changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                self.assertEqual(count, 1, pattern)
                with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                    check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_row_matching_and_minimal_blank_contact_lists(self):
        # A finite illustration of the contact comparison, outside the proof.
        # Each opposite pair has two names. Compare entire rows literally.
        from itertools import combinations

        names = range(16)
        gate = tuple(frozenset((i, (i + 8) % 16)) for i in names)
        tables = [tuple(gate[(i + a) % 16] for i in names) for a in range(8)]
        tables.append(tuple(frozenset() for _ in names))

        def square(table):
            return tuple(frozenset(j for z in names if row == gate[z] for j in table[z])
                         for row in table)

        def contacts(i, j):
            return frozenset(a for a, table in enumerate(tables) if j in table[i])

        # Aliases, repeated cells and changes of column give no new signatures.
        signatures = {contacts(i, j) for i in names for j in names}
        self.assertEqual(signatures, {frozenset([a]) for a in range(8)})
        covers = [set().union(*cells) for k in range(len(signatures) + 1)
                  for cells in combinations(signatures, k)]
        stage = tables
        endpoints = {0}
        for height in range(4):
            hits = {a for a, table in enumerate(stage) if 0 in table[0]}
            self.assertNotIn(8, hits)
            self.assertEqual(len({gate[x] for x in endpoints}), 2 ** height)
            for a, table in enumerate(tables):
                positive = {gate[x] for x in endpoints if 0 in table[x]}
                self.assertEqual(len(positive), int(a in hits))
            self.assertEqual(min(len(c) for c in covers if hits <= c), 2 ** height)
            endpoints = {z for x in endpoints for table in tables for z in names
                         if table[x] == gate[z] and 0 in table[z]}
            stage = [square(table) for table in stage]

    def test_one_raw_contact_identifies_the_source_and_reads_a_parent(self):
        for rule in ("branch_add",):
            self.check_missing_link("branch_foot_product", rule)
        for rule in ("branch_identify", "branch_last", "branch_relay_cell", "branch_twin_input"):
            self.check_missing_link("branch_foot_shared", rule)
        for rule in ("branch_last", "branch_relay_active", "branch_relay_cell",
                     "branch_relay_literal", "branch_sparse_native", "branch_twin_input"):
            self.check_missing_link("branch_foot_input", rule)

    def test_blank_support_and_raw_inquiries_determine_each_other(self):
        for rule in ("branch_add", "branch_bounds", "branch_cut_successor", "branch_foot_shared",
                     "branch_lower", "branch_reach_join", "branch_reach_pad",
                     "branch_relay_literal", "branch_twin_input"):
            self.check_missing_link("branch_foot_prefix", rule)
        for rule in ("branch_relay_blank", "branch_relay_exact", "branch_relay_prepare",
                     "branch_sparse_domain", "branch_twin_certain", "branch_twin_chain",
                     "branch_twin_input"):
            self.check_missing_link("branch_foot_stage", rule)
        for rule in ("branch_bounds", "branch_cut_successor", "branch_inquiry_next",
                     "branch_relay_same", "branch_sparse_domain", "branch_twin_input"):
            self.check_missing_link("branch_foot_reverse", rule)
        for rule in ("branch_foot_reverse", "branch_reach_certain", "branch_source_need",
                     "branch_sparse_domain"):
            self.check_missing_link("branch_foot_bit", rule)
        for rule in ("branch_foot_prefix", "branch_foot_reverse", "branch_reach_certain",
                     "branch_source_need", "branch_sparse_domain"):
            self.check_missing_link("branch_foot_value", rule)
        for rule in ("branch_foot_bit", "branch_foot_value"):
            self.check_missing_link("branch_foot_reading", rule)

    def test_simulation_multiplies_the_question_and_contact_counts(self):
        for rule in ("branch_foot_prefix",):
            self.check_missing_link("branch_foot_continue", rule)
        for rule in ("branch_foot_continue", "branch_foot_product", "branch_sparse_domain"):
            self.check_missing_link("branch_foot_simulate", rule)
        for rule in ("branch_foot_simulate",):
            self.check_missing_link("branch_foot_transfer", rule)
        for rule in ("branch_foot_transfer", "branch_reach_sharp"):
            self.check_missing_link("branch_foot_need", rule)
        for rule in ("branch_foot_input", "branch_foot_need", "branch_foot_product",
                     "branch_inquiry_polynomial", "branch_inquiry_predecessor", "branch_match_unit",
                     "branch_scale_bound", "branch_scale_combine", "branch_scale_gap"):
            self.check_missing_link("branch_foot_family", rule)

    def test_squaring_a_generated_budget_preserves_the_family_comparison(self):
        for rule in ("branch_bounds", "branch_foot_reading", "branch_lower", "branch_match_unit",
                     "branch_reach_certain", "branch_reach_pad"):
            self.check_missing_link("branch_foot_embed", rule)
        for rule in ("branch_foot_budget", "branch_foot_embed", "branch_foot_product",
                     "branch_foot_transfer"):
            self.check_missing_link("branch_foot_compare", rule)

    def test_the_changed_parents_count_the_required_raw_contacts(self):
        for rule in ("branch_inquiry_exact", "branch_last", "branch_leaf", "branch_reach_certain",
                     "branch_reach_local", "branch_reach_single", "branch_sparse_domain"):
            self.check_missing_link("branch_foot_parents", rule)
        for rule in ("branch_change", "branch_count", "branch_index_level", "branch_span_subset",
                     "branch_sparse_domain"):
            self.check_missing_link("branch_foot_changes", rule)
        for rule in ("branch_foot_changes", "branch_foot_parents", "branch_foot_reading",
                     "branch_pool_count", "branch_size_mono", "branch_sparse_domain"):
            self.check_missing_link("branch_foot_score", rule)

    def test_one_default_and_its_exceptions_characterize_construction(self):
        for rule in ("branch_height_definite", "branch_uniform_choice"):
            self.check_missing_link("branch_foot_valid", rule)
        for rule in ("branch_change", "branch_foot_parents", "branch_foot_reading",
                     "branch_foot_reverse", "branch_foot_valid", "branch_inquiry_answers",
                     "branch_source_labels", "branch_sparse_domain"):
            self.check_missing_link("branch_foot_default", rule)
        for rule in ("branch_foot_changes", "branch_foot_score"):
            self.check_missing_link("branch_foot_limit", rule)
        for rule in ("branch_foot_default", "branch_foot_limit", "branch_foot_valid"):
            self.check_missing_link("branch_foot_tasks", rule)

    def test_intrinsic_counts_recover_the_family_comparison(self):
        for rule in ("branch_foot_compare", "branch_foot_tasks"):
            self.check_missing_link("branch_foot_intrinsic", rule)
        for rule in ("branch_foot_family", "branch_foot_intrinsic", "branch_reach_return"):
            self.check_missing_link("branch_foot_return", rule)

    def test_all_blank_support_results_reach_the_same_root(self):
        for rule in ("branch_foot_bit", "branch_foot_budget", "branch_foot_changes",
                     "branch_foot_compare", "branch_foot_continue", "branch_foot_default",
                     "branch_foot_embed", "branch_foot_family", "branch_foot_input",
                     "branch_foot_intrinsic", "branch_foot_limit", "branch_foot_need",
                     "branch_foot_parents", "branch_foot_prefix", "branch_foot_product",
                     "branch_foot_reading", "branch_foot_return", "branch_foot_reverse",
                     "branch_foot_score", "branch_foot_shared", "branch_foot_simulate",
                     "branch_foot_stage", "branch_foot_tasks", "branch_foot_transfer",
                     "branch_foot_valid", "branch_foot_value"):
            self.check_missing_link("complexity_return", rule)

    def test_blank_support_arguments_cannot_use_family_conclusions(self):
        for name in ("branch_foot_reverse", "branch_foot_continue", "branch_foot_simulate",
                     "branch_foot_score", "branch_foot_default", "branch_foot_tasks"):
            key = check.NS + name
            for other in ("branch_foot_family", "branch_foot_return", "branch_reach_return",
                          "branch_reach_full"):
                with self.subTest(theorem=name, excluded=other):
                    excluded = check.NS + other
                    self.assertNotIn(excluded, self.data[key][3])
                    edges = self.data[key][3] + [excluded]
                    message = "Blank support argument uses a family conclusion in " + name + "$"
                    with self.assertRaisesRegex(ValueError, message):
                        check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_blank_support_and_changed_parent_counts_are_conclusions_of_both_roots(self):
        for root in (check.ENTRY, check.MODEL):
            for pattern in (r"\brc_count\s+Q\s+e\s+o\s+k\s+∧\s+[\w.]*am_mul\s+Q\s+e\s+o\s+i\s+b\s+k",
                            r"bothChildren\s+m\s+R\s+G\s+x\s+y\s+→\s+sameOn\s+d\s+R\s+F\s+G",
                            r"level\s+d\s+R\s+A\s+→\s+nearBlank\s+d\s+R\s+e\b",
                            r"rawHit\s+b\s+H\s+\(bothChildren\s+m\s+R\s+F\)\s+→\s+equal\s+\(V\s+F\)\s+T",
                            r"twinReading\s+d\s+R\s+h\s+B\s+→\s+nearBlank\s+d\s+R\s+b\s+B",
                            r"\(throughStage\s+d\s+R\s+o\)\s+k\s+V\s+→\s+∃[^,]*,\s*[\w.]*IntrinsicSum\s+Q\s+d\s+d\s+m\s+∧\s+rawSlots\s+k\s+H",
                            r"stageCost\s+d\s+R\s+o\s+k\s+\(markedBit\s+B\)\s+→\s+\(?nearBlank",
                            r"rawPrice\s+d\s+R\s+k\s+V\s+↔\s+keepsMarks\s+d\s+R\s+V\s+∧\s+blankList",
                            r"B\s+F\s+∨\s+¬\s*B\s+F\)\s+∧\s+stageCost\s+d\s+R\s+o\s+k\s+\(markedBit\s+B\)",
                            r"rawPrice\s+d\s+R\s+i\s+Y\s+→\s+rawPrice\s+d\s+R\s+l\s+W",
                            r"\bam_mul\s+Q\s+e\s+o\s+k\s+b\s+l\s+→\s+rawPrice\s+d\s+R\s+l\s+V",
                            r"localRoute\s+d\s+R\s+b\s+k\s+L\s+→\s+stageCost\s+d\s+R\s+o\s+l\s+L",
                            r"localRoute\s+d\s+R\s+b\s+k\s+\(candidate\s+d\s+R\s+identityTask\)\s+→\s+¬\s*[\w.]*ro_less",
                            r"localRoute\s+d\s+R\s+b\s+k\s+\(markedBit\b",
                            r"atScale\s+t\s+\(computed\s+\(contactSize\s+t\s+R\)\)\s+P\s+footCheck",
                            r"¬\s*atScale\s+t\s+\(computed\s+\(contactSize\s+t\s+R\)\)\s+P\s+footMake",
                            r"¬\s*atScale\s+t\s+\(computed\s+\(contactSize\s+t\s+R\)\)\s+P\s+footDecide",
                            r"stageCost\s+d\s+R\s+o\s+k\s+L\s+→\s+localRoute\s+d\s+R\s+k\s+k\s+L",
                            r"generated\s+\(computed\s+size\)\s+\(productBudget\s+B\s+B\)",
                            r"footCheck\s+↔\s+atScale\s+t\s+\(computed\s+size\)\s+P\s+\(stagedCheck\s+o\)",
                            r"footMake\s+↔\s+atScale\s+t\s+\(computed\s+size\)\s+P\s+\(stagedMake\s+o\)",
                            r"footDecide\s+↔\s+atScale\s+t\s+\(computed\s+size\)\s+P\s+\(stagedDecide\s+o\)",
                            r"stageCost\s+d\s+R\s+o\s+k\s+L\s+↔\s+plan\s+d\s+R\s+\(oneSource\s+d\s+R\)\s+k\s+L",
                            r"within\s+d\s+c\s+∧\s+indexed\s+c\s+\(changes\s+d\s+R\s+B\)",
                            r"nearBlank\s+d\s+R\s+k\s+B\s+↔\s+¬\s*[\w.]*ro_less\s+Q\s+e\s+o\s+k\s+c",
                            r"respectsMarks\s+d\s+R\s+\(fitsDefault\s+m\s+S\s+V\s+T\)",
                            r"candidate\s+m\s+S\s+V\s+off\s+T\s+∧\s+nearBlank\s+d\s+R\s+k\s+\(fitsDefault",
                            r"smallChange\s+d\s+R\s+k\s+B\s+↔\s+nearBlank\s+d\s+R\s+k\s+B",
                            r"stagedCheck\s+o\s+d\s+R\s+m\s+S\s+V\s+k\s+↔\s+∀[^,]*,\s*level\s+m\s+S\s+T\s+→\s+smallChange",
                            r"stagedMake\s+o\s+d\s+R\s+m\s+S\s+V\s+k\s+↔\s+∃[^,]*,\s*candidate\s+m\s+S\s+V\s+off\s+T\s+∧\s+smallChange",
                            r"stagedDecide\s+o\s+d\s+R\s+m\s+S\s+V\s+k\s+↔\s+smallChange",
                            r"footCheck\s+↔\s+atScale\s+t\s+\(computed\s+size\)\s+P\s+countCheck",
                            r"footMake\s+↔\s+atScale\s+t\s+\(computed\s+size\)\s+P\s+countMake",
                            r"footDecide\s+↔\s+atScale\s+t\s+\(computed\s+size\)\s+P\s+countDecide",
                            r"atScale\s+t\s+\(computed\s+\(contactSize\s+t\s+R\)\)\s+P\s+countCheck",
                            r"¬\s*atScale\s+t\s+\(computed\s+\(contactSize\s+t\s+R\)\)\s+P\s+countMake",
                            r"¬\s*atScale\s+t\s+\(computed\s+\(contactSize\s+t\s+R\)\)\s+P\s+countDecide"):
                with self.subTest(root=root, pattern=pattern):
                    changed, count = re.subn(pattern, r"False → \g<0>", self.data[root][2], count=1)
                    self.assertEqual(count, 1, pattern)
                    with self.assertRaisesRegex(ValueError, "Changed conclusion"):
                        check.validate(self.change(root, 2, changed), self.args, self.names)

    def test_all_two_answer_requests_on_four_parents_and_a_blank(self):
        # Every record gets any subset of the two possible answers. Minimize
        # depth over raw question trees without using the change formulas.
        from functools import lru_cache
        from itertools import product

        @lru_cache(None)
        def depth(options):
            # options[0] is the blank. Only the other records can be queried.
            common = 3
            for allowed in options:
                common &= allowed
            if common:
                return 0
            return 1 + min(max(depth((options[i],)), depth(options[:i] + options[i+1:]))
                           for i in range(1, len(options)))

        def bit(values):
            return tuple(2 if v else 1 for v in values)

        def changes(values):
            return sum(v != values[0] for v in values[1:])

        for request in product(range(4), repeat=5):
            for answer in (1, 2):
                verification = bit(r & answer for r in request)
                self.assertEqual(depth(verification), changes(verification), request)
            presence = bit(request)
            self.assertEqual(depth(presence), changes(presence), request)
            # If no answer is accepted, either candidate is allowed.
            valid = tuple(r or 3 for r in request)
            costs = [sum(not (v & default) for v in valid[1:])
                     for default in (1, 2) if valid[0] & default]
            self.assertEqual(depth(valid), min(costs), request)

    def test_lost_proof(self):
        key = check.ENTRY
        edges = [n for n in self.data[key][3] if n != check.NS + "branch_examples"]
        with self.assertRaisesRegex(ValueError, "Unreachable|Check proof"):
            check.validate(self.change(key, 3, edges), self.args, self.names)

    def test_all_new_proofs_in_one_tree(self):
        scope = check.lock.closure(self.data, check.ENTRY)
        self.assertTrue({check.NS + n for n in self.names} - {check.MODEL} <= scope)
        self.assertEqual(self.args[check.MODEL], [])
        self.assertEqual([v[1] for v in self.args[check.ENTRY]], [False, False, True])


if __name__ == "__main__":
    unittest.main()
