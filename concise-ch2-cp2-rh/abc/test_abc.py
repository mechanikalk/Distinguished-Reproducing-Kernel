"""Negative controls for the abc package. No Lean process is launched."""
import gzip
import json
import unittest
from unittest.mock import Mock, call, patch

import check_abc as audit


def read_kernel(folder, filename="kernel.json.gz"):
    return gzip.decompress((folder / filename).read_bytes())


class GuardedFile(unittest.TestCase):
    class Stopped(Exception):
        pass

    memory = "Resident memory is unavailable or above the guard threshold."
    cmd = ("lean", "-j1", "-M9536", "Example.lean")

    def supervise(self, outcomes):
        self.guard = Mock(Stopped=self.Stopped)
        self.guard.supervise.side_effect = outcomes
        with patch("builtins.print"):
            audit.guarded_file(self.guard, self.cmd, 77, "Example.lean")

    def test_stopped_worker_needs_a_new_success_under_the_same_lock(self):
        self.supervise([self.Stopped(self.memory), 0])
        self.assertEqual(self.guard.supervise.call_args_list, [call(self.cmd, 77)] * 2)

    def test_repeated_resource_stops_propagate(self):
        with self.assertRaises(self.Stopped):
            self.supervise([self.Stopped(self.memory) for _ in range(3)] + [0])
        self.assertEqual(self.guard.supervise.call_count, 3)

    def test_no_retry_after_overlap_or_proof_error(self):
        with self.assertRaises(self.Stopped):
            self.supervise([self.Stopped("Another Lean or Lake job is active."), 0])
        self.guard.supervise.assert_called_once_with(self.cmd, 77)
        with self.assertRaisesRegex(ValueError, "Failed Example"):
            self.supervise([1, 0])
        self.guard.supervise.assert_called_once_with(self.cmd, 77)


class LockedBoundary(unittest.TestCase):
    """Exercise the dependency filters against the immutable reference."""

    @classmethod
    def setUpClass(cls):
        raw = read_kernel(audit.lock.SAVED, "direct-kernel.json.gz")
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.anchor = audit.lock.ANCHOR
        audit.lock.validate(cls.data, {r[0]: r[1] for r in records}, [cls.anchor])

    def check(self, data, root):
        return audit.foundation(data, [root], {root: audit.lock.closure(data, root)})

    def test_inherited_rules_are_listed(self):
        result = self.check(self.data, self.anchor)
        inherited = result["inherited"]
        for name in ("And", "Or", "Exists", "Eq", "Iff", "Eq.rec", "Bool"):
            self.assertEqual(inherited[name]["source"], "host")
        self.assertEqual(result["host_declarations"], 82)
        self.assertEqual(result["project_primitives"], 14)
        self.assertEqual(len(result["generated_recursors"]), 13)
        self.assertIn("Iff.rec", result["generated_recursors"])
        self.assertIn(audit.JOINT + "ag_laws.rec", result["generated_recursors"])

    def test_transitive_host_dependency(self):
        entry, helper = audit.NS + "candidate", audit.NS + "auxiliary"
        for dep in ("NewHost.elim", "Nat", "_private.Init.Example.0.helper"):
            with self.subTest(dep=dep):
                data = dict(self.data)
                data[entry] = [entry, "theorem", "", [self.anchor, helper], []]
                data[helper] = [helper, "theorem", "", [dep], []]
                data[dep] = [dep, "definition", "", [], []]
                with self.assertRaisesRegex(ValueError, "Additional host declarations"):
                    self.check(data, entry)

    def test_project_namespace_does_not_hide_new_primitives(self):
        entry = audit.NS + "candidate"
        for prefix in (audit.NS, "Contact."):
            for kind in ("inductive", "constructor", "recursor"):
                with self.subTest(prefix=prefix, kind=kind):
                    name = prefix + "NewRule"
                    data = dict(self.data)
                    data[entry] = [entry, "theorem", "", [self.anchor, name], []]
                    data[name] = [name, kind, "", [], []]
                    with self.assertRaisesRegex(ValueError, "Additional project primitives"):
                        self.check(data, entry)

    def test_import_headers(self):
        tail = "\n\nset_option autoImplicit false\n"
        approved = {"CountGaussian", "RHGCD"}
        audit.lock.local_header("import RHGCD" + tail, approved)
        for header in ("import Init", "import Mathlib", "import Std", "public import Lean",
                       "import Lean.Meta", "import Unknown", "import RHGCD\nimport Init"):
            with self.subTest(header=header), self.assertRaises(ValueError):
                audit.lock.local_header(header + tail, approved)


class AbcInventory(unittest.TestCase):
    """Mutate only in-memory copies of the package's saved kernel output."""

    @classmethod
    def setUpClass(cls):
        cls.raw = read_kernel(audit.SAVED)
        cls.summary = audit.inventory(cls.raw)

    def setUp(self):
        self.kernel = json.loads(self.raw)
        self.rows, self.records, self.groups, _, _ = self.kernel
        self.data = {r[0]: r for r in self.rows}
        self.args = {r[0]: r[1] for r in self.records}

    def rejected(self, message):
        with self.assertRaisesRegex(ValueError, message):
            audit.inventory(json.dumps(self.kernel).encode())

    def test_saved_sources_and_inventory(self):
        self.assertEqual(self.summary, json.loads((audit.SAVED / "summary.json").read_text()))
        self.assertEqual(self.summary["other_helpers"], [])
        self.assertEqual(self.args[audit.ENTRY], self.args[audit.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])
        self.assertGreater(self.summary["model_nat_declarations"], 0)
        self.assertIn(audit.ENTRY, audit.lock.closure(self.data, audit.MODEL))

    def reached(self, short):
        return {n.split(".")[-1] for n in audit.lock.closure(self.data, audit.NS + short)}

    def test_intersection_is_independent(self):
        self.assertTrue({"CountDvd", "CountCover", "rc_count"} <= self.reached("AbcRadical"))
        self.assertFalse({"CountPrime", "CountMultiplicity", "AbcIndicator", "AbcCap", "AbcPoint",
                          "AbcUniform"} & self.reached("AbcRadical"))
        self.assertTrue({"CountPrime", "CountMultiplicity"} <= self.reached("AbcIndicator"))
        self.assertFalse({"AbcRadical", "AbcCap", "AbcUniform"} & self.reached("AbcIndicator"))
        self.assertTrue({"count_prime_induction", "count_euclid", "cd_decide", "tally_push",
                         "multiplicity_order", "count_image_prime", "abc_radical_unique"} <=
                        self.reached("abc_radical_iff"))

    def test_uniform_scope(self):
        self.assertTrue({"AbcReading", "rpow_at", "Within", "AbcPoint", "CountCoprime",
                         "IntrinsicSum", "am_mul", "AbcRadical"} <= self.reached("AbcUniform"))
        self.assertFalse({"AbcCap", "AbcTail", "AbcRepeatTail", "AbcIndicator", "CountPrime",
                          "CountMultiplicity", "DistinctAxis"} & self.reached("AbcUniform"))
        # In particular the multiplier is chosen before every triple.
        src = (audit.HERE / "AbcPoint.lean").read_text()
        expected = """def AbcUniform (Q : X → X → Prop) (e o : X) : Prop :=
            ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
              ∃ d, rc_count Q e o d ∧ (¬ SameRow Q d o) ∧
                ∀ a b c n r x y z, AbcPoint Q e o a b c n r →
                  AbcReading Q e o c r k d x y z → Within Q e o x z"""
        self.assertEqual(" ".join(expected.split()), " ".join(
            src[src.index("def AbcUniform"):].split("\n\n")[0].split()))

    def test_witnesses_are_supplied(self):
        self.assertTrue({"abc_point_exists", "abc_point_unique", "abc_reading_exists",
                         "abc_power", "abc_small_example", "abc_support_example", "abc_repeat",
                         "abc_radical_exists", "abc_linear_fails"} <= self.reached("abc_return"))
        self.assertTrue({"abc_growth", "abc_growth_radical", "divisor_within"} <=
                        self.reached("abc_linear_fails"))
        self.assertTrue({"abc_height", "abc_predecessor_product", "abc_square_iff",
                         "abc_cap_iff", "abc_over_cap", "multiplicity_power_test"} <=
                        self.reached("abc_exception"))

    def test_reductions_and_conclusion(self):
        self.assertTrue({"abc_tail_uniform", "abc_uniform_tail", "abc_square_excludes"} <=
                        self.reached("abc_tail_iff"))
        self.assertTrue({"abc_repeat_test", "abc_repeat", "abc_dilate", "rpow_product"} <=
                        self.reached("abc_repeat_tail_iff"))
        self.assertTrue({"abc_tail_iff", "abc_repeat_tail_iff", "abc_support_laws",
                         "abc_point_laws", "abc_radical_laws"} <= self.reached("abc_return"))
        for root in (audit.ENTRY, audit.MODEL):
            self.assertIn(audit.NS + "AbcResult", self.data[root][4])
        result = self.data[audit.NS + "AbcResult"]
        self.assertIn("Iff", result[3])
        self.assertTrue({"AbcUniform", "AbcTail", "AbcRepeatTail"} <=
                        {n.split(".")[-1] for n in result[3]})

    def test_gap_reading_does_not_encode_the_generator(self):
        reading = self.reached("AbcGapImage")
        self.assertTrue({"AbcGapProbe", "rc_count", "am_mul", "IntrinsicSum"} <= reading)
        self.assertFalse({"AbcPoint", "CountDvd", "AbcRadical", "CountPrime", "CountMultiplicity",
                          "AbcIndicator", "AbcUniform", "Within", "rpow_at"} & reading)
        image = self.reached("AbcImage")
        self.assertTrue({"pmv_pair", "RowMoved", "rc_count"} <= image)
        self.assertFalse({"CountDvd", "AbcRadical", "AbcGapProbe"} & image)

    def test_same_gap_is_tested_and_every_gap_occurs(self):
        self.assertTrue({"count_coprime_bezout", "az_exchange", "ag_distrib"} <=
                        self.reached("abc_gap_probe"))
        self.assertTrue({"abc_gap_three", "abc_gap_leg", "bezout_translate", "crt_product_dvd",
                         "abc_dvd_cancel", "abc_split_coprime"} <= self.reached("abc_gap_iff"))
        self.assertTrue({"abc_gap_probe", "abc_gap_iff", "count_image_action",
                         "count_image_equal", "cd_antisymm"} <= self.reached("abc_gap_select"))
        self.assertTrue({"abc_gap_select", "abc_image_exists", "abc_gap_height",
                         "abc_repeat_test", "divisor_within"} <= self.reached("abc_gap_laws"))
        self.assertIn("abc_gap_laws", self.reached("abc_return"))

    def test_image_proof_is_independent_of_optional_representations(self):
        optional = {"AbcGroups", "AbcGroupBound", "AbcScale", "AbcDigits", "AbcPattern",
                    "AbcUniform", "AbcTail", "AbcPatternBound", "AbcDigitJet", "AbcProductRule"}
        self.assertFalse(optional & self.reached("abc_gap_laws"))

    def test_no_native_gap_supplier(self):
        self.data[audit.NS + "abc_gap_exists"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_no_assumed_image_witness(self):
        self.data[audit.NS + "abc_gap_select"][3].append(audit.NS + "assumed_image")
        self.rejected("Missing dependency")

    def test_unit_gap_selection_starts_without_the_radical(self):
        definition = self.reached("AbcReaches")
        self.assertTrue({"AbcAccept", "AbcGapProbe", "rpow_at", "am_mul", "IntrinsicSum"}
                        <= definition)
        self.assertFalse({"CountDvd", "AbcRadical", "AbcPoint", "CountGCD", "CountPrime",
                          "CountMultiplicity", "CountLength", "Within", "AbcCap"} & definition)
        self.assertTrue({"abc_probe_total", "abc_probe_iff", "abc_accept_iff", "abc_eventual_iff",
                         "abc_prime_of_power", "abc_length_cap", "abc_cap_iff", "count_bound_antisymm"}
                        <= self.reached("abc_reaches_least"))
        self.assertTrue({"abc_reaches_iff", "abc_reaches_at", "abc_eventual_bound",
                         "abc_reaches_least"} <= self.reached("abc_motion_laws"))

    def test_radical_is_supplied_independently_of_iteration(self):
        reading = {"AbcGapProbe", "AbcAccept", "AbcReaches"}
        local = {name.split(".")[-1] for name in audit.declarations(audit.files())}
        self.assertEqual(local & self.reached("AbcReaches"), reading)
        for name in ("abc_radical_exists", "abc_radical_iff", "abc_point_exists"):
            with self.subTest(theorem=name):
                self.assertFalse(reading & self.reached(name))
        self.assertIn("abc_radical_exists", self.reached("abc_point_exists"))
        self.assertTrue({"abc_point_exists", "abc_radical_iff", "abc_image_exists",
                         "abc_reaches_least"} <= self.reached("abc_return"))

    def test_iteration_keeps_the_same_images_and_tests_the_unit(self):
        for name, body in (
            ("AbcReaches", "∃ j x, rpow_at Q e o s j x ∧ AbcAccept Q e o a b A B C x e"),
            ("AbcAccept", "∃ i j k, AbcGapProbe Q e o a b s d i j k ∧ A i ∧ B j ∧ C k"),
        ):
            with self.subTest(definition=name):
                src = (audit.HERE / (name + ".lean")).read_text()
                stmt = src[src.index("def " + name + " "):].split("\n\n")[0]
                self.assertEqual(" ".join(stmt.split(":=", 1)[1].split()), body)
        self.assertFalse({"AbcUniform", "AbcOutsideBound", "AbcTail", "AbcReading",
                          "AbcPairUniform", "AbcPatternBound"} & self.reached("abc_motion_laws"))

    def test_composition_and_unique_residual(self):
        self.assertTrue({"abc_accept_compose", "abc_accepts_image", "abc_accepts_step",
                         "abc_residual_data", "count_gcd", "count_greatest", "am_cancel",
                         "cd_antisymm", "abc_dvd_cancel"} <= self.reached("abc_motion_laws"))
        self.assertFalse({"CountPrime", "AbcRadical", "AbcPoint", "AbcCap", "AbcUniform",
                          "CountMultiplicity"} & self.reached("abc_residual_data"))
        for name in ("abc_motion_laws", "abc_second_laws"):
            self.assertIn(name, self.reached("abc_return"))
            self.assertFalse({"AbcGroups", "AbcPattern", "AbcDigits", "AbcDigitJet"} &
                             self.reached(name))

    def test_second_application_estimates_and_witnesses(self):
        self.assertTrue({"abc_second_bound", "abc_pair_gap", "abc_pair_square", "abc_gap_size",
                         "abc_gap_size_square", "abc_gap_side", "abc_pair_factor", "abc_power_step"}
                        <= self.reached("abc_pair_uniform"))
        self.assertTrue({"abc_larger_pair", "abc_larger_cube", "abc_pair_cube", "abc_over_cap",
                         "abc_outside_unbounded", "abc_outside_iff", "abc_two_accept",
                         "abc_linear_fails", "abc_pair_uniform"} <= self.reached("abc_second_laws"))
        self.assertFalse({"AbcTail", "AbcUniform", "AbcOutsideBound"} &
                         self.reached("abc_pair_uniform"))
        self.assertTrue({"abc_large_outside", "abc_square_cutoff", "abc_power_strict",
                         "abc_pair_residual_large", "abc_outside_unit"} <= self.reached("abc_second_laws"))
        self.assertTrue({"abc_allowed_factor", "abc_square_power", "abc_force_outside",
                         "abc_reaches_iff", "abc_uniform_outside", "abc_outside_uniform"}
                        <= self.reached("abc_outside_iff_uniform"))

    def test_pair_bound_precedes_the_sum(self):
        src = (audit.HERE / "AbcPairUniform.lean").read_text()
        stmt = " ".join(src[src.index("def AbcPairUniform"):].split("\n\n")[0].split())
        self.assertIn("∀ k, rc_count Q e o k → ∃ d j, IntrinsicSum Q e e d ∧ "
                      "rpow_at Q e o d k j ∧ rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ "
                      "∀ a b c n r m, AbcPoint Q e o a b c n r → AbcLargerPair Q e o a b c m → "
                      "AbcCap Q e o m d →", stmt)
        self.assertEqual(stmt.count("AbcCap"), 1)
        self.assertIn("AbcReading Q e o c r k j x y z → Within Q e o x z", stmt)

    def test_outside_bound_keeps_multipliers_unrestricted(self):
        deps = self.reached("AbcOutsideBound")
        self.assertTrue({"AbcImage", "AbcReaches", "AbcGapOutside", "CountCoprime",
                         "AbcOutsideAt", "AbcAccept", "AbcGapProbe", "rpow_at", "Smaller"} <= deps)
        self.assertFalse({"CountPrime", "CountMultiplicity", "AbcRadical", "AbcPoint",
                          "AbcCap", "AbcUniform", "AbcTail", "CountLength", "AbcPairUniform"}
                         & deps)
        src = (audit.HERE / "AbcOutside.lean").read_text()
        stmt = " ".join(src[src.index("def AbcOutsideBound"):].split("\n\n")[0].split())
        self.assertIn("∀ k, rc_count Q e o k → (¬ SameRow Q k o) → "
                      "∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧ ∀ a b c A B C s v x y z,", stmt)
        self.assertIn("am_mul Q e o s s v → AbcOutsideAt Q e o a b A B C k v", stmt)
        self.assertTrue(stmt.endswith("AbcReading Q e o c s k h x y z → Within Q e o x z"))

    def test_every_allowed_factor_is_tested_on_the_same_images(self):
        src = (audit.HERE / "AbcFurther.lean").read_text()
        stmt = src[src.index("def AbcOutsideAt"):].split("\n\n")[0]
        expected = """def AbcOutsideAt (Q : X → X → Prop) (e o a b : X) (A B C : X → Prop) (k v : X) : Prop :=
          ∀ q m t, rc_count Q e o q → (¬ SameRow Q q o) →
            rpow_at Q e o q k m → Within Q e o m v → am_mul Q e o v q t →
              AbcGapOutside Q e o a b A B C t"""
        self.assertEqual(" ".join(expected.split()), " ".join(stmt.split()))
        proof = self.reached("abc_allowed_factor")
        self.assertTrue({"abc_square_power", "abc_gap_size_at", "abc_accept_iff"} <= proof)
        self.assertFalse({"AbcCap", "AbcUniform", "AbcOutsideBound", "AbcOutsideAt"} & proof)

    def test_pair_residual_is_constructed_without_a_multiplicity_cap(self):
        self.assertFalse({"AbcCap", "AbcTail", "AbcOutsideAt", "AbcUniform"} &
                         self.reached("AbcPairResidualBound"))
        self.assertTrue({"abc_residual_data", "abc_allowed_factor", "abc_pair_gap", "abc_power_mono",
                         "abc_pair_factor", "abc_square_power"} <= self.reached("abc_pair_residual_bound"))
        self.assertIn("abc_pair_residual_bound", self.reached("abc_second_laws"))
        src = (audit.HERE / "AbcPairResidual.lean").read_text()
        stmt = " ".join(src[src.index("def AbcPairResidualBound"):].split("\n\n")[0].split())
        self.assertIn("∃ v h q u, am_mul Q e o r r v ∧ CountGCD Q e o m v h", stmt)
        self.assertIn("am_mul Q e o h q m ∧ rpow_at Q e o q k u", stmt)
        self.assertIn("Within Q e o u v → ∀ x y z, AbcReading Q e o c r k j x y z", stmt)

    def test_no_native_length_supplier(self):
        self.data[audit.NS + "abc_length_cap"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_no_assumed_size_estimate(self):
        self.data[audit.NS + "abc_gap_size_square"][3].append(audit.NS + "assumed_square")
        self.rejected("Missing dependency")

    def test_square_observation_does_not_assume_the_norm_identity(self):
        view = self.reached("AbcSquareView")
        self.assertTrue({"Gaussian", "CountCoprime", "am_mul", "IntrinsicSum", "rc_count"} <= view)
        self.assertFalse({"AbcPoint", "AbcEstimate", "AbcRightBound", "AbcUniform",
                          "AbcLegs", "NormAt", "AbcRadical", "AbcRightLift"} & view)
        reading = self.reached("AbcTurnReading")
        self.assertTrue({"NormAt", "AbcRadical", "am_mul"} <= reading)
        self.assertFalse({"AbcRightLift", "AbcPoint", "AbcUniform", "AbcLegs", "AbcEstimate"} & reading)
        self.assertTrue({"norm_mul", "norm_squares", "gaussian_norm", "abc_square_point",
                         "abc_coprime_square", "abc_root_radical"} <= self.reached("abc_turn_measure"))

    def test_same_gaussian_square_and_both_norms(self):
        src = (audit.HERE / "AbcTurnSquare.lean").read_text()
        stmt = src[src.index("def AbcTurnSquare"):].split("\n\n")[0]
        expected = """∃ U V G H, am_mul Q e o I a U ∧ IntrinsicSum Q c U G ∧
          am_mul Q e o I y V ∧ IntrinsicSum Q x V H ∧
          Gaussian Q e o I G ∧ Gaussian Q e o I H ∧ am_mul Q e o G G H ∧
          NormAt Q e o G z ∧ NormAt Q e o H k"""
        self.assertEqual(" ".join(expected.split()), " ".join(stmt.split(":=", 1)[1].split()))
        self.assertTrue({"abc_square_join", "turn_axis", "aq_quad", "norm_squares",
                         "raq_medial"} <= self.reached("abc_turn_square"))

    def test_odd_summand_is_supplied_and_both_orders_are_covered(self):
        proof = self.reached("abc_turn_uniform")
        self.assertTrue({"abc_one_odd", "abc_point_swap", "abc_odd_leg", "abc_leg_two_prime",
                         "abc_right_lift", "abc_lift_view", "abc_square_difference",
                         "abc_leg_product", "abc_leg_support", "abc_turn_square"} <= proof)
        self.assertFalse({"AbcCap", "AbcOutsideBound", "AbcGroups", "AbcDigits",
                          "AbcPattern", "AbcPairUniform", "AbcTail"} & proof)

    def test_lift_retains_the_exact_product_and_radical(self):
        src = (audit.HERE / "AbcRightLift.lean").read_text()
        stmt = " ".join(src[src.index("def AbcRightLift"):].split("\n\n")[0].split())
        self.assertIn("∀ I, Turn Q e o I → AbcTurnSquare Q e o I c a x y z k", stmt)
        self.assertIn("am_mul Q e o r l R ∧ am_mul Q e o d R S ∧ am_mul Q e o S z h", stmt)
        self.assertTrue(stmt.endswith("am_mul Q e o r q n ∧ am_mul Q e o h q g ∧ "
                                      "am_mul Q e o g g m ∧ AbcRadical Q e o h s"))
        self.assertTrue({"abc_leg_product", "abc_repeat", "abc_turn_square", "abc_lift_unique",
                         "abc_turn_unique", "abc_turn_measure", "turn_exists"} <= self.reached("abc_right_laws"))

    def test_turn_and_right_bounds_choose_one_multiplier_before_the_input(self):
        src = (audit.HERE / "AbcTurnBound.lean").read_text()
        prefix = ("∀ p, rc_count Q e o p → (¬ SameRow Q p o) → "
                  "∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧ ")
        for name, clause in (
            ("AbcRightBound", "∀ i j k m s x y z, AbcPoint Q e o i j k m s → "
             "AbcLegs Q e o i j k x y z → AbcEstimate Q e o k s p h"),
            ("AbcTurnBound", "∀ G H x y z k g r, AbcSquareView Q e o I G H x y → "
             "AbcTurnReading Q e o G H x y z k g r → AbcEstimate Q e o k r p h"),
        ):
            with self.subTest(definition=name):
                stmt = src[src.index("def " + name + " "):].split("\n\n")[0]
                self.assertEqual(" ".join(stmt.split(":=", 1)[1].split()), prefix + clause)
                self.assertFalse({"AbcCap", "AbcUniform", "AbcRightLift", "AbcOutsideAt"} &
                                 self.reached(name))
        self.assertNotIn("AbcPoint", self.reached("AbcTurnBound"))

    def test_turn_estimate_descends_twice_and_is_recorded(self):
        src = (audit.HERE / "AbcLegHeight.lean").read_text()
        self.assertEqual(src.count("abc_square_descent w"), 2)
        self.assertTrue({"abc_square_descent", "abc_leg_scale", "abc_estimate_lower",
                         "abc_dilate", "abc_power_strict", "abc_estimate_scale"} <=
                        self.reached("abc_leg_descent"))
        proof = self.reached("abc_right_laws")
        self.assertTrue({"abc_uniform_right", "abc_right_turn", "abc_turn_uniform",
                         "abc_turn_equiv", "abc_right_equiv", "abc_leg_descent"} <= proof)
        self.assertIn("abc_right_laws", self.reached("abc_return"))
        self.assertIn("AbcRightLaws", self.reached("AbcResult"))

    def test_the_two_new_radicals_have_disjoint_support(self):
        src = (audit.HERE / "AbcNewFactors.lean").read_text()
        stmt = " ".join(src[src.index("def AbcNewFactors"):].split("\n\n")[0].split())
        self.assertIn("CountCoprime Q e o n l", stmt)
        self.assertIn("am_mul Q e o n l h ∧ CountCoprime Q e o h z", stmt)
        self.assertIn("am_mul Q e o h z p ∧ AbcRadical Q e o p s", stmt)
        self.assertTrue(stmt.endswith("AbcRadical Q e o l L ∧ AbcRadical Q e o z Z ∧ "
                                      "am_mul Q e o r L R ∧ am_mul Q e o R Z s"))
        self.assertTrue({"abc_two_hits", "abc_fresh_leg", "abc_norm_fresh", "abc_drop_copy",
                         "abc_new_factors", "abc_new_divisor"} <= self.reached("abc_leg_descent"))

    def test_norm_root_precedes_restrictions_on_individual_primes(self):
        proof = self.reached("abc_norm_prime")
        self.assertTrue({"abc_norm_root", "abc_norm_odd", "count_inverse",
                         "count_square_mod_four", "count_prime_root_iff"} <= proof)
        self.assertFalse({"AbcRightLift", "AbcUniform", "AbcTurnBound", "AbcCap"} & proof)
        self.assertTrue({"abc_norm_laws", "abc_norm_prime", "abc_new_factors"}
                        <= self.reached("abc_return"))
        self.assertIn("AbcNormLaws", self.reached("AbcResult"))

    def test_one_triple_misses_every_allowed_factor_at_all_indices_from_two(self):
        src = (audit.HERE / "AbcFaceOutside.lean").read_text()
        stmt = " ".join(src[src.index("def AbcFaceLaws"):].split("\n\n")[0].split())
        self.assertIn("∀ l, rc_count Q e o l → ∃ d t b c n r z v,", stmt)
        self.assertIn("AbcPoint Q e o e b c n r ∧ am_mul Q e o l r z ∧ Smaller Q e o z c", stmt)
        self.assertIn("am_mul Q e o r r v ∧ ∀ A B C,", stmt)
        self.assertIn("AbcAccept Q e o e b A B C v g → Smaller Q e o r g", stmt)
        self.assertTrue(stmt.endswith("∀ k, rc_count Q e o k → Within Q e o d k → "
                                      "AbcOutsideAt Q e o e b A B C k v"))
        proof = self.reached("abc_face_laws")
        self.assertTrue({"abc_linear_support", "abc_face_growth", "abc_face_divisor",
                         "abc_face_gap", "abc_face_power", "abc_accept_compose",
                         "abc_reaches_iff", "abc_power_strict"} <= proof)
        self.assertFalse({"AbcUniform", "AbcOutsideBound", "AbcTail"} & proof)
        # Reaching the unit uses the proved cap at the factor length of
        # this product. No such cap enters the statement or gap comparison.
        self.assertTrue({"abc_eventual_bound", "abc_length_cap", "tally_exists"}
                        <= self.reached("abc_reaches_iff"))
        for name in ("AbcFaceLaws", "abc_face_growth", "abc_face_gap", "abc_face_power"):
            with self.subTest(name=name):
                self.assertNotIn("AbcCap", self.reached(name))
        self.assertIn("abc_face_laws", self.reached("abc_return"))
        self.assertIn("AbcFaceLaws", self.reached("AbcResult"))

    def test_missing_prime_support_proof_is_rejected(self):
        self.data[audit.NS + "abc_face_gap"][3].append(audit.NS + "assumed_support")
        self.rejected("Missing dependency")

    def test_native_arithmetic_in_norm_inverse_is_rejected(self):
        self.data[audit.NS + "abc_norm_root"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_small_primes_are_counted_once_without_assuming_a_cap(self):
        proof = self.reached("abc_distinct_bound")
        self.assertTrue({"abc_single_strip", "abc_radical_single", "abc_charge_small",
                         "abc_prime_power_high", "abc_small_join", "count_common_multiple",
                         "abc_radical_iff", "tally_induct", "abc_dvd_power"} <= proof)
        self.assertFalse({"AbcPoint", "AbcUniform", "AbcDistinctBound", "AbcGroups"} & proof)
        src = (audit.HERE / "AbcCharge.lean").read_text()
        stmt = " ".join(src[src.index("theorem abc_distinct_bound"):].split(" := by")[0].split())
        self.assertIn("∃ M', rc_count Q e o M' ∧ (¬ SameRow Q M' o) ∧ ∀ n r j z y,", stmt)
        self.assertIn("AbcRadical Q e o n r → CountLength Q e o r j →", stmt)
        self.assertNotIn("AbcCap", stmt)

    def test_large_term_places_no_multiplicity_cap_on_the_product(self):
        src = (audit.HERE / "AbcLargeTerm.lean").read_text()
        stmt = " ".join(src[src.index("def AbcLargeTerm"):].split("\n\n")[0].split())
        self.assertIn("CountDvd Q e o x n → AbcRadical Q e o x s → CountLength Q e o s j", stmt)
        self.assertTrue(stmt.endswith("rpow_at Q e o d j u → am_mul Q e o u s g → "
                                      "Within Q e o b g → AbcEstimate Q e o c r k H"))
        self.assertFalse({"AbcCap", "AbcReaches", "AbcOutsideAt", "AbcUniform"}
                         & self.reached("AbcLargeTerm"))
        proof = self.reached("abc_large_term")
        self.assertTrue({"abc_per_prime", "abc_distinct_bound", "abc_swap_indices",
                         "abc_scale_height", "abc_raise_radical", "abc_divisor_radical"} <= proof)
        self.assertFalse({"AbcUniform", "AbcDistinctBound", "AbcTurnBound"} & proof)

    def test_prime_powers_in_examples_have_unbounded_index(self):
        src = (audit.HERE / "AbcDistinctLaws.lean").read_text()
        stmt = " ".join(src[src.index("def AbcDistinctLaws"):].split("\n\n")[0].split())
        self.assertIn("∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧ AbcLargeTerm Q e o d k H ∧ "
                      "∀ j, rc_count Q e o j → ∃ x u b c n r,", stmt)
        self.assertIn("AbcRadical Q e o x x ∧ CountLength Q e o x j ∧ "
                      "rpow_at Q e o d j u ∧ am_mul Q e o u x b", stmt)
        self.assertTrue({"abc_many_primes", "count_primes_unbounded", "abc_radical_mul",
                         "abc_point_exists"} <= self.reached("abc_large_examples"))
        self.assertTrue({"abc_large_term", "abc_large_examples", "abc_distinct_laws"}
                        <= self.reached("abc_return"))

    def test_distinct_multiplier_is_raised_to_the_length_of_the_radical(self):
        src = (audit.HERE / "AbcDistinct.lean").read_text()
        body = src[src.index("def AbcDistinctBound"):].split("\n\n")[0].split(":=")[1]
        self.assertEqual(" ".join(body.split()),
                         "∀ k, rc_count Q e o k → (¬ SameRow Q k o) → "
                         "∃ d, rc_count Q e o d ∧ (¬ SameRow Q d o) ∧ "
                         "∀ a b c n r j u, AbcPoint Q e o a b c n r → CountLength Q e o r j → "
                         "rpow_at Q e o d j u → AbcEstimate Q e o c r k u")
        self.assertTrue({"abc_distinct_uniform", "abc_uniform_distinct", "abc_spend_one",
                         "abc_distinct_bound", "abc_two_hits", "abc_length_divides"}
                        <= self.reached("abc_distinct_iff"))
        self.assertIn("abc_distinct_iff", self.reached("abc_return"))

    def test_squaring_forces_new_odd_support(self):
        proof = self.reached("abc_chain_length")
        self.assertTrue({"abc_odd_start", "abc_odd_step", "abc_odd_length",
                         "count_coprime_bezout", "abc_radical_mul", "abc_length_divides",
                         "count_prime_factor", "tally_product", "count_euclid"} <= proof)
        self.assertFalse({"AbcUniform", "AbcDistinctBound", "AbcEstimate", "AbcPoint"} & proof)
        src = (audit.HERE / "AbcOddChain.lean").read_text()
        stmt = " ".join(src[src.index("def AbcOddPart"):].split("\n\n")[0].split())
        self.assertIn("rpow_at Q e o d i u ∧ rpow_at Q e o N u c", stmt)
        self.assertIn("(¬ CountDvd Q e o d v) ∧ IntrinsicSum Q e b c", stmt)
        self.assertNotIn("CountLength", stmt)

    def test_same_odd_component_controls_the_gap_and_height(self):
        proof = self.reached("abc_chain_laws")
        self.assertTrue({"abc_odd_unique", "abc_chain_length", "abc_odd_transfer",
                         "abc_odd_reverse", "abc_chain_large", "abc_face_test",
                         "abc_odd_point", "abc_odd_ceiling", "abc_spend_one",
                         "abc_index_cost", "abc_per_prime"} <= proof)
        self.assertFalse({"AbcUniform", "AbcDistinctBound", "AbcOutsideBound", "AbcTurnBound"} & proof)
        self.assertIn("abc_chain_laws", self.reached("abc_return"))
        src = (audit.HERE / "AbcChainLaws.lean").read_text()
        stmt = " ".join(src[src.index("def AbcChainLaws"):].split("\n\n")[0].split())
        self.assertIn("∃ K C, IntrinsicSum Q k k K ∧ rc_count Q e o C", stmt)
        self.assertIn("CountLength Q e o s j ∧ Within Q e o i j ∧ AbcPoint Q e o e b c n r", stmt)
        self.assertIn("AbcOutsideAt Q e o e b A B C k y", stmt)
        self.assertIn("AbcEstimate Q e o c r k H → AbcEstimate Q e o v s k T", stmt)

    def test_residue_product_is_internal(self):
        proof = self.reached("abc_prime_return")
        self.assertTrue({"abc_row_action", "abc_row_strip", "abc_band_product",
                         "abc_residue_action", "abc_residue_cancel", "residue_small_eq",
                         "AbcRowProduct", "CongruentCount"} <= proof)
        self.assertFalse({"AbcEstimate", "AbcRadical", "AbcFresh", "AbcPoint"} & proof)

    def test_height_determines_the_factor_before_testing_divisibility(self):
        fresh = self.reached("AbcFresh")
        self.assertTrue({"rpow_at", "IntrinsicSum", "am_mul", "rc_count"} <= fresh)
        self.assertFalse({"AbcRadical", "CountPrime", "CountDvd", "CountCoprime",
                          "AbcStage", "AbcEstimate", "CongruentCount"} & fresh)
        step = self.reached("abc_stage_step")
        self.assertTrue({"abc_odd_step", "abc_fresh_step", "abc_radical_exists",
                         "abc_radical_mul", "abc_radical_unique", "am_cancel"} <= step)
        self.assertTrue({"abc_fresh_unique", "abc_stage_exists", "abc_stage_step",
                         "abc_stage_growth", "abc_stage_increment"} <= self.reached("abc_fresh_laws"))

    def test_growth_uses_residue_return_without_any_bound(self):
        proof = self.reached("abc_stage_growth")
        self.assertTrue({"abc_fresh_growth", "abc_fresh_lower", "abc_fresh_prime",
                         "abc_prime_return", "abc_negative_order", "abc_fresh_divisors",
                         "count_prime_induction", "count_prime_factor", "abc_stage_start",
                         "abc_stage_step", "abc_power_iterate"} <= proof)
        self.assertFalse({"AbcUniform", "AbcEstimate", "AbcPoint", "AbcCap",
                          "AbcFreshBound", "AbcChainBound"} & proof)

    def test_uniform_cost_precedes_every_index_in_both_directions(self):
        src = (audit.HERE / "AbcFreshBound.lean").read_text()
        pre = ("∀ k, rc_count Q e o k → (¬ SameRow Q k o) → "
               "∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧ ")
        for name, domain in (
            ("AbcFreshBound", "∀ i t r, AbcFresh Q e o d N i t → AbcRadical Q e o t r → "
             "AbcEstimate Q e o t r k H"),
            ("AbcChainBound", "∀ i u b c n r, rpow_at Q e o d i u → rpow_at Q e o N u c → "
             "AbcPoint Q e o e b c n r → AbcEstimate Q e o c r k H"),
        ):
            body = src[src.index("def " + name):].split("\n\n")[0].split(":=")[1]
            self.assertEqual(" ".join(body.split()), pre + domain)
        forward = self.reached("abc_fresh_to_chain")
        back = self.reached("abc_chain_to_fresh")
        self.assertTrue({"abc_estimate_product", "abc_stage_estimate", "abc_index_cost",
                         "abc_spend_one", "abc_odd_transfer", "abc_point_unique"} <= forward)
        self.assertTrue({"abc_fresh_descent", "abc_square_descent", "abc_estimate_scale",
                         "abc_odd_point", "abc_fresh_unique"} <= back)
        self.assertNotIn("AbcUniform", forward | back)
        self.assertTrue({"abc_fresh_to_chain", "abc_chain_to_fresh", "abc_fresh_laws"}
                        <= self.reached("abc_return"))
        self.assertIn("AbcFreshLaws", self.reached("AbcResult"))

    def test_unsupplied_prime_return_is_rejected(self):
        self.data[audit.NS + "abc_fresh_prime"][3].append(audit.NS + "assumed_prime_return")
        self.rejected("Missing dependency")

    def test_host_arithmetic_in_band_product_is_rejected(self):
        self.data[audit.NS + "abc_band_product"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_unproved_small_prime_estimate_is_rejected(self):
        self.data[audit.NS + "abc_spend_one"][3].append(audit.NS + "unproved_loss_bound")
        self.rejected("Missing dependency")

    def test_host_exponent_in_odd_chain_is_rejected(self):
        self.data[audit.NS + "abc_odd_length"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_count_bound_does_not_require_canonical_encodings(self):
        size = self.reached("AbcAtMost")
        self.assertTrue({"rc_count", "Smaller", "Within", "SameRow"} <= size)
        self.assertFalse({"AbcLabel", "AbcLayout", "AbcPoint", "AbcRadical", "AbcUniform",
                          "CountDivision", "AbcFailure"} & size)
        proof = self.reached("abc_label_count")
        self.assertTrue({"abc_pigeon", "abc_label_decode", "abc_word_decode",
                         "abc_word_modulus", "abc_decode", "residue_unique"} <= proof)
        self.assertFalse({"AbcRange", "AbcRadical", "AbcUniform", "AbcLayout"} & proof)

    def test_encoding_only_two_columns_still_distinguishes_all_three(self):
        src = (audit.HERE / "AbcLabel.lean").read_text()
        label = " ".join(src[src.index("def AbcLabel"):].split("\n\n")[0].split())
        for left, tag, right in [("a", "o", "b"), ("a", "e", "c"), ("b", "d", "c")]:
            self.assertIn(f"AbcWord Q e o B l {left} {tag} i ∧ AbcWord Q e o B l {right} i j", label)
        self.assertIn("IntrinsicSum Q a b c", label)
        self.assertEqual(label.count("AbcWord"), 6)
        self.assertTrue({"abc_width_pair", "abc_columns_bounds", "abc_triple_cost",
                         "abc_volume", "abc_volume_width", "abc_word_pair", "abc_word_length",
                         "abc_append", "abc_digits_range"} <= self.reached("abc_label_bound"))

    def test_range_has_no_factor_or_digit_hypothesis(self):
        src = (audit.HERE / "AbcCoverage.lean").read_text()
        body = src[src.index("def AbcRange"):].split("\n\n")[0].split(":=")[1]
        self.assertEqual(" ".join(body.split()), "∃ n r, AbcPoint Q e o a b c n r ∧ "
                         "Within Q e o c H ∧ Within Q e o r R")
        self.assertFalse({"AbcCap", "AbcLayout", "AbcPattern", "AbcShort", "AbcGroups",
                          "AbcUniform", "CountMultiplicity"} & self.reached("AbcRange"))
        self.assertTrue({"abc_cutoff", "abc_cutoff_bound", "abc_count_failure", "abc_survey",
                         "abc_label_count"} <= self.reached("abc_exponent_count"))

    def test_threshold_and_count_are_independent_of_exponent(self):
        src = (audit.HERE / "AbcSparse.lean").read_text()
        body = src[src.index("def AbcSparse"):].split("\n\n")[0].split(":=")[1]
        self.assertEqual(" ".join(body.split()),
                         "∀ L, rc_count Q e o L → ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧ "
                         "∀ Y, rc_count Q e o Y → Smaller Q e o z Y → "
                         "∃ W T, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ am_mul Q e o L W T ∧ "
                         "Smaller Q e o T Y ∧ AbcAtMost Q e o W (AbcRange Q e o Y Y) ∧ "
                         "∀ k, rc_count Q e o k → AbcAtMost Q e o W (AbcFailure Q e o k Y)")
        proof = self.reached("abc_sparse")
        self.assertTrue({"abc_power_exception", "abc_radix_exists", "abc_radix_after",
                         "abc_ceiling_power", "abc_wide_exists", "abc_saving_width", "abc_coverage",
                         "abc_label_bound", "abc_label_decode", "abc_pigeon"} <= proof)
        self.assertFalse({"AbcUniform", "AbcTail", "AbcGroupBound", "AbcPatternBound"} & proof)
        self.assertIn("abc_census_laws", self.reached("abc_return"))
        self.assertIn("AbcSparse", self.reached("AbcResult"))

    def test_unproved_counting_rule_is_rejected(self):
        self.data[audit.NS + "abc_label_count"][3].append(audit.NS + "assumed_injection_bound")
        self.rejected("Missing dependency")

    def test_host_arithmetic_in_decoding_is_rejected(self):
        self.data[audit.NS + "abc_word_decode"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_mass_uses_the_same_radical_and_gap(self):
        for name in ("AbcMass", "AbcHigh", "AbcLight"):
            definition = self.reached(name)
            self.assertTrue({"AbcPoint", "AbcRadical", "IntrinsicSum", "Smaller", "Within",
                             "am_mul", "rpow_at"} <= definition)
            self.assertFalse({"AbcCap", "CountMultiplicity", "AbcUniform", "AbcTail",
                              "AbcLabel", "AbcHighLimit", "AbcMassLimit"} & definition)
        self.assertTrue({"abc_gap_select", "abc_repeat", "abc_mass_gap", "abc_dilate",
                         "rpow_product"} <= self.reached("abc_mass_gap_laws"))

    def test_copy_bound_is_unconditional_and_shared_across_exponents(self):
        src = (audit.HERE / "AbcLight.lean").read_text()
        body = src[src.index("def AbcLightSparse"):].split("\n\n")[0].split(":=")[1]
        self.assertEqual(" ".join(body.split()),
                         "∀ L, rc_count Q e o L → ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧ "
                         "∀ Y, rc_count Q e o Y → Smaller Q e o z Y → "
                         "∃ W T, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ am_mul Q e o L W T ∧ "
                         "Smaller Q e o T Y ∧ ∀ k, rc_count Q e o k → "
                         "AbcAtMost Q e o W (AbcLight Q e o h v k Y)")
        self.assertTrue({"abc_spare_grows", "abc_light_sparse", "abc_light_label",
                         "abc_ceiling_room", "abc_label_copies", "abc_append", "abc_decode",
                         "abc_label_decode", "abc_pigeon"} <= self.reached("abc_mass_widths"))
        for proof in ("abc_mass_widths", "abc_high_exception", "abc_moving_index"):
            self.assertFalse({"AbcUniform", "AbcTail", "AbcMassSparse", "AbcHighLimit",
                              "AbcMassLimit"} & self.reached(proof))

    def test_full_and_high_counts_fix_the_exponent_first(self):
        for stem, name, test in (("AbcMassLift", "AbcMassLimit", "AbcMass Q e o k Y"),
                                 ("AbcHighLift", "AbcHighLimit", "AbcHigh Q e o h v k Y")):
            src = (audit.HERE / (stem + ".lean")).read_text()
            body = src[src.index("def " + name):].split("\n\n")[0].split(":=")[1]
            self.assertEqual(" ".join(body.split()),
                             "∀ k, rc_count Q e o k → (¬ SameRow Q k o) → "
                             "∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧ "
                             "∀ Y, rc_count Q e o Y → Smaller Q e o z Y → "
                             "∃ W, rc_count Q e o W ∧ Smaller Q e o W Y ∧ "
                             f"AbcAtMost Q e o W ({test})")
        self.assertTrue({"abc_linear_fails", "AbcHigh", "AbcAtMost"} <=
                        self.reached("abc_moving_index"))

    def test_mass_implications_are_supplied_in_both_directions(self):
        self.assertTrue({"AbcMassSparse", "AbcMassLimit", "AbcHighLimit", "AbcMovingIndex",
                         "AbcMassGapLaws", "AbcLightSparse"} <= self.reached("AbcResult"))
        self.assertIn("abc_mass_laws", self.reached("abc_return"))
        self.assertTrue({"abc_mass_lift", "abc_mass_tail", "abc_high_lift", "abc_high_tail",
                         "abc_tail_uniform", "abc_uniform_tail", "abc_mass_limit", "abc_mass_high",
                         "abc_tail_mass", "abc_tail_light", "abc_mass_widths", "abc_moving_index",
                         "abc_mass_gap_laws"} <= self.reached("abc_mass_laws"))
        self.assertTrue({"abc_high_exception", "abc_mass_support", "abc_mass_power",
                         "abc_power_iterate"} <= self.reached("abc_tail_light"))

    def test_external_label_arithmetic_is_rejected(self):
        self.data[audit.NS + "abc_label_copies"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_assumed_power_bound_is_rejected(self):
        self.data[audit.NS + "abc_mass_power"][3].append(audit.NS + "assumed_power_bound")
        self.rejected("Missing dependency")

    def test_ceiling_changes_only_the_height_power(self):
        def body(stem):
            src = (audit.HERE / (stem + ".lean")).read_text()
            return " ".join(src[src.index("def " + stem):].split("\n\n")[0].split(":=")[1].split())
        mass = body("AbcMass")
        self.assertEqual(mass.count("rpow_at Q e o c k x"), 1)
        self.assertEqual(body("AbcCeilingMass"),
                         mass.replace("rpow_at Q e o c k x", "rpow_at Q e o Y k x"))
        for definition in ("AbcCeilingMass", "AbcSmallRadical", "AbcLargeRadical"):
            self.assertFalse({"AbcCap", "AbcUniform", "AbcTail", "CountMultiplicity",
                              "AbcHigh", "AbcLight", "AbcDegree"} & self.reached(definition))

    def test_bucket_code_spends_the_saving_on_the_same_entry(self):
        self.assertTrue({"abc_bucket_radical", "abc_bucket_width", "abc_bucket_iterate",
                         "abc_label_bound", "abc_digits_range", "abc_index_order"} <=
                        self.reached("abc_bucket_entry"))
        self.assertTrue({"abc_pigeon", "abc_decode", "abc_word_modulus", "abc_label_decode",
                         "abc_append", "rpow_congr"} <= self.reached("abc_bucket_code"))
        self.assertTrue({"abc_bucket_entry", "abc_bucket_code", "abc_bucket_scale",
                         "abc_bucket_length", "abc_ceiling_room"} <= self.reached("abc_bucket_sparse"))

    def test_radical_partition_is_supplied_and_disjoint(self):
        self.assertTrue({"abc_point_unique", "rpow_congr"} <= self.reached("abc_radical_separate"))
        self.assertTrue({"abc_radical_split", "abc_radical_separate", "abc_large_light",
                         "abc_tight_radical", "abc_large_sparse", "abc_bucket_indices",
                         "abc_small_varying", "abc_varying_tail", "abc_high_lift"} <=
                        self.reached("abc_bucket_laws"))
        self.assertTrue({"abc_ceiling_light", "abc_high_small", "abc_tight_radical",
                         "abc_radical_separate"} <= self.reached("abc_large_sparse"))
        self.assertFalse({"AbcUniform", "AbcTail", "AbcSmallLimit", "AbcMassLimit"} &
                         self.reached("abc_large_sparse"))

    def test_unrestricted_count_has_no_cut_on_the_label(self):
        self.assertTrue({"AbcMass", "AbcCeilingMass", "AbcAtMost", "rpow_at", "am_mul"} <=
                        self.reached("AbcFullCount"))
        self.assertFalse({"AbcLight", "AbcHigh", "AbcLargeRadical", "AbcSmallRadical",
                          "AbcCap", "AbcDegree", "AbcUniform"} & self.reached("AbcFullCount"))
        proof = self.reached("abc_full_count")
        self.assertTrue({"abc_first_ceiling", "abc_ceiling_transfer", "abc_bucket_sparse",
                         "abc_all_ceilings", "abc_enlarge", "abc_mass_ceiling",
                         "abc_radix_exists", "abc_swap_indices"} <= proof)
        self.assertFalse({"AbcUniform", "AbcTail", "AbcDegree", "AbcMassLimit", "AbcSmallLimit",
                          "AbcVaryingCut", "AbcMassSparse", "AbcHighLimit"} & proof)

    def test_fixed_degree_precedes_the_exponent_and_uses_actual_heights(self):
        src = (audit.HERE / "AbcFixedDegree.lean").read_text()
        degree = src[src.index("def AbcDegree"):].split("\n\n")[0]
        self.assertEqual(" ".join(degree.split()),
                         "def AbcDegree (Q : X → X → Prop) (e o d : X) : Prop := "
                         "∀ k, rc_count Q e o k → (¬ SameRow Q k o) → "
                         "∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧ "
                         "∀ Y, rc_count Q e o Y → Smaller Q e o Z Y → "
                         "∃ W U, rc_count Q e o W ∧ rpow_at Q e o Y d U ∧ Smaller Q e o W U ∧ "
                         "AbcAtMost Q e o W (AbcMass Q e o k Y)")
        self.assertIn("abc_moment_laws", self.reached("abc_return"))
        self.assertTrue({"abc_mass_degree", "abc_degree_lift", "abc_degree_tail",
                         "abc_tail_uniform", "abc_full_count", "abc_ceiling_obstruction",
                         "abc_bucket_laws"} <= self.reached("abc_moment_laws"))
        self.assertNotIn("AbcCeilingMass", self.reached("abc_degree_tail"))

    def test_ceiling_counterexample_is_a_concrete_sum(self):
        proof = self.reached("abc_ceiling_obstruction")
        self.assertTrue({"abc_small_example", "AbcCeilingMass", "AbcAtMost",
                         "abc_power_strict", "abc_dilate"} <= proof)
        self.assertFalse({"AbcUniform", "AbcMass", "AbcDegree", "AbcTail"} & proof)

    def test_assumed_tight_radical_is_rejected(self):
        self.data[audit.NS + "abc_tight_radical"][3].append(audit.NS + "assumed_radical_estimate")
        self.rejected("Missing dependency")

    def test_native_digit_width_is_rejected(self):
        self.data[audit.NS + "abc_bucket_width"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_degree_ratio_uses_one_pair_for_all_larger_heights(self):
        src = (audit.HERE / "AbcDegreeRatio.lean").read_text()
        degree = src[src.index("def AbcDegreeRatio"):].split("\n\n")[0]
        self.assertEqual(" ".join(degree.split()),
                         "def AbcDegreeRatio (Q : X → X → Prop) (e o : X) : Prop := "
                         "∀ l, rc_count Q e o l → (¬ SameRow Q l o) → "
                         "∃ d m t Z, rc_count Q e o d ∧ (¬ SameRow Q d o) ∧ rc_count Q e o m ∧ "
                         "(¬ SameRow Q m o) ∧ am_mul Q e o l d t ∧ Within Q e o t m ∧ "
                         "rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧ "
                         "∀ Y, rc_count Q e o Y → Smaller Q e o Z Y → "
                         "∃ W U, rc_count Q e o W ∧ rpow_at Q e o Y d U ∧ Smaller Q e o W U ∧ "
                         "AbcAtMost Q e o W (AbcMass Q e o m Y)")
        self.assertTrue({"abc_mass_raise", "abc_degree_lift", "abc_mass_support"} <=
                        self.reached("abc_ratio_tail"))
        self.assertTrue({"abc_ratio_tail", "abc_degree_ratio"} <= self.reached("abc_moment_laws"))
        self.assertNotIn("AbcCeilingMass", self.reached("abc_ratio_tail"))

    def test_single_pair_capacity_is_independent_of_the_desired_bound(self):
        self.assertTrue({"IntrinsicSum", "am_mul", "Smaller", "Within"} <= self.reached("AbcCapacity"))
        self.assertFalse({"AbcMass", "AbcCeilingMass", "AbcAtMost", "AbcUniform", "AbcTail",
                          "AbcDegreeRatio"} & self.reached("AbcCapacity"))
        self.assertTrue({"abc_pigeon", "abc_dilate", "abc_capacity_iff", "abc_capacity_of_total",
                         "AbcMass", "AbcCeilingMass"} <= self.reached("abc_capacity_laws"))
        self.assertIn("abc_capacity_laws", self.reached("abc_moment_laws"))

    def test_same_divisors_constrain_all_three_legs(self):
        src = (audit.HERE / "AbcSlopeBox.lean").read_text()
        box = " ".join(src[src.index("def AbcSlopeBox"):].split("\n\n")[0].split())
        self.assertEqual(box, "def AbcSlopeBox (Q : X → X → Prop) (e o Y x y z a b c : X) : Prop := "
                         "∃ n r, AbcPoint Q e o a b c n r ∧ Within Q e o c Y ∧ "
                         "CountDvd Q e o x a ∧ CountDvd Q e o y b ∧ CountDvd Q e o z c")
        proof = self.reached("abc_slope_box")
        self.assertTrue({"abc_slope_slot", "residue_exists", "abc_slope_narrow",
                         "abc_slope_divisor", "abc_split_coprime", "crt_product_dvd",
                         "abc_slope_equal", "abc_pigeon"} <= proof)
        self.assertFalse({"AbcDigits", "AbcSlopeKey", "AbcRepeatLeg", "AbcCap", "AbcUniform",
                          "AbcTail", "AbcMass", "AbcSlopeException"} & proof)

    def test_linear_comparison_uses_actual_height_and_no_cutoff(self):
        src = (audit.HERE / "AbcSlopeActual.lean").read_text()
        test = " ".join(src[src.index("def AbcSlopeLinear"):].split("\n\n")[0].split())
        self.assertEqual(test, "def AbcSlopeLinear (Q : X → X → Prop) (e o B x y z a b c : X) : Prop := "
                         "∃ n r u, AbcPoint Q e o a b c n r ∧ AbcRepeatLeg Q e o a x ∧ "
                         "AbcRepeatLeg Q e o b y ∧ AbcRepeatLeg Q e o c z ∧ "
                         "am_mul Q e o B r u ∧ Within Q e o u c")
        proof = self.reached("abc_slope_linear")
        self.assertTrue({"abc_repeat_legs_mul", "abc_split_radical", "abc_slope_threshold",
                         "abc_slope_band", "abc_slope_digit_bound", "abc_slope_quotient",
                         "abc_slope_cross_bound", "abc_slope_divisor", "abc_pigeon"} <= proof)
        self.assertFalse({"AbcSlopeBox", "AbcSlopeException", "AbcUniform", "AbcTail",
                          "AbcCapacity", "AbcCap"} & proof)

    def test_exception_comparison_is_independent_of_its_code(self):
        src = (audit.HERE / "AbcSlopeKey.lean").read_text()
        test = " ".join(src[src.index("def AbcSlopeException"):].split("\n\n")[0].split())
        self.assertEqual(test, "def AbcSlopeException (Q : X → X → Prop) (e o k l x y z a b c : X) : Prop := "
                         "∃ n r u v, AbcPoint Q e o a b c n r ∧ AbcRepeatLeg Q e o a x ∧ "
                         "AbcRepeatLeg Q e o b y ∧ AbcRepeatLeg Q e o c z ∧ "
                         "rpow_at Q e o r l u ∧ rpow_at Q e o c k v ∧ Smaller Q e o u v")
        self.assertFalse({"AbcDigits", "AbcSlopeKey", "AbcSlopeBox", "AbcAtMost",
                          "AbcCap", "AbcTail", "AbcUniform"} & self.reached("AbcSlopeException"))
        self.assertFalse({"AbcSlopeException", "AbcAtMost", "AbcUniform", "AbcTail"} &
                         self.reached("AbcSlopeKey"))

    def test_exception_class_is_supplied_and_unique(self):
        src = (audit.HERE / "AbcSlopeRepeats.lean").read_text()
        leg = " ".join(src[src.index("def AbcRepeatLeg"):].split("\n\n")[0].split())
        self.assertEqual(leg, "def AbcRepeatLeg (Q : X → X → Prop) (e o a x : X) : Prop := "
                         "rc_count Q e o x ∧ ∃ t, AbcRadical Q e o a t ∧ am_mul Q e o t x a")
        proof = self.reached("abc_slope_cover")
        self.assertTrue({"abc_repeat_legs", "abc_repeat", "abc_radical_exists",
                         "abc_repeat_leg_unique", "abc_radical_unique", "am_cancel"} <= proof)
        self.assertFalse({"AbcSlopeKey", "AbcDigits", "AbcCap", "AbcUniform"} & proof)

    def test_one_bound_k_applies_to_every_exception_class(self):
        src = (audit.HERE / "AbcSlopeLaws.lean").read_text()
        stmt = " ".join(src[src.index("def AbcSlopeLaws"):].split("\n\n")[0].split())
        self.assertTrue(stmt.endswith(
            "∀ k, rc_count Q e o k → ∃ l, IntrinsicSum Q k e l ∧ "
            "(∀ a b c n r u v, AbcPoint Q e o a b c n r → "
            "rpow_at Q e o r l u → rpow_at Q e o c k v → Smaller Q e o u v → "
            "∃ x y z, AbcSlopeException Q e o k l x y z a b c ∧ "
            "∀ i j d, AbcSlopeException Q e o k l i j d a b c → "
            "SameRow Q x i ∧ SameRow Q y j ∧ SameRow Q z d) ∧ "
            "∀ x y z, AbcAtMost Q e o k (AbcSlopeException Q e o k l x y z)"))
        self.assertIn("abc_slope_laws", self.reached("abc_return"))
        self.assertTrue({"abc_slope_cover", "abc_slope_exceptions", "abc_slope_box",
                         "abc_slope_linear"} <= self.reached("abc_slope_laws"))

    def test_exception_count_needs_both_cross_products(self):
        proof = self.reached("abc_slope_exceptions")
        self.assertTrue({"abc_slope_loss", "abc_split_radical", "abc_slope_position",
                         "abc_slope_digits", "abc_slope_power_cross", "abc_slope_key_decode",
                         "abc_slope_cross_bound", "abc_slope_divisor", "abc_slope_equal",
                         "abc_pigeon", "abc_index_order"} <= proof)
        self.assertFalse({"AbcSlopeBox", "AbcSlopeLinear", "AbcCap", "AbcUniform", "AbcTail",
                          "AbcDegreeRatio", "AbcMass", "AbcCapacity", "AbcCeilingMass"} & proof)
        src = (audit.HERE / "AbcSlopeExceptions.lean").read_text()
        decode = src[src.index("theorem abc_slope_key_decode"):].split("\n\n")[0]
        self.assertIn("kl first second same aj", decode)
        self.assertIn("kl second first (am_rev same) ib", decode)

    def test_assumed_cross_product_estimate_is_rejected(self):
        self.data[audit.NS + "abc_slope_power_cross"][3].append(audit.NS + "assumed_cross_bound")
        self.rejected("Missing dependency")

    def test_native_position_in_exception_count_is_rejected(self):
        self.data[audit.NS + "abc_slope_position"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_output_entry_has_no_height_or_summand_cutoff(self):
        src = (audit.HERE / "AbcOutputEntry.lean").read_text()
        entry = " ".join(src[src.index("def AbcOutputEntry"):].split("\n\n")[0].split())
        self.assertEqual(entry, "def AbcOutputEntry (Q : X → X → Prop) (e o k l Y a b j : X) : Prop := "
                         "rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ "
                         "∃ c n r z t u v, AbcPoint Q e o a b c n r ∧ AbcRepeatLeg Q e o c z ∧ "
                         "Within Q e o z Y ∧ am_mul Q e o j r t ∧ rpow_at Q e o t l u ∧ "
                         "rpow_at Q e o c k v ∧ Smaller Q e o u v")
        failure = " ".join(src[src.index("def AbcOutputFailure"):].split("\n\n")[0].split())
        self.assertEqual(failure, "def AbcOutputFailure (Q : X → X → Prop) (e o k l Y a b c : X) : Prop := "
                         "∃ n r z u v, AbcPoint Q e o a b c n r ∧ AbcRepeatLeg Q e o c z ∧ "
                         "Within Q e o z Y ∧ rpow_at Q e o r l u ∧ rpow_at Q e o c k v ∧ "
                         "Smaller Q e o u v")
        for name in ("AbcOutputEntry", "AbcOutputFailure", "AbcOutputSlice"):
            self.assertFalse({"AbcOutputTail", "AbcOutputRoot", "AbcAtMost", "AbcCap",
                              "AbcLayout", "AbcWord", "AbcCost", "AbcUniform"} & self.reached(name))

    def test_output_cancellation_retains_the_height_radical(self):
        src = (audit.HERE / "AbcOutputHeight.lean").read_text()
        stmt = " ".join(src[src.index("theorem abc_output_height"):].split(" := by")[0].split())
        self.assertIn("am_mul Q e o E z c ∧ am_mul Q e o A B T ∧ am_mul Q e o T E r ∧ "
                      "am_mul Q e o j T R ∧ rpow_at Q e o R l x ∧ rpow_at Q e o z k y ∧ "
                      "am_mul Q e o x E g ∧ (Smaller Q e o u v ↔ Smaller Q e o g y)", stmt)
        self.assertTrue(stmt.endswith("(Smaller Q e o u v → Smaller Q e o c h)"))
        proof = self.reached("abc_output_height")
        self.assertTrue({"abc_split_radical", "abc_output_cancel", "abc_dilate",
                         "rpow_product", "divisor_within"} <= proof)
        self.assertFalse({"AbcSlopeException", "AbcUniform", "AbcTail", "AbcOutputRoot",
                          "AbcOutputTail"} & proof)

    def test_output_cost_is_constructed_for_both_original_summands(self):
        proof = self.reached("abc_output_columns")
        self.assertTrue({"abc_output_cancel", "abc_output_cost", "abc_output_budget",
                         "abc_group_cost", "abc_join_cost", "abc_split_radical", "abc_power_iterate",
                         "abc_radical_exists"} <= proof)
        self.assertFalse({"AbcUniform", "AbcOutputTail", "AbcTail", "AbcSlopeException",
                          "AbcTripleGroups", "AbcOutputRoot"} & proof)
        self.assertFalse({"AbcCap", "AbcGroups", "AbcCost", "AbcUniform"} &
                         self.reached("abc_output_budget"))

    def test_output_count_starts_with_the_label_and_decodes_both_columns(self):
        proof = self.reached("abc_output_count")
        self.assertTrue({"abc_output_widths", "abc_output_ceiling", "abc_output_columns",
                         "abc_output_places", "abc_output_layout", "abc_output_word", "abc_word_length",
                         "abc_label_pair", "abc_word_decode", "abc_pigeon", "abc_output_unit",
                         "abc_output_forget", "abc_point_unique"} <= proof)
        self.assertFalse({"AbcTail", "AbcOutputRoot", "AbcOutputTail", "AbcUniform", "AbcMass",
                          "AbcSlopeException", "AbcDegreeRatio", "AbcCeilingMass"} & proof)
        src = (audit.HERE / "AbcOutputWord.lean").read_text()
        self.assertIn("AbcWord Q e o B l a j r ∧ AbcWord Q e o B l b r i", src)

    def test_output_scale_is_chosen_before_the_ceiling(self):
        src = (audit.HERE / "AbcOutputLaws.lean").read_text()
        stmt = " ".join(src[src.index("def AbcOutputLaws"):].split("\n\n")[0].split())
        self.assertTrue(stmt.endswith(
            "∃ d, IntrinsicSum Q e e d ∧ ∀ k, rc_count Q e o k → ∃ l, IntrinsicSum Q k e l ∧ "
            "AbcOutputSparse Q e o k l ∧ ∀ D', rc_count Q e o D' → Within Q e o d D' → "
            "∃ m p v V, am_mul Q e o l D' m ∧ am_mul Q e o k D' p ∧ "
            "IntrinsicSum Q p d v ∧ IntrinsicSum Q v e V ∧ AbcOutputCount Q e o k l m V"))
        src = (audit.HERE / "AbcOutputCount.lean").read_text()
        count = " ".join(src[src.index("def AbcOutputCount"):].split("\n\n")[0].split())
        self.assertEqual(count, "def AbcOutputCount (Q : X → X → Prop) (e o k l m V : X) : Prop := "
                         "∀ L, rc_count Q e o L → ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧ "
                         "∀ Y, rc_count Q e o Y → Smaller Q e o Z Y → ∃ W U T P, rc_count Q e o W ∧ "
                         "(¬ SameRow Q W o) ∧ rpow_at Q e o W m U ∧ am_mul Q e o L U T ∧ "
                         "rpow_at Q e o Y V P ∧ Smaller Q e o T P ∧ "
                         "AbcAtMost Q e o W (AbcOutputEntry Q e o k l Y) ∧ "
                         "AbcAtMost Q e o W (AbcOutputFailure Q e o k l Y)")
        self.assertTrue({"abc_output_count", "abc_output_slice", "rpow_product"} <=
                        self.reached("abc_output_sparse"))
        self.assertIn("abc_output_laws", self.reached("abc_return"))

    def test_output_root_asks_only_about_one_value_at_a_time(self):
        src = (audit.HERE / "AbcOutputSlice.lean").read_text()
        cut = " ".join(src[src.index("def AbcOutputSlice"):].split("\n\n")[0].split())
        self.assertEqual(cut, "def AbcOutputSlice (Q : X → X → Prop) (e o k l z a b j : X) : Prop := "
                         "rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ ∃ c n r t u v, "
                         "AbcPoint Q e o a b c n r ∧ AbcRepeatLeg Q e o c z ∧ "
                         "am_mul Q e o j r t ∧ rpow_at Q e o t l u ∧ rpow_at Q e o c k v ∧ "
                         "Smaller Q e o u v")
        src = (audit.HERE / "AbcOutputEmpty.lean").read_text()
        root = " ".join(src[src.index("def AbcOutputRoot"):].split("\n\n")[0].split())
        self.assertEqual(root, "def AbcOutputRoot (Q : X → X → Prop) (e o : X) : Prop := "
                         "∀ k l, rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l → "
                         "∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧ ∀ z, rc_count Q e o z → "
                         "Smaller Q e o Z z → ∃ W U x, rc_count Q e o W ∧ IntrinsicSum Q W e U ∧ "
                         "rpow_at Q e o U l x ∧ Within Q e o x z ∧ "
                         "AbcAtMost Q e o W (AbcOutputSlice Q e o k l z)")
        proof = self.reached("abc_output_root")
        self.assertTrue({"abc_output_empty", "abc_output_fill", "abc_output_lift",
                         "abc_output_height", "abc_output_root_tail", "abc_repeat_legs",
                         "abc_tail_uniform", "abc_uniform_tail"} <= proof)
        self.assertFalse({"AbcOutputEntry", "AbcOutputCount", "AbcOutputSparse", "AbcCap",
                          "AbcMass", "AbcSlopeException"} & proof)

    def test_assumed_output_ceiling_is_rejected(self):
        self.data[audit.NS + "abc_output_columns"][3].append(audit.NS + "assumed_output_cut")
        self.rejected("Missing dependency")

    def test_native_label_counter_is_rejected(self):
        self.data[audit.NS + "abc_output_word"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_slice_split_is_a_forced_factorization(self):
        src = (audit.HERE / "AbcSliceParts.lean").read_text()
        parts = " ".join(src[src.index("def AbcSliceParts"):].split("\n\n")[0].split())
        self.assertIn("am_mul Q e o E z c ∧ AbcRadical Q e o z G ∧ rc_count Q e o F ∧ "
                      "(¬ SameRow Q F o) ∧ am_mul Q e o G F E", parts)
        self.assertIn("CountDvd Q e o p F ↔ CountDvd Q e o p c ∧ ¬ CountDvd Q e o p z", parts)
        self.assertTrue(parts.endswith(
            "SameRow Q E A ∧ SameRow Q z y ∧ SameRow Q G B ∧ SameRow Q F H"))
        self.assertTrue({"abc_radical_exists", "abc_repeat", "abc_divisor_radical",
                         "abc_single_strip", "abc_repeat_leg_unique", "abc_radical_unique",
                         "abc_slice_factor_prime", "am_cancel"} <= self.reached("abc_slice_parts"))

    def test_slice_entries_use_the_actual_exponent_and_label(self):
        src = (audit.HERE / "AbcSliceSelect.lean").read_text()
        entry = " ".join(src[src.index("def AbcSliceEntry"):].split("\n\n")[0].split())
        self.assertEqual(entry, "def AbcSliceEntry (Q : X → X → Prop) (e o k l z G s a b j : X) : Prop := "
                         "AbcOutputSlice Q e o k l z a b j ∧ ∃ y Y J H S Z, rpow_at Q e o z k y ∧ "
                         "am_mul Q e o y y Y ∧ am_mul Q e o j Y J ∧ am_mul Q e o G G H ∧ "
                         "rpow_at Q e o z s S ∧ am_mul Q e o H S Z ∧ Within Q e o J Z")
        self.assertFalse({"AbcCap", "AbcAtMost", "AbcSlicePair", "AbcOutputRoot", "AbcUniform"}
                         & self.reached("AbcSliceEntry"))

    def test_slice_minimum_has_three_possible_products(self):
        src = (audit.HERE / "AbcSliceMin.lean").read_text()
        stmt = " ".join(src[src.index("theorem abc_slice_min"):].split(" := by")[0].split())
        self.assertIn("(AB : am_mul Q e o A B T) (AF : am_mul Q e o A F u) (BF : am_mul Q e o B F v)", stmt)
        self.assertTrue(stmt.endswith("∃ p q, (SameRow Q p T ∨ SameRow Q p u ∨ SameRow Q p v) ∧ "
                                      "rpow_at Q e o p h q ∧ Within Q e o q z"))
        proof = self.reached("abc_slice_select")
        self.assertTrue({"abc_slice_min", "abc_slice_power", "abc_output_height", "abc_slice_factor",
                         "abc_slice_choice", "abc_output_cancel", "rc_distance", "abc_dilate"} <= proof)
        self.assertFalse({"AbcCap", "AbcUniform", "AbcAtMost", "AbcOutputRoot"} & proof)

    def test_slice_code_keeps_the_label_and_orientation(self):
        src = (audit.HERE / "AbcSliceDecode.lean").read_text()
        code = " ".join(src[src.index("def AbcSliceCode"):].split("\n\n")[0].split())
        self.assertIn("am_mul Q e o W u t ∧ IntrinsicSum Q t i v", code)
        self.assertTrue(code.endswith("∃ r, AbcWord Q e o B m x j r ∧ AbcWord Q e o B m y r i"))
        self.assertTrue({"abc_decode", "abc_slice_untag", "abc_label_pair", "abc_word_decode",
                         "am_congr", "ag_rows"} <= self.reached("abc_slice_decode"))

    def test_slice_scale_precedes_every_sum(self):
        src = (audit.HERE / "AbcSliceLaws.lean").read_text()
        laws = " ".join(src[src.index("def AbcSliceLaws"):].split("\n\n")[0].split())
        self.assertTrue(laws.endswith(
            "∀ s D', rc_count Q e o s → rc_count Q e o D' → (¬ SameRow Q D' o) → "
            "∃ m p v V, am_mul Q e o h D' m ∧ am_mul Q e o s D' p ∧ IntrinsicSum Q p i v ∧ "
            "IntrinsicSum Q v e V ∧ AbcSliceCount Q e o k l s m V"))
        src = (audit.HERE / "AbcSliceCount.lean").read_text()
        count = " ".join(src[src.index("def AbcSliceCount"):].split("\n\n")[0].split())
        self.assertEqual(count, "def AbcSliceCount (Q : X → X → Prop) (e o k l s m V : X) : Prop := "
                         "∀ L, rc_count Q e o L → ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧ "
                         "∀ z, rc_count Q e o z → Smaller Q e o Z z → ∃ G W U N Y, AbcRadical Q e o z G ∧ "
                         "rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ rpow_at Q e o W m U ∧ am_mul Q e o L U N ∧ "
                         "rpow_at Q e o z V Y ∧ Smaller Q e o N Y ∧ AbcAtMost Q e o W (AbcSliceEntry Q e o k l z G s)")

    def test_slice_count_uses_recovered_columns_and_pigeonhole(self):
        proof = self.reached("abc_slice_count")
        self.assertTrue({"abc_slice_columns", "abc_group_cost", "abc_join_cost", "abc_slice_select",
                         "abc_slice_pack", "abc_output_layout", "abc_slice_tag", "abc_slice_decode",
                         "abc_output_ceiling", "abc_output_widths", "abc_pigeon"} <= proof)
        self.assertFalse({"AbcTail", "AbcOutputRoot", "AbcOutputTail", "AbcUniform", "AbcMass",
                          "AbcSliceSavings", "AbcSliceFirst", "AbcOutputCount"} & proof)

    def test_slice_savings_cover_all_ordinary_exceptions(self):
        src = (audit.HERE / "AbcSliceBounds.lean").read_text()
        sums = " ".join(src[src.index("def AbcSliceSum"):].split("\n\n")[0].split())
        self.assertEqual(sums, "def AbcSliceSum (Q : X → X → Prop) (e o k l z a b c : X) : Prop := "
                         "∃ n r u v, AbcPoint Q e o a b c n r ∧ AbcRepeatLeg Q e o c z ∧ "
                         "rpow_at Q e o r l u ∧ rpow_at Q e o c k v ∧ Smaller Q e o u v")
        self.assertTrue({"abc_slice_balance", "abc_slice_take", "abc_slice_scales", "abc_slice_forget",
                         "abc_slice_unit", "abc_slice_all", "abc_slice_light", "abc_point_unique"}
                        <= self.reached("abc_slice_savings"))
        self.assertIn("AbcSliceLaws", self.reached("AbcResult"))

    def test_slice_first_states_the_restriction_on_all_labels(self):
        src = (audit.HERE / "AbcSliceFirst.lean").read_text()
        first = " ".join(src[src.index("def AbcSliceFirst"):].split("\n\n")[0].split())
        self.assertIn("IntrinsicSum Q W e u ∧ rpow_at Q e o u d x ∧ Smaller Q e o x z", first)
        self.assertTrue(first.endswith(
            "AbcAtMost Q e o W (AbcSliceSum Q e o e d z) ∧ (AbcCap Q e o z N → Within Q e o z v) ∧ "
            "(Within Q e o z v → AbcAtMost Q e o W (AbcOutputSlice Q e o e d z))"))
        self.assertTrue({"abc_cap_iff", "divisor_within"} <= self.reached("abc_slice_first"))
        self.assertFalse({"AbcUniform", "AbcTail", "AbcOutputRoot"} & self.reached("abc_slice_laws"))

    def test_slice_full_label_count_chooses_the_exponent_first(self):
        src = (audit.HERE / "AbcSliceLaws.lean").read_text()
        self.assertIn("∀ N, rc_count Q e o N → AbcSliceFirst Q e o d N", src)
        self.assertIn("∀ N, rc_count Q e o N → AbcSliceWideCount Q e o k l N", src)
        src = (audit.HERE / "AbcSliceWideCount.lean").read_text()
        wide = " ".join(src[src.index("def AbcSliceWideCount"):].split("\n\n")[0].split())
        self.assertEqual(wide, "def AbcSliceWideCount (Q : X → X → Prop) (e o k l N : X) : Prop := "
                         "∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧ ∀ z G A, rc_count Q e o z → "
                         "Smaller Q e o Z z → AbcRadical Q e o z G → rpow_at Q e o G N A → "
                         "Within Q e o z A → ∃ W u x y, rc_count Q e o W ∧ IntrinsicSum Q W e u ∧ "
                         "rpow_at Q e o u l x ∧ rpow_at Q e o z k y ∧ Smaller Q e o x y ∧ "
                         "AbcAtMost Q e o W (AbcOutputSlice Q e o k l z)")
        proof = self.reached("abc_slice_wide_count")
        self.assertTrue({"abc_slice_reserve", "abc_slice_indices", "abc_slice_take",
                         "abc_output_cancel", "abc_output_cost", "abc_slice_wide_code", "abc_pigeon",
                         "abc_output_ceiling", "abc_word_decode", "abc_divisor_radical"} <= proof)
        self.assertFalse({"AbcSliceEntry", "AbcUniform", "AbcTail", "AbcOutputRoot"} & proof)

    def test_raised_pair_does_not_encode_an_estimate(self):
        src = (audit.HERE / "AbcRaisedPair.lean").read_text()
        pair = " ".join(src[src.index("def AbcRaisedPair"):].split("\n\n")[0].split())
        self.assertEqual(pair, "def AbcRaisedPair (Q : X → X → Prop) (e o d x y : X) : Prop := "
                         "∃ a b, rc_count Q e o a ∧ rc_count Q e o b ∧ "
                         "rpow_at Q e o a d x ∧ rpow_at Q e o b d y")
        self.assertFalse({"AbcUniform", "AbcCap", "AbcPoint", "AbcRadical", "AbcEstimate",
                          "AbcAtMost", "AbcRaisedData"} & self.reached("AbcRaisedPair"))
        uniform = " ".join(src[src.index("def AbcRaisedUniform"):].split("\n\n")[0].split())
        self.assertTrue(uniform.endswith(
            "∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∃ h, rc_count Q e o h ∧ ¬ SameRow Q h o ∧ "
            "∀ x y z m s, AbcPoint Q e o x y z m s → AbcRaisedPair Q e o d x y → "
            "AbcEstimate Q e o z s k h"))

    def test_raised_quotient_is_read_twice(self):
        src = (audit.HERE / "AbcRaisedData.lean").read_text()
        data = " ".join(src[src.index("def AbcRaisedData"):].split("\n\n")[0].split())
        for part in ("am_mul Q e o c q z ∧ am_mul Q e o r q h", "am_mul Q e o r u s",
                     "am_mul Q e o u g q ∧ am_mul Q e o s g h",
                     "AbcRepeatLeg Q e o c A ∧ AbcRepeatLeg Q e o z B ∧ am_mul Q e o A g B",
                     "Within Q e o c z ∧ Within Q e o z V ∧ Within Q e o q v"):
            self.assertIn(part, data)
        proof = self.reached("abc_raised_data")
        self.assertTrue({"abc_odd_power_divides", "cd_diff", "abc_raised_height", "abc_raised_support",
                         "abc_raised_exact", "abc_raised_repeat", "abc_split_radical", "abc_dvd_cancel",
                         "abc_prime_of_power", "abc_divisor_radical"} <= proof)
        self.assertFalse({"AbcRaisedUniform", "AbcUniform", "AbcAtMost", "AbcEstimate"} & proof)
        self.assertTrue({"abc_point_unique", "am_cancel", "rpow_unique", "abc_repeat_leg_unique"}
                        <= self.reached("abc_raised_unique"))

    def test_raised_comparison_keeps_the_full_coefficient_power(self):
        src = (audit.HERE / "AbcRaisedLaws.lean").read_text()
        laws = " ".join(src[src.index("def AbcRaisedLaws"):].split("\n\n")[0].split())
        self.assertIn("∃ t d, IntrinsicSum Q i i t ∧ IntrinsicSum Q t e d ∧ "
                      "(AbcUniform Q e o ↔ AbcRaisedUniform Q e o d) ∧ "
                      "(AbcUniform Q e o ↔ AbcRaisedRoot Q e o d)", laws)
        self.assertTrue(laws.endswith(
            "am_mul Q e o k d p → IntrinsicSum Q p t j → rc_count Q e o H → (¬ SameRow Q H o) → "
            "rpow_at Q e o H d D' → rc_count Q e o I → Within Q e o I D' → "
            "rc_count Q e o S → Within Q e o S h → AbcReading Q e o c r k H R T Y → "
            "Smaller Q e o Y R → AbcReading Q e o z S j I Z U F → Smaller Q e o F Z"))
        proof = self.reached("abc_raised_same")
        self.assertTrue({"abc_raised_budget", "abc_raised_compare", "abc_raised_transfer",
                         "abc_power_iterate", "abc_power_strict", "abc_radix_bound", "abc_dilate"} <= proof)
        self.assertFalse({"AbcUniform", "AbcRaisedUniform", "AbcRaisedRoot"} & proof)

    def test_powered_sparsity_counts_every_pair_before_testing_abc(self):
        src = (audit.HERE / "AbcRaisedSparse.lean").read_text()
        below = " ".join(src[src.index("def AbcRaisedBelow"):].split("\n\n")[0].split())
        self.assertTrue(below.endswith("AbcRaisedPair Q e o d x y ∧ Within Q e o z Y ∧ "
                                       "∃ m s, AbcPoint Q e o x y z m s"))
        proof = self.reached("abc_raised_sparse")
        self.assertTrue({"abc_ceiling_room", "abc_slope_list", "abc_append", "abc_decode",
                         "abc_point_unique", "rpow_add_iff", "rpow_product"} <= proof)
        self.assertFalse({"AbcEstimate", "AbcUniform", "AbcRaisedRoot", "AbcRaisedSlice",
                          "AbcOutputSlice", "AbcReading", "AbcRaisedUniform"} & proof)
        src = (audit.HERE / "AbcRaisedLaws.lean").read_text()
        laws = " ".join(src[src.index("def AbcRaisedLaws"):].split("\n\n")[0].split())
        self.assertIn("∀ L, rc_count Q e o L → ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧ "
                      "∀ Y, rc_count Q e o Y → Smaller Q e o T Y → ∃ W U V, rc_count Q e o W ∧ "
                      "rpow_at Q e o W i U ∧ am_mul Q e o L U V ∧ Smaller Q e o V Y ∧ "
                      "AbcAtMost Q e o W (AbcRaisedBelow Q e o d Y)", laws)

    def test_powered_slice_requires_both_restrictions(self):
        src = (audit.HERE / "AbcRaisedRoot.lean").read_text()
        hit = " ".join(src[src.index("def AbcRaisedSlice"):].split("\n\n")[0].split())
        self.assertTrue(hit.endswith("AbcRaisedPair Q e o d a b ∧ AbcOutputSlice Q e o k l z a b j ∧ "
                                     "∃ x, rpow_at Q e o j l x ∧ Within Q e o x z"))
        root = " ".join(src[src.index("def AbcRaisedRoot"):].split("\n\n")[0].split())
        self.assertTrue(root.endswith("IntrinsicSum Q W e U ∧ rpow_at Q e o U l x ∧ "
                                      "Within Q e o x z ∧ AbcAtMost Q e o W (AbcRaisedSlice Q e o d k l z)"))
        self.assertTrue({"abc_raised_data", "abc_raised_index", "abc_raised_same", "abc_raised_root_bound",
                         "abc_output_lift", "abc_raised_fill", "abc_tail_uniform", "abc_raised_root_forward"}
                        <= self.reached("abc_raised_root"))
        self.assertTrue({"abc_raised_data", "abc_raised_same", "abc_reading_exists", "abc_raised_index"}
                        <= self.reached("abc_raised_uniform"))
        self.assertTrue({"abc_raised_laws", "abc_raised_sparse", "abc_raised_unique",
                         "abc_raised_uniform", "abc_raised_root"} <= self.reached("abc_return"))

    def test_native_power_quotient_is_rejected(self):
        self.data[audit.NS + "abc_odd_power_divides"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_assumed_odd_power_bound_is_rejected(self):
        self.data[audit.NS + "abc_raised_budget"][3].append(audit.NS + "assumed_power_bound")
        self.rejected("Missing dependency")

    def test_power_spacing_uses_the_actual_base_difference(self):
        src = (audit.HERE / "AbcSpanBound.lean").read_text()
        span = " ".join(src[src.index("def AbcPowerSpan"):].split("\n\n")[0].split())
        self.assertTrue(span.endswith(
            "rc_count Q e o p ∧ rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ IntrinsicSum Q p g q ∧ "
            "rpow_at Q e o p d x ∧ rpow_at Q e o q d y ∧ Within Q e o b x ∧ Within Q e o y c ∧ "
            "am_mul Q e o g h t ∧ Within Q e o a t"))
        proof = self.reached("abc_span_bound")
        self.assertTrue({"abc_span_gap", "abc_span_power", "abc_power_mono",
                         "rpow_product", "abc_dilate"} <= proof)
        self.assertFalse({"AbcPoint", "AbcRadical", "AbcReading", "AbcUniform",
                          "AbcPowerRoom", "AbcEstimate", "AbcSpanAll"} & proof)

    def test_power_spacing_uses_one_scale_on_all_terms(self):
        src = (audit.HERE / "AbcSpanRoom.lean").read_text()
        room = " ".join(src[src.index("def AbcPowerRoom"):].split("\n\n")[0].split())
        self.assertTrue(room.endswith(
            "rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ rc_count Q e o t ∧ "
            "am_mul Q e o m a x ∧ am_mul Q e o m b y ∧ am_mul Q e o m c z ∧ "
            "AbcPowerSpan Q e o x y z d t ∧ rpow_at Q e o t d v ∧ rpow_at Q e o m l p ∧ "
            "rpow_at Q e o h d r ∧ am_mul Q e o p r i ∧ Within Q e o v i"))
        self.assertTrue({"abc_span_bound", "abc_span_scale", "abc_dilate"} <= self.reached("abc_span_room"))
        self.assertFalse({"AbcUniform", "AbcSpanAll", "abc_span_source", "abc_span_ready"}
                         & self.reached("abc_span_room"))

    def test_power_spacing_source_is_unconditional(self):
        proof = self.reached("abc_span_source")
        self.assertTrue({"abc_span_bernoulli", "abc_power_mono", "rpow_product", "rc_induct"} <= proof)
        self.assertFalse({"AbcUniform", "AbcEstimate", "AbcRadical", "AbcPowerRoom",
                          "AbcPoint", "AbcSpanAll"} & proof)
        src = (audit.HERE / "AbcSpacingLaws.lean").read_text()
        laws = " ".join(src[src.index("def AbcSpacingLaws"):].split("\n\n")[0].split())
        self.assertIn("AbcPowerRoom Q e o a b c k l r → AbcEstimate Q e o c r k e", laws)
        self.assertIn("∃ u v m x y z, rpow_at Q e o l l u ∧ rpow_at Q e o c k v ∧ "
                      "am_mul Q e o u v m ∧ rc_count Q e o m ∧ (¬ SameRow Q m o)", laws)
        self.assertIn("am_mul Q e o m c z ∧ AbcPowerSpan Q e o x y z l m", laws)

    def test_spacing_multiplier_precedes_every_pair_and_scale(self):
        src = (audit.HERE / "AbcSpacingLaws.lean").read_text()
        laws = " ".join(src[src.index("def AbcSpacingLaws"):].split("\n\n")[0].split())
        self.assertTrue(laws.endswith(
            "∀ F, rc_count Q e o F → (¬ SameRow Q F o) → ∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧ "
            "∀ a b c n r, AbcPoint Q e o a b c n r → AbcSpanTest Q e o a b c r l d F → "
            "AbcEstimate Q e o c r k H"))
        proof = self.reached("abc_span_uniform")
        self.assertTrue({"abc_per_prime", "abc_span_index", "abc_span_room",
                         "abc_swap_indices", "abc_power_strict"} <= proof)
        self.assertFalse({"AbcUniform", "AbcSpanAll", "abc_span_forward"} & proof)
        self.assertFalse({"AbcUniform", "AbcCap", "AbcEstimate"} & self.reached("AbcSpanTest"))
        self.assertTrue({"abc_span_forward", "abc_span_ready", "abc_span_source", "abc_span_uniform",
                         "abc_two_hits", "tally_exists"} <= self.reached("abc_span_iff"))
        self.assertTrue({"abc_spacing_laws", "abc_span_iff", "abc_span_unscaled"} <= self.reached("abc_return"))

    def test_height_side_uses_the_same_product_and_both_factors(self):
        dep = self.reached("abc_quiet_side")
        self.assertTrue({"abc_common_height", "abc_split_radical", "abc_radical_exists",
                         "abc_mul_mono", "abc_power_mono", "read_no_back"} <= dep)
        self.assertFalse({"AbcCommonTest", "AbcUniform", "AbcBandBound"} & dep)
        src = " ".join((audit.HERE / "AbcQuietSide.lean").read_text().split())
        self.assertIn("AbcSmooth Q e o a c ∨ ∃ i j, AbcSmooth Q e o a i ∧ "
                      "AbcSmooth Q e o a j ∧ IntrinsicSum Q i j c", src)

    def test_support_pool_is_constructed_without_choosing_a_global_order(self):
        self.assertTrue({"rc_induct", "abc_quiet_union", "odd_upper"} <= self.reached("abc_quiet_pool"))
        dep = self.reached("abc_quiet_codes")
        self.assertTrue({"abc_quiet_pool", "abc_quiet_pair", "abc_quiet_side", "abc_smooth_pack",
                         "abc_smooth_unpack", "abc_quiet_widen"} <= dep)
        self.assertFalse({"AbcUniform", "AbcTail", "AbcCommonTest", "AbcQuietScale"} & dep)
        self.assertTrue({"abc_smooth_width", "abc_quiet_widen", "abc_power_mono"}
                        <= self.reached("abc_quiet_width"))

    def test_height_exponents_share_the_base_and_ceiling(self):
        dep = self.reached("abc_quiet_scale")
        self.assertTrue({"abc_ceiling_room", "abc_quiet_sizes", "abc_quiet_codes",
                         "abc_quiet_width", "abc_quiet_powers", "abc_quiet_cost", "abc_swap_indices",
                         "rpow_product", "abc_power_iterate", "smaller_cancel"} <= dep)
        src = " ".join((audit.HERE / "AbcQuietIndices.lean").read_text().split())
        self.assertIn("IntrinsicSum Q g E i ∧ IntrinsicSum Q i e a ∧ IntrinsicSum Q n t b ∧ "
                      "IntrinsicSum Q a b K ∧ IntrinsicSum Q K e h", src)
        src = " ".join((audit.HERE / "AbcQuietScale.lean").read_text().split())
        self.assertIn("rpow_at Q e o B h H ∧ Within Q e o Y H ∧ rpow_at Q e o B a V ∧ "
                      "rpow_at Q e o B b I", src)
        self.assertIn("am_mul Q e o I V x ∧ Smaller Q e o x N ∧ am_mul Q e o U U y ∧ "
                      "Smaller Q e o y N ∧ am_mul Q e o I I z ∧ Smaller Q e o Y z", src)

    def test_early_height_decision_uses_a_finite_search(self):
        dep = self.reached("abc_quiet_decide")
        self.assertTrue({"abc_quiet_scan", "cd_scan", "abc_common_height", "abc_quiet_move",
                         "count_gcd", "abc_point_exists", "abc_point_unique", "abc_reading_exists",
                         "rpow_congr"} <= dep)
        self.assertFalse({"AbcUniform", "AbcTail", "AbcCommonTest", "AbcQuietScale"} & dep)
        self.assertTrue({"abc_quiet_decide", "abc_quiet_rows", "abc_smooth_unpack", "abc_pigeon"}
                        <= self.reached("abc_quiet_block"))

    def test_blocks_cover_every_sum_and_every_lower_index(self):
        src = " ".join((audit.HERE / "AbcQuietInterval.lean").read_text().split())
        self.assertIn("Within Q e o N p ∧ IntrinsicSum Q p I q ∧ Within Q e o q Y", src)
        self.assertIn("∃ v, ∀ j, rc_count Q e o j → Within Q e o j k → AbcCommonColumn", src)
        self.assertIn("Smaller Q e o c p) v ↔ AbcCommonColumn Q e o "
                      "(fun c => AbcEarlyHeight Q e o j c ∧ Smaller Q e o c q) v", src)
        self.assertIn("∀ a b n r, AbcPoint Q e o a b c n r → AbcEstimate Q e o c r j e", src)
        dep = self.reached("abc_quiet_interval")
        self.assertTrue({"abc_quiet_block", "abc_quiet_clean", "abc_quiet_lower", "abc_fold_lower",
                         "abc_common_column_prefix"} <= dep)
        self.assertFalse({"AbcUniform", "AbcCommonTest", "abc_common_test", "AbcTail"} & dep)

    def test_height_bound_precedes_every_interval(self):
        src = " ".join((audit.HERE / "AbcQuietLaws.lean").read_text().split())
        self.assertIn("∀ N, rc_count Q e o N → Smaller Q e o Z N → ∃ Y U V I, IntrinsicSum Q N N Y", src)
        self.assertIn("SameRow Q c d ∧ SameRow Q c f' ∧ Within Q e o c Y ∧ ∃ j, "
                      "rc_count Q e o j ∧ Within Q e o j k ∧ AbcEarlyHeight Q e o j c", src)
        self.assertLess(src.index("∀ k t,"), src.index("∃ E m g l n h i a b K Z,"))
        self.assertLess(src.index("∃ E m g l n h i a b K Z,"), src.index("∀ N,"))
        self.assertTrue({"abc_quiet_indices", "abc_quiet_count", "abc_quiet_scale",
                         "abc_quiet_interval"} <= self.reached("abc_quiet_laws"))
        self.assertTrue({"abc_quiet_laws", "AbcQuietLaws"} <= self.reached("abc_return"))
        self.assertFalse({"AbcUniform", "AbcCommonTest", "AbcTail"} & self.reached("abc_quiet_laws"))

    def test_no_assumed_stability_for_the_upper_half(self):
        self.data[audit.NS + "abc_quiet_interval"][3].append(audit.NS + "assumed_stability")
        self.rejected("Missing dependency")

    def test_no_native_scan_for_early_heights(self):
        self.data[audit.NS + "abc_quiet_decide"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_no_unproved_selection_of_the_shorter_side(self):
        self.data[audit.NS + "abc_quiet_side"][3].append(audit.NS + "assumed_support_cut")
        self.rejected("Missing dependency")

    def test_no_assumed_uniform_width(self):
        self.data[audit.NS + "abc_quiet_width"][3].append(audit.NS + "assumed_width")
        self.rejected("Missing dependency")

    def test_ray_least_input_primes_have_an_actual_first_step(self):
        dep = self.reached("abc_ray_support")
        self.assertTrue({"abc_ray_birth", "abc_first_jump", "abc_first_exists",
                         "abc_quiet_decide", "count_euclid"} <= dep)
        self.assertFalse({"AbcUniform", "AbcRayStop", "AbcRaySmall"} & dep)
        src = " ".join((audit.HERE / "AbcRayBirth.lean").read_text().split())
        self.assertIn("AbcEarlyHeight Q e o j c ∧ CountDvd Q e o p c ∧ "
                      "AbcFirstInput Q e o j h x ∧ AbcFirstInput Q e o j c y", src)
        self.assertIn("(¬ CountDvd Q e o p x) ∧ rc_count Q e o q ∧ am_mul Q e o x q y ∧ CountDvd Q e o p q", src)

    def test_ray_unit_through_the_modulus(self):
        dep = self.reached("abc_ray_prefix")
        self.assertTrue({"abc_ray_support", "abc_ray_above", "residue_gap_dvd",
                         "count_prime_factor"} <= dep)
        self.assertFalse({"AbcUniform"} & dep)

    def test_ray_diagonals_belong_to_the_same_selected_lift(self):
        dep = self.reached("abc_ray_seed")
        self.assertTrue({"abc_ray_start", "abc_ray_below", "abc_mirror_pick",
                         "abc_mirror_choice", "abc_mirror_descent"} <= dep)
        self.assertFalse({"AbcUniform"} & dep)
        src = " ".join((audit.HERE / "AbcRayAxes.lean").read_text().split())
        self.assertIn("rpow_at Q e o a q x ∧ rpow_at Q e o b q y ∧ "
                      "IntrinsicSum Q y u z ∧ IntrinsicSum Q z u x", src)

    def test_ray_two_powers_and_the_index_double_together(self):
        dep = self.reached("abc_ray_index")
        self.assertTrue({"abc_ray_seed", "abc_ray_double", "abc_ray_step", "abc_first_branch",
                         "abc_fan_next", "rpow_add"} <= dep)
        self.assertFalse({"AbcUniform", "AbcRayStop"} & dep)
        src = " ".join((audit.HERE / "AbcRayIndex.lean").read_text().split())
        self.assertIn("am_mul Q e o d p q ∧ am_mul Q e o d q V ∧ rc_count Q e o j ∧ "
                      "(¬ SameRow Q j o) ∧ IntrinsicSum Q j e i ∧ am_mul Q e o V l i ∧ "
                      "∀ c, AbcEarlyHeight Q e o k c", src)

    def test_ray_prime_test_uses_the_same_two_powers(self):
        dep = self.reached("abc_ray_predecessor")
        self.assertTrue({"abc_ray_prime", "abc_negative_order", "abc_prime_return",
                         "abc_swap_indices", "abc_support_coprime"} <= dep)
        self.assertFalse({"AbcUniform"} & dep)
        src = " ".join((audit.HERE / "AbcRayPrime.lean").read_text().split())
        self.assertIn("rpow_at Q e o a u x) (by' : rpow_at Q e o b u y) "
                      "(xy : IntrinsicSum Q x y s)", src)

    def test_ray_outer_source_preserves_multiplicities(self):
        dep = self.reached("abc_ray_divisors")
        self.assertTrue({"abc_ray_double", "abc_ray_predecessor", "abc_fresh_divisors",
                         "AbcFirstSource", "AbcRayTrack"} <= dep)
        self.assertFalse({"AbcUniform"} & dep)
        src = " ".join((audit.HERE / "AbcRayDivisors.lean").read_text().split())
        self.assertIn("∀ b, rc_count Q e o b → CountDvd Q e o b B → CongruentCount Q e o V b e", src)

    def test_ray_divisor_fits_every_passing_input(self):
        dep = self.reached("abc_ray_input")
        self.assertTrue({"abc_first_gcd", "count_greatest", "abc_first_exists", "abc_mul_mono"} <= dep)
        self.assertFalse({"AbcUniform", "AbcRayStop", "AbcRaySmall"} & dep)
        src = " ".join((audit.HERE / "AbcRayInput.lean").read_text().split())
        self.assertIn("Smaller Q e o L b ∧ (∀ a, rc_count Q e o a → CountDvd Q e o a b → "
                      "CongruentCount Q e o V a e) ∧ ∀ x, rc_count Q e o x → "
                      "AbcFirstPass Q e o j Y x → CountDvd Q e o b x", src)

    def test_ray_degree_before_modulus_and_height(self):
        dep = self.reached("abc_ray_force")
        self.assertTrue({"abc_ray_input", "abc_ray_divisors", "abc_ray_index",
                         "abc_first_cube_source", "abc_first_tower", "abc_first_step",
                         "abc_quiet_lower"} <= dep)
        self.assertFalse({"AbcUniform", "AbcRayStop", "AbcRaySmall"} & dep)
        src = " ".join((audit.HERE / "AbcRayForce.lean").read_text().split())
        self.assertIn("IntrinsicSum Q E E F ∧ IntrinsicSum Q F F L ∧ IntrinsicSum Q F L I ∧ "
                      "IntrinsicSum Q I e T ∧ rpow_at Q e o d T P' ∧ ∀ k", src)
        self.assertIn("∀ V j, rc_count Q e o j → AbcRayScale Q e o d K V j → "
                      "∀ c, AbcEarlyHeight Q e o k c → AbcRayLarge Q e o E V j c", src)

    def test_ray_late_quotients_preserve_all_prime_powers(self):
        dep = self.reached("abc_ray_still_bound")
        self.assertTrue({"abc_first_mono", "abc_first_exists", "abc_direct_coprime",
                         "crt_product_dvd", "abc_dvd_cancel"} <= dep)
        self.assertFalse({"AbcUniform"} & dep)
        src = " ".join((audit.HERE / "AbcRayJump.lean").read_text().split())
        self.assertIn("am_mul Q e o x q y → CountPrime Q e o p → CountDvd Q e o p q → "
                      "¬ CongruentCount Q e o V p e", src)

    def test_nine_examples_use_only_the_selected_height(self):
        for name in ("abc_ray_nine", "abc_fan_nine", "abc_first_example"):
            with self.subTest(name=name):
                dep = self.reached(name)
                self.assertTrue({"abc_column_seed", "abc_column_nine", "abc_smooth_nine"} <= dep)
                self.assertFalse({"AbcUniform", "AbcColumnLaws", "abc_column_laws"} & dep)

    def test_late_selection_uses_the_predecessor_of_the_odd_power(self):
        dep = self.reached("abc_late_select")
        self.assertTrue({"abc_late_gap", "abc_square_difference", "abc_late_radical",
                         "abc_power_strict", "abc_dilate", "abc_common_height", "abc_quiet_lower"} <= dep)
        self.assertFalse({"AbcUniform", "AbcLayerSmall", "AbcLateSmall"} & dep)
        src = " ".join((audit.HERE / "AbcLateSelect.lean").read_text().split())
        self.assertIn("(odd : ¬ CountDvd Q e o d a) (dr : rpow_at Q e o d t r)", src)
        self.assertIn("(aa : am_mul Q e o a a u) (ur : Within Q e o u r)", src)
        self.assertIn("(Tl : Within Q e o T l) : AbcEarlyHeight Q e o j c", src)

    def test_late_one_degree_bounds_every_prime_power(self):
        dep = self.reached("abc_late_range")
        self.assertTrue({"abc_layer_single", "abc_late_upper", "abc_layer_growth",
                         "abc_dilate", "abc_fold_divides"} <= dep)
        self.assertFalse({"AbcLayerSequence", "abc_layer_peak", "abc_late_select"} & dep)
        src = " ".join((audit.HERE / "AbcLateRange.lean").read_text().split())
        self.assertIn("rpow_at Q e o p s a → CountDvd Q e o a B → Within Q e o a Y", src)
        self.assertIn("(Ur : Smaller Q e o U r)", src)

    def test_late_large_degree_on_odd_products_both_directions(self):
        dep = self.reached("abc_late_iff")
        self.assertTrue({"abc_late_range", "abc_late_select", "abc_late_product", "abc_late_odd",
                         "abc_fan_root", "abc_layer_read", "abc_block_power", "multiplicity_order",
                         "multiplicity_greatest", "multiplicity_power_test"} <= dep)
        self.assertFalse({"AbcUniform", "AbcLateSmall"} & dep)
        src = " ".join((audit.HERE / "AbcLateRange.lean").read_text().split())
        self.assertIn("(odd : ¬ CountDvd Q e o d B)", src)
        self.assertIn("CountDvd Q e o Z x ↔ AbcLateRange Q e o Y B", src)

    def test_late_stage_uses_the_first_index_only(self):
        dep = self.reached("abc_late_step_decide")
        self.assertTrue({"abc_first_exists", "abc_layer_read", "abc_late_stage", "cd_decide"} <= dep)
        src = " ".join((audit.HERE / "AbcLateStage.lean").read_text().split())
        self.assertIn("rpow_at Q e o d t r → Smaller Q e o r U → IntrinsicSum Q r r T", src)
        self.assertIn("IntrinsicSum Q j e l → am_mul Q e o T i l → rpow_at Q e o Y T W → "
                      "rpow_at Q e o a r A → AbcLayerRead Q e o j W A", src)

    def test_late_finite_at_the_candidates_own_square(self):
        dep = self.reached("abc_late_finite")
        self.assertTrue({"abc_late_restrict", "abc_late_odd", "abc_late_cover",
                         "abc_prime_power_high", "abc_first_narrow_cancel", "abc_quiet_lower"} <= dep)
        self.assertFalse({"AbcUniform", "AbcLateSmall", "AbcLateRow"} & dep)
        src = " ".join((audit.HERE / "AbcLateFinite.lean").read_text().split())
        self.assertIn("(aa : am_mul Q e o a a U)", src)
        self.assertIn("(aY : Within Q e o a Y) : AbcLayerSequence Q e o d h Y a ↔ "
                      "AbcLatePass Q e o d h Y U a", src)

    def test_late_decision_and_class_have_suppliers(self):
        dep = self.reached("abc_late_good_decide")
        self.assertTrue({"abc_late_class", "abc_late_exclude", "abc_late_decide",
                         "abc_late_step_decide", "abc_quiet_scan", "abc_late_finite",
                         "abc_ray_above", "count_prime_induction", "abc_fresh_divisors"} <= dep)
        src = " ".join((audit.HERE / "AbcLateDecide.lean").read_text().split())
        self.assertIn("∀ t, rc_count Q e o t → Smaller Q e o t U → AbcLateStage", src)

    def test_late_join_keeps_each_full_prime_power(self):
        dep = self.reached("abc_late_scan")
        self.assertTrue({"abc_late_join", "abc_return_split", "abc_direct_join", "abc_late_unit",
                         "abc_late_down", "abc_late_combine", "abc_late_good_decide"} <= dep)
        src = " ".join((audit.HERE / "AbcLateJoin.lean").read_text().split())
        self.assertIn("rpow_at Q e o p s y → CountDvd Q e o y c → "
                      "CountDvd Q e o y a ∨ CountDvd Q e o y b", src)

    def test_late_row_definition_has_no_infinite_sequence(self):
        dep = self.reached("AbcLateRow")
        self.assertTrue({"AbcLatePass", "AbcLateStage", "AbcLateClass", "AbcLayerRead"} <= dep)
        self.assertFalse({"AbcLayerSequence", "AbcLateGood", "AbcLateForce", "AbcUniform",
                          "AbcLateSmall", "AbcLayerSmall"} & dep)
        src = " ".join((audit.HERE / "AbcLateRow.lean").read_text().split())
        self.assertIn("Within Q e o a Y → AbcLateClass Q e o V a → am_mul Q e o a a U → "
                      "AbcLatePass Q e o d h Y U a → CountDvd Q e o a x", src)

    def test_late_every_positive_divisor_no_product_cutoff(self):
        dep = self.reached("abc_late_exact")
        self.assertTrue({"abc_late_row", "abc_late_scan", "abc_late_unique", "cd_antisymm",
                         "abc_late_include", "abc_late_product", "abc_layer_peak"} <= dep)
        self.assertFalse({"AbcUniform", "AbcLateSmall", "AbcLayerSmall"} & dep)
        src = " ".join((audit.HERE / "AbcLateRow.lean").read_text().split())
        self.assertIn("(hB : rc_count Q e o B) (nB : ¬ SameRow Q B o) : "
                      "CountDvd Q e o B z ↔ AbcLateGood Q e o d h V Y B", src)

    def test_late_first_and_later_rows(self):
        self.assertTrue({"abc_late_exact", "count_prime_factor", "abc_layer_peak", "abc_ray_above"}
                        <= self.reached("abc_late_start"))
        dep = self.reached("abc_late_nine")
        self.assertTrue({"abc_column_seed", "abc_column_nine", "abc_late_force", "abc_layer_size",
                         "abc_index_order", "abc_late_scale", "abc_late_exact"} <= dep)
        self.assertFalse({"AbcUniform", "AbcLateSmall", "AbcLayerSmall"} & dep)
        src = " ".join((audit.HERE / "AbcLateNine.lean").read_text().split())
        self.assertIn("CountLength Q e o r t ∧ Smaller Q e o E t ∧ rpow_at Q e o Y t u ∧ "
                      "Within Q e o z u ∧ am_mul Q e o t V x ∧ Smaller Q e o x Y", src)

    def test_late_selected_height_forces_a_large_finite_row(self):
        dep = self.reached("abc_late_force")
        self.assertTrue({"abc_layer_force", "abc_late_scale", "abc_late_row", "abc_late_exact",
                         "divisor_within"} <= dep)
        self.assertFalse({"AbcUniform", "AbcLateSmall", "AbcLayerSmall"} & dep)
        src = " ".join((audit.HERE / "AbcLateForce.lean").read_text().split())
        self.assertIn("∀ c, AbcEarlyHeight Q e o k c → ∃ Y z H, rc_count Q e o Y ∧ "
                      "Within Q e o c Y ∧ AbcLateRow Q e o d h V Y z ∧ "
                      "rpow_at Q e o Y E H ∧ Smaller Q e o H z", src)

    def test_late_equivalence_exposes_the_remaining_quantifiers(self):
        dep = self.reached("abc_late_laws")
        self.assertTrue({"abc_late_start", "abc_late_nine", "abc_late_iff", "abc_late_uniform",
                         "abc_tail_uniform", "abc_late_small", "abc_layer_small"} <= dep)
        self.assertIn("abc_late_laws", self.reached("abc_return"))
        self.assertFalse({"AbcUniform", "AbcLayerSmall", "AbcLateGood", "AbcLayerSequence"}
                         & self.reached("AbcLateSmall"))
        src = " ".join((audit.HERE / "AbcLateTest.lean").read_text().split())
        self.assertIn("∃ E, rc_count Q e o E ∧ (¬ SameRow Q E o) ∧ ∀ d K", src)
        self.assertIn("∀ Y z H, rc_count Q e o Y → Smaller Q e o Z Y → "
                      "AbcLateRow Q e o d h V Y z → rpow_at Q e o Y E H → Within Q e o z H", src)

    def test_late_no_assumed_late_selection(self):
        self.data[audit.NS + "abc_late_select"][3].append(audit.NS + "assumed_large_degree")
        self.rejected("Missing dependency")

    def test_late_no_native_scan(self):
        self.data[audit.NS + "abc_late_decide"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_late_no_unproved_join(self):
        self.data[audit.NS + "abc_late_join"][3].append(audit.NS + "assumed_join")
        self.rejected("Missing dependency")

    def test_late_no_assumed_uniform_estimate(self):
        self.data[audit.NS + "abc_late_uniform"][3].append(audit.NS + "assumed_fixed_power")
        self.rejected("Missing dependency")

    def test_layer_power_uses_odd_height_exponent(self):
        dep = self.reached("abc_layer_power")
        self.assertTrue({"abc_layer_strip", "abc_fold_witness_strip", "abc_quiet_scan",
                         "abc_quiet_decide", "abc_fan_root", "abc_dvd_cancel", "count_euclid"} <= dep)
        self.assertFalse({"AbcUniform", "AbcRaySmall", "AbcLayerSmall"} & dep)
        src = " ".join((audit.HERE / "AbcLayerPower.lean").read_text().split())
        self.assertIn("(ns : IntrinsicSum Q n e s) (nn : IntrinsicSum Q n n t) "
                      "(tu : IntrinsicSum Q t e u)", src)
        self.assertIn("CountDvd Q e o a x ↔ ∃ c, rc_count Q e o c ∧ Within Q e o c Y ∧ "
                      "AbcEarlyHeight Q e o j c ∧ CountDvd Q e o b c", src)
        self.assertEqual(src.count("abc_layer_strip w hp pu"), 2)

    def test_layer_read_all_powers_of_the_same_divisor(self):
        dep = self.reached("abc_layer_read")
        self.assertTrue({"abc_layer_power", "multiplicity_greatest", "multiplicity_power_test",
                         "multiplicity_order"} <= dep)
        src = " ".join((audit.HERE / "AbcLayerRead.lean").read_text().split())
        self.assertIn("rpow_at Q e o p s b → rpow_at Q e o p u c → CountDvd Q e o b a → "
                      "∃ h, rc_count Q e o h ∧ Within Q e o h Y", src)
        self.assertIn("CountDvd Q e o a x ↔ AbcLayerRead Q e o j Y a", src)

    def test_layer_prefix_reaches_boundary(self):
        dep = self.reached("abc_layer_prefix")
        self.assertTrue({"abc_layer_power", "abc_ray_above", "abc_dvd_power", "abc_power_strict"} <= dep)
        src = " ".join((audit.HERE / "AbcLayerPrefix.lean").read_text().split())
        self.assertIn("(Vu : rpow_at Q e o V u W) (YW : Within Q e o Y W)", src)
        self.assertIn("(bs : rpow_at Q e o b s a) (ax : CountDvd Q e o a x)", src)

    def test_layer_inner_point_and_coprime_product(self):
        dep = self.reached("abc_first_step")
        self.assertTrue({"abc_first_branch", "abc_first_double", "abc_first_power_coprime",
                         "abc_first_product_coprime"} <= dep)
        self.assertIn("abc_layer_point_move", self.reached("abc_first_tower"))
        src = " ".join((audit.HERE / "AbcFirstGrowth.lean").read_text().split())
        self.assertIn("AbcFirstPoint Q e o d j a b c → Within Q e o u c → Within Q e o c v", src)
        self.assertIn("CountCoprime Q e o r c → T r → am_mul Q e o c r s → T s", src)
        self.assertIn("abc_first_product_band", self.reached("abc_first_cluster"))

    def test_layer_product_requires_each_square_at_the_new_index(self):
        dep = self.reached("abc_layer_product")
        self.assertTrue({"abc_first_pick", "abc_quiet_lower", "abc_power_mono", "abc_fan_root",
                         "abc_first_power_coprime", "crt_product_dvd"} <= dep)
        self.assertFalse({"AbcUniform", "AbcLayerSmall", "AbcLayerForce"} & dep)
        src = " ".join((audit.HERE / "AbcLayerProduct.lean").read_text().split())
        self.assertIn("(rr : IntrinsicSum Q r r T)", src)
        self.assertIn("(YW : rpow_at Q e o Y T W)", src)
        self.assertIn("(Br : rpow_at Q e o B r Z) : CountDvd Q e o Z x", src)

    def test_layer_one_product_before_every_degree(self):
        dep = self.reached("abc_layer_force")
        self.assertTrue({"abc_ray_product", "abc_first_cube_source", "abc_ray_divisors", "abc_ray_index",
                         "abc_first_tower", "abc_layer_sequence", "abc_layer_product", "abc_layer_read",
                         "abc_layer_power", "abc_first_narrow_cancel"} <= dep)
        self.assertFalse({"AbcUniform", "AbcLayerSmall", "abc_ray_force"} & dep)
        src = " ".join((audit.HERE / "AbcLayerSequence.lean").read_text().split())
        self.assertIn("(e o d h Y B : X) : Prop := ∀ t r T i j l H W A", src)
        self.assertIn("am_mul Q e o T i H → Within Q e o H l → rpow_at Q e o Y T W → "
                      "rpow_at Q e o B r A → AbcLayerRead Q e o j W A", src)
        src = " ".join((audit.HERE / "AbcLayerForce.lean").read_text().split())
        self.assertIn("IntrinsicSum Q E E L ∧ IntrinsicSum Q E L I ∧ IntrinsicSum Q I e T ∧ "
                      "rpow_at Q e o d T P' ∧ ∀ k", src)
        self.assertIn("∀ c, AbcEarlyHeight Q e o k c → ∃ Y B H", src)
        self.assertIn("Smaller Q e o H B ∧", src)

    def test_layer_prime_power_limit_uses_recovered_counts(self):
        dep = self.reached("abc_layer_peak")
        self.assertTrue({"abc_layer_single", "abc_layer_limit", "abc_layer_growth", "abc_prime_power_high",
                         "abc_power_iterate", "abc_fan_next", "abc_dilate"} <= dep)
        self.assertFalse({"AbcUniform", "AbcLayerSmall", "abc_layer_force"} & dep)
        src = " ".join((audit.HERE / "AbcLayerPeak.lean").read_text().split())
        self.assertIn("(ab : CountDvd Q e o a B) : Within Q e o a Y", src)

    def test_layer_count_is_the_length_of_the_radical(self):
        dep = self.reached("abc_layer_size")
        self.assertTrue({"abc_layer_peak", "abc_layer_bound", "abc_smooth_strip", "abc_length_cap",
                         "abc_layer_width", "abc_layer_list", "abc_pigeon", "abc_radical_exists",
                         "tally_exists"} <= dep)
        self.assertFalse({"AbcUniform", "AbcLayerSmall"} & dep)
        src = " ".join((audit.HERE / "AbcLayerSize.lean").read_text().split())
        self.assertIn("AbcRadical Q e o B r ∧ CountLength Q e o r t ∧ rpow_at Q e o Y t u ∧ "
                      "am_mul Q e o t V z ∧ Within Q e o B u ∧ Smaller Q e o z Y", src)

    def test_layer_nine_survives_all_degrees(self):
        dep = self.reached("abc_layer_nine")
        self.assertTrue({"abc_column_seed", "abc_column_nine", "abc_layer_force", "abc_layer_size",
                         "abc_index_order"} <= dep)
        self.assertFalse({"AbcUniform", "AbcColumnLaws", "AbcLayerSmall"} & dep)
        src = " ".join((audit.HERE / "AbcLayerNine.lean").read_text().split())
        self.assertIn("CountLength Q e o r t ∧ Smaller Q e o E t ∧ am_mul Q e o t V z ∧ "
                      "Smaller Q e o z Y", src)

    def test_layer_uniformity_keeps_degree_outside_scale(self):
        dep = self.reached("abc_layer_laws")
        self.assertTrue({"abc_layer_small", "abc_first_fixed", "abc_layer_uniform", "abc_tail_uniform",
                         "abc_layer_force", "abc_layer_nine", "abc_layer_prefix"} <= dep)
        self.assertIn("abc_layer_laws", self.reached("abc_return"))
        src = " ".join((audit.HERE / "AbcLayerTest.lean").read_text().split())
        self.assertIn("∃ E, rc_count Q e o E ∧ (¬ SameRow Q E o) ∧ ∀ d K", src)
        self.assertIn("rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧ ∀ Y B H", src)
        self.assertIn("AbcLayerSequence Q e o d h Y B → Within Q e o B H", src)

    def test_layer_no_assumed_multiplicity_bound(self):
        self.data[audit.NS + "abc_layer_peak"][3].append(audit.NS + "assumed_power_limit")
        self.rejected("Missing dependency")

    def test_layer_no_host_limit(self):
        self.data[audit.NS + "abc_layer_limit"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_layer_no_assumed_common_product(self):
        self.data[audit.NS + "abc_layer_sequence"][3].append(audit.NS + "assumed_repetition")
        self.rejected("Missing dependency")

    def test_layer_no_assumed_degree(self):
        self.data[audit.NS + "abc_layer_uniform"][3].append(audit.NS + "assumed_degree")
        self.rejected("Missing dependency")

    def test_ray_nine_at_every_modulus(self):
        dep = self.reached("abc_ray_nine")
        self.assertTrue({"abc_ray_birth", "abc_ray_prefix", "abc_ray_above", "abc_ray_force",
                         "abc_column_nine"} <= dep)
        self.assertFalse({"AbcUniform", "AbcRaySmall", "AbcRayStop"} & dep)

    def test_ray_two_identifications_and_threshold_order(self):
        dep = self.reached("abc_ray_laws")
        self.assertTrue({"abc_ray_force", "abc_ray_nine", "abc_ray_stop", "abc_ray_small",
                         "abc_ray_uniform", "abc_ray_still_of_uniform", "abc_ray_still_bound",
                         "abc_tail_uniform", "abc_first_fixed"} <= dep)
        src = " ".join((audit.HERE / "AbcRayTest.lean").read_text().split())
        self.assertIn("∃ E, rc_count Q e o E ∧ (¬ SameRow Q E o) ∧ ∀ d K", src)
        self.assertIn("rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧ ∀ Y x b L", src)
        self.assertIn("(∀ a, rc_count Q e o a → CountDvd Q e o a b → CongruentCount Q e o V a e) "
                      "→ rpow_at Q e o Y E L → Within Q e o b L", src)
        self.assertIn("abc_ray_laws", self.reached("abc_return"))

    def test_ray_no_native_prime_classification(self):
        self.data[audit.NS + "abc_ray_prime"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_ray_no_assumption_of_a_prime_source(self):
        self.data[audit.NS + "abc_first_step"][3].append(audit.NS + "assumed_source")
        self.rejected("Missing dependency")

    def test_ray_no_assumption_of_small_divisors(self):
        self.data[audit.NS + "abc_ray_uniform"][3].append(audit.NS + "assumed_small")
        self.rejected("Missing dependency")

    def test_mirror_constructs_both_parities(self):
        dep = self.reached("abc_mirror_construct")
        self.assertTrue({"abc_mirror_even", "abc_mirror_pair", "abc_mirror_even_size",
                         "abc_mirror_odd", "abc_mirror_halves", "abc_mirror_odd_size",
                         "abc_mirror_swap", "abc_mirror_form_swap", "abc_mirror_image",
                         "abc_right_lift"} <= dep)
        self.assertFalse({"AbcUniform", "AbcMirrorCommon", "AbcMirrorShort"} & dep)

    def test_mirror_image_agrees_after_exchange_and_row_changes(self):
        dep = self.reached("abc_mirror_unique")
        self.assertTrue({"abc_mirror_form_unique", "abc_mirror_gap_unique", "abc_point_unique"} <= dep)
        src = " ".join((audit.HERE / "AbcMirrorLaws.lean").read_text().split())
        self.assertIn("SameRow Q a A → SameRow Q b B → SameRow Q K L ∧ SameRow Q s S", src)
        self.assertIn("AbcMirrorImage Q e o b a c r K s ∧", src)

    def test_mirror_exact_support(self):
        dep = self.reached("abc_mirror_construct")
        self.assertTrue({"abc_mirror_radical", "abc_leg_radical", "abc_support_product",
                         "abc_mirror_factors", "count_euclid"} <= dep)
        src = " ".join((audit.HERE / "AbcMirrorImage.lean").read_text().split())
        self.assertIn("am_mul Q e o c h u ∧ Smaller Q e o u z ∧ am_mul Q e o z z K ∧ "
                      "am_mul Q e o r h H ∧ am_mul Q e o H z W ∧ AbcRadical Q e o W s", src)

    def test_mirror_descent_uses_the_same_strict_gain(self):
        dep = self.reached("abc_mirror_descent")
        self.assertTrue({"abc_mirror_gain", "abc_mirror_power", "abc_power_strict",
                         "abc_power_mono", "abc_dilate"} <= dep)
        self.assertFalse({"AbcUniform", "abc_leg_descent", "AbcMirrorShort"} & dep)
        src = " ".join((audit.HERE / "AbcMirrorLaws.lean").read_text().split())
        self.assertIn("am_mul Q e o c s x → am_mul Q e o r K y → Smaller Q e o x y", src)

    def test_mirror_coefficient_precedes_the_original_sums(self):
        dep = self.reached("abc_mirror_transfer")
        self.assertTrue({"abc_mirror_construct", "abc_reading_exists", "abc_mirror_index",
                         "abc_mirror_descent", "abc_smooth_reach"} <= dep)
        self.assertFalse({"AbcUniform"} & dep)
        src = " ".join((audit.HERE / "AbcMirrorFailed.lean").read_text().split())
        self.assertIn("AbcMirrorIndex Q e k p ∧ am_mul Q e o d d U ∧ am_mul Q e o U U V ∧ "
                      "∀ a b c n r, AbcPoint Q e o a b c n r → AbcEstimate Q e o c r k d ∨", src)
        self.assertIn("AbcMirrorImage Q e o a b c r K s ∧ "
                      "AbcReading Q e o K s p V x y z ∧ Smaller Q e o z x", src)

    def test_mirror_selection_uses_a_failing_decomposition(self):
        dep = self.reached("abc_mirror_choice")
        self.assertTrue({"abc_common_height", "abc_mirror_construct", "abc_smooth_reach"} <= dep)
        self.assertFalse({"AbcUniform"} & dep)
        src = " ".join((audit.HERE / "AbcMirrorChoice.lean").read_text().split())
        self.assertIn("SameRow Q c d ∧ AbcPoint Q e o a b d n r ∧ "
                      "(¬ AbcEstimate Q e o d r k e) ∧ AbcMirrorImage Q e o a b d r K s", src)

    def test_mirror_one_product_through_smaller_cutoffs(self):
        dep = self.reached("abc_mirror_bound")
        self.assertTrue({"abc_quiet_laws", "abc_mirror_product", "abc_mirror_return",
                         "abc_mirror_choice", "abc_mirror_ceiling", "abc_return_prefix",
                         "abc_return_move", "abc_norm_root", "crt_restrict", "residue_exists"} <= dep)
        self.assertFalse({"AbcUniform", "AbcMirrorCommon", "AbcMirrorShort"} & dep)
        src = " ".join((audit.HERE / "AbcMirrorReturn.lean").read_text().split())
        self.assertIn("am_mul Q e o V V B ∧ Smaller Q e o B Y ∧ am_mul Q e o Y Y U ∧ "
                      "am_mul Q e o U U W ∧ rpow_at Q e o W V v ∧ Smaller Q e o x v ∧ "
                      "∀ h, Within Q e o h Y → AbcMirrorPass Q e o k h x", src)

    def test_mirror_global_witness_precedes_the_choice_of_image(self):
        dep = self.reached("abc_mirror_common")
        self.assertTrue({"abc_mirror_pick", "abc_mirror_choice", "abc_tri_common",
                         "abc_tri_choice", "abc_mirror_descent"} <= dep)
        src = " ".join((audit.HERE / "AbcMirrorShort.lean").read_text().split())
        self.assertIn("∃ n, AbcFullReturn Q e o n ∧ ∀ c, AbcEarlyHeight Q e o k c → "
                      "∃ K, AbcMirrorChoice Q e o k c K ∧ CountDvd Q e o K n", src)

    def test_mirror_input_floor_and_short_return_identification(self):
        dep = self.reached("abc_mirror_uniform")
        self.assertTrue({"abc_mirror_size", "abc_tri_beyond", "abc_mirror_floor",
                         "abc_tail_uniform"} <= dep)
        src = " ".join((audit.HERE / "AbcMirrorShort.lean").read_text().split())
        self.assertIn("∃ x u v C, AbcMirrorPass Q e o k Y x ∧ IntrinsicSum Q x x u ∧ "
                      "IntrinsicSum Q u u v ∧ am_mul Q e o Y Y C ∧ Within Q e o v C", src)
        self.assertTrue({"abc_mirror_laws", "abc_mirror_transfer", "abc_mirror_bound",
                         "abc_mirror_unique", "abc_mirror_common", "abc_mirror_short",
                         "abc_mirror_uniform"} <= self.reached("abc_return"))

    def test_mirror_no_native_supply_of_representatives(self):
        self.data[audit.NS + "abc_mirror_return"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_mirror_no_assumption_of_a_ratio_gain(self):
        self.data[audit.NS + "abc_mirror_gain"][3].append(audit.NS + "assumed_gain")
        self.rejected("Missing dependency")

    def test_mirror_no_assumption_of_uniformity(self):
        self.data[audit.NS + "abc_mirror_bound"][3].append(audit.NS + "assumed_common_return")
        self.rejected("Missing dependency")

    def test_tri_reads_three_parts_of_one_lift(self):
        dep = self.reached("abc_tri_views")
        self.assertTrue({"abc_split_radical", "abc_square_join", "abc_square_difference",
                         "AbcTriRead", "AbcRightLift", "AbcSmooth"} <= dep)
        self.assertFalse({"AbcUniform", "AbcTriCommon", "AbcTriShort"} & dep)
        src = " ".join((audit.HERE / "AbcTriViews.lean").read_text().split())
        self.assertIn("am_mul Q e o A B T ∧ am_mul Q e o T C s", src)
        self.assertIn("CountDvd Q e o A R ∨ CountDvd Q e o B R ∨ CountDvd Q e o C R", src)

    def test_tri_exact_residual_product_and_label(self):
        dep = self.reached("abc_tri_fit")
        self.assertTrue({"abc_tri_views", "abc_tri_small", "abc_tri_split",
                         "abc_residual_data", "abc_dvd_cancel", "abc_power_mono"} <= dep)
        src = " ".join((audit.HERE / "AbcTriTest.lean").read_text().split())
        self.assertIn("am_mul Q e o R q m ∧ CountDvd Q e o s m ∧ am_mul Q e o j j x ∧ "
                      "am_mul Q e o x j y ∧ am_mul Q e o y q v", src)
        self.assertIn("rpow_at Q e o v l u ∧ Smaller Q e o u t", src)

    def test_tri_counts_distinct_pairs_with_one_width(self):
        dep = self.reached("abc_tri_cube")
        self.assertTrue({"abc_tri_width", "abc_tri_cost", "abc_tri_powers", "abc_tri_count",
                         "abc_tri_pool", "abc_tri_codes", "abc_tri_half_bound", "abc_quiet_pool",
                         "abc_smooth_unpack", "abc_pigeon", "abc_ceiling_room", "abc_quiet_width"} <= dep)
        self.assertFalse({"AbcUniform", "AbcTriShort", "AbcTriCommon"} & dep)
        src = " ".join((audit.HERE / "AbcTriScale.lean").read_text().split())
        self.assertIn("am_mul Q e o V V x ∧ am_mul Q e o x V y ∧ Smaller Q e o y Y", src)
        self.assertIn("∀ R b, rc_count Q e o R → (¬ SameRow Q R o) → rpow_at Q e o Y A b → "
                      "Within Q e o R b → AbcTriCount Q e o R k Y V", src)
        self.assertIn("SameRow Q K c ∧ Within Q e o K Y ∧ AbcTriHit Q e o R k K j",
                      (audit.HERE / "AbcTriCount.lean").read_text())

    def test_tri_selects_actual_lifts_by_bounded_scan(self):
        dep = self.reached("abc_tri_decide")
        self.assertTrue({"abc_quiet_scan", "abc_tri_below", "abc_lift_unique",
                         "abc_point_unique", "abc_right_lift", "abc_tri_lift_move"} <= dep)
        self.assertFalse({"AbcUniform", "AbcTriCommon"} & dep)

    def test_tri_input_uses_only_listed_heights(self):
        dep = self.reached("abc_tri_return")
        self.assertTrue({"abc_selected_product", "abc_tri_decide", "abc_tri_label",
                         "abc_tri_move", "abc_return_prefix", "residue_exists", "crt_restrict",
                         "abc_return_move", "abc_norm_root"} <= dep)
        self.assertFalse({"AbcUniform", "AbcTriShort", "AbcTriCommon"} & dep)
        src = " ".join((audit.HERE / "AbcTriReturn.lean").read_text().split())
        self.assertIn("rpow_at Q e o Y V p ∧ rc_count Q e o x ∧ Smaller Q e o x p", src)
        self.assertIn("∀ K, Within Q e o K Y → AbcTriPick Q e o k K → CountDvd Q e o K n", src)

    def test_tri_common_return_precedes_the_lifts(self):
        dep = self.reached("abc_tri_common")
        self.assertTrue({"abc_tri_choice", "abc_return_selected", "abc_right_lift",
                         "abc_leg_descent", "abc_tri_output", "abc_norm_root"} <= dep)
        src = " ".join((audit.HERE / "AbcTriUniform.lean").read_text().split())
        self.assertIn("∃ n, AbcFullReturn Q e o n ∧ ∀ K, AbcTriPick Q e o k K → CountDvd Q e o K n", src)
        self.assertIn("AbcUniform Q e o ↔ AbcTriCommon Q e o", src)

    def test_tri_short_allows_different_inputs_at_each_square(self):
        self.assertTrue({"abc_tri_beyond", "abc_tri_common", "abc_return_prefix",
                         "abc_radix_previous", "cd_diff"} <= self.reached("abc_tri_short"))
        src = " ".join((audit.HERE / "AbcTriShort.lean").read_text().split())
        self.assertIn("∀ H Y, rc_count Q e o H → Smaller Q e o Z H → am_mul Q e o H H Y → "
                      "∃ x a n, rc_count Q e o x ∧ Within Q e o x H", src)
        self.assertIn("AbcUniform Q e o ↔ AbcTriShort Q e o", src)
        self.assertTrue({"abc_tri_laws", "abc_tri_cube", "abc_tri_return", "abc_tri_short",
                         "abc_tri_escape"} <= self.reached("abc_return"))

    def test_tri_escape_allows_the_index_to_change(self):
        dep = self.reached("abc_tri_escape")
        self.assertTrue({"abc_linear_fails", "abc_return_cost", "abc_tri_choice",
                         "abc_right_lift", "abc_leg_descent"} <= dep)
        self.assertFalse({"AbcUniform", "AbcTriCommon", "AbcTriShort"} & dep)

    def test_tri_no_unproved_support_reading(self):
        self.data[audit.NS + "abc_tri_views"][3].append(audit.NS + "assumed_leg_reading")
        self.rejected("Missing dependency")

    def test_tri_no_native_scan(self):
        self.data[audit.NS + "abc_tri_decide"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_tri_no_assumption_of_a_small_input(self):
        self.data[audit.NS + "abc_tri_return"][3].append(audit.NS + "assumed_short_input")
        self.rejected("Missing dependency")

    def test_full_return_motion_and_divisors(self):
        dep = self.reached("AbcFullReturn")
        self.assertTrue({"AbcColumnMotion", "pmv_pair", "Turn", "rc_count"} <= dep)
        self.assertFalse({"AbcPoint", "AbcUniform", "AbcEarlyHeight", "TurnRoot"} & dep)
        self.assertTrue({"abc_return_read", "turn_exists", "abc_column_motion",
                         "norm_squares", "TurnRoot"} <= self.reached("abc_return_root"))

    def test_full_return_join_handles_shared_prime_powers(self):
        src = (audit.HERE / "AbcReturnJoin.lean").read_text()
        signature = src.split("theorem abc_return_join", 1)[1].split(":= by", 1)[0]
        self.assertNotIn("CountCoprime", signature)
        self.assertTrue({"abc_return_split", "abc_residual_data", "count_prime_induction",
                         "abc_first_product_coprime", "crt_exists", "crt_product_dvd",
                         "abc_return_move"} <= self.reached("abc_return_join"))

    def test_full_return_decision_reduces_arbitrary_inputs(self):
        dep = self.reached("abc_return_decide")
        self.assertTrue({"abc_return_move", "abc_quiet_scan", "residue_exists",
                         "cd_decide", "residue_dvd_transport"} <= dep)
        self.assertFalse({"AbcEarlyHeight", "CountPrime", "AbcUniform"} & dep)

    def test_full_return_prefix_retains_an_earlier_output(self):
        dep = self.reached("abc_return_prefix")
        self.assertTrue({"abc_return_extend", "abc_return_join", "abc_return_decide",
                         "abc_return_root", "rc_induct"} <= dep)
        self.assertFalse({"AbcEarlyHeight", "AbcUniform", "AbcTail"} & dep)
        src = " ".join((audit.HERE / "AbcReturnPrefix.lean").read_text().split())
        self.assertIn("∃ n, AbcFullReturn Q e o n ∧ CountDvd Q e o m n ∧ ∀ d,", src)
        self.assertIn("Within Q e o d h → (CountDvd Q e o d n ↔ TurnRoot Q e o d)", src)

    def test_full_return_greatest_part_is_attained(self):
        dep = self.reached("abc_return_part")
        self.assertTrue({"abc_return_parts", "abc_return_prefix", "abc_return_part_mono",
                         "count_gcd", "count_greatest", "cd_antisymm"} <= dep)
        self.assertFalse({"AbcUniform", "AbcTail", "AbcPoint", "AbcFirstInput"} & dep)

    def test_full_return_finite_scope_and_uniform_scope(self):
        dep = self.reached("abc_return_finite")
        self.assertTrue({"abc_return_parts", "count_common_multiple",
                         "AbcFirstInput", "AbcReturnPart"} <= dep)
        self.assertFalse({"AbcUniform", "AbcReturnAll", "AbcReturnSquares"} & dep)
        src = " ".join((audit.HERE / "AbcReturnMaximum.lean").read_text().split())
        self.assertIn("∃ n, AbcFullReturn Q e o n ∧ ∀ k j, Within Q e o j h → "
                      "AbcReturnMaximum Q e o k j n", src)
        self.assertIn("∀ k, rc_count Q e o k → (¬ SameRow Q k o) → ∃ n, AbcFullReturn Q e o n ∧ "
                      "∀ h, rc_count Q e o h → AbcReturnMaximum Q e o k h n", src)
        self.assertIn("∃ n, AbcFullReturn Q e o n ∧ ∀ c m, AbcEarlyHeight Q e o k c → "
                      "AbcFullReturn Q e o m → CountDvd Q e o c m → CountDvd Q e o c n", src)

    def test_full_return_identification_uses_the_whole_norm(self):
        dep = self.reached("abc_return_iff")
        self.assertTrue({"abc_return_selected", "abc_return_square_selected", "abc_return_all",
                         "abc_return_square_all", "abc_first_exists", "abc_fan_root",
                         "abc_return_right", "abc_right_equiv", "abc_norm_root", "abc_leg_descent",
                         "abc_common_height", "abc_column_identify"} <= dep)
        self.assertTrue({"abc_return_iff", "abc_return_finite", "abc_return_escape",
                         "abc_return_part", "abc_return_laws"} <= self.reached("abc_return"))
        self.assertFalse({"AbcPoint", "AbcRadical", "AbcUniform", "AbcRightBound",
                          "AbcTail"} & self.reached("AbcReturnSelected"))

    def test_full_return_selected_squares_are_unbounded_across_indices(self):
        dep = self.reached("abc_return_escape")
        self.assertTrue({"abc_return_cost", "abc_linear_fails", "abc_right_lift",
                         "abc_leg_descent", "abc_norm_root", "abc_first_pick"} <= dep)
        self.assertFalse({"AbcUniform", "AbcReturnAll", "AbcReturnSquares"} & dep)

    def test_full_return_no_native_root_search(self):
        self.data[audit.NS + "abc_return_decide"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_full_return_no_assumed_common_output(self):
        self.data[audit.NS + "abc_return_extend"][3].append(audit.NS + "assumed_common_return")
        self.rejected("Missing dependency")

    def test_full_return_no_assumed_norm_root(self):
        self.data[audit.NS + "abc_return_right"][3].append(audit.NS + "assumed_norm_root")
        self.rejected("Missing dependency")

    def test_fan_split_recovers_both_lifts_on_either_side(self):
        dep = self.reached("abc_fan_split")
        self.assertTrue({"abc_fan_split_gap", "abc_fan_split_odd", "abc_lift_parity",
                         "residue_gap_dvd", "rc_distance"} <= dep)
        dep = self.reached("abc_fan_lift")
        self.assertTrue({"abc_fan_lift_step", "abc_square_difference", "count_euclid",
                         "abc_prime_of_power", "rpow_induct"} <= dep)
        self.assertFalse({"AbcEarlyHeight", "AbcUniform", "AbcFanFull"} & dep)

    def test_fan_two_squares_control_the_same_modulus(self):
        dep = self.reached("abc_fan_step")
        self.assertTrue({"abc_fan_factor", "abc_fan_scale", "abc_fan_join", "abc_fan_split",
                         "abc_fan_lift", "abc_first_branch", "abc_first_room", "abc_first_double",
                         "abc_fold_inner", "abc_fold_outer", "abc_square_descent"} <= dep)
        self.assertFalse({"AbcUniform", "AbcTail", "AbcFirstLocal"} & dep)
        src = " ".join((audit.HERE / "AbcFanRun.lean").read_text().split())
        self.assertIn("∀ y, CongruentCount Q e o l u y → ∃ x, AbcFanMark Q e o d j m x ∧ "
                      "Within Q e o u x ∧ Within Q e o x v ∧ CongruentCount Q e o m x y", src)
        self.assertIn("am_mul Q e o p r l → am_mul Q e o p l m", src)

    def test_fan_force_fixes_the_index_before_source_heights(self):
        src = " ".join((audit.HERE / "AbcFanForce.lean").read_text().split())
        self.assertIn("IntrinsicSum Q j e i ∧ am_mul Q e o p b i ∧ ∀ J, rc_count Q e o J → "
                      "Within Q e o j J → ∀ c, AbcEarlyHeight Q e o k c → AbcFanFamily", src)
        self.assertIn("CountDvd Q e o c r ∧ CountDvd Q e o F r ∧ AbcFanGap Q e o p r u", src)
        self.assertIn("rpow_at Q e o F p A ∧ am_mul Q e o A u v", src)
        dep = self.reached("abc_fan_force")
        self.assertTrue({"abc_fan_family", "abc_fan_power", "abc_fan_next", "abc_fan_start",
                         "abc_fan_unit", "abc_fan_step", "abc_fan_promote"} <= dep)
        self.assertFalse({"AbcUniform", "AbcTail", "AbcFanSparse", "AbcFanOmit"} & dep)

    def test_fan_observes_only_divisors_of_one_input(self):
        dep = self.reached("AbcFanFull")
        self.assertTrue({"AbcFanDivisor", "CountDvd", "am_mul", "CongruentCount"} <= dep)
        self.assertFalse({"AbcPoint", "AbcEarlyHeight", "AbcUniform", "AbcFanMark",
                          "AbcFanCover", "AbcFirstPass", "AbcFirstInput"} & dep)
        self.assertTrue({"abc_fan_root", "abc_first_gcd", "abc_dvd_cancel", "count_greatest",
                         "crt_restrict"} <= self.reached("abc_fan_full"))
        self.assertTrue({"abc_fan_count", "abc_fan_count_gap", "residue_gap_dvd"}
                        <= self.reached("abc_fan_lower"))

    def test_fan_actual_obstruction_at_each_large_index(self):
        src = " ".join((audit.HERE / "AbcFanMany.lean").read_text().split())
        self.assertIn("∀ W j H, rc_count Q e o W → (¬ SameRow Q W o) → rc_count Q e o j → "
                      "am_mul Q e o B W H → Smaller Q e o H j → ∃ t p,", src)
        self.assertIn("rpow_at Q e o d p y ∧ Within Q e o y u", src)
        self.assertIn("∀ a, rc_count Q e o a → (¬ SameRow Q a o) → AbcFirstPass Q e o j v a → "
                      "¬ AbcAtMost Q e o W", src)
        self.assertTrue({"abc_column_nine", "abc_fan_all", "abc_fan_index", "abc_digits_range",
                         "abc_fan_input", "abc_fan_many", "abc_fan_lower"} <= self.reached("abc_fan_nine"))
        self.assertFalse({"AbcFanOmit", "AbcFanSparse", "AbcUniform"} & self.reached("abc_fan_all"))

    def test_fan_parameters_are_chosen_before_the_window(self):
        src = " ".join((audit.HERE / "AbcFanTest.lean").read_text().split())
        self.assertIn("am_mul Q e o K W H ∧ Smaller Q e o H j ∧ ∀ d F t p,", src)
        self.assertIn("am_mul Q e o p K H ∧ Within Q e o H i ∧ rc_count Q e o Z ∧ "
                      "(¬ SameRow Q Z o) ∧ ∀ l m u v x", src)
        self.assertTrue({"abc_fan_sparse", "abc_fan_ceiling", "abc_column_identify",
                         "abc_fan_omit", "abc_fan_tail", "abc_tail_uniform", "abc_first_exists"}
                        <= self.reached("abc_fan_iff"))
        for entry in ("abc_return", "abc_model"):
            self.assertTrue({"AbcFanLaws", "abc_fan_laws", "abc_fan_iff", "abc_fan_nine",
                             "abc_fan_force", "abc_fan_all"} <= self.reached(entry))

    def test_no_imported_parity_or_native_power_of_two(self):
        self.data[audit.NS + "abc_fan_lift"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_no_assumed_surjection_onto_residue_classes(self):
        self.data[audit.NS + "abc_fan_step"][3].append(audit.NS + "assumed_coverage")
        self.rejected("Missing dependency")

    def test_no_assumed_divisor_bound_for_the_least_input(self):
        self.data[audit.NS + "abc_fan_tail"][3].append(audit.NS + "assumed_divisor_count")
        self.rejected("Missing dependency")

    def test_no_missing_square_reflection_step(self):
        self.data[audit.NS + "abc_fan_full"][3].append(audit.NS + "assumed_square_reflection")
        self.rejected("Missing dependency")

    def test_first_positive_input_generates_all_passing_rows(self):
        src = " ".join((audit.HERE / "AbcFirstInput.lean").read_text().split())
        self.assertIn("rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ ∀ y, rc_count Q e o y → "
                      "(AbcFirstPass Q e o k h y ↔ CountDvd Q e o x y)", src)
        dep = self.reached("abc_first_exists")
        self.assertTrue({"abc_first_gcd", "abc_first_least", "count_greatest", "cd_decide",
                         "abc_quiet_decide", "count_common_multiple"} <= dep)
        self.assertFalse({"AbcUniform", "AbcFirstLocal", "AbcColumnUnit"} & dep)
        self.assertIn("abc_column_motion", self.reached("abc_first_motion"))

    def test_first_jump_retains_the_full_residual(self):
        dep = self.reached("abc_first_jump")
        self.assertTrue({"abc_first_last", "abc_first_mono", "abc_first_residual",
                         "abc_residual_data", "abc_dvd_cancel"} <= dep)
        src = " ".join((audit.HERE / "AbcFirstJump.lean").read_text().split())
        self.assertIn("am_mul Q e o x x a ∧ CountGCD Q e o c a g ∧ rc_count Q e o d ∧ "
                      "am_mul Q e o g d c", src)
        self.assertIn("CountDvd Q e o q t ↔ (AbcEarlyHeight Q e o k c → CountDvd Q e o d b)", src)

    def test_first_stabilization_uses_the_inputs_own_square(self):
        dep = self.reached("abc_first_fixed")
        self.assertTrue({"abc_column_unit", "abc_common_column_iff", "abc_first_exists",
                         "abc_first_motion", "abc_first_read"} <= dep)
        src = " ".join((audit.HERE / "AbcFirstFixed.lean").read_text().split())
        self.assertIn("∃ x u, rc_count Q e o x ∧ am_mul Q e o x x u ∧ ∀ j, rc_count Q e o j → "
                      "Within Q e o u j → AbcFirstInput Q e o k j x", src)

    def test_first_available_exponent_is_chosen_after_the_scale(self):
        src = " ".join((audit.HERE / "AbcFirstPolynomial.lean").read_text().split())
        self.assertIn("∀ N, rc_count Q e o N → Smaller Q e o Z N → ∃ U V E, "
                      "rc_count Q e o U ∧ am_mul Q e o U U V ∧ Smaller Q e o V N ∧ "
                      "IntrinsicSum Q U U E ∧ ∀ j F", src)
        dep = self.reached("abc_first_available")
        self.assertTrue({"abc_first_scale", "abc_first_bound", "abc_first_product",
                         "abc_quiet_laws", "abc_quiet_lower", "abc_first_twice"} <= dep)
        self.assertFalse({"AbcUniform", "AbcFirstLocal", "AbcTail"} & dep)

    def test_first_cluster_picks_one_index_for_every_source_height(self):
        src = " ".join((audit.HERE / "AbcFirstCluster.lean").read_text().split())
        self.assertIn("∃ j, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ ∀ c, AbcEarlyHeight Q e o k c → "
                      "∃ u v B W", src)
        self.assertIn("Within Q e o W B ∧ ∀ X', rc_count Q e o X' → "
                      "AbcFirstBand Q e o j u v X' → CountDvd Q e o B X'", src)
        dep = self.reached("abc_first_cluster")
        self.assertTrue({"abc_first_tower", "abc_first_step", "abc_first_narrow", "abc_span_bernoulli",
                         "abc_first_small", "abc_first_small_finish", "abc_first_envelope",
                         "abc_square_descent", "abc_fold_inner", "abc_fold_outer",
                         "abc_first_power_coprime", "crt_product_dvd"} <= dep)
        self.assertFalse({"AbcUniform", "AbcTail", "AbcFirstLocal"} & dep)
        self.assertTrue({"abc_first_tower", "abc_first_cubic", "abc_first_cubic_power"}
                        <= self.reached("abc_first_cube"))

    def test_first_local_keeps_the_two_parameters_before_every_index(self):
        src = " ".join((audit.HERE / "AbcFirstLocal.lean").read_text().split())
        self.assertIn("∃ E F, rc_count Q e o E ∧ (¬ SameRow Q E o) ∧ rc_count Q e o F ∧ "
                      "(¬ SameRow Q F o) ∧ ∀ j, rc_count Q e o j → (¬ SameRow Q j o) → "
                      "∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧ ∀ u", src)
        self.assertTrue({"AbcColumnMotion", "AbcEarlyHeight", "AbcFirstNear", "CongruentCount"}
                        <= self.reached("AbcFirstLocal"))
        self.assertFalse({"AbcUniform", "AbcTail", "AbcFirstInput", "AbcFirstBound"}
                         & self.reached("AbcFirstLocal"))
        self.assertTrue({"abc_tail_iff", "abc_first_obstruction", "abc_first_exclude", "abc_first_trial",
                         "abc_first_cluster"} <= self.reached("abc_first_polynomial"))

    def test_first_trial_fails_arbitrarily_late_with_varying_index(self):
        src = " ".join((audit.HERE / "AbcFirstLaws.lean").read_text().split())
        self.assertIn("∀ E F H, rc_count Q e o E → rc_count Q e o F → rc_count Q e o H → ∃ j u,", src)
        self.assertIn("Smaller Q e o H u ∧ AbcEarlyHeight Q e o j u ∧ ¬ AbcFirstTrial Q e o E F j u", src)
        self.assertTrue({"abc_column_nine", "abc_first_small", "abc_first_obstruction"}
                        <= self.reached("abc_first_example"))
        for entry in ("abc_return", "abc_model"):
            self.assertTrue({"AbcFirstLaws", "abc_first_laws", "abc_first_fixed", "abc_first_unique",
                             "abc_first_polynomial", "abc_first_jump", "abc_first_available",
                             "abc_first_cube", "abc_first_example"} <= self.reached(entry))

    def test_no_assumption_of_stable_first_input(self):
        self.data[audit.NS + "abc_first_fixed"][3].append(audit.NS + "assumed_stabilization")
        self.rejected("Missing dependency")

    def test_no_native_minimum_for_the_first_input(self):
        self.data[audit.NS + "abc_first_least"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_no_assumption_that_the_two_factors_are_coprime(self):
        self.data[audit.NS + "abc_first_step"][3].append(audit.NS + "assumed_coprime")
        self.rejected("Missing dependency")

    def test_no_assumed_fixed_degree_in_a_short_interval(self):
        self.data[audit.NS + "abc_first_polynomial"][3].append(audit.NS + "assumed_local_degree")
        self.rejected("Missing dependency")

    def test_motion_returns_the_square_plus_one_for_every_turn(self):
        body = " ".join((audit.HERE / "AbcColumnMotion.lean").read_text().split())
        self.assertIn("∃ A B z t v, IntrinsicSum Q x i z ∧ pmv_pair Q A B ∧ A e z ∧ B t e ∧ "
                      "A t v ∧ SameRow Q v n", body)
        self.assertIn("(∃ n, AbcColumnMotion Q e i x n) ∧ "
                      "∀ p, AbcColumnMotion Q e i x p ↔ IntrinsicSum Q a e p", body)
        dep = self.reached("abc_column_motion")
        self.assertTrue({"norm_squares", "norm_unique", "norm_zero", "am_exact"} <= dep)
        self.assertFalse({"AbcCommonTest", "AbcUniform", "AbcEarlyHeight"} & dep)

    def test_positive_input_precedes_turn_and_all_selected_heights(self):
        src = " ".join((audit.HERE / "AbcColumnUnit.lean").read_text().split())
        self.assertIn("∃ x, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ ∀ i n, Turn Q e o i → "
                      "AbcColumnMotion Q e i x n → ∀ c, rc_count Q e o c → (¬ SameRow Q c o) → "
                      "T c → CongruentCount Q e o c e n", src)
        dep = self.reached("abc_column_unit")
        self.assertTrue({"abc_common_column_read", "turn_exists", "abc_column_motion",
                         "residue_add_multiple", "residue_gap_dvd", "ag_classify"} <= dep)
        self.assertFalse({"AbcCommonTest", "AbcTail", "AbcUniform", "AbcEarlyHeight"} & dep)

    def test_return_itself_is_excluded_on_a_selected_height(self):
        dep = self.reached("abc_column_laws")
        self.assertTrue({"abc_column_nine", "abc_smooth_nine", "abc_parcel_nine",
                         "abc_column_miss", "abc_column_turn", "count_prime_root_iff",
                         "count_prime_three", "residue_small_eq", "abc_quiet_lower"} <= dep)
        src = " ".join((audit.HERE / "AbcColumnContrast.lean").read_text().split())
        self.assertIn("∀ v, Q n v → ¬ AbcCommonColumn Q e o (AbcEarlyHeight Q e o k) v", src)
        self.assertIn("am_mul Q e o t t c ∧ AbcEarlyHeight Q e o j c", src)
        self.assertFalse({"AbcUniform", "AbcCommonTest"} & self.reached("abc_column_miss"))

    def test_column_identification_is_in_public_and_closed_proofs(self):
        self.assertTrue({"abc_column_unit", "abc_common_test"} <= self.reached("abc_column_identify"))
        self.assertTrue({"abc_column_identify", "abc_common_column_prefix",
                         "abc_column_unit"} <= self.reached("abc_column_laws"))
        self.assertTrue({"abc_column_laws", "AbcColumnLaws"} <= self.reached("abc_return"))
        self.assertIn("abc_column_laws", self.reached("abc_model"))

    def test_no_global_input_assumed_in_column_identification(self):
        self.data[audit.NS + "abc_column_unit"][3].append(audit.NS + "assumed_global_input")
        self.rejected("Missing dependency")

    def test_no_native_nine_computation(self):
        self.data[audit.NS + "abc_column_nine"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_common_column_requires_one_test_across_all_images(self):
        text = " ".join((audit.HERE / "AbcCommonColumn.lean").read_text().split())
        self.assertIn("(∃ u, rc_count Q e o u ∧ Q u v) ∧ ∀ c, rc_count Q e o c → "
                      "(¬ SameRow Q c o) → T c → ∀ C, AbcImage Q e o c C → ∃ x, C x ∧ Q x v", text)
        dep = self.reached("abc_common_column_read")
        self.assertTrue({"ac_level", "cd_axis", "abc_image_exists", "abc_image_read",
                         "count_image_inside", "cd_move"} <= dep)
        self.assertFalse({"AbcUniform", "AbcCommonTest", "count_common_multiple"} & dep)

    def test_common_test_uses_only_the_early_readings_and_incidence(self):
        dep = self.reached("AbcCommonTest")
        self.assertTrue({"AbcCommonColumn", "AbcEarlyHeight", "AbcWindowHit", "AbcImage",
                         "RowMoved", "pmv_pair", "CongruentCount", "rpow_at", "Smaller"} <= dep)
        self.assertFalse({"AbcPoint", "AbcRadical", "AbcReading", "CountPrime", "CountCoprime",
                          "CountDvd", "AbcUniform", "AbcTail", "AbcWindow", "AbcCap"} & dep)
        text = " ".join((audit.HERE / "AbcCommonHeight.lean").read_text().split())
        self.assertIn("∀ k, rc_count Q e o k → (¬ SameRow Q k o) → "
                      "∃ v, AbcCommonColumn Q e o (AbcEarlyHeight Q e o k) v", text)
        self.assertIn("IntrinsicSum Q k e l ∧ rpow_at Q e o c k x ∧ rpow_at Q e o s l y ∧ "
                      "Smaller Q e o y x ∧ (¬ SameRow Q j o) ∧ AbcWindowHit Q e o j a b c s", text)

    def test_common_column_prefix_is_supplied_for_arbitrary_predicates(self):
        dep = self.reached("abc_common_column_prefix")
        self.assertTrue({"count_common_multiple", "ag_classify", "am_is_zero", "abc_common_column_read"} <= dep)
        self.assertFalse({"AbcPoint", "AbcUniform", "AbcEarlyHeight", "AbcCommonTest"} & dep)
        text = " ".join((audit.HERE / "AbcCommonLaws.lean").read_text().split())
        self.assertIn("∀ (T : X → Prop) h, rc_count Q e o h → "
                      "∃ v, AbcCommonColumn Q e o (fun c => T c ∧ Within Q e o c h) v", text)
        self.assertTrue({"abc_common_column_prefix", "abc_common_column_iff", "divisor_within"}
                        <= self.reached("abc_common_column_stable"))

    def test_common_column_identification_uses_both_directions(self):
        dep = self.reached("abc_common_test")
        self.assertTrue({"abc_common_height", "abc_window_clock", "abc_window_early", "abc_window_hit",
                         "abc_window_first", "abc_power_mono", "abc_common_column_iff",
                         "abc_tail_uniform", "abc_uniform_tail"} <= dep)
        self.assertTrue({"abc_common_test", "abc_common_linear", "abc_common_column_stable",
                         "abc_common_laws"} <= self.reached("abc_return"))
        text = " ".join((audit.HERE / "AbcCommonLaws.lean").read_text().split())
        self.assertIn("(AbcUniform Q e o ↔ AbcCommonTest Q e o)", text)

    def test_persistent_linear_hits_defeat_every_proposed_column(self):
        dep = self.reached("abc_common_linear")
        self.assertTrue({"abc_common_escape", "abc_window_linear", "abc_linear_fails",
                         "ac_level", "read_no_back", "abc_image_exists"} <= dep)
        self.assertFalse({"AbcUniform", "AbcCommonTest", "AbcEarlyHeight"} & dep)
        text = " ".join((audit.HERE / "AbcCommonLinear.lean").read_text().split())
        self.assertIn("∀ H t, Within Q e o c H → AbcWindow Q e o H t → AbcWindowHit Q e o t e b c s", text)
        self.assertIn("Smaller Q e o h c ∧ ∀ C, AbcImage Q e o c C → ¬ ∃ x, C x ∧ Q x v", text)

    def test_common_column_rejects_an_assumed_global_hit(self):
        self.data[audit.NS + "abc_common_test"][3].append(audit.NS + "assumed_global_column")
        self.rejected("Missing dependency")

    def test_common_column_rejects_a_missing_contact_proof(self):
        self.data[audit.NS + "abc_common_column_read"][3].append(audit.NS + "assumed_contact")
        self.rejected("Missing dependency")

    def test_common_column_rejects_native_cutoff_arithmetic(self):
        self.data[audit.NS + "abc_common_column_prefix"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_mixed_return_uses_both_parts_and_the_same_cut(self):
        dep = self.reached("abc_band_split")
        self.assertTrue({"abc_band_mixed", "abc_window_parts", "count_prime_factor",
                         "abc_prime_of_power", "abc_window_one", "AbcFoldPrefix"} <= dep)
        self.assertFalse({"AbcUniform", "AbcBandTest", "AbcBandBound"} & dep)
        src = " ".join((audit.HERE / "AbcBandSplit.lean").read_text().split())
        self.assertIn("((¬ CountDvd Q e o n x) ∧ (¬ CongruentCount Q e o n x e)) ↔", src)
        self.assertIn("Within Q e o q m ∧ Smaller Q e o m p", src)

    def test_mixed_lower_bound_and_short_cofactor(self):
        dep = self.reached("abc_band_lower")
        self.assertTrue({"abc_band_mixed", "abc_band_short", "abc_band_divides",
                         "abc_band_pair_single", "abc_band_pair", "abc_window_early",
                         "abc_window_first", "abc_raise_radical", "abc_dilate"} <= dep)
        self.assertFalse({"AbcUniform", "AbcBandBound", "AbcBandTest"} & dep)
        src = " ".join((audit.HERE / "AbcBandLower.lean").read_text().split())
        self.assertIn("IntrinsicSum Q m e i → am_mul Q e o d i j → Within Q e o j r", src)
        self.assertIn("am_mul Q e o d d i → am_mul Q e o i m j → Within Q e o c j → "
                      "am_mul Q e o p q c ∧ CountDvd Q e o c r ∧ ∀ k, AbcEstimate Q e o c r k e", src)

    def test_mixed_family_has_unbounded_exact_multiplicity(self):
        dep = self.reached("abc_band_family")
        self.assertTrue({"abc_band_range_bound", "abc_band_range", "abc_digits_range",
                         "abc_band_multiple", "count_primes_unbounded", "abc_index_strict",
                         "abc_band_split", "tally_product", "abc_divisor_radical", "abc_band_unit"} <= dep)
        self.assertFalse({"AbcUniform", "AbcBandBound", "AbcBandTest", "AbcFoldTrial"} & dep)
        src = " ".join((audit.HERE / "AbcBandFamily.lean").read_text().split())
        for text in ("Smaller Q e o L j", "CountMultiplicity Q e o d c j", "AbcRadical Q e o c r",
                     "Smaller Q e o u x ∧ Within Q e o x v", "∃ b n s, AbcPoint Q e o e b c n s",
                     "∀ a b n s, AbcPoint Q e o a b c n s → AbcEstimate Q e o c s k e"):
            self.assertIn(text, src)

    def test_cube_root_cutoff_comes_from_both_power_identities(self):
        dep = self.reached("abc_band_send")
        self.assertTrue({"abc_band_degree", "abc_band_send"} <= self.reached("abc_band_laws"))
        self.assertTrue({"AbcBandDegree", "abc_band_powers", "abc_band_cube", "abc_band_room",
                         "abc_square_difference", "abc_fold_send", "abc_band_trial", "abc_band_roots",
                         "abc_band_limit", "abc_band_factors", "abc_support_product"} <= dep)
        self.assertFalse({"AbcUniform", "AbcBandBound", "AbcBandTest"} & dep)
        src = " ".join((audit.HERE / "AbcBandLimit.lean").read_text().split())
        self.assertIn("am_mul Q e o m m v ∧ am_mul Q e o m v c", src)
        self.assertIn("∀ p, CountPrime Q e o p → CountDvd Q e o p n → Within Q e o p m", src)
        self.assertFalse({"AbcFoldTrial", "AbcWindowHit", "AbcRadical"} & self.reached("AbcBand"))

    def test_cube_gcd_is_the_first_base_even_with_repetitions(self):
        dep = self.reached("abc_band_reading")
        self.assertTrue({"abc_window_hit", "abc_window_first", "abc_band_gcd", "abc_band_base_cap",
                         "abc_divisor_radical", "abc_radical_single", "abc_groups_cap_test",
                         "multiplicity_forward", "count_greatest"} <= dep)
        self.assertFalse({"AbcUniform", "AbcBandBound", "AbcBandTest"} & dep)

    def test_cube_question_and_transfers(self):
        clause = self.reached("AbcBandTest")
        self.assertTrue({"AbcWindowHit", "CountGCD", "AbcFoldBase", "AbcEstimate"} <= clause)
        self.assertFalse({"AbcPoint", "AbcUniform", "AbcRadical", "AbcFoldTrial", "AbcBand"} & clause)
        src = " ".join((audit.HERE / "AbcBandTest.lean").read_text().split())
        self.assertLess(src.index("∃ h,"), src.index("∀ m v c B t,"))
        self.assertLess(src.index("∀ m v c B t,"), src.index("∀ a b u n g,"))
        self.assertTrue({"abc_band_forward", "abc_band_back", "abc_band_hit", "abc_band_trial",
                         "abc_band_all", "abc_fold_iff", "abc_fold_back", "abc_uniform_tail",
                         "abc_fold_base", "abc_window_clock"} <= self.reached("abc_band_iff"))
        self.assertTrue({"abc_band_laws", "abc_band_family", "abc_band_lower", "abc_band_send",
                         "abc_band_linear", "abc_band_iff"} <= self.reached("abc_return"))

    def test_cube_heights_still_defeat_linear_comparison(self):
        dep = self.reached("abc_band_linear")
        self.assertTrue({"abc_linear_fails", "abc_band_scale", "abc_band_roots",
                         "abc_fold_power", "abc_dilate", "abc_band_cube"} <= dep)
        self.assertFalse({"AbcUniform", "AbcBandBound", "AbcBandTest"} & dep)

    def test_no_native_supplier_for_the_power_gap(self):
        self.data[audit.NS + "abc_band_cube"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_no_assumed_prime_cap_for_the_cube(self):
        self.data[audit.NS + "abc_band_roots"][3].append(audit.NS + "assumed_prime_cap")
        self.rejected("Missing dependency")

    def test_no_assumed_bound_on_the_short_cofactor(self):
        self.data[audit.NS + "abc_band_short"][3].append(audit.NS + "assumed_short_bound")
        self.rejected("Missing dependency")

    def test_no_assumed_mixed_family(self):
        self.data[audit.NS + "abc_band_family"][3].append(audit.NS + "assumed_height")
        self.rejected("Missing dependency")

    def test_no_assumed_cube_exclusion(self):
        self.data[audit.NS + "abc_band_iff"][3].append(audit.NS + "assumed_cube_exclusion")
        self.rejected("Missing dependency")

    def test_window_exponent_comes_before_the_base_and_modulus(self):
        src = " ".join((audit.HERE / "AbcWindowLaws.lean").read_text().split())
        self.assertIn("∀ H, rc_count Q e o H → ∃ t, AbcWindow Q e o H t", src)
        self.assertIn("∃ x y, rpow_at Q e o s t x ∧ rc_count Q e o y ∧ IntrinsicSum Q e y x ∧ "
                      "∀ n, rc_count Q e o n", src)
        self.assertTrue({"abc_fold_minimum", "abc_fold_period"} <= self.reached("abc_window_clock"))
        self.assertFalse({"AbcUniform", "AbcWindowTest", "AbcWindowHit"} & self.reached("abc_window_clock"))

    def test_window_consecutive_gcd_split_preserves_multiplicities(self):
        dep = self.reached("abc_window_project")
        self.assertTrue({"abc_window_product_power", "multiplicity_order", "multiplicity_greatest",
                         "abc_window_parts", "abc_window_split", "abc_window_parts_unique",
                         "abc_window_unit", "abc_window_zero", "count_gcd", "crt_product_dvd"} <= dep)
        self.assertFalse({"AbcUniform", "AbcWindowExclusion", "AbcWindowHit"} & dep)
        self.assertFalse({"AbcWindow", "CountGCD", "AbcFoldPeriod"} & self.reached("AbcWindowParts"))
        src = " ".join((audit.HERE / "AbcWindowReading.lean").read_text().split())
        self.assertIn("am_mul Q e o A B n ∧ CountCoprime Q e o A B", src)

    def test_window_four_readings_do_not_mention_the_radical(self):
        dep = self.reached("AbcWindowHit")
        self.assertTrue({"rpow_at", "CongruentCount"} <= dep)
        self.assertFalse({"AbcRadical", "AbcPoint", "CountPrime", "AbcSmooth", "CountCoprime",
                          "AbcWindow", "AbcWindowParts", "AbcUniform"} & dep)
        src = " ".join((audit.HERE / "AbcWindowHit.lean").read_text().split())
        self.assertIn("CongruentCount Q e o a x o ∧ CongruentCount Q e o b x o ∧ "
                      "CongruentCount Q e o c x o ∧ CongruentCount Q e o b u e", src)
        self.assertIn("AbcWindowHit Q e o t a b c s ↔ CountDvd Q e o r s", src)

    def test_window_linear_failure_survives_all_larger_cutoffs(self):
        dep = self.reached("abc_window_linear")
        self.assertTrue({"abc_window_first", "abc_window_hit", "abc_window_one", "abc_window_smooth",
                         "abc_window_cap", "abc_linear_fails", "abc_smooth_support"} <= dep)
        self.assertFalse({"AbcWindowExclusion", "AbcUniform"} & dep)
        src = " ".join((audit.HERE / "AbcWindowTest.lean").read_text().split())
        self.assertIn("∀ H t, Within Q e o c H → AbcWindow Q e o H t → AbcWindowHit Q e o t e b c s", src)

    def test_window_isolated_returns_transfer_without_assuming_a_period(self):
        dep = self.reached("AbcWindowExclusion")
        self.assertTrue({"AbcWindowHit", "Smaller", "IntrinsicSum"} <= dep)
        self.assertFalse({"AbcWindow", "AbcFoldPeriod", "AbcRadical", "AbcUniform", "CountPrime",
                          "CountCoprime", "AbcWindowTest"} & dep)
        self.assertTrue({"abc_window_early", "abc_window_forward", "abc_window_back", "abc_tail_uniform",
                         "abc_window_clock", "abc_window_first"} <= self.reached("abc_window_exclusion"))
        self.assertTrue({"abc_window_laws", "abc_window_stable", "abc_window_exclusion",
                         "abc_window_project"} <= self.reached("abc_return"))

    def test_native_simultaneous_power_supplier_is_rejected(self):
        self.data[audit.NS + "abc_window_product_power"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_assumed_gcd_split_is_rejected(self):
        self.data[audit.NS + "abc_window_split"][3].append(audit.NS + "assumed_gcd_split")
        self.rejected("Missing dependency")

    def test_assumed_residue_exclusion_is_rejected(self):
        self.data[audit.NS + "abc_window_exclusion"][3].append(audit.NS + "assumed_exclusion")
        self.rejected("Missing dependency")

    def test_direct_step_reads_both_gaps_before_any_bound(self):
        src = " ".join((audit.HERE / "AbcDirectStep.lean").read_text().split())
        self.assertIn("AbcRepeatLeg Q e o b A ∧ AbcRepeatLeg Q e o y B ∧ am_mul Q e o A U B", src)
        self.assertTrue({"abc_direct_data", "abc_direct_unique", "abc_direct_equal",
                         "abc_direct_compare", "abc_direct_chain", "abc_point_unique"} <=
                        self.reached("abc_direct_all"))
        self.assertFalse({"AbcUniform", "AbcDirectTest", "AbcDirectCheck", "AbcFoldPair"} &
                         self.reached("abc_direct_all"))

    def test_direct_powers_multiply_gap_repetitions(self):
        dep = self.reached("abc_direct_chain")
        self.assertTrue({"abc_power_iterate", "abc_direct_compose", "abc_repeat_leg_unique",
                         "abc_direct_unique", "am_cancel"} <= dep)
        self.assertFalse({"abc_direct_reading", "abc_direct_pair", "AbcDirectProbe"} & dep)

    def test_direct_reading_needs_no_simultaneous_period(self):
        dep = self.reached("abc_direct_reading")
        self.assertTrue({"abc_direct_fermat", "abc_direct_new", "abc_direct_fresh",
                         "abc_direct_split", "abc_fold_order", "abc_fold_keep", "abc_fold_peel",
                         "abc_fold_reading_unique", "abc_fresh_divisors"} <= dep)
        self.assertFalse({"AbcFoldPair", "AbcFoldPeriod", "AbcFoldTrial", "AbcUniform"} & dep)

    def test_direct_probe_does_not_contain_its_divisibility_construction(self):
        dep = self.reached("AbcDirectProbe")
        self.assertTrue({"CountPrime", "CountDvd", "rpow_at", "CongruentCount", "Within"} <= dep)
        self.assertFalse({"AbcRadical", "AbcDirectUnion", "AbcDirectData", "AbcFoldTrial",
                          "AbcDirectCheck", "AbcEstimate", "AbcUniform"} & dep)
        src = " ".join((audit.HERE / "AbcDirectProbe.lean").read_text().split())
        self.assertIn("CountDvd Q e o A T ↔ (¬ CountDvd Q e o p n) ∧ CongruentCount Q e o B C G", src)
        self.assertIn("(¬ CountDvd Q e o d b) ∧ Within Q e o d H", src)

    def test_direct_union_requires_one_supplier_for_each_whole_prime_power(self):
        dep = self.reached("abc_direct_identify")
        self.assertTrue({"abc_direct_join", "abc_direct_pair", "abc_direct_apart",
                         "abc_direct_union", "abc_direct_union_unique", "abc_direct_probe_unique",
                         "abc_direct_common", "abc_direct_decide", "abc_direct_hit_skip",
                         "abc_direct_hit_step", "abc_direct_reading", "crt_product_dvd"} <= dep)
        src = " ".join((audit.HERE / "AbcDirectUnion.lean").read_text().split())
        self.assertIn("CountDvd Q e o A T ↔ AbcDirectHit Q e o a b c H A", src)
        self.assertFalse({"AbcUniform", "AbcDirectTest"} & dep)

    def test_direct_range_chooses_one_coefficient_for_all_degrees(self):
        src = " ".join((audit.HERE / "AbcDirectRange.lean").read_text().split())
        self.assertIn("∃ l I, IntrinsicSum Q k e l ∧ rpow_at Q e o N l I ∧ rc_count Q e o I ∧ "
                      "(¬ SameRow Q I o) ∧ ∀ a b c n r d x y z m s q U T", src)
        self.assertIn("Within Q e o l d → am_mul Q e o N r T → Within Q e o U T → "
                      "AbcEstimate Q e o z s k I", src)
        dep = self.reached("abc_direct_range")
        self.assertTrue({"abc_direct_light", "abc_direct_compare", "abc_fold_exchange_back",
                         "abc_fold_slack"} <= dep)
        self.assertFalse({"AbcDirectTest", "AbcUniform", "AbcFoldPeriod"} & dep)

    def test_direct_square_example_has_unbounded_multiplicity(self):
        src = " ".join((audit.HERE / "AbcDirectExample.lean").read_text().split())
        self.assertIn("am_mul Q e o p U q ∧ rpow_at Q e o p H U ∧ Smaller Q e o H U", src)
        self.assertTrue({"abc_direct_reading", "abc_square_difference", "count_prime_three",
                         "abc_occurrence_growth"} <= self.reached("abc_direct_example"))

    def test_direct_test_threshold_precedes_the_pair(self):
        src = " ".join((audit.HERE / "AbcDirectTest.lean").read_text().split())
        self.assertIn("∃ N, rc_count Q e o N ∧ (¬ SameRow Q N o) ∧ ∀ a b c n r T V B l", src)
        self.assertFalse({"AbcEstimate", "AbcUniform", "AbcDirectUnion", "AbcDirectData"} &
                         self.reached("AbcDirectTest"))
        self.assertTrue({"abc_direct_threshold", "abc_direct_lower", "abc_direct_forward",
                         "abc_direct_root", "abc_direct_absorb", "abc_direct_tail", "abc_direct_back",
                         "abc_fold_limit", "abc_tail_uniform"} <= self.reached("abc_direct_iff"))

    def test_direct_mirror_proves_the_radical_product(self):
        src = " ".join((audit.HERE / "AbcDirectMirror.lean").read_text().split())
        self.assertIn("(rb : AbcRadical Q e o b B) : am_mul Q e o s B S", src)
        self.assertTrue({"abc_direct_mirror_product", "abc_split_radical", "abc_direct_reading",
                         "abc_direct_equal", "abc_direct_mirror", "abc_fold_exchange_back"} <=
                        self.reached("abc_direct_convert"))

    def test_direct_restricted_case_carries_no_target_inequality(self):
        dep = self.reached("AbcDirectCase")
        self.assertTrue({"AbcPoint", "AbcFoldPair", "AbcDirectProbe", "CountPrime", "Smaller"} <= dep)
        self.assertFalse({"AbcDirectCheck", "AbcDirectData", "AbcFoldTrial", "AbcEstimate",
                          "AbcUniform", "AbcDirectRare"} & dep)
        src = " ".join((audit.HERE / "AbcDirectRare.lean").read_text().split())
        self.assertIn("am_mul Q e o U U W ∧ CountDvd Q e o q W", src)
        self.assertIn("Within Q e o p H → ¬ CountDvd Q e o p U", src)
        self.assertIn("Smaller Q e o N U ∧ am_mul Q e o c U V ∧ am_mul Q e o N r B ∧ "
                      "Smaller Q e o B V", src)

    def test_direct_high_conditions_are_simultaneous_for_every_cutoff(self):
        dep = self.reached("abc_direct_witness_high")
        self.assertTrue({"abc_direct_case", "abc_direct_high", "abc_direct_sort", "abc_direct_order",
                         "abc_direct_dense", "abc_direct_square", "abc_direct_tall", "abc_direct_period",
                         "abc_fold_minimum", "count_primes_unbounded", "abc_growth_radical"} <= dep)
        self.assertFalse({"AbcUniform", "AbcDirectRare", "AbcDirectTest", "AbcFoldQuestion"} & dep)
        src = " ".join((audit.HERE / "AbcDirectWitness.lean").read_text().split())
        self.assertIn("(hN : rc_count Q e o N) : ∃ a b c n r q U V B W, "
                      "AbcDirectCase Q e o d H N a b c n r e q U V B W", src)

    def test_direct_restricted_question_and_both_transfers_reach_return(self):
        dep = self.reached("abc_direct_restricted")
        self.assertTrue({"abc_direct_restrict", "abc_direct_low", "abc_direct_trial_high",
                         "abc_direct_trials", "abc_direct_restore", "abc_direct_convert",
                         "abc_direct_threshold", "abc_fold_exact", "abc_fold_iff", "abc_fold_send"} <= dep)
        self.assertFalse({"AbcUniform", "AbcEstimate", "AbcFoldQuestion", "AbcDirectTest"} &
                         self.reached("AbcDirectRare"))
        self.assertTrue({"abc_direct_laws", "abc_direct_restricted", "abc_direct_range",
                         "abc_direct_iff", "abc_direct_witness_high"} <= self.reached("abc_return"))
        src = " ".join((audit.HERE / "AbcDirectLaws.lean").read_text().split())
        self.assertIn("AbcUniform Q e o ↔ AbcDirectRare Q e o d H", src)

    def test_native_repetition_union_is_rejected(self):
        self.data[audit.NS + "abc_direct_union"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_assumed_prime_degree_separation_is_rejected(self):
        self.data[audit.NS + "abc_direct_pair"][3].append(audit.NS + "assumed_separation")
        self.rejected("Missing dependency")

    def test_assumed_dense_witness_is_rejected(self):
        self.data[audit.NS + "abc_direct_case"][3].append(audit.NS + "assumed_dense_quotient")
        self.rejected("Missing dependency")

    def test_assumed_upper_bound_in_the_high_range_is_rejected(self):
        self.data[audit.NS + "abc_direct_restricted"][3].append(audit.NS + "assumed_high_bound")
        self.rejected("Missing dependency")

    def test_fold_period_is_supplied_for_all_small_moduli_and_units(self):
        src = " ".join((audit.HERE / "AbcFoldPeriod.lean").read_text().split())
        self.assertIn("∀ n x y, rc_count Q e o n → (¬ SameRow Q n o) → Within Q e o n m → "
                      "rc_count Q e o x → CountCoprime Q e o n x → rpow_at Q e o x d y → "
                      "CongruentCount Q e o n y e", src)
        dep = self.reached("abc_fold_minimum")
        self.assertTrue({"abc_fold_period", "count_common_multiple", "abc_pigeon",
                         "abc_fold_period_gap", "abc_fold_period_cancel", "abc_fold_minimum_decide",
                         "abc_fold_minimum_multiple", "residue_exists"} <= dep)
        self.assertFalse({"AbcPoint", "AbcUniform", "AbcFoldTrial"} & dep)
        self.assertIn("AbcFoldPeriod Q e o H j ↔ CountDvd Q e o t j",
                      (audit.HERE / "AbcFoldLaws.lean").read_text())

    def test_fold_image_uses_the_whole_input_product(self):
        src = " ".join((audit.HERE / "AbcFoldSend.lean").read_text().split())
        self.assertIn("CountDvd Q e o n g ∧ CountDvd Q e o g y", src)
        self.assertIn("AbcPoint Q e o x y z m s ∧ Within Q e o c z", src)
        self.assertIn("(point : AbcPoint Q e o a b c n r) : ∃ x y z m s, AbcFoldImage", src)
        dep = self.reached("abc_fold_send")
        self.assertTrue({"abc_fold_difference", "abc_fold_collect", "abc_fold_outer", "abc_fold_inner",
                         "abc_fold_hit", "abc_fold_units", "abc_fold_finish", "abc_fold_apply",
                         "abc_fold_transfer", "abc_span_bernoulli", "abc_square_descent",
                         "abc_raised_compare"} <= dep)
        self.assertFalse({"AbcUniform", "AbcFoldQuestion", "AbcFoldTarget"} & dep)

    def test_fold_cost_is_unique_before_the_pair(self):
        src = " ".join((audit.HERE / "AbcFoldLaws.lean").read_text().split())
        self.assertIn("∀ J G, AbcFoldCost Q e o t d k J G → SameRow Q j J ∧ SameRow Q F G", src)
        self.assertTrue({"abc_fold_cost", "abc_fold_scale_unique", "abc_fold_cost_unique",
                         "abc_fold_send"} <= self.reached("abc_fold_laws"))
        self.assertFalse({"AbcPoint", "AbcUniform", "AbcFoldTrial"} & self.reached("AbcFoldCost"))

    def test_fold_trial_uses_only_the_large_prime_divisibility_test(self):
        src = " ".join((audit.HERE / "AbcFoldRough.lean").read_text().split())
        self.assertIn("CountDvd Q e o t j ↔ ∀ p, CountPrime Q e o p → CountDvd Q e o p n → "
                      "Smaller Q e o h p → CountDvd Q e o p j", src)
        dep = self.reached("AbcFoldTrial")
        self.assertTrue({"AbcFoldPair", "AbcFoldRough", "CongruentCount", "CountCoprime"} <= dep)
        self.assertFalse({"AbcPoint", "AbcRadical", "AbcUniform", "AbcFoldRecord", "AbcEstimate"} & dep)
        self.assertTrue({"abc_fold_small", "abc_fold_rough", "abc_residual_data",
                         "abc_dvd_cancel"} <= self.reached("abc_fold_exact"))

    def test_fold_fixed_cutoff_equivalence_has_two_proved_directions(self):
        dep = self.reached("abc_fold_iff")
        self.assertTrue({"abc_fold_forward", "abc_fold_back", "abc_fold_cost", "abc_fold_exact",
                         "abc_fold_send", "abc_fold_restore", "abc_fold_trial", "abc_fold_read"} <= dep)
        src = " ".join((audit.HERE / "AbcFoldTrial.lean").read_text().split())
        self.assertIn("∃ I, rc_count Q e o I ∧ (¬ SameRow Q I o) ∧ ∀ d, AbcFoldAt", src)
        self.assertIn("AbcUniform Q e o ↔ AbcFoldQuestion Q e o H d",
                      (audit.HERE / "AbcFoldReturn.lean").read_text())

    def test_fold_record_recovers_the_divided_gap_at_composite_degree(self):
        src = " ".join((audit.HERE / "AbcFoldRecord.lean").read_text().split())
        self.assertIn("am_mul Q e o d E q ∧ am_mul Q e o g q y", src)
        self.assertIn("Within Q e o i d → CongruentCount Q e o i E e", src)
        self.assertIn("CountCoprime Q e o n E", src)
        self.assertNotIn("CountPrime Q e o d", src)
        self.assertTrue({"abc_fold_roots", "abc_fold_normal", "abc_fold_residue",
                         "abc_fold_quotient_step", "abc_fold_quotient", "abc_dvd_cancel",
                         "abc_fold_fresh", "abc_fold_split_support", "abc_fold_split",
                         "crt_product_dvd"} <= self.reached("abc_fold_record"))
        self.assertFalse({"AbcFoldDemand", "AbcUniform", "AbcEstimate"} & self.reached("abc_fold_record"))

    def test_fold_repetitions_and_old_primes_use_the_same_product(self):
        src = " ".join((audit.HERE / "AbcFoldRecord.lean").read_text().split())
        self.assertIn("AbcFoldRough Q e o H n a ∧ AbcRadical Q e o E b ∧ am_mul Q e o a b t ∧ "
                      "rc_count Q e o U ∧ am_mul Q e o b U E", src)
        dep = self.reached("abc_fold_repeats")
        self.assertTrue({"abc_fold_measure", "abc_fold_ratio", "abc_fold_exchange",
                         "abc_fold_exchange_back", "abc_fold_slack", "abc_span_gap",
                         "abc_span_bernoulli"} <= dep)
        self.assertFalse({"AbcFoldTarget", "AbcUniform"} & dep)

    def test_fold_target_supplies_both_ranges_without_assuming_a_bound(self):
        src = " ".join((audit.HERE / "AbcFoldDemand.lean").read_text().split())
        self.assertIn("am_mul Q e o v U V → am_mul Q e o N a B → Smaller Q e o B V → "
                      "rpow_at Q e o V l L → rpow_at Q e o a l R → am_mul Q e o R z C → Within Q e o L C", src)
        self.assertFalse({"AbcUniform", "AbcEstimate", "AbcFoldTail"} & self.reached("AbcFoldDemand"))
        self.assertTrue({"abc_fold_record", "abc_fold_bound", "abc_fold_limit", "abc_fold_bounded_tail",
                         "abc_fold_slack_tail", "abc_fold_repeats"} <= self.reached("abc_fold_recover"))
        self.assertFalse({"AbcUniform", "AbcFoldTarget"} & self.reached("abc_fold_recover"))

    def test_fold_target_is_one_exponent_for_unbounded_degrees(self):
        src = " ".join((audit.HERE / "AbcFoldTarget.lean").read_text().split())
        self.assertIn("Within Q e o k d ∧ am_mul Q e o d d H", src)
        self.assertIn("AbcFoldCost Q e o t d d j F ∧ IntrinsicSum Q j j h ∧ IntrinsicSum Q h e J ∧ "
                      "IntrinsicSum Q J e l ∧ rc_count Q e o N ∧ (¬ SameRow Q N o) ∧ AbcFoldDemand", src)
        self.assertIn("AbcUniform Q e o ↔ AbcFoldTarget Q e o", src)
        self.assertIn("AbcFoldLaws", self.reached("AbcResult"))
        self.assertIn("abc_fold_laws", self.reached("abc_return"))
        self.assertTrue({"abc_fold_diagonal", "abc_fold_demand", "abc_fold_above", "abc_fold_recover",
                         "abc_fold_lower", "abc_fold_tail_bound", "abc_fold_back"} <=
                        self.reached("abc_fold_target"))

    def test_fold_prime_reading_uses_two_power_comparisons(self):
        src = " ".join((audit.HERE / "AbcFoldReading.lean").read_text().split())
        self.assertIn("rpow_at Q e o p j A → am_mul Q e o p A B → rc_count Q e o l → IntrinsicSum Q l e p", src)
        self.assertIn("CountDvd Q e o A U ↔ (¬ CountDvd Q e o p n) ∧ CongruentCount Q e o p x z ∧ "
                      "CongruentCount Q e o B C G", src)
        dep = self.reached("AbcFoldReading")
        self.assertFalse({"AbcRadical", "AbcFoldTrial", "AbcPoint", "AbcFoldRecord", "AbcEstimate",
                          "CountMultiplicity", "AbcUniform"} & dep)
        self.assertTrue({"CountPrime", "CountDvd", "CongruentCount", "rpow_at"} <= dep)

    def test_fold_every_power_of_a_new_prime_is_detected(self):
        dep = self.reached("abc_fold_reading")
        self.assertTrue({"abc_fold_fermat", "abc_fold_test", "abc_fold_order", "abc_lift_restore",
                         "abc_fold_witness_strip", "abc_fold_keep", "abc_fold_peel", "tally_product",
                         "multiplicity_power_test", "abc_fresh_divisors"} <= dep)
        self.assertFalse({"AbcUniform", "AbcFoldDemand", "AbcFoldPrimes"} & dep)
        self.assertTrue({"abc_fold_attach", "abc_fold_reading", "abc_fold_reading_unique",
                         "abc_fold_power_unique", "multiplicity_greatest", "multiplicity_order"} <=
                        self.reached("abc_fold_present"))
        self.assertTrue({"abc_fold_unique", "abc_fold_present", "abc_fold_primes"} <=
                        self.reached("abc_fold_laws"))

    def test_fold_prime_degree_does_not_limit_the_original_sums(self):
        src = " ".join((audit.HERE / "AbcFoldPrime.lean").read_text().split())
        self.assertIn("CountPrime Q e o d ∧ Smaller Q e o k d", src)
        self.assertIn("AbcUniform Q e o ↔ AbcFoldPrimes Q e o", src)
        self.assertTrue({"count_primes_unbounded", "abc_fold_test_iff", "abc_fold_present",
                         "abc_fold_target", "abc_fold_send"} <= self.reached("abc_fold_primes"))
        dep = self.reached("AbcFoldPrimeTest")
        self.assertTrue({"AbcFoldReading", "AbcFoldSource", "AbcFoldRough"} <= dep)
        self.assertFalse({"AbcFoldTrial", "AbcRadical", "AbcFoldRecord", "AbcPoint", "AbcEstimate",
                          "AbcUniform", "AbcFoldDemand"} & dep)

    def test_assumed_prime_power_detection_is_rejected(self):
        self.data[audit.NS + "abc_fold_reading"][3].append(audit.NS + "assumed_power_detection")
        self.rejected("Missing dependency")

    def test_native_period_supplier_is_rejected(self):
        self.data[audit.NS + "abc_fold_period"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_assumed_power_image_is_rejected(self):
        self.data[audit.NS + "abc_fold_send"][3].append(audit.NS + "assumed_power_image")
        self.rejected("Missing dependency")

    def test_assumed_divided_gap_coprimality_is_rejected(self):
        self.data[audit.NS + "abc_fold_fresh"][3].append(audit.NS + "assumed_divided_gap_coprime")
        self.rejected("Missing dependency")

    def test_assumed_bound_on_new_repetitions_is_rejected(self):
        self.data[audit.NS + "abc_fold_target"][3].append(audit.NS + "assumed_repetition_bound")
        self.rejected("Missing dependency")

    def test_lift_old_prime_count_does_not_assume_a_prime_degree(self):
        src = " ".join((audit.HERE / "AbcLiftCount.lean").read_text().split())
        self.assertIn("(odd : ¬ CountDvd Q e o l d)", src)
        self.assertIn("(pc : CountDvd Q e o p c) : ∃ j, CountMultiplicity Q e o p d j ∧ "
                      "CountMultiplicity Q e o p q j", src)
        self.assertNotIn("CountPrime Q e o d", src)
        dep = self.reached("abc_lift_count")
        self.assertTrue({"abc_lift_addend", "abc_lift_once", "abc_lift_prime", "abc_lift_residue",
                         "abc_lift_trace", "abc_lift_shift", "abc_lift_step", "count_prime_induction",
                         "abc_odd_power_divides", "abc_power_iterate", "tally_product"} <= dep)
        self.assertFalse({"AbcUniform", "AbcLiftExcess", "AbcLiftBound", "AbcParcelFront"} & dep)

    def test_lift_excess_is_constructed_independently_of_the_tally(self):
        src = (audit.HERE / "AbcLiftExcess.lean").read_text()
        ex = " ".join(src[src.index("def AbcLiftExcess"):].split("\n\n")[0].split())
        self.assertIn("∀ i t, rc_count Q e o i → am_mul Q e o d i t → "
                      "(CountDvd Q e o g t ↔ CountDvd Q e o E i)", ex)
        self.assertFalse({"AbcUniform", "CountMultiplicity", "AbcPoint", "AbcEstimate",
                          "CountGCD", "AbcRaisedData"} & self.reached("AbcLiftExcess"))
        record = " ".join((audit.HERE / "AbcLiftRecord.lean").read_text().split())
        self.assertIn("(∀ U, AbcLiftExcess Q e o g d U → SameRow Q E U)", record)
        self.assertIn("(CountDvd Q e o p c → SameRow Q J K)", record)
        self.assertIn("(SameRow Q I o ∧ Within Q e o K L)", record)
        self.assertIn("(¬ CountDvd Q e o p c) ∧ CountDvd Q e o p u ∧ IntrinsicSum Q L I K", record)
        self.assertTrue({"abc_residual_data", "abc_lift_difference", "abc_lift_count", "abc_lift_new",
                         "abc_lift_excess", "abc_lift_tally"} <= self.reached("abc_lift_record"))

    def test_lift_growth_counts_repeated_degree_factors_above_three(self):
        record = " ".join((audit.HERE / "AbcLiftRecord.lean").read_text().split())
        self.assertIn("CountPrime Q e o d → CountDvd Q e o p u → ∃ j, rc_count Q e o j ∧ "
                      "IntrinsicSum Q j e p ∧ CountDvd Q e o d j", record)
        self.assertIn("Smaller Q e o l c → ∃ J K L H, CountLength Q e o d J ∧ rpow_at Q e o h J K ∧ "
                      "am_mul Q e o K d L ∧ am_mul Q e o L r H ∧ Within Q e o H s", record)
        self.assertTrue({"abc_lift_order", "abc_lift_period", "abc_prime_return", "abc_lift_twice",
                         "abc_lift_size", "abc_lift_gain", "abc_lift_count", "multiplicity_order"} <=
                        self.reached("abc_lift_double"))
        self.assertTrue({"abc_lift_chain", "abc_lift_double", "abc_lift_factor_power",
                         "count_prime_induction"} <= self.reached("abc_lift_record"))

    def test_lift_coefficient_precedes_degree_and_base(self):
        src = " ".join((audit.HERE / "AbcLiftLaws.lean").read_text().split())
        self.assertIn("∀ k N, rc_count Q e o k → rc_count Q e o N → (¬ SameRow Q N o) → "
                      "∃ L j H I O, IntrinsicSum Q k e L ∧ am_mul Q e o F L j ∧ "
                      "rpow_at Q e o j L H ∧ rpow_at Q e o N L I ∧ am_mul Q e o H I O ∧ "
                      "rc_count Q e o O ∧ (¬ SameRow Q O o) ∧ AbcLiftBound Q e o k L N O ∧ ∀ a b", src)
        self.assertIn("Within Q e o L d → AbcLiftExcess Q e o g d E → am_mul Q e o N r T → "
                      "Within Q e o E T → AbcEstimate Q e o z s k O", src)
        bound = " ".join((audit.HERE / "AbcLiftUniform.lean").read_text().split())
        self.assertIn("Within Q e o l d → am_mul Q e o r d W → am_mul Q e o N W U → "
                      "Within Q e o g U → AbcEstimate Q e o z s k H", bound)
        dep = self.reached("abc_lift_uniform")
        self.assertTrue({"abc_lift_height", "abc_lift_height_cost", "abc_lift_height_cancel",
                         "abc_lift_cost", "abc_smooth_reach"} <= dep)
        self.assertFalse({"AbcUniform", "AbcLiftObstruction", "AbcLiftRemaining"} & dep)
        self.assertIn("abc_lift_pay", self.reached("abc_lift_allow"))

    def test_lift_example_has_a_repeated_new_prime(self):
        src = " ".join((audit.HERE / "AbcLiftExample.lean").read_text().split())
        self.assertIn("am_mul Q e o p p q ∧ SameRow Q u p ∧ SameRow Q g p ∧ AbcLiftExcess Q e o g l p ∧ "
                      "Within Q e o p r", src)
        self.assertTrue({"abc_lift_seven", "abc_lift_example_base", "abc_lift_forty_nine",
                         "abc_raised_data", "abc_lift_uniform", "abc_lift_allow", "abc_lift_new",
                         "abc_lift_cube", "count_prime_square_pair"} <= self.reached("abc_lift_example"))

    def test_successor_comparison_covers_pairs_without_power_representations(self):
        dep = self.reached("abc_lift_index")
        self.assertTrue({"abc_lift_stop", "abc_lift_cross", "abc_parcel_scaled", "abc_distinct_bound",
                         "abc_smooth_price", "abc_smooth_point"} <= dep)
        self.assertFalse({"AbcLiftExcess", "AbcLiftBound", "AbcRaisedData", "AbcLiftRemaining",
                          "AbcUniform", "abc_parcel_iff"} & dep)
        src = " ".join((audit.HERE / "AbcLiftStop.lean").read_text().split())
        self.assertIn("rpow_at Q e o F t W ∧ am_mul Q e o W H U ∧ rpow_at Q e o U l V ∧ Smaller Q e o Y V", src)
        self.assertIn("AbcParcelFront Q e o F Y x y k → AbcPoint Q e o x y z m s → ¬ AbcEstimate Q e o z s l H", src)

    def test_lift_obstruction_applies_to_every_qualifying_representation(self):
        src = (audit.HERE / "AbcLiftFront.lean").read_text()
        ob = " ".join(src[src.index("def AbcLiftObstruction"):].split("\n\n")[0].split())
        self.assertIn("∀ a b c n r i t d z m s q R u g A B v V", ob)
        self.assertIn("Within Q e o L d → AbcRaisedData", ob)
        self.assertIn("am_mul Q e o N W Z ∧ Smaller Q e o Z g ∧ am_mul Q e o N r T ∧ "
                      "AbcLiftExcess Q e o g d E ∧ Smaller Q e o T E", ob)
        self.assertIn("CountPrime Q e o p ∧ CountDvd Q e o p E ∧ CountDvd Q e o p u", ob)
        self.assertIn("IntrinsicSum Q J e M' ∧ IntrinsicSum Q M' I K", ob)
        self.assertFalse({"AbcParcelFront", "AbcUniform", "AbcLiftBound"} & self.reached("AbcLiftObstruction"))
        self.assertIn("∃ l L T, IntrinsicSum Q k e l ∧ IntrinsicSum Q l e L", " ".join(src.split()))
        self.assertTrue({"abc_lift_index", "abc_lift_obstruction", "abc_lift_tally", "abc_lift_uniform",
                         "abc_lift_allow", "count_prime_factor"} <= self.reached("abc_lift_front"))

    def test_lift_remainder_is_an_equivalence_only(self):
        src = (audit.HERE / "AbcLiftLaws.lean").read_text()
        self.assertIn("(AbcUniform Q e o ↔ AbcLiftRemaining Q e o W)", src)
        self.assertIn("AbcLiftLaws", self.reached("AbcResult"))
        self.assertIn("abc_lift_laws", self.reached("abc_return"))
        self.assertTrue({"abc_parcel_forward", "abc_parcel_backward", "abc_lift_front"} <=
                        self.reached("abc_lift_iff"))
        self.assertFalse({"AbcUniform", "AbcLiftRemaining"} & self.reached("abc_lift_front"))

    def test_new_native_multiplicity_supplier_is_rejected(self):
        self.data[audit.NS + "abc_lift_count"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_assumed_excess_bound_is_rejected(self):
        self.data[audit.NS + "abc_lift_pay"][3].append(audit.NS + "assumed_small_excess")
        self.rejected("Missing dependency")

    def test_assumed_power_representation_is_rejected(self):
        self.data[audit.NS + "abc_lift_front"][3].append(audit.NS + "assumed_shared_odd_degree")
        self.rejected("Missing dependency")

    def test_assumed_absence_of_remaining_pairs_is_rejected(self):
        self.data[audit.NS + "abc_lift_iff"][3].append(audit.NS + "assumed_remaining_empty")
        self.rejected("Missing dependency")

    def test_parcel_interval_uses_only_the_joint_support_and_sum(self):
        src = (audit.HERE / "AbcParcelTable.lean").read_text()
        interval = " ".join(src[src.index("def AbcParcelSum"):].split("\n\n")[0].split())
        self.assertEqual(interval, "def AbcParcelSum (Q : X → X → Prop) (e o s Y Z a b : X) : Prop := "
                         "AbcSmooth Q e o s a ∧ AbcSmooth Q e o s b ∧ CountCoprime Q e o a b ∧ "
                         "∃ c, IntrinsicSum Q a b c ∧ AbcSmooth Q e o s c ∧ Within Q e o Y c ∧ Within Q e o c Z")
        self.assertFalse({"AbcUniform", "AbcEstimate", "CountMultiplicity", "AbcRadical", "AbcCap",
                          "AbcSmoothEntry", "AbcParcelTable"} & self.reached("AbcParcelSum"))
        self.assertIn("SameRow Q i j → SameRow Q a u ∧ SameRow Q b v", src)

    def test_parcel_does_not_require_injective_codes_for_individual_legs(self):
        src = (audit.HERE / "AbcParcelCover.lean").read_text()
        self.assertIn("∃ x, S x ∧ AbcParcelFactor Q e o W x a", src)
        tree = self.reached("abc_parcel_tree")
        self.assertTrue({"abc_parcel_fork", "abc_parcel_split", "abc_parcel_join", "abc_parcel_map",
                         "abc_digits_exists", "abc_smooth_strip", "abc_length_cap", "row_count_descent",
                         "tally_strip", "abc_smooth_pack", "abc_smooth_unpack"} <= tree)
        self.assertFalse({"AbcPoint", "AbcUniform", "AbcSmoothEntry", "AbcParcelSum"} & tree)
        self.assertTrue({"abc_parcel_cross", "abc_slope_cross_bound", "abc_slope_divisor",
                         "abc_slope_equal", "abc_append", "abc_decode"} <= self.reached("abc_parcel_table"))

    def test_parcel_width_precedes_all_scales_and_indices(self):
        src = (audit.HERE / "AbcParcelBand.lean").read_text()
        base = " ".join(src[src.index("def AbcParcelBase"):].split("\n\n")[0].split())
        self.assertEqual(base, "def AbcParcelBase (Q : X → X → Prop) (e o d a b g u F : X) : Prop := "
                         "IntrinsicSum Q e e d ∧ IntrinsicSum Q d e a ∧ IntrinsicSum Q a a b ∧ "
                         "IntrinsicSum Q e b g ∧ am_mul Q e o g a u ∧ rpow_at Q e o d u F")
        laws = " ".join((audit.HERE / "AbcParcelLaws.lean").read_text().split())
        self.assertIn("∀ s r t H, rc_count Q e o s → (¬ SameRow Q s o) → AbcRadical Q e o s r → "
                      "CountLength Q e o r t → rpow_at Q e o F t H → (∀ Y Z, rc_count Q e o Y → "
                      "(¬ SameRow Q Y o) → am_mul Q e o Y Y Z → AbcParcelTable Q e o s Y Z H", laws)
        self.assertIn("AbcAtMost Q e o H (AbcParcelLast Q e o s) ∧ (∀ N, am_mul Q e o H s N →", laws)
        band = self.reached("abc_parcel_band")
        self.assertTrue({"abc_parcel_tree", "abc_parcel_window", "abc_parcel_table", "abc_radix_exists",
                         "abc_power_iterate", "abc_slope_cross_bound"} <= band)
        self.assertFalse({"AbcSmoothTarget", "AbcSmoothLinear", "AbcUniform", "AbcParcelAbsent",
                          "abc_smooth_width", "abc_distinct_bound"} & band)

    def test_parcel_quotient_and_first_label_are_supplied_and_unique(self):
        self.assertTrue({"residue_exists", "abc_radical_exists", "tally_exists", "abc_power"} <=
                        self.reached("abc_parcel_read"))
        self.assertTrue({"abc_radical_unique", "tally_unique", "rpow_congr", "residue_unique"} <=
                        self.reached("abc_parcel_unique_read"))
        self.assertTrue({"abc_smooth_nine", "abc_parcel_nine", "abc_parcel_five", "abc_square_difference",
                         "abc_parcel_front"} <= self.reached("abc_parcel_example"))
        self.assertTrue({"abc_parcel_read", "abc_parcel_unique_read", "abc_parcel_example",
                         "abc_parcel_base", "abc_parcel_total", "abc_parcel_band", "abc_parcel_iff"} <=
                        self.reached("abc_model"))

    def test_parcel_small_and_unrestricted_counts_are_distinct(self):
        laws = " ".join((audit.HERE / "AbcParcelLaws.lean").read_text().split())
        self.assertIn("AbcAtMost Q e o N (AbcSmoothEntry Q e o s k l) ∧ "
                      "AbcAtMost Q e o s (fun x y j => AbcSmoothEntry Q e o s k l x y j ∧ "
                      "∃ z, am_mul Q e o H j z ∧ Within Q e o z s)", laws)
        self.assertIn("AbcAtMost Q e o s (fun x y j => AbcSmoothEntry Q e o s k l x y j ∧ Within Q e o j J)", laws)
        for n in ("abc_parcel_entries", "abc_parcel_small"):
            dep = self.reached(n)
            self.assertTrue({"abc_parcel_list", "abc_parcel_entry", "abc_smooth_strict",
                             "abc_smooth_strip_bound", "abc_pigeon"} <= dep)
            self.assertFalse({"AbcParcelAbsent", "AbcUniform", "AbcSmoothLinear", "AbcTail"} & dep)

    def test_parcel_cutoff_eventually_exceeds_each_fixed_power_cutoff(self):
        law = " ".join((audit.HERE / "AbcParcelLaws.lean").read_text().split())
        self.assertIn("∀ m l, rc_count Q e o m → IntrinsicSum Q m e l → ∃ T, rc_count Q e o T ∧ "
                      "(¬ SameRow Q T o) ∧ ∀ s r t H J v,", law)
        self.assertIn("CountDivision Q e o H s J v → (¬ SameRow Q J o) ∧ ∀ x z, "
                      "rpow_at Q e o s m x → rpow_at Q e o J l z → Smaller Q e o x z", law)
        dep = self.reached("abc_parcel_limit")
        self.assertTrue({"abc_parcel_price", "abc_parcel_cut", "abc_smooth_price", "abc_distinct_bound"} <= dep)
        self.assertFalse({"AbcParcelAbsent", "AbcUniform", "AbcEstimate"} & dep)

    def test_parcel_final_exponent_count_omits_label_multiplicity(self):
        src = (audit.HERE / "AbcParcelLast.lean").read_text()
        last = " ".join(src[src.index("def AbcParcelLast"):].split("\n\n")[0].split())
        self.assertEqual(last, "def AbcParcelLast (Q : X → X → Prop) (e o s a b k : X) : Prop := "
                         "rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ ∃ l j y z, IntrinsicSum Q k e l ∧ "
                         "AbcSmoothEntry Q e o s k l a b j ∧ rpow_at Q e o s k y ∧ "
                         "rpow_at Q e o j l z ∧ Smaller Q e o y z")
        dep = self.reached("abc_parcel_total")
        self.assertTrue({"abc_parcel_jump", "abc_parcel_pass", "abc_parcel_after", "abc_parcel_unique",
                         "abc_parcel_last", "abc_pigeon"} <= dep)
        self.assertFalse({"AbcParcelAbsent", "AbcUniform", "AbcTail", "AbcParcelFront"} & dep)

    def test_parcel_front_is_one_label_and_absence_is_open(self):
        src = (audit.HERE / "AbcParcelFront.lean").read_text()
        front = " ".join(src[src.index("def AbcParcelFront"):].split("\n\n")[0].split())
        self.assertIn("rpow_at Q e o F t H ∧ CountDivision Q e o H s J v ∧ IntrinsicSum Q J e i ∧ "
                      "IntrinsicSum Q k e l ∧ AbcSmoothEntry Q e o s k l a b i", front)
        self.assertFalse({"AbcParcelLast", "AbcUniform", "AbcParcelAbsent"} & self.reached("AbcParcelFront"))
        self.assertIn("AbcUniform Q e o ↔ AbcParcelAbsent Q e o F",
                      (audit.HERE / "AbcParcelLaws.lean").read_text())
        self.assertTrue({"abc_parcel_limit", "abc_parcel_tail", "abc_parcel_last", "abc_uniform_tail"} <=
                        self.reached("abc_parcel_forward"))
        back = self.reached("abc_parcel_backward")
        self.assertTrue({"abc_parcel_band", "abc_parcel_front", "abc_parcel_small", "abc_smooth_backward"} <= back)
        self.assertFalse({"abc_parcel_forward", "abc_parcel_tail"} & back)

    def test_native_support_assignment_is_rejected(self):
        self.data[audit.NS + "abc_parcel_join"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_assumed_remainder_size_is_rejected(self):
        self.data[audit.NS + "abc_parcel_window"][3].append(audit.NS + "assumed_remainder")
        self.rejected("Missing dependency")

    def test_assumed_label_absence_is_rejected(self):
        self.data[audit.NS + "abc_parcel_backward"][3].append(audit.NS + "assumed_no_front")
        self.rejected("Missing dependency")

    def test_support_is_independent_of_the_height_estimate(self):
        src = (audit.HERE / "AbcSmooth.lean").read_text()
        smooth = " ".join(src[src.index("def AbcSmooth "):].split("\n\n")[0].split())
        self.assertEqual(smooth, "def AbcSmooth (Q : X → X → Prop) (e o s x : X) : Prop := "
                         "rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ "
                         "∀ p, CountPrime Q e o p → CountDvd Q e o p x → CountDvd Q e o p s")
        self.assertFalse({"CountMultiplicity", "AbcPoint", "AbcRadical", "AbcCap",
                          "AbcEstimate", "AbcUniform"} & self.reached("AbcSmooth"))
        self.assertTrue({"AbcPoint", "AbcSmooth", "AbcRadical"} <= self.reached("abc_smooth_support"))

    def test_support_code_handles_uncapped_prime_powers(self):
        src = (audit.HERE / "AbcSmoothWidth.lean").read_text()
        law = " ".join(src[src.index("theorem abc_smooth_width"):].split(":= by")[0].split())
        self.assertIn("∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧ ∀ Y s, rc_count Q e o Y → "
                      "Smaller Q e o T Y → rc_count Q e o s → (¬ SameRow Q s o) → Within Q e o s Y →", law)
        self.assertTrue(law.endswith("rpow_at Q e o W k V ∧ Smaller Q e o V Y ∧ "
                                    "AbcSmoothCodes Q e o W (fun x => AbcSmooth Q e o s x ∧ Within Q e o x Y)"))
        proof = self.reached("abc_smooth_width")
        self.assertTrue({"abc_smooth_box", "abc_smooth_price", "abc_smooth_strip", "abc_extract",
                         "abc_smooth_digits", "abc_append", "abc_decode", "abc_ceiling_room",
                         "abc_distinct_bound"} <= proof)
        self.assertFalse({"AbcSmoothEntry", "AbcSmoothTarget", "AbcPoint", "AbcUniform"} & proof)

    def test_support_labels_are_tested_at_the_same_parameter(self):
        src = (audit.HERE / "AbcSmoothEntry.lean").read_text()
        strip = " ".join(src[src.index("def AbcSmoothEntry"):].split("\n\n")[0].split())
        self.assertEqual(strip, "def AbcSmoothEntry (Q : X → X → Prop) (e o s k l a b j : X) : Prop := "
                         "AbcSmooth Q e o s a ∧ AbcSmooth Q e o s b ∧ CountCoprime Q e o a b ∧ "
                         "rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ "
                         "∃ c x y z t, IntrinsicSum Q a b c ∧ AbcSmooth Q e o s c ∧ "
                         "rpow_at Q e o c k x ∧ rpow_at Q e o s k y ∧ rpow_at Q e o s l z ∧ "
                         "am_mul Q e o j y t ∧ Smaller Q e o t x ∧ Within Q e o x z")
        self.assertFalse({"AbcRadical", "AbcUniform", "AbcEstimate", "AbcSmoothTarget", "AbcCap"} &
                         self.reached("AbcSmoothEntry"))

    def test_label_estimates_keep_their_distinct_exponents(self):
        for name in ("abc_smooth_count", "abc_smooth_small"):
            proof = self.reached(name)
            self.assertTrue({"abc_smooth_budget", "abc_smooth_pairs", "abc_smooth_width",
                             "abc_smooth_strip_bound", "abc_smooth_floor", "abc_pigeon"} <= proof)
            self.assertFalse({"AbcUniform", "AbcEstimate", "AbcTail", "AbcSmoothTarget"} & proof)
        src = " ".join((audit.HERE / "AbcSmoothLaws.lean").read_text().split())
        self.assertIn("am_mul Q e o V V z ∧ Smaller Q e o z s ∧ AbcAtMost Q e o V "
                      "(fun a b j => AbcSmoothEntry Q e o s k l a b j ∧ ∃ v, rpow_at Q e o j F v ∧ Within Q e o v s)", src)
        self.assertIn("rpow_at Q e o s g y → ∃ V z, rc_count Q e o V ∧ rpow_at Q e o V d z ∧ "
                      "Smaller Q e o z y ∧ AbcAtMost Q e o V (AbcSmoothEntry Q e o s k l)", src)

    def test_unrestricted_square_estimate_is_an_equivalence(self):
        src = (audit.HERE / "AbcSmoothTarget.lean").read_text()
        target = " ".join(src[src.index("def AbcSmoothTarget"):].split("\n\n")[0].split())
        self.assertEqual(target, "def AbcSmoothTarget (Q : X → X → Prop) (e o : X) : Prop := "
                         "∀ k l, rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l → "
                         "∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧ ∀ s, rc_count Q e o s → "
                         "Smaller Q e o T s → ∃ V z, rc_count Q e o V ∧ am_mul Q e o V V z ∧ "
                         "Smaller Q e o z s ∧ AbcAtMost Q e o V (AbcSmoothEntry Q e o s k l)")
        self.assertTrue({"abc_smooth_forward", "abc_smooth_backward", "abc_smooth_linear"} <= self.reached("abc_smooth_iff"))
        self.assertTrue({"abc_smooth_lift", "abc_smooth_small"} <= self.reached("abc_smooth_forward"))
        back = self.reached("abc_smooth_backward")
        self.assertTrue({"abc_smooth_round", "abc_smooth_reach", "abc_smooth_fill", "abc_smooth_both"} <= back)
        self.assertFalse({"abc_smooth_forward", "AbcSmoothTarget", "abc_tail_iff"} & back)
        self.assertIn("abc_smooth_iff", self.reached("abc_return"))

    def test_linear_threshold_and_coefficient(self):
        src = (audit.HERE / "AbcSmoothLinear.lean").read_text()
        target = " ".join(src[src.index("def AbcSmoothLinear"):].split("\n\n")[0].split())
        self.assertEqual(target, "def AbcSmoothLinear (Q : X → X → Prop) (e o : X) : Prop := "
                         "∀ k l, rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l → "
                         "∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧ ∀ s, rc_count Q e o s → "
                         "Smaller Q e o T s → AbcAtMost Q e o s (AbcSmoothEntry Q e o s k l)")
        self.assertTrue({"abc_smooth_backward", "abc_smooth_forward", "abc_smooth_linear"} <=
                        self.reached("abc_smooth_linear_iff"))
        back = self.reached("abc_smooth_backward")
        self.assertTrue({"abc_span_bernoulli", "abc_smooth_step", "abc_smooth_both",
                         "abc_small_example", "abc_smooth_round", "rpow_product"} <= back)
        src = " ".join((audit.HERE / "AbcSmoothBackward.lean").read_text().split())
        self.assertLess(src.index("abc_power w hB nB hl"), src.index("rintro a b c n r x y v"))
        self.assertIn("abc_smooth_linear_iff", self.reached("abc_return"))

    def test_linear_bound_for_truncated_labels_has_fixed_degree(self):
        src = (audit.HERE / "AbcSmoothBorder.lean").read_text()
        law = " ".join(src[src.index("theorem abc_smooth_border"):].split(":= by")[0].split())
        self.assertIn("(md : IntrinsicSum Q m e d) : ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧ ∀ s k l x,", law)
        self.assertIn("rpow_at Q e o s m x → AbcAtMost Q e o s (fun a b j => AbcSmoothEntry Q e o s k l a b j ∧ "
                      "∃ v, rpow_at Q e o j d v ∧ Within Q e o v x)", law)
        proof = self.reached("abc_smooth_border")
        self.assertIn("abc_smooth_budget", proof)
        self.assertFalse({"AbcSmoothLinear", "AbcSmoothTarget", "AbcEstimate", "AbcUniform"} & proof)

    def test_assumed_linear_bound_is_rejected(self):
        self.data[audit.NS + "abc_smooth_backward"][3].append(audit.NS + "assumed_linear_bound")
        self.rejected("Missing dependency")

    def test_two_prime_classification_and_witness(self):
        proof = self.reached("abc_smooth_few_iff")
        self.assertTrue({"abc_smooth_exception", "abc_smooth_few", "abc_smooth_split",
                         "abc_smooth_neighbor_bound", "abc_smooth_prime_power", "abc_smooth_nine",
                         "abc_smooth_odd_step", "abc_smooth_square", "abc_smooth_twice"} <= proof)
        self.assertFalse({"AbcUniform", "AbcTail", "AbcSmoothTarget"} & proof)
        self.assertTrue({"abc_smooth_strict", "abc_smooth_exception"} <= self.reached("abc_smooth_last"))
        self.assertTrue({"abc_smooth_last", "abc_smooth_uniform", "abc_smooth_few_iff",
                         "abc_smooth_count", "abc_smooth_iff", "abc_smooth_laws"} <= self.reached("abc_model"))
        src = " ".join((audit.HERE / "AbcSmoothLaws.lean").read_text().split())
        self.assertIn("AbcPoint Q e o e E N n R ∧ CountLength Q e o R d ∧ Smaller Q e o R N", src)
        self.assertIn("AbcSmoothFewBound Q e o d k h ↔ AbcEstimate Q e o N R k h", src)
        self.assertIn("∀ k, rc_count Q e o k → ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧ "
                      "rpow_at Q e o d k h ∧ AbcSmoothFewBound Q e o d k h", src)

    def test_missing_support_price_is_rejected(self):
        self.data[audit.NS + "abc_smooth_width"][3].append(audit.NS + "assumed_support_price")
        self.rejected("Missing dependency")

    def test_missing_prime_neighbor_bound_is_rejected(self):
        self.data[audit.NS + "abc_smooth_exception"][3].append(audit.NS + "assumed_prime_neighbor")
        self.rejected("Missing dependency")

    def test_native_support_digits_are_rejected(self):
        self.data[audit.NS + "abc_smooth_digits"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_occurrences_are_observed_before_radical_comparison(self):
        src = (audit.HERE / "AbcOccurrenceMotion.lean").read_text()
        step = " ".join(src[src.index("def AbcOccurrenceStep"):].split("\n\n")[0].split())
        self.assertEqual(step, "def AbcOccurrenceStep (Q : X → X → Prop) (e o n d : X) : Prop := "
                         "∃ p j x, CountPrime Q e o p ∧ CountMultiplicity Q e o p n j ∧ "
                         "rc_count Q e o x ∧ am_mul Q e o p x n ∧ am_mul Q e o j x d")
        self.assertTrue({"AbcOccurrenceStep", "CountMultiplicity", "IntrinsicSum", "am_mul"} <=
                        self.reached("AbcOccurrenceMotion"))
        for name in ("AbcOccurrenceMotion", "abc_occurrence_principal", "AbcOccurrenceBound"):
            self.assertFalse({"AbcRadical", "AbcIndicator", "AbcGapProbe", "AbcUniform",
                              "AbcOccurrenceFactor", "AbcCap"} & self.reached(name))
        self.assertTrue({"count_bezout", "count_gcd", "count_prime_induction", "tally_exists",
                         "abc_occurrence_gcd"} <= self.reached("abc_occurrence_principal"))

    def test_occurrence_generator_and_every_multiplicity_cover(self):
        self.assertTrue({"abc_occurrence_factor", "abc_occurrence_forced", "abc_occurrence_principal",
                         "abc_occurrence_realize", "abc_occurrence_collect", "abc_occurrence_join",
                         "abc_occurrence_bezout", "abc_radical_single"} <= self.reached("abc_occurrence_data"))
        self.assertTrue({"abc_gap_iff", "abc_dvd_cancel", "abc_dvd_product"} <= self.reached("abc_occurrence_gap"))
        self.assertTrue({"abc_occurrence_data", "abc_occurrence_unique", "abc_occurrence_factor_unique",
                         "abc_occurrence_gap", "abc_occurrence_exact", "abc_occurrence_coprime",
                         "abc_occurrence_valuation", "abc_occurrence_power"} <= self.reached("abc_occurrence_laws"))

    def test_occurrence_exception_has_both_prime_cases(self):
        proof = self.reached("abc_occurrence_exact")
        self.assertTrue({"abc_occurrence_prime", "abc_occurrence_power", "abc_extract",
                         "count_prime_factor", "cd_decide"} <= proof)
        laws = (audit.HERE / "AbcOccurrenceLaws.lean").read_text()
        self.assertIn("SameRow Q g u ↔ ∀ p, CountPrime Q e o p", laws)
        self.assertIn("CountMultiplicity Q e o p n j → ¬ CountDvd Q e o p j", laws)
        self.assertIn("(¬ CountDvd Q e o p n) → ¬ ∃ x, rc_count Q e o x ∧ rpow_at Q e o x p n", laws)
        self.assertIn("CountDvd Q e o z h ↔ CountDvd Q e o z j ∧", laws)
        self.assertTrue({"abc_occurrence_power", "abc_dvd_cancel"} <= self.reached("abc_occurrence_valuation"))

    def test_occurrence_cost_uses_only_the_repeated_part(self):
        src = (audit.HERE / "AbcOccurrenceCover.lean").read_text()
        cover = " ".join(src[src.index("def AbcOccurrenceCover"):].split("\n\n")[0].split())
        self.assertEqual(cover, "def AbcOccurrenceCover (Q : X → X → Prop) (e o n t : X) : Prop := "
                         "∀ p j, CountPrime Q e o p → CountDvd Q e o p n → "
                         "CountMultiplicity Q e o p n j → CountDvd Q e o j t")
        src = (audit.HERE / "AbcOccurrenceSharp.lean").read_text()
        law = " ".join(src[src.index("theorem abc_occurrence_sharp"):].split(":= by")[0].split())
        self.assertIn("∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧ ∀ n r u, rc_count Q e o n → "
                      "(¬ SameRow Q n o) → AbcRadical Q e o n r → rc_count Q e o u → "
                      "(¬ SameRow Q u o) → am_mul Q e o r u n → ∃ t x y,", law)
        self.assertIn("AbcOccurrenceCover Q e o n t ∧ rpow_at Q e o t k x ∧ "
                      "am_mul Q e o H u y ∧ Within Q e o x y", law)
        self.assertIn("CountDvd Q e o h t ∧ ∀ z, rpow_at Q e o h k z → Within Q e o z y", law)
        proof = self.reached("abc_occurrence_sharp")
        self.assertTrue({"abc_occurrence_cost", "residue_exists", "abc_occurrence_strip",
                         "abc_occurrence_block", "abc_occurrence_cover", "abc_occurrence_reduce",
                         "abc_occurrence_uniform", "abc_distinct_bound", "abc_occurrence_fourth"} <= proof)
        self.assertFalse({"AbcUniform", "AbcOccurrenceBound", "AbcTail", "AbcEstimate"} & proof)

    def test_occurrence_height_coefficient_is_chosen_before_every_sum(self):
        src = (audit.HERE / "AbcOccurrenceBound.lean").read_text()
        law = " ".join(src[src.index("def AbcOccurrenceBound"):].split("\n\n")[0].split())
        self.assertEqual(law, "def AbcOccurrenceBound (Q : X → X → Prop) (e o : X) : Prop := "
                         "∀ k, rc_count Q e o k → (¬ SameRow Q k o) → ∃ H, rc_count Q e o H ∧ "
                         "(¬ SameRow Q H o) ∧ ∀ a b c t n, rc_count Q e o a → rc_count Q e o b → "
                         "(¬ SameRow Q a o) → (¬ SameRow Q b o) → CountCoprime Q e o a b → "
                         "IntrinsicSum Q a b c → am_mul Q e o a b t → am_mul Q e o t c n → "
                         "∃ g x y z v, AbcOccurrenceMotion Q e o n g ∧ (¬ SameRow Q g o) ∧ "
                         "rpow_at Q e o g k x ∧ rpow_at Q e o t k y ∧ am_mul Q e o c y z ∧ "
                         "am_mul Q e o H z v ∧ Within Q e o x v")
        self.assertTrue({"abc_occurrence_loss", "abc_occurrence_lift", "abc_occurrence_growth_gap",
                         "abc_occurrence_combine", "abc_occurrence_fourth", "abc_occurrence_data"} <=
                        self.reached("abc_occurrence_forward"))
        back = self.reached("abc_occurrence_backward")
        self.assertTrue({"abc_occurrence_forced", "abc_occurrence_lift", "abc_repeat"} <= back)
        self.assertFalse({"abc_occurrence_forward", "abc_occurrence_loss"} & back)
        self.assertIn("AbcOccurrenceLaws", self.reached("AbcResult"))
        self.assertTrue({"abc_occurrence_laws", "abc_occurrence_sharp", "abc_occurrence_forward",
                         "abc_occurrence_backward"} <= self.reached("abc_return"))

    def test_occurrence_least_multiple_is_selected(self):
        src = (audit.HERE / "AbcOccurrenceMinimum.lean").read_text()
        sel = " ".join(src[src.index("def AbcOccurrenceMinimum"):].split("\n\n")[0].split())
        self.assertEqual(sel, "def AbcOccurrenceMinimum (Q : X → X → Prop) (e o n t : X) : Prop := "
                         "rc_count Q e o t ∧ (¬ SameRow Q t o) ∧ AbcOccurrenceCover Q e o n t ∧ "
                         "∀ s, rc_count Q e o s → AbcOccurrenceCover Q e o n s → CountDvd Q e o t s")
        self.assertTrue({"abc_residual", "count_prime_induction", "tally_exists"} <=
                        self.reached("abc_occurrence_minimum"))
        self.assertTrue({"abc_occurrence_minimum", "abc_occurrence_single", "abc_occurrence_weight",
                         "abc_occurrence_height"} <= self.reached("abc_occurrence_range"))
        self.assertIn("AbcOccurrenceRange", self.reached("AbcResult"))

    def test_occurrence_weight_and_height_keep_the_restriction(self):
        proof = self.reached("abc_occurrence_weight")
        self.assertTrue({"abc_occurrence_sharp", "abc_distinct_bound", "abc_swap_indices",
                         "abc_repeat", "aq_quad"} <= proof)
        self.assertFalse({"AbcUniform", "AbcTail", "AbcOccurrenceBound", "AbcEstimate"} & proof)
        src = (audit.HERE / "AbcOccurrenceRange.lean").read_text()
        law = " ".join(src[src.index("def AbcOccurrenceHeight"):].split("\n\n")[0].split())
        self.assertIn("AbcPoint Q e o a b c n r → CountLength Q e o r j → "
                      "AbcOccurrenceMinimum Q e o n t → rpow_at Q e o d j v → am_mul Q e o v t z → "
                      "rpow_at Q e o z q s → am_mul Q e o s r y → Within Q e o c y → "
                      "AbcEstimate Q e o c r k h", law)
        self.assertIn("∀ d q k, rc_count Q e o d → (¬ SameRow Q d o) → rc_count Q e o q → "
                      "(¬ SameRow Q q o) → rc_count Q e o k → ∃ H, rc_count Q e o H ∧ "
                      "(¬ SameRow Q H o) ∧ AbcOccurrenceHeight Q e o d q k H", " ".join(src.split()))
        proof = self.reached("abc_occurrence_height")
        self.assertTrue({"abc_occurrence_weight", "abc_occurrence_transfer",
                         "abc_occurrence_growth_gap", "abc_occurrence_fourth", "abc_dilate"} <= proof)
        self.assertFalse({"AbcUniform", "AbcOccurrenceBound", "AbcTail"} & proof)

    def test_assumed_occurrence_minimum_is_rejected(self):
        self.data[audit.NS + "abc_occurrence_minimum"][3].append(audit.NS + "assumed_lcm")
        self.rejected("Missing dependency")

    def test_assumed_occurrence_cover_is_rejected(self):
        self.data[audit.NS + "abc_occurrence_block"][3].append(audit.NS + "assumed_multiplicity_bound")
        self.rejected("Missing dependency")

    def test_native_occurrence_arithmetic_is_rejected(self):
        self.data[audit.NS + "abc_occurrence_cost"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_assumed_spacing_scale_is_rejected(self):
        self.data[audit.NS + "abc_span_source"][3].append(audit.NS + "assumed_scale")
        self.rejected("Missing dependency")

    def test_native_power_spacing_is_rejected(self):
        self.data[audit.NS + "abc_span_gap"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_assumed_slice_allowance_is_rejected(self):
        self.data[audit.NS + "abc_slice_reserve"][3].append(audit.NS + "assumed_spare_power")
        self.rejected("Missing dependency")

    def test_assumed_slice_minimum_is_rejected(self):
        self.data[audit.NS + "abc_slice_select"][3].append(audit.NS + "assumed_minimum")
        self.rejected("Missing dependency")

    def test_native_tag_arithmetic_is_rejected(self):
        self.data[audit.NS + "abc_slice_tag"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_missing_turn_witness_is_rejected(self):
        self.data[audit.NS + "abc_turn_square"][3].append(audit.NS + "assumed_turn_square")
        self.rejected("Missing dependency")

    def test_native_square_descent_is_rejected(self):
        self.data[audit.NS + "abc_square_descent"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_group_question_only_uses_products_and_the_sum(self):
        question = self.reached("AbcGroupBound")
        self.assertTrue({"AbcFactorTriple", "AbcGroups", "CountCoprime", "IntrinsicSum",
                         "am_mul", "rpow_at", "Smaller", "Within"} <= question)
        self.assertFalse({"AbcRadical", "AbcCap", "AbcBase", "AbcPoint", "AbcCost",
                          "CountPrime", "AbcUniform", "CountMultiplicity"} & question)
        self.assertFalse({"AbcRadical", "AbcGroups", "AbcCost"} & self.reached("AbcBase"))

    def test_group_height_is_chosen_before_all_factors(self):
        src = (audit.HERE / "AbcGroupBound.lean").read_text()
        stmt = src[src.index("def AbcGroupBound"):].split("\n\n")[0]
        expected = """def AbcGroupBound (Q : X → X → Prop) (e o : X) : Prop :=
            ∀ m, rc_count Q e o m → (¬ SameRow Q m o) →
              ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
                ∀ a b c l s x y, rc_count Q e o a → rc_count Q e o b → (¬ SameRow Q a o) →
                  (¬ SameRow Q b o) → CountCoprime Q e o a b → IntrinsicSum Q a b c →
                  IntrinsicSum Q m e l → AbcFactorTriple Q e o l a b c s →
                  rpow_at Q e o c m x → rpow_at Q e o s l y → Smaller Q e o y x → Within Q e o c h"""
        self.assertEqual(" ".join(expected.split()), " ".join(stmt.split()))

    def test_minimal_grouped_base_is_constructed(self):
        proof = self.reached("abc_group_cost")
        self.assertTrue({"abc_pack", "abc_groups", "abc_extract", "abc_pack_base",
                         "abc_block_order", "abc_prime_of_power", "abc_dvd_cancel",
                         "abc_groups_cap_test"} <= proof)
        self.assertTrue({"abc_base_unique", "abc_group_cost", "abc_triple_cost",
                         "abc_groups_iff"} <= self.reached("abc_grouping_laws"))
        self.assertIn(audit.NS + "AbcGroupingLaws", self.data[audit.NS + "AbcResult"][3])
        self.assertIn("abc_grouping_laws", self.reached("abc_return"))

    def test_both_directions_of_group_reduction(self):
        self.assertTrue({"abc_tail_groups", "abc_groups_tail", "abc_group_index",
                         "abc_triple_cost", "abc_split_radical", "abc_group_strict",
                         "abc_fourth", "abc_groups_hits", "abc_power_strict",
                         "abc_group_radical", "abc_power_iterate", "abc_dilate"} <= self.reached("abc_groups_iff"))
        self.assertTrue({"AbcGroupBound", "AbcUniform", "Iff"} <=
                        {n.split(".")[-1] for n in self.data[audit.NS + "abc_groups_iff"][4]})

    def test_new_dependency_in_group_estimate(self):
        self.data[audit.NS + "abc_group_strict"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_every_grouping_satisfies_the_square_bound(self):
        proof = self.reached("abc_group_square")
        self.assertTrue({"abc_groups_power", "abc_ab_next", "abc_mix_mono",
                         "abc_predecessor_product", "abc_power_mono", "abc_dilate",
                         "rpow_product", "abc_dvd_product", "divisor_within"} <= proof)
        self.assertFalse({"AbcRadical", "AbcBase", "AbcCost", "AbcUniform", "CountCoprime",
                          "AbcGroupBound", "AbcPoint", "CountPrime"} & proof)
        self.assertTrue({"abc_group_square", "rpow_add_iff", "read_no_back"} <=
                        self.reached("abc_group_estimates"))
        self.assertIn(audit.NS + "AbcGroupEstimates", self.data[audit.NS + "AbcResult"][3])
        self.assertIn("abc_group_estimates", self.reached("abc_return"))

    def test_missing_group_witness(self):
        self.data[audit.NS + "abc_groups_power"][3].append(audit.NS + "missing_group_witness")
        self.rejected("Missing dependency")

    def test_digit_definitions_are_independent(self):
        digits = self.reached("AbcDigits")
        self.assertIn("CountDivision", digits)
        self.assertFalse({"rpow_at", "AbcRadix", "AbcScale", "AbcLayout", "AbcDigitBound"} & digits)
        for statement in ("AbcDigitBound", "AbcPatternBound"):
            deps = self.reached(statement)
            self.assertTrue({"AbcScale", "AbcDigits", "CountDivision", "CountCoprime",
                             "IntrinsicSum", "am_mul", "rpow_at", "Smaller"} <= deps)
            self.assertFalse({"AbcRadical", "AbcCap", "AbcUniform", "AbcTail", "AbcPoint",
                              "CountPrime", "CountMultiplicity", "AbcGroupBound", "AbcBase",
                              "AbcCost", "AbcFactorTriple"} & deps)
        self.assertFalse({"AbcEncoded", "AbcPatternBound"} & self.reached("AbcDigitBound"))
        self.assertFalse({"AbcDigitBound", "AbcShort", "AbcLayout"} & self.reached("AbcPatternBound"))

    def test_radix_and_positions_are_constructed(self):
        self.assertTrue({"abc_radix_exists", "abc_radix_bound", "abc_radix_previous",
                         "abc_radix_iff", "rpow_product", "row_count_descent"} <= self.reached("abc_scale"))
        self.assertTrue({"abc_digits_exists", "residue_exists", "abc_digits_move",
                         "abc_digits_range", "abc_digits_order", "abc_index_strict"} <=
                        self.reached("abc_digits_iff"))
        self.assertTrue({"abc_radix_unique", "abc_digits_unique", "abc_digits_iff",
                         "abc_layout_bounds", "abc_scale"} <= self.reached("abc_digit_laws"))

    def test_compression_uses_the_same_three_products(self):
        proof = self.reached("abc_compress")
        self.assertTrue({"abc_budget", "abc_digit_gap", "abc_columns_exists", "abc_columns_bounds",
                         "abc_layout_exists", "abc_layout_bounds", "abc_power_iterate",
                         "abc_digit_product_mul", "abc_scale", "abc_index_order"} <= proof)
        self.assertFalse({"AbcUniform", "AbcGroupBound", "AbcDigitBound", "AbcRadical",
                          "CountCoprime", "CountPrime", "AbcPoint"} & proof)
        self.assertTrue({"abc_group_radical", "abc_columns_bounds", "abc_power_iterate",
                         "abc_power_strict", "abc_index_strict"} <= self.reached("abc_short_exception"))

    def test_fixed_pattern_bounds_assemble_by_count_induction(self):
        self.assertTrue({"abc_finite_four", "abc_finite_bound", "rc_induct", "abc_short_pattern",
                         "abc_encode_bound", "abc_encode", "abc_append", "abc_slots"} <=
                        self.reached("abc_patterns_digits"))
        self.assertTrue({"abc_decode", "residue_unique", "abc_positions_cases"} <=
                        self.reached("abc_positions_unique"))
        pattern_proof = self.reached("abc_pattern_iff")
        self.assertTrue({"abc_digits_patterns", "abc_patterns_digits", "abc_pattern_short",
                         "abc_digits_groups", "abc_tail_digits", "abc_groups_iff",
                         "abc_compress", "abc_short_exception"} <= pattern_proof)
        self.assertTrue({"AbcDigitLaws", "AbcPatternLaws"} <=
                        {n.split(".")[-1] for n in self.data[audit.NS + "AbcResult"][3]})
        self.assertTrue({"abc_digit_laws", "abc_pattern_laws"} <= self.reached("abc_return"))

    def test_pattern_bound_is_uniform_in_scale_and_digits(self):
        src = (audit.HERE / "AbcPatternBound.lean").read_text()
        stmt = src[src.index("def AbcPatternBound"):].split("\n\n")[0]
        expected = """def AbcPatternBound (Q : X → X → Prop) (e o : X) : Prop :=
            ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
              ∀ l A C E, rc_count Q e o l → rc_count Q e o A → rc_count Q e o C → rc_count Q e o E →
                ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
                  ∀ i x y z c, SameRow Q i l → SameRow Q x A → SameRow Q y C → SameRow Q z E →
                    AbcPatternHeight Q e o k i x y z c → Within Q e o c h"""
        self.assertEqual(" ".join(expected.split()), " ".join(stmt.split()))

    def test_no_arithmetic_oracle_in_expansion(self):
        self.data[audit.NS + "abc_digits_exists"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_missing_uniformity_supplier(self):
        self.data[audit.NS + "abc_finite_four"][3].append(audit.NS + "assumed_bound")
        self.rejected("Missing dependency")

    def test_pattern_screen_uses_only_positions(self):
        test = self.reached("AbcWide")
        self.assertTrue({"AbcPositions", "AbcTriangle", "CountDivision", "Smaller",
                         "Within", "am_mul", "IntrinsicSum"} <= test)
        self.assertFalse({"AbcPattern", "AbcShort", "AbcLayout", "AbcDigits", "AbcScale",
                          "AbcUniform", "AbcPatternBound", "rpow_at", "AbcPoint"} & test)
        screen = self.reached("abc_pattern_wide")
        self.assertTrue({"abc_layout_top", "abc_scale_sum", "abc_triangle_unique",
                         "abc_top_strict", "abc_index_strict", "abc_power_strict"} <= screen)
        self.assertFalse({"AbcPatternBound", "AbcDigitBound", "AbcUniform"} & screen)
        self.assertIn("abc_pattern_wide", self.reached("abc_return"))

    def test_no_host_rule_in_pattern_screen(self):
        self.data[audit.NS + "abc_scale_sum"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_prior_model_excluded(self):
        self.assertFalse({audit.counts.MODEL, audit.FIELD, audit.MODEL} &
                         audit.lock.closure(self.data, audit.ENTRY))
        self.assertTrue({audit.ENTRY, audit.FIELD, audit.NS + "polar_recover"} <=
                        audit.lock.closure(self.data, audit.MODEL))
        self.assertEqual(self.summary["general_declarations"], self.summary["entry_declarations"])

    def test_changed_return_equation(self):
        row = self.data[audit.ENTRY]
        self.assertIn("Q k t ↔", row[2])
        row[2] = row[2].replace("Q k t ↔", "Q t k ↔", 1)
        self.rejected("Changed input")

    def test_extra_premise(self):
        self.args[audit.ENTRY].append(["extra", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_changed_support(self):
        self.data[audit.NS + "SameViews"][3].append("And")
        self.rejected("Changed selection dependency")

    def test_model_is_closed(self):
        self.args[audit.MODEL].append(["given", True, "Exists", ["Exists"]])
        self.rejected("Model must be closed")

    def test_missing_theorem(self):
        self.records.pop()
        self.rejected("Duplicate or missing entry")

    def test_new_type_dependency(self):
        self.data[audit.ENTRY][4].append("NewHost.hidden")
        self.rejected("Untraced dependency")

    def test_new_dependency_in_helper(self):
        self.data[audit.NS + "abc_radical_exists"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_recursors_are_counted(self):
        self.groups[0][3] += 1
        self.rejected("Wrong recursor count")

    def test_missing_prime_supplier(self):
        self.data[audit.NS + "abc_exception"][3].append(audit.NS + "absent_proof")
        self.rejected("Missing dependency")


if __name__ == "__main__":
    unittest.main()
