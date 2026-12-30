"""Negative controls for the quaternion package. No Lean process is launched."""
import gzip
import json
import unittest

import check_quat as audit


def read_kernel(folder, filename="kernel.json.gz"):
    return gzip.decompress((folder / filename).read_bytes())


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
        approved = {"QuatTurn", "RHNorm"}
        audit.lock.local_header("import RHNorm" + tail, approved)
        for header in ("import Init", "import Mathlib", "import Std", "public import Lean",
                       "import Lean.Meta", "import Unknown", "import RHNorm\nimport Init"):
            with self.subTest(header=header), self.assertRaises(ValueError):
                audit.lock.local_header(header + tail, approved)


class QuatInventory(unittest.TestCase):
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

    def test_intrinsic_question_is_independent(self):
        self.assertTrue({"Aligned", "ap_value", "am_mul", "IntrinsicSum"} <=
                        self.reached("QuatDiagonal"))
        self.assertFalse({"QuatAct", "QuatJ", "wa", "QuatMul", "QuatNorm", "Turn", "QuatPair"} &
                         self.reached("QuatDiagonal"))
        self.assertTrue({"quat_same_diag", "quat_cross", "quat_compare", "quat_realize",
                         "quat_diagonal"} <= self.reached("quat_diagonal_iff"))

    def test_product_is_forced_by_action(self):
        self.assertFalse({"QuatMul", "QuatNorm", "QuatPair", "QuatDiagonal"} &
                         self.reached("QuatAct"))
        self.assertTrue({"quat_j_add", "quat_j_twice", "quat_j_scale",
                         "hs_section_twice", "raq_medial"} <= self.reached("quat_compose"))
        self.assertTrue({"quat_compose", "quat_faithful", "quat_mul_total"} <=
                        self.reached("quat_product_forced"))
        self.assertTrue({"quat_mul_assoc", "quat_left_distrib", "quat_right_distrib",
                         "quat_mul_unit", "quat_ring_rows"} <= self.reached("quat_ring_laws"))

    def test_all_witnesses_are_supplied(self):
        self.assertTrue({"quat_four_laws", "quat_diagonal_iff", "quat_operations",
                         "quat_ring_laws", "quat_inverse_unique", "quat_inverse", "quat_units",
                         "quat_norm_product", "quat_star_product", "quat_center", "quat_sphere_iff",
                         "polar_select", "turn_exists", "hs_section_direction"} <=
                        self.reached("quat_return"))
        self.assertTrue({"quat_conjugate", "quat_norm_zero", "quat_scale_right",
                         "quat_scale_left", "am_inverse"} <= self.reached("quat_inverse"))
        self.assertTrue({"quat_act_norm", "quat_compose"} <= self.reached("quat_norm_product"))

    def test_roots_and_dimension(self):
        self.assertTrue({"quat_square_minus_one", "quat_sphere", "quat_pair_total",
                         "quat_pair_norm"} <= self.reached("quat_sphere_iff"))
        self.assertTrue({"quat_pair_unique", "quat_realize", "quat_pair_make",
                         "quat_pair_congr", "quat_faithful"} <= self.reached("quat_four_laws"))
        for root in (audit.ENTRY, audit.MODEL):
            self.assertIn(audit.NS + "QuatResult", self.data[root][4])
        result = self.data[audit.NS + "QuatResult"]
        self.assertTrue({"QuatOperatorLaws", "QuatOperations", "QuatDivision", "QuatRingLaws",
                         "Turn", "QuatCoordinates", "QuatFourLaws"} <=
                        {n.split(".")[-1] for n in result[3]})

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
        self.data[audit.NS + "quat_realize"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_recursors_are_counted(self):
        self.groups[0][3] += 1
        self.rejected("Wrong recursor count")

    def test_missing_area_supplier(self):
        self.data[audit.NS + "quat_j_total"][3].append(audit.NS + "absent_proof")
        self.rejected("Missing dependency")


if __name__ == "__main__":
    unittest.main()
