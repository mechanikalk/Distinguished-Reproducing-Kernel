"""Negative controls for the observability package. No Lean process is launched."""
import gzip
import json
import unittest

import check_sight as audit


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
        approved = {"SightCollision", "RHSixList"}
        audit.lock.local_header("import RHSixList" + tail, approved)
        for header in ("import Init", "import Mathlib", "import Std", "public import Lean",
                       "import Lean.Meta", "import Unknown", "import RHSixList\nimport Init"):
            with self.subTest(header=header), self.assertRaises(ValueError):
                audit.lock.local_header(header + tail, approved)


class SightInventory(unittest.TestCase):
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

    def test_same_datum_for_each_public_theorem(self):
        for name in audit.PUBLIC:
            self.assertEqual(self.args[name], self.args[audit.lock.ANCHOR])

    def test_two_distinct_measurements(self):
        # Neither definition may assume that its labels recover the pairing.
        for name in ("SingleFact", "DoubleFact", "SameCell", "PredictsCell"):
            deps = self.reached(name)
            self.assertFalse({"CellLoss", "ScalarFact", "SightLaws", "sight_return",
                              "sight_collision", "hs_match_twice"} & deps)
        self.assertIn("DoubleProbe", self.reached("DoubleFact"))
        self.assertNotIn("DoubleProbe", self.reached("SingleFact"))
        self.assertNotIn("ap_value", self.reached("PredictsCell"))

    def test_measurement_and_recovery_are_separate(self):
        self.assertFalse({"sight_loss", "SingleFact", "DoubleFact"} & self.reached("sight_readback"))
        self.assertFalse({"FullReadback", "sight_views", "sight_collision"} & self.reached("sight_scale"))
        self.assertFalse({"SingleFact", "DoubleFact", "SightLaws"} & self.reached("sight_collision"))
        self.assertTrue({"CellLoss", "ViewLaws", "FullReadback", "ScalarFact", "PredictsCell"}
                        <= self.reached("SightLaws"))
        self.assertTrue({"sight_two", "sight_scale", "sight_exchange", "sight_single_fact",
                         "sight_double_fact", "sight_center", "sight_views", "sight_no_rule",
                         "sight_readback", "sight_collision"} <= self.reached("sight_return"))

    def test_same_cubic_on_all_cells_and_the_exception(self):
        self.assertIn("sight_cubic", self.reached("sight_return"))
        self.assertTrue({"sight_balance", "sight_equal_cubes"} <= self.reached("sight_loss"))
        self.assertIn("SightBalance", self.reached("CellLoss"))
        self.assertTrue({"sight_square", "hs_cube_product", "ri_half_unique"}
                        <= self.reached("sight_cubic"))
        self.assertFalse({"SingleFact", "DoubleFact", "sight_collision", "sight_loss"}
                         & self.reached("sight_cubic"))

    def test_public_conclusion(self):
        self.data[audit.ENTRY][4].remove(audit.NS + "SightLaws")
        self.rejected("Missing public conclusion")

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
        self.data[audit.NS + "sight_exchange"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_recursors_are_counted(self):
        self.groups[0][3] += 1
        self.rejected("Wrong recursor count")

    def test_missing_collision_supplier(self):
        self.data[audit.NS + "sight_collision"][3].append(audit.NS + "absent_proof")
        self.rejected("Missing dependency")


if __name__ == "__main__":
    unittest.main()
