"""Offline controls on the fibre proof. Only in-memory copies are changed."""
import gzip
import json
import unittest

import check_fibres as audit


class Sources(unittest.TestCase):
    def test_predecessor(self):
        self.assertEqual(audit.fingerprints(audit.sight.files()), audit.predecessor()["sources"])

    def test_import_boundary(self):
        body = "\n\nset_option autoImplicit false\n"
        allowed = {"SightCubic", "RHPolarSelection"}
        audit.lock.local_header("import SightCubic" + body, allowed)
        for header in ("import Init", "import Std", "import Mathlib", "import Lean",
                       "import SightCubic\nimport Unverified", "public import SightCubic"):
            with self.subTest(header=header), self.assertRaises(ValueError):
                audit.lock.local_header(header + body, allowed)

    def test_group_coverage(self):
        sources = audit.files()
        self.assertEqual({s for s in sources if s.parent == audit.HERE}, set(audit.HERE.glob("*.lean")))
        self.assertEqual(len(sources), len(set(p.stem for p in sources)))
        self.assertEqual(audit.files("FibreReturn")[-1].stem, "FibreReturn")
        self.assertNotIn("FibreModel", {p.stem for p in audit.files("FibreReturn")})
        with self.assertRaisesRegex(ValueError, "Unknown fibre module"):
            audit.files("Missing")


class FibreInventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((audit.SAVED / "kernel.json.gz").read_bytes())
        cls.summary = audit.inventory(cls.raw)

    def setUp(self):
        self.kernel = json.loads(self.raw)
        rows, self.records, self.groups, _, _ = self.kernel
        self.data = {r[0]: r for r in rows}
        self.args = {r[0]: r[1] for r in self.records}

    def rejected(self, message):
        with self.assertRaisesRegex(ValueError, message):
            audit.inventory(json.dumps(self.kernel).encode())

    def test_sources_and_boundary(self):
        self.assertEqual(self.summary, json.loads((audit.SAVED / "summary.json").read_text()))
        self.assertEqual(self.args[audit.ENTRY], self.args[audit.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])
        self.assertGreater(self.summary["model_nat_declarations"], 0)
        self.assertIn(audit.ENTRY, audit.lock.closure(self.data, audit.MODEL))
        self.assertNotIn(audit.FIELD, audit.lock.closure(self.data, audit.ENTRY))
        self.assertIn(audit.NS + "SightBalance", audit.lock.closure(self.data, audit.ENTRY))

    def test_extra_premise(self):
        self.args[audit.ENTRY].append(["extra", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_changed_return_equation(self):
        row = self.data[audit.ENTRY]
        self.assertIn("Q k t ↔", row[2])
        row[2] = row[2].replace("Q k t ↔", "Q t k ↔", 1)
        self.rejected("Changed input")

    def test_model_assumption(self):
        self.args[audit.MODEL].append(["given", True, "Exists", ["Exists"]])
        self.rejected("Model must be closed")

    def test_lost_conclusion(self):
        self.data[audit.ENTRY][4].remove(audit.LAWS)
        self.rejected("Missing public conclusion")

    def test_missing_dependency(self):
        self.data[audit.LAWS][3].append(audit.NS + "absent")
        self.rejected("Missing dependency")

    def test_host_dependency(self):
        self.data[audit.LAWS][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_changed_measurement(self):
        self.data[audit.NS + "SightBalance"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_doubling_changes_a_measured_cell(self):
        change = audit.NS + "fibre_change"
        route = audit.lock.closure(self.data, change)
        self.assertTrue({audit.NS + name for name in ("sight_balance", "sight_two")} <= route)
        self.assertTrue({audit.NS + name for name in ("SameCell", "SightBalance")}
                        <= set(self.data[change][4]))
        self.assertNotIn(audit.LAWS, route)
        self.assertIn(audit.NS + "sight_collision", audit.lock.closure(self.data, audit.ENTRY))

    def test_measurement_cannot_inherit_the_answer(self):
        claims = audit.declarations(audit.files())
        route = audit.lock.closure(self.data, audit.NS + "SightBalance")
        self.assertFalse(route.intersection(claims))

    def test_coordinates_do_not_include_criticality(self):
        for label in ("FibreCoordinates", "JointCoordinates"):
            route = audit.lock.closure(self.data, audit.NS + label)
            self.assertFalse({audit.NS + name for name in
                              ("FibrePoint", "FibreCritical", "FibreSingular",
                               "JointCritical", "JointTest", "JointResult")} & route)

    def test_both_tests_are_part_of_the_conclusion(self):
        laws = set(self.data[audit.LAWS][3])
        self.assertTrue({audit.NS + name for name in
                         ("FibrePoint", "FibreCritical", "FibreSingular", "JointResult",
                          "FibreExample")} <= laws)
        types = set(self.data[audit.NS + "FibreExample"][3])
        self.assertTrue({audit.NS + name for name in
                         ("FibrePoint", "FibreCritical", "FibreSingular",
                          "JointCoordinates", "JointCritical", "SameCell")} <= types)

    def test_joint_identity_is_derived_before_the_singularity_test(self):
        construction = audit.lock.closure(self.data, audit.NS + "fibre_joint")
        self.assertIn(audit.NS + "fibre_expand", construction)
        self.assertNotIn(audit.NS + "JointCritical", construction)
        self.assertNotIn(audit.NS + "FibreSingular", construction)
        witness = audit.lock.closure(self.data, audit.NS + "fibre_example")
        for label in ("fibre_joint_test", "fibre_joint", "fibre_change", "fibre_unique"):
            self.assertIn(audit.NS + label, witness)

    def test_unrecorded_type_dependency(self):
        self.data[audit.ENTRY][4].append("ExternalRule")
        self.rejected("Untraced dependency")

    def test_hidden_project_primitive(self):
        name = audit.NS + "UnexpectedConstructor"
        self.kernel[0].append([name, "constructor", "", [], []])
        self.data[audit.LAWS][3].append(name)
        self.rejected("Additional project primitives")

    def test_missing_recording(self):
        self.records.pop()
        self.rejected("Duplicate or missing entry")

    def test_recursors(self):
        self.groups[0][3] += 1
        self.rejected("Wrong recursor count")


if __name__ == "__main__":
    unittest.main()
