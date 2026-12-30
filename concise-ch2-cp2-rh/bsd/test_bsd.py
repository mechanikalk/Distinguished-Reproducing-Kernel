"""Offline regression controls. No Lean process or ledger writes."""
import gzip
import json
import unittest
from unittest.mock import patch

import check_bsd as audit


class Sources(unittest.TestCase):
    def test_pinned_suppliers(self):
        parents = audit.predecessors()
        self.assertEqual(len(parents), len({p.stem for p in parents}))
        seen = set(audit.counts.external(parents))
        for p in parents:
            self.assertTrue(set(audit.imports(p)) <= seen, p.name)
            seen.add(p.stem)
        self.assertTrue({"FibreReturn", "HVReturn", "CountPrimes", "RHPolarSelection"} <= seen)
        with patch.dict(audit.SUPPLIERS, {audit.fibres: "changed"}):
            with self.assertRaisesRegex(ValueError, "Changed reference"):
                audit.summary(audit.fibres)

    def test_import_boundary(self):
        body = "\n\nset_option autoImplicit false\n"
        allowed = {"HVReturn", "FibreReturn", "CountPrimes"}
        audit.lock.local_header("import HVReturn" + body, allowed)
        for header in ("import Init", "import Std", "import Mathlib", "import Lean",
                       "import HVReturn\nimport Unverified", "public import HVReturn"):
            with self.subTest(header=header), self.assertRaises(ValueError):
                audit.lock.local_header(header + body, allowed)

    def test_source_coverage(self):
        sources = audit.files()
        self.assertEqual({s for s in sources if s.parent == audit.HERE}, set(audit.HERE.glob("*.lean")))
        self.assertEqual(len(sources), len(set(p.stem for p in sources)))
        parents = [p for p in sources if p.parent != audit.HERE]
        with patch.object(audit, "predecessors", side_effect=parents.copy):
            direct = audit.files("BSDReturn.lean")
            self.assertEqual(direct[-1].stem, "BSDReturn")
            self.assertNotIn("BSDModel", {p.stem for p in direct})
            self.assertEqual(audit.files(["BSDReturn", "BSDModel"])[-1].stem, "BSDModel")
            with self.assertRaisesRegex(ValueError, "Unknown BSD module"):
                audit.files("Missing")


class Kernel(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((audit.SAVED / "kernel.json.gz").read_bytes())
        cls.summary = audit.inventory(cls.raw)
        cls.kinds = audit.declarations(audit.files())

    def setUp(self):
        self.kernel = json.loads(self.raw)
        rows, self.records, self.groups, _, _ = self.kernel
        self.data = {r[0]: r for r in rows}
        self.args = {r[0]: r[1] for r in self.records}

    def rejected(self, message):
        with self.assertRaisesRegex(ValueError, message):
            audit.inspect_kernel(self.kernel, self.kinds)

    def test_public_and_closed_proofs(self):
        self.assertEqual(self.summary, json.loads((audit.SAVED / "summary.json").read_text()))
        self.assertEqual(self.args[audit.ENTRY], self.args[audit.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])
        self.assertGreater(self.summary["model_nat_declarations"], 0)
        self.assertIn(audit.ENTRY, audit.lock.closure(self.data, audit.MODEL))
        self.assertNotIn(audit.FIELD, audit.lock.closure(self.data, audit.ENTRY))
        for name in (audit.ENTRY, audit.MODEL):
            self.assertIn(audit.RESULT, self.data[name][4])

    def test_extra_premise(self):
        self.args[audit.ENTRY].append(["extra", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_changed_return(self):
        row = self.data[audit.ENTRY]
        self.assertIn("Q k t ↔", row[2])
        row[2] = row[2].replace("Q k t ↔", "Q t k ↔", 1)
        self.rejected("Changed input")

    def test_unclosed_model(self):
        self.args[audit.MODEL].append(["given", True, "Exists", ["Exists"]])
        self.rejected("Model must be closed")

    def test_missing_result(self):
        self.data[audit.ENTRY][4].remove(audit.RESULT)
        self.rejected("Missing statement component")

    def test_missing_dependency(self):
        self.data[audit.RESULT][3].append(audit.NS + "absent")
        self.rejected("Missing dependency")

    def test_foreign_foundation(self):
        self.data[audit.RESULT][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_hidden_primitive(self):
        name = audit.NS + "UnexpectedConstructor"
        self.kernel[0].append([name, "constructor", "", [], []])
        self.data[audit.RESULT][3].append(name)
        self.rejected("Additional project primitives")

    def test_route_check(self):
        with patch.dict(audit.ROUTES, {"bsd_return": ("bsd_model",)}):
            self.rejected("Missing supplier")

    def test_circular_comparison(self):
        for name, imported in (("bsd_descent", "BSDRankOne"), ("BSDHidden", "ProbeTrace"), ("BSDOrderOne", "BSDRankOne"),
                               ("bsd_minor", "HVAt"), ("bsd_coefficient", "HMEigen")):
            with self.subTest(name=name):
                deps = self.data[audit.NS + name][3]
                deps.append(audit.NS + imported)
                self.rejected("Dependent measurements")
                deps.pop()

    def test_arithmetic_statement(self):
        for short, component in (("BSDGraph", "UnitField"), ("BSDDetection", "BSDOrderOne"),
                                 ("BSDResult", "BSDDetection")):
            with self.subTest(short=short):
                deps = self.data[audit.NS + short][3]
                before = deps.copy()
                deps.remove(audit.NS + component)
                with self.assertRaisesRegex(ValueError, "Missing statement component"):
                    audit.check_routes(self.data, {n: audit.lock.closure(self.data, n)
                                                  for n in self.kinds})
                deps[:] = before

    def test_untraced_type(self):
        self.data[audit.ENTRY][4].append("ExternalRule")
        self.rejected("Untraced dependency")

    def test_missing_recording(self):
        self.records.pop()
        self.rejected("Duplicate or missing entry")

    def test_recursors(self):
        self.groups[0][3] += 1
        self.rejected("Wrong recursor count")


if __name__ == "__main__":
    unittest.main()
