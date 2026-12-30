"""Offline regression controls. No Lean process or ledger writes."""
import gzip
import json
import unittest
from unittest.mock import patch

import check_points as audit


class Sources(unittest.TestCase):
    def test_pinned_suppliers(self):
        parents = audit.predecessors()
        self.assertEqual(len(parents), len({p.stem for p in parents}))
        seen = set(audit.counts.external(parents))
        for p in parents:
            self.assertTrue(set(audit.imports(p)) <= seen, p.name)
            seen.add(p.stem)
        self.assertTrue({"FibreReturn", "HVReturn", "CountPrimes", "RHPolarSelection", "BSDReturn"} <= seen)
        with patch.object(audit, "BSD_LEDGER", "changed"):
            with self.assertRaisesRegex(ValueError, "Changed BSD reference"):
                audit.summary()

    def test_saved_bsd_kernel(self):
        raw = gzip.decompress((audit.bsd.SAVED / "kernel.json.gz").read_bytes())
        self.assertEqual(audit.sha(raw), audit.summary()["kernel_sha256"])
        rows, records, *_ = json.loads(raw)
        # Exercise overlap with all ancestor inventories without a new build.
        audit.check_predecessors({r[0]: r for r in rows}, {r[0]: r for r in records})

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
            direct = audit.files("BPReturn.lean")
            self.assertEqual(direct[-1].stem, "BPReturn")
            self.assertNotIn("BPModel", {p.stem for p in direct})
            self.assertEqual(audit.files(["BPReturn", "BPModel"])[-1].stem, "BPModel")
            with self.assertRaisesRegex(ValueError, "Unknown BP module"):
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
        with patch.dict(audit.ROUTES, {"bp_return": ("bp_model",)}):
            self.rejected("Missing supplier")

    def test_inherited_claim(self):
        # The public proof uses bsd_result directly or through bsd_return.
        name = audit.NS + "bsd_result"
        self.assertIn(name, audit.lock.closure(self.data, audit.ENTRY))
        self.data[name][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_measurement_separation(self):
        with patch.dict(audit.INDEPENDENT, {"bp_return": ("polar_select",)}):
            self.rejected("Dependent measurements")

    def test_observable_conditions(self):
        # Check every declared separation independently of the group size tests.
        scopes = {name: audit.lock.closure(self.data, name) for name in self.kinds}
        for short, excluded in audit.INDEPENDENT.items():
            for candidate in excluded:
                with self.subTest(short=short, candidate=candidate):
                    n = candidate if "." in candidate else audit.NS + candidate
                    scope = scopes[audit.NS + short]
                    self.assertNotIn(n, scope)
                    scope.add(n)
                    with self.assertRaisesRegex(ValueError, "Dependent measurements"):
                        audit.check_routes(self.data, scopes)
                    scope.remove(n)

    def test_statement_components(self):
        scopes = {name: audit.lock.closure(self.data, name) for name in self.kinds}
        for short, components in audit.STATEMENTS.items():
            for component in components:
                with self.subTest(short=short, component=component):
                    name = component if "." in component else audit.NS + component
                    row = self.data[audit.NS + short]
                    deps = row[3 if row[1] == "definition" else 4]
                    self.assertIn(name, deps)
                    before = deps.copy()
                    deps.remove(name)
                    with self.assertRaisesRegex(ValueError, "Missing statement component"):
                        audit.check_routes(self.data, scopes)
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
