"""Negative controls for the datum boundary and the reduced proof."""
import gzip
import json
import re
import unittest

import check


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((check.LEDGER / "kernel.json.gz").read_bytes())
        rows, records, *_ = json.loads(cls.raw)
        cls.data = {r[0]: r for r in rows}
        cls.records = {r[0]: r for r in records}
        cls.suppliers = set((check.LEDGER / "support.txt").read_text().splitlines())
        cls.explicit = check.proof_sources()[1]

    def validate(self, *, data=None, records=None, suppliers=None, explicit=None):
        check.validate(data or self.data, records or self.records, suppliers or self.suppliers,
                       explicit or self.explicit)

    def test_all_entry_domains(self):
        for name in check.ENTRIES:
            with self.subTest(entry=name):
                rec = self.records[name].copy()
                rec[1] = rec[1] + [["extra", True, "outside", []]]
                with self.assertRaisesRegex(ValueError, "Changed input"):
                    self.validate(records={**self.records, name: rec})

    def test_new_axiom(self):
        with self.assertRaisesRegex(ValueError, "Axiom or unchecked"):
            self.validate(data={**self.data, "given": ["given", "axiom", "True", [], []]})

    def test_no_new_host_theorem(self):
        name = check.END
        row = self.data[name].copy()
        row[3] = row[3] + ["NewHost.answer"]
        data = {**self.data, name: row, "NewHost.answer": ["NewHost.answer", "theorem", "", [], []]}
        with self.assertRaisesRegex(ValueError, "Additional host"):
            check.no_new_foundation(data, [name])

    def test_library_imports(self):
        for name in ["Lean", "Init", "Std", "Mathlib", "Other"]:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Unapproved"):
                check.local_header("import " + name + "\nset_option autoImplicit false\n",
                                   {"InternalFoundation"})

    def test_verifier_imports(self):
        # Same compiler facilities as ProofLoader.lean and tools/Audit.lean
        # at 1380eccd9. They are excluded from the proof term closure.
        imports = {item for p in (check.ROOT / "tools").glob("*.lean.in")
                   for item in re.findall(r"(?m)^import (\S+)", p.read_text())}
        self.assertEqual(imports, {"Lean.Replay", "Lean.Elab.Command", "Lean.Namespace",
                                  "Lean.Util.FoldConsts", "Lean.PrettyPrinter", "InternalSimultaneous"})

    def test_no_model(self):
        for name in ["Nat", "Concise.FieldModel.any", "Classical.choice", "Quot.sound", "propext"]:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "External"):
                self.validate(data={**self.data, name: [name, "definition", "", [], []]})

    def test_missing_selection(self):
        data = dict(self.data)
        del data[check.ANCHOR]
        with self.assertRaisesRegex(ValueError, "Missing dependency"):
            check.closure(data, check.END)

    def test_no_unused_source(self):
        with self.assertRaisesRegex(ValueError, "Unused or missing"):
            self.validate(explicit=self.explicit | {"optional_external_formula"})

    def test_no_spare_proof_data(self):
        with self.assertRaisesRegex(ValueError, "Unclosed support"):
            self.validate(suppliers=self.suppliers | {"outside"})

    def test_changed_conclusion(self):
        row = self.data[check.END].copy()
        row[2] += " → True"
        with self.assertRaisesRegex(ValueError, "Changed public theorem"):
            self.validate(data={**self.data, check.END: row})

    def test_arithmetic_only_additions_absent(self):
        forbidden = {"ZLabel", "ZFlux", "FluxAction", "ExchangeAction", "ContractionLaw",
                     "Casimir", "TransferTest", "polar_closed", "particle_together_model"}
        self.assertFalse(forbidden & {n.rsplit(".", 1)[-1] for n in self.data})

    def test_common_comparisons(self):
        scope = {n.rsplit(".", 1)[-1] for n in check.closure(self.data, check.END)}
        self.assertTrue({"polar_select", "graph_line_witness", "thermal_reading",
                         "thermal_projection_count", "particle_factor_complete",
                         "particle_third_census", "particle_probe_frame", "particle_together_both",
                         "particle_together_free", "particle_together_independent"} <= scope)
        self.assertEqual(len(check.closure(self.data, check.END)), 4136)


if __name__ == "__main__":
    unittest.main()
