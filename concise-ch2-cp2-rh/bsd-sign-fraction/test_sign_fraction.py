"""Check the two cancellation bounds and the inherited BSD question."""
import gzip
import json
import re
import unittest
from runpy import run_path

import check_sign_fraction as audit
from check_sign_fraction import BRANCH, NS, points


class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((audit.SAVED / "kernel.json.gz").read_bytes())
        cls.summary = json.loads((audit.SAVED / "summary.json").read_text())
        cls.paths = points.files(pkg=BRANCH)
        cls.kinds = points.declarations(cls.paths, BRANCH)

    def setUp(self):
        self.kernel = json.loads(self.raw)
        self.data = {row[0]: row for row in self.kernel[0]}
        self.args = {row[0]: row[1] for row in self.kernel[1]}

    def rejected(self, error):
        with self.assertRaisesRegex(ValueError, error):
            points.inspect_kernel(self.kernel, self.kinds, BRANCH)

    def test_evidence(self):
        # Full recursive inventory runs in replay_checked.py and --inventory.
        self.assertEqual(audit.sha(self.raw), self.summary["kernel_sha256"])
        self.assertEqual(points.fingerprints(self.paths), self.summary["sources"])
        self.assertEqual(self.summary[audit.LEDGER_KEY], audit.BSD_LEDGER)
        self.assertEqual({p for p in self.paths if p.parent == audit.HERE},
                         set(audit.HERE.glob("*.lean")))
        self.assertEqual({name: digest for name, digest in self.summary["sources"].items()
                          if not name.startswith("bsd-sign-fraction/")}, audit.summary()["sources"])
        self.assertEqual({NS+info[0] for info in self.kernel[2]}, self.kinds.keys())
        scopes = {key: points.lock.closure(self.data, key) for key in self.kinds}
        points.check_routes(self.data, scopes, BRANCH)
        points.lock.validate(self.data, self.args, [audit.ENTRY])
        self.assertEqual(self.kinds.keys() - scopes[audit.ENTRY], {audit.MODEL})
        self.assertEqual(len(self.args), self.summary["recorded_theorems"])
        self.assertEqual(len(scopes[audit.ENTRY] & self.args.keys()), self.summary["general_theorems"])
        self.assertEqual(self.args[audit.ENTRY], self.args[points.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])

    def test_extra_premise(self):
        self.args[audit.ENTRY].append(["premise", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_measurements_do_not_use_the_conclusion(self):
        scopes = {key: points.lock.closure(self.data, key) for key in self.kinds}
        for name, forbidden in audit.INDEPENDENT.items():
            for bad in forbidden:
                with self.subTest(name=name, bad=bad):
                    key = NS + name
                    dep = bad if "." in bad else NS + bad
                    self.assertNotIn(dep, scopes[key])
                    scopes[key].add(dep)
                    try:
                        with self.assertRaisesRegex(ValueError, "Dependent measurements in " + name):
                            points.check_routes(self.data, scopes, BRANCH)
                    finally:
                        scopes[key].remove(dep)

    def test_missing_statement_components(self):
        scopes = {key: points.lock.closure(self.data, key) for key in self.kinds}
        for name, parts in audit.STATEMENTS.items():
            row = self.data[NS + name]
            deps = row[3 if row[1] == "definition" else 4]
            for part in parts:
                with self.subTest(name=name, part=part):
                    idx = deps.index(part if "." in part else NS + part)
                    removed = deps.pop(idx)
                    try:
                        with self.assertRaisesRegex(ValueError, "Missing statement component in " + name):
                            points.check_routes(self.data, scopes, BRANCH)
                    finally:
                        deps.insert(idx, removed)

    def test_direct_use(self):
        records = {row[0]: row for row in self.kernel[1]}
        for name, dependencies in audit.DIRECT.items():
            deps = self.data[NS + name][3]
            for dependency in dependencies:
                with self.subTest(name=name, dependency=dependency):
                    idx = deps.index(NS + dependency)
                    removed = deps.pop(idx)
                    try:
                        with self.assertRaisesRegex(ValueError, "Missing supplier for " + name):
                            audit.check_predecessors(self.data, records)
                    finally:
                        deps.insert(idx, removed)

    def test_preceding_result_removed(self):
        self.data[NS+"bfr_result"][3].remove(NS+"bpf_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bpf_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bpf_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_joint_review_coverage(self):
        from review_sign_fraction import measurements, meetings
        scopes = {n[len(NS):]: measurements(self.data, n) for n in self.data if n.startswith(NS)}
        expected = set.union(*(front for _, front in meetings(scopes)))
        report = (audit.ROOT / "bsd-prefix-descent/CONJUNCTIONS.md").read_text().split("## The restriction")[0]
        rows = re.findall(r"\[(\w+)\]\(\.\./([^#)]+)#L(\d+)\)", report)
        self.assertEqual({n for n, _, _ in rows} | {"bzk_rank", "bhw_peaks", "bhw_high", "bpf_independent"}, expected)
        for name, file, line in rows:
            self.assertRegex((audit.ROOT / file).read_text().splitlines()[int(line) - 1],
                             r"^(def|theorem) " + name + r"\b")

    def test_no_extra_input_in_local_claims(self):
        from review_sign_fraction import measurements
        for name in ("bfr_loss", "bfr_fraction", "bfr_earlier", "bfr_grid"):
            scope = measurements(self.data, NS+name)
            self.assertFalse(scope.intersection((*audit.NO_RANK, "BOThin")))
            self.assertTrue({"BORepeat", "BUCoeff", "BClOften", "BClLoss"} <= scope)
        for name in ("bfr_fraction", "bfr_earlier"):
            self.assertNotIn("BFrControl", measurements(self.data, NS+name))

    def test_one_endpoint_and_both_bounds(self):
        from review_sign_fraction import bodies
        terms = bodies({"BFrResult", "BClOften", "BClLoss"})
        often = " ".join(terms["BClOften"].split())
        self.assertIn("∀ b, rc_count Q e o b → ∃ m a x c r u v", often)
        self.assertIn("BClLoss Q e o F m a x c ∧ am_mul Q e o m m r", often)
        self.assertIn("am_mul Q e o K' c u ∧ am_mul Q e o L' c v", often)
        self.assertIn("Within Q e o r u ∧ Within Q e o a v", often)
        self.assertIn("IntrinsicSum Q x c a", terms["BClLoss"])
        claim = " ".join(terms["BFrResult"].split())
        self.assertEqual(claim.count("BClOften Q e o"), 3)
        self.assertEqual(claim.count("BORepeat Q e o (BUCoeff Q e o A B h)"), 3)
        self.assertIn("Smaller Q e o x o) ↔ ∃ u v", claim)
        self.assertIn("BClLoss Q e o H q a x c → ¬ SameRow Q c o", claim)
        self.assertIn("BClLoss Q e o H m a x c → ¬ SameRow Q c o", claim)

    def test_two_marks_record_opposite_freedom(self):
        from review_sign_fraction import bodies
        pair = bodies({"BClPair"})["BClPair"]
        self.assertIn("∧ BUFree Q e o o B (fun _ => False) x", pair)
        self.assertIn("∧ ¬ BUFree Q e o o B (fun _ => False) a", pair)
        self.assertIn("BClCheck Q e o o B h G x y p ∧ BClCheck Q e o o B h G a o p", pair)
        self.assertIn("SameRow Q b c ∧ ¬ SameRow Q u v", pair)
        sample = bodies({"BCnSample"})["BCnSample"]
        self.assertIn("BOFades Q e o F i ↔ BGrMesh", sample)

    def test_no_new_joint_tests(self):
        from review_sign_fraction import frontier, measurements
        scopes = {n[len(NS):]: measurements(self.data, n) for n in self.data if n.startswith(NS)}
        for term in ("BOFades", "BOThin", "BUIndependent", "BUChain", "BPySteps"):
            first = frontier(scopes, "BClOften", term)
            self.assertFalse(any(n.startswith(("BFr", "bfr_")) for n in first))

    def test_result_conjunctions(self):
        from review_sign_fraction import bodies
        names = {n[len(NS):] for n, row in self.data.items() if n.startswith(NS)
                 and row[1] == "definition" and NS + "BUBSD" in row[3]}
        self.assertEqual(len(names), 13)
        for name, statement in bodies(names).items():
            with self.subTest(declaration=name):
                self.assertEqual(len(re.findall(r"\bBUBSD\b", statement)), 1)
                self.assertIn("BUBSD Q e o ↔ ∀ A B", statement)

    def test_unmodified_question(self):
        targets = [r for r in self.data.values() if r[1] == "theorem" and NS + "BUBSD" in r[4]]
        self.assertEqual(len(targets), 10)
        for row in targets:
            self.assertIn("(BUBSD Q e o ↔ ∀", " ".join(row[2].replace(NS, "").split()))


class FiniteReadings(unittest.TestCase):
    def test_bounds(self):
        module = run_path(str(audit.HERE / "readings.py"))
        self.assertEqual(module["check"](), (35035, 195, 5317, 2))

    def test_position_sum(self):
        module = run_path(str(audit.HERE / "readings.py"))
        self.assertEqual(list(module["marks"]()), [
            (4, 4, 60, 1, -4, 348),
            (8, 4, 56, 1, -4, 348),
            (23, 4, 41, 1, -4, 348),
        ])

    def test_grid(self):
        module = run_path(str(audit.HERE / "readings.py"))
        self.assertEqual(list(module["example"]()), [
            (0, 0, -11, 7476, -238, 7238),
            (1, 1, -10, 17581, 6517, 11064),
            (2, 2, -8, 39201, 30085, 9116),
        ])


if __name__ == "__main__":
    unittest.main()
