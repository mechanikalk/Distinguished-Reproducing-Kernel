"""Check fixed cutoffs, signs, shared witnesses and proof dependencies."""
import gzip
import json
import unittest
from runpy import run_path

import check_common_sign as audit
from check_common_sign import BRANCH, NS, points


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
                          if not name.startswith("bsd-common-sign/")}, audit.summary()["sources"])
        self.assertEqual({NS+info[0] for info in self.kernel[2]}, self.kinds.keys())
        scopes = {key: points.lock.closure(self.data, key) for key in self.kinds}
        points.check_routes(self.data, scopes, BRANCH)
        points.lock.validate(self.data, self.args, [audit.ENTRY])
        self.assertEqual(self.kinds.keys() - scopes[audit.ENTRY], {audit.MODEL})
        self.assertEqual(len(self.args), self.summary["recorded_theorems"])
        self.assertEqual(len(scopes[audit.ENTRY] & self.args.keys()), self.summary["general_theorems"])
        self.assertEqual(self.args[audit.ENTRY], self.args[points.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])

    def test_direct_input_and_dependencies(self):
        points.lock.validate(self.data, self.args, [audit.CORE_ENTRY])
        deps = points.lock.closure(self.data, audit.CORE_ENTRY)
        aggregate = points.lock.closure(self.data, audit.ENTRY)
        self.assertLess(deps, aggregate)
        self.assertIn(points.lock.ANCHOR, deps)
        anchor = points.lock.closure(self.data, points.lock.ANCHOR)
        report = (audit.SAVED / "review.txt").read_text()
        added = report.split("including the direct theorem\n", 1)[1].splitlines()
        self.assertEqual(added, [self.data[n][1]+" "+n for n in sorted(deps-anchor)])
        for n in audit.ROUTES["byn_direct"]:
            self.assertIn(NS+n, deps)
        for n in ("byn_marked", "BYnMarked", "BYnJoint", "byn_joint",
                  "BUIndependent", "BUBSD", "BOFades", "BVPick"):
            self.assertIn(NS+n, aggregate)
            self.assertNotIn(NS+n, deps)
        self.args[audit.CORE_ENTRY].append(["premise", True, "Exists", ["Exists"]])
        with self.assertRaisesRegex(ValueError, "Changed input"):
            points.lock.validate(self.data, self.args, [audit.CORE_ENTRY])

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
                    idx = deps.index(audit.qualified(dependency))
                    removed = deps.pop(idx)
                    try:
                        with self.assertRaisesRegex(ValueError, "Missing supplier for " + name):
                            audit.check_predecessors(self.data, records)
                    finally:
                        deps.insert(idx, removed)

    def test_preceding_result_removed(self):
        self.data[audit.ENTRY][3].remove(NS+"bym_core")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bkr_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bkr_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_signed_statements(self):
        from review_common_sign import statements
        found = {name: " ".join(source.split()) for _, name, file, source in statements()
                 if file.startswith("bsd-common-sign/")}
        self.assertEqual({NS + name for name in found}, set(self.kinds))
        def ordered(name, *clauses):
            text = found[name]
            for clause in clauses:
                self.assertEqual(text.count(clause), 1, (name, clause))
                text = text.split(clause)[1]
        ordered("BYnKeep", "∀ y t u g", "BYmError Q e o G i n t", "IntrinsicSum Q y t x",
                "am_mul Q e o z y u", "am_mul Q e o n n g", "Smaller Q e o g u")
        ordered("BYnRange", "am_mul Q e o u u x", "am_mul Q e o x u y", "Within Q e o y n",
                "∨ Within Q e o a j")
        ordered("BYnPeak", "∃ p x", "SameRow Q p l ∨ IntrinsicSum Q p l o", "BOTotal Q e o G n x",
                "BYnKeep Q e o G i n p x", "∀ j u I y", "BRcProduct Q e o t j u", "¬ SameRow Q j o",
                "Within Q e o u n", "BYnRange Q e o a j u n",
                "BORepeat Q e o (BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) F) i I",
                "BOTotal Q e o I n y", "BYnKeep Q e o G i n p y")
        ordered("BYnForce", "∀ m k v l", "am_mul Q e o s m k", "am_mul Q e o s k v",
                "IntrinsicSum Q v v l", "∀ b", "∃ a c", "∀ n x", "Within Q e o c n",
                "BEBox Q e o m e n x ∨ BYnFound Q e o F G i t a l b n")
        ordered("BYnFound", "∃ n", "Within Q e o b n", "Within Q e o n m", "BYnPeak Q e o F G i t a l n")
        ordered("BYnCore", "∃ d s t", "BRcGap Q e o A B h d s t", "∀ r", "BRcGap Q e o A B h d s r",
                "∀ i G", "BORepeat Q e o (BUCoeff Q e o A B h) i G", "BYnForce Q e o (BUCoeff Q e o A B h) G i r s")
        ordered("BYnJoint", "BUChain Q e o A B i C ↔", "∃ r F R b l G", "BCuCorners Q e o A B i C F R",
                "BORepeat Q e o (BUCoeff Q e o A B h) i G", "∀ j u p", "BRcProduct Q e o r j u",
                "BPySteps Q e o A B h p i C F G", "BCuGrid Q e o A B h l R p",
                "BCuTrace Q e o A B l R p x ↔ BUCoeff Q e o A B h p x",
                "BYnForce Q e o (BUCoeff Q e o A B h) G i r s",
                "BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYnMarked Q e o A B h i r C F G")
        ordered("BYnMarked", "∀ l", "∃ b", "∀ n z", "SameRow Q z l ∨ IntrinsicSum Q z l o",
                "∃ p r u y v g", "am_mul Q e o p p r", "am_mul Q e o r p u", "Within Q e o u n",
                "BPySteps Q e o A B h p i C F G", "BMvRead Q e o A B p i F G n y",
                "am_mul Q e o z y v", "am_mul Q e o n n g", "Within Q e o v g")
        self.assertNotIn("BYmError", found["BYnMarked"])

    def test_same_row_clauses(self):
        from review_common_sign import same_row_mentions, target_references, measurements
        groups = list(same_row_mentions().values())
        self.assertIn("BUStep", groups[0] & groups[4])
        self.assertIn("BUClaim", groups[-1])
        self.assertIn("bmv_meet", groups[-2] - groups[-1])
        refs = dict(target_references(self.data))
        self.assertTrue(refs["BUBSD"])
        self.assertIn("BYnJoint", {r[1] for r in refs["BYnMarked"]})
        self.assertNotIn("BOFades", measurements(self.data, NS+"BYnMarked"))
        self.assertNotIn("BUIndependent", measurements(self.data, NS+"BYnJoint"))

    def test_individual_mark_is_not_identified(self):
        from review_common_sign import bodies
        pair = " ".join(bodies({"BMvPair"})["BMvPair"].split())
        for term in ("BUFree Q e o o B (fun _ => False) x", "¬ BUFree Q e o o B (fun _ => False) a",
                     "SameRow Q b c ∧ ¬ SameRow Q r v", "∀ n, rc_count Q e o n",
                     "∀ u, BMvRead Q e o o B p e (BVInsert Q (fun _ _ => False) x y) G n u ↔",
                     "BMvRead Q e o o B p e (BVInsert Q (fun _ _ => False) a o) G n u"):
            self.assertIn(term, pair)
        self.assertIn(NS+"bmv_pair_read", points.lock.closure(self.data, audit.ENTRY))
        self.assertIn(NS+"bmv_exchange", self.data[NS+"bmv_pair_read"][3])

    def test_finite_readings(self):
        samples = run_path(str(audit.HERE / "readings.py"))["inspect"]()
        self.assertEqual([samples[n][-1] for n in sorted(samples)], [1, 0, 0, -1])


if __name__ == "__main__":
    unittest.main()
