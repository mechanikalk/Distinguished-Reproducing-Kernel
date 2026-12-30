"""Check the joint growth results on the original rows."""
import gzip
import json
import unittest
from runpy import run_path

import check_doubling_tail as audit
from check_doubling_tail import BRANCH, NS, points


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
                          if not name.startswith("bsd-doubling-tail/")}, audit.summary()["sources"])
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
        for n in ("byf_later", "byf_cost", "byf_cover", "byf_push", "byf_head", "byf_scan",
                  "byf_pair", "byf_sample", "byf_all", "BYfSide", "BYfRun", "BYfRise", "BYfFar",
                  "byc_alternative", "byb_sign", "bk_transfer", "BOFades", "BUCoeff", "BOTotal"):
            self.assertIn(NS+n, deps)
        for n in ("bye_joint", "bye_core", "bye_rank", "byd_joint", "byd_core", "BUBSD"):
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
        self.data[audit.ENTRY][3].remove(NS+"bkr_result")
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

    def test_joint_review_coverage(self):
        from review_doubling_tail import index, measurements, meetings

        def compare(data):
            scopes = {n[len(NS):]: measurements(data, n) for n in data if n.startswith(NS)}
            return dict(meetings(scopes))

        previous = compare(index(audit.supplier.SAVED))
        now = compare(self.data)
        self.assertEqual(now.keys(), previous.keys())
        for pair, prior in previous.items():
            self.assertEqual({n for n in now[pair] if not n.startswith(("BYf", "byf_"))},
                             prior - {"bye_direct", "bye_return", "bye_model"})
        self.assertIn("bzk_rank", now[("BUIndependent", "BOFades")])
        for right in ("BOFades", "BOThin"):
            additions = {n for n in now[("BUIndependent", right)] if n.startswith(("BYf", "byf_"))}
            self.assertIn("BClPair", now[("BUIndependent", right)])
            self.assertEqual(additions, set())

    def test_all_new_declarations_in_review(self):
        report = (audit.SAVED / "review.txt").read_text()
        for key in self.kinds:
            self.assertIn("\n " + key[len(NS):] + " bsd-doubling-tail/", report)

    def test_common_definitions(self):
        from review_doubling_tail import common
        left, right, _ = common(self.data)
        self.assertEqual({n for n in left & right if n.startswith(NS + "BU")}, {NS + "BUError"})
        self.assertIn(NS + "BUFree", left - right)
        self.assertIn(NS + "BUCount", right - left)
        # A spurious reference from the count into the chain changes the overlap.
        self.data[NS+"BUCount"][3].append(NS+"BUChain")
        with self.assertRaisesRegex(ValueError, "Changed common definitions"):
            common(self.data)

    def test_single_orientation(self):
        from review_doubling_tail import bodies, check_propagation
        text = bodies({"byf_all"}, True)["byf_all"]
        check_propagation(text)
        for old, new in (("Smaller", "Within"), ("G m b", "H m b"),
                         ("A B h) j H", "A B g) j H"), ("∃ z", "∀ z"),
                         ("(hm :", "(given : BOThin Q e o G) (hm :")):
            self.assertIn(old, text)
            with self.assertRaisesRegex(ValueError, "Changed sign"):
                check_propagation(text.replace(old, new))

    def test_quantifier_order(self):
        from review_doubling_tail import bodies
        names = {"BYfCore", "BYfRun", "BYfRise", "BYfPair", "BYfFar", "BYfWeight", "BYfSide"}
        definitions = bodies(names)

        def ordered(name, *pieces):
            tail = " ".join(definitions[name].split())
            for piece in pieces:
                self.assertIn(piece, tail)
                tail = tail.split(piece, 1)[1]

        ordered("BYfCore", "∀ A B h", "∀ i G", "BORepeat Q e o (BUCoeff Q e o A B h) i G",
                "∀ m b", "∃ z", "∀ j H", "Smaller Q e o i j", "BYfRise Q e o H z (BYbSmall Q e o G m b)",
                "∀ j H", "Within Q e o i j", "BOFades Q e o (BUCoeff Q e o A B h) j → BYfPair Q e o G H",
                "∀ j", "IntrinsicSum Q i e j", "BOFades Q e o (BUCoeff Q e o A B h) j",
                "BYfFar Q e o G", "BYfSide Q e o G → BOFades Q e o (BUCoeff Q e o A B h) i")
        ordered("BYfRun", "∀ k", "E₀ ∨ ∃ a b h", "am_mul Q e o a a b",
                "am_mul Q e o k b h", "∀ i", "Within Q e o a i", "E₀ ∨ Within Q e o h y")
        ordered("BYfRise", "∀ k", "E₀ ∨ ∃ d", "∀ n u y s t", "Within Q e o d n",
                "BOTotal Q e o F n u", "am_mul Q e o z u y", "am_mul Q e o n n s",
                "am_mul Q e o k s t", "E₀ ∨ Within Q e o t y")
        ordered("BYfPair", "∀ m b", "∃ n u v a s x y", "Within Q e o b n",
                "BOTotal Q e o G n u", "BOTotal Q e o H n v", "BOTotal Q e o (BSmSize Q e o G) n a",
                "am_mul Q e o n n s", "am_mul Q e o m u x", "am_mul Q e o m v y",
                "Box Q e o x a ∧ Box Q e o y s")
        ordered("BYfFar", "∀ m c r d", "∃ b", "∀ n u s k j x", "BOTotal Q e o F n u",
                "IntrinsicSum Q k j o", "Smaller Q e o s x", "∃ i", "Smaller Q e o d i",
                "am_mul Q e o r i a", "Within Q e o a n", "BOTotal Q e o F i v",
                "am_mul Q e o j v y", "BYfWeight Q e o i w'", "am_mul Q e o w' y z",
                "am_mul Q e o i i t", "am_mul Q e o c t g", "Smaller Q e o g z")
        ordered("BYfWeight", "IntrinsicSum Q e e d", "rpow_at Q e o d j p",
                "IntrinsicSum Q j d l", "IntrinsicSum Q l e u", "am_mul Q e o u l y",
                "IntrinsicSum Q p p b", "Within Q e o i b", "IntrinsicSum Q i e q", "Within Q e o p q")
        ordered("BYfSide", "∃ a c b", "∀ i u x l y t z", "BYfWeight Q e o i l",
                "am_mul Q e o l x y", "am_mul Q e o i i t", "am_mul Q e o c t z", "Within Q e o y z")

    def test_fixed_row_and_scope(self):
        from review_doubling_tail import bodies, dependency_path
        sigs = bodies({"byf_sample", "byf_small", "byf_all", "byf_push"}, True)
        for name in ("byf_sample", "byf_all", "byf_push"):
            for target in ("BOThin", "BOFades", "BYfSide", "BUIndependent", "BUClaim", "BUBSD"):
                self.assertNotIn(target, sigs[name])
        self.assertIn("∀ z", sigs["byf_sample"])
        self.assertIn("∃ j H k", sigs["byf_sample"])
        self.assertIn("Within Q e o i j", sigs["byf_small"])
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) j", sigs["byf_small"])
        self.assertIn("BYbSmall Q e o G m b", sigs["byf_small"])
        self.assertFalse(dependency_path(self.data, "byf_small", "BYfSide"))
        self.assertTrue(dependency_path(self.data, "byf_pair", "byf_push"))
        self.assertTrue(dependency_path(self.data, "byf_push", "bk_transfer"))
        self.assertFalse(dependency_path(self.data, "byf_all", "byf_down"))

    def test_no_assumed_selection_or_fading(self):
        independent = points.lock.closure(self.data, NS + "byf_all")
        direct = points.lock.closure(self.data, audit.CORE_ENTRY)
        for name in ("BOThin", "BOFades", "BYfSide", "BYfWeight", "BYfFar"):
            self.assertNotIn(NS + name, independent)
        for name in (*audit.NO_RANK, "BVInsert", "BVPick", "BMvRead"):
            self.assertNotIn(NS + name, direct)
        self.assertIn(NS + "BUCoeff", independent)
        self.assertIn(NS + "CountRead", independent)
        self.assertIn(NS + "bv_first", direct)

    def test_literal_review(self):
        from review_doubling_tail import same_row_mentions
        groups = same_row_mentions()
        self.assertIn("BUStep", groups["Depth zero on the original coefficient"])
        self.assertIn("BUClaim", groups["Direct equivalence of independence and fading on that coefficient"])
        self.assertFalse(any(n.startswith(("BYf", "byf_")) for group in groups.values() for n in group))


class Readings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.readings = run_path(str(audit.HERE / "readings.py"))

    def test_different_comparisons(self):
        self.assertEqual(self.readings["pair"](), (6656, -1607, 2254112, 1996800, 482100, 1000000))

    def test_all_spacing_terms(self):
        scans, heads, bands = self.readings["check"]()
        self.assertEqual((scans, heads), (43344, 244))
        self.assertEqual(bands, {"forced": 281, "also high": 253, "bounded": 362})


if __name__ == "__main__":
    unittest.main()
