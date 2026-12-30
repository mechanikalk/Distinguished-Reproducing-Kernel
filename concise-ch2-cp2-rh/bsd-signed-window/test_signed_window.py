"""Test the locked input, proof routes, sign witnesses and order of quantifiers."""
import gzip
import json
import unittest

from test_window_examples import Windows

import check_signed_window as audit
from check_signed_window import BRANCH, NS, points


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
                          if not name.startswith("bsd-signed-window/")}, audit.summary()["sources"])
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
        for n in audit.ROUTES["byu_direct"]:
            self.assertIn(audit.qualified(n), deps)
        for n in ("byp_rank", "BYpSpan", "BYpQuiet", "byq_joint", "BOThin",
                  "BUIndependent", "BUBSD", "BOFades", "BYsCut", "BYtTogether", "BYtSmall"):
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
        self.data[audit.ENTRY][3].remove(NS+"byt_core")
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

    def test_conjunctions(self):
        from review_signed_window import same_row_mentions, target_references, REDUCTIONS, reduction_context
        groups = list(same_row_mentions().values())
        self.assertIn("BUStep", groups[0] & groups[4])
        self.assertIn("BUClaim", groups[-1])
        self.assertIn("BYpEmpty", groups[-2] - groups[-1])
        self.assertIn("bmv_meet", groups[-2] - groups[-1])
        refs = dict(target_references(self.data))
        self.assertTrue(refs["BUBSD"])
        for _, name, _, text in refs["BUBSD"]:
            with self.subTest(name=name):
                self.assertEqual(text.count("BUBSD"), text.count("BUBSD Q e o ↔"))
        for target in REDUCTIONS:
            seen = {reduction_context(target, text) for _, _, _, text in refs[target]}
            self.assertEqual(seen, {"BUBSD", "BUClaim"}, target)
            self.assertEqual(reduction_context(target, "∀ A B h, " + target + " Q e o A B h"), "inspect")
        self.assertIn("BYuMeet", {entry[1] for entry in refs["BQtFace"]})
        self.assertIn("BYuRank", {entry[1] for entry in refs["BXqSupply"]})
        self.assertIn("byu_meet", {entry[1] for entry in refs["BYuMeet"]})

    def test_same_prime_and_order(self):
        from review_signed_window import bodies, check_order, restrictions
        clauses = restrictions()
        terms = bodies(set(clauses))
        for name, required in clauses.items():
            check_order(name, terms[name], required)
        for name, original, changed in (
                ("BYuHit", "BXqFirst Q e o H p c", "BXqFirst Q e o H t c"),
                ("BYuHit", "BYuOften Q e o H", "BYuOften Q e o G"),
                ("BYuMeet", "C F G R S p", "C F G R S r"),
                ("BYuMeet", "∀ E t,", "∃ E t,"),
                ("BYuRank", "BEAfter Q e o G e k →", "BEAfter Q e o G e k ∧"),
                ("BYuRank", "BUIndependent Q e o A B j ∧", "BUIndependent Q e o A B i ∧"),
                ("BYuChoice", "BOTotal Q e o G n z", "BOTotal Q e o H n z"),
                ("BYuOften", "∀ m a x c,", "∃ m a x c,")):
            with self.subTest(name=name, changed=changed):
                with self.assertRaisesRegex(ValueError, "Recheck binding"):
                    check_order(name, terms[name].replace(original, changed), clauses[name])

    def test_statement_scope(self):
        from review_signed_window import measurements
        direct = measurements(self.data, audit.CORE_ENTRY)
        self.assertTrue({"BYuCore", "BYuPower", "BYuChoice", "BUMask", "BUCoeff", "BORepeat", "BOTotal"} <= direct)
        self.assertFalse({"BOThin", "BOFades", "BUIndependent", "BUFree", "BUBSD", "BYuMeet"} & direct)
        self.assertIn("BYuRank", measurements(self.data, audit.ENTRY))
        hit = measurements(self.data, NS+"BYuHit")
        self.assertTrue({"BXqGrid", "BLjPair", "BXqFirst", "BClLoss", "BYuOften"} <= hit)
        self.assertFalse({"BUFree", "BOFades", "BOThin", "BUIndependent"} & hit)
        # Every occupied new cell carries a genuine pick. It is a restriction
        # in the statement, even though its top-level syntax only mentions faces.
        meet = measurements(self.data, NS+"BYuMeet")
        self.assertTrue({"BQtFace", "BUFree", "BVPick", "BYuHit", "BOTotal", "BUCoeff"} <= meet)
        self.assertFalse({"BOFades", "BOThin", "BUIndependent", "BXqSupply"} & meet)
        rank = measurements(self.data, NS+"BYuRank")
        self.assertTrue({"BXqSupply", "BUIndependent", "BYuMeet", "BEAfter"} <= rank)
        self.assertFalse({"BOThin", "BOFades", "BUClaim", "BUBSD"} & rank)

    def test_no_fade_premise(self):
        for name in self.kinds:
            if self.kinds[name] != "theorem" or name in {audit.ENTRY, audit.MODEL}:
                continue
            for arg, _, _, terms in self.args[name]:
                with self.subTest(name=name, arg=arg):
                    self.assertFalse({NS+n for n in ("BOThin", "BOFades", "BUBSD", "BUClaim")} & set(terms))


if __name__ == "__main__":
    unittest.main()
