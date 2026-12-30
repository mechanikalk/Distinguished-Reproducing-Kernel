"""Check simultaneous readings, independence and square growth on the original row."""
import gzip
import json
import unittest
from runpy import run_path

import check_probe_return as audit
from check_probe_return import BRANCH, NS, points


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
                          if not name.startswith("bsd-probe-return/")}, audit.summary()["sources"])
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
        for n in ("byd_stride", "byd_take", "byd_skip", "byd_late", "byd_hit", "byd_change",
                  "byd_rank", "bzk_step", "byd_test", "byd_bound", "byd_fixed", "byd_uniform",
                  "byd_both", "BYdSpan", "BUCoeff", "BMvRead", "BKAt", "BOTotal", "BEAfter",
                  "BUIndependent", "BOFades", "BOThin"):
            self.assertIn(NS+n, deps)
        for n in ("byd_joint", "byd_count", "byd_seeds", "byc_core", "byc_joint", "byb_core", "BUBSD"):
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
                    idx = deps.index(NS + dependency)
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
        from review_probe_return import index, measurements, meetings

        def compare(data):
            scopes = {n[len(NS):]: measurements(data, n) for n in data if n.startswith(NS)}
            return dict(meetings(scopes))

        previous = compare(index(audit.supplier.SAVED))
        now = compare(self.data)
        self.assertEqual(now.keys(), previous.keys())
        for pair, prior in previous.items():
            self.assertEqual({n for n in now[pair] if not n.startswith(("BYd", "byd_"))},
                             prior - {"byc_direct", "byc_return", "byc_model"})
        self.assertIn("bzk_rank", now[("BUIndependent", "BOFades")])
        for right in ("BOFades", "BOThin"):
            additions = {n for n in now[("BUIndependent", right)] if n.startswith(("BYd", "byd_"))}
            # The example inherits an existing meeting at BClPair.
            self.assertIn("BClPair", now[("BUIndependent", right)])
            self.assertEqual(additions, {"BYdCore"})

    def test_all_new_declarations_in_review(self):
        report = (audit.SAVED / "review.txt").read_text()
        for key in self.kinds:
            self.assertIn("\n " + key[len(NS):] + " bsd-probe-return/", report)

    def test_common_definitions(self):
        from review_probe_return import common
        left, right, _ = common(self.data)
        self.assertEqual({n for n in left & right if n.startswith(NS + "BU")}, {NS + "BUError"})
        self.assertIn(NS + "BUFree", left - right)
        self.assertIn(NS + "BUCount", right - left)
        # A spurious reference from the count into the chain changes the overlap.
        self.data[NS+"BUCount"][3].append(NS+"BUChain")
        with self.assertRaisesRegex(ValueError, "Changed common definitions"):
            common(self.data)

    def test_quantifier_order(self):
        from review_probe_return import bodies
        defs = bodies({"BYdCore", "BYdJoint", "BYdAt", "BYdAll", "BYdSpan", "BYdChange", "BYdHit"})

        def ordered(name, *pieces):
            s = " ".join(defs[name].split())
            for part in pieces:
                self.assertIn(part, s)
                s = s.partition(part)[2]

        ordered("BYdCore", "∀ A B h", "∀ i G", "BORepeat Q e o (BUCoeff Q e o A B h) i G",
                "∀ t", "∃ s", "∀ j", "BYdSpan Q e o A B i G s", "BUIndependent Q e o A B j",
                "BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYdAll Q e o A B i G s",
                "∀ p", "BYdAt Q e o A B h i G p", "∀ F c r", "BARead Q e o A B p F c r",
                "BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYdSmall Q e o A B p i F G")
        ordered("BYdJoint", "∀ i C", "BUChain Q e o A B i C", "∃ F G, ∃ T : X → Prop",
                "BVPick Q e o A B i C F", "BORepeat Q e o (BUCoeff Q e o A B h) i G",
                "∀ x, T x ↔ ∃ y, F x y", "∀ j H s", "BYdSpan Q e o A B j H s) i T",
                "BYdSpan Q e o A B j H s T z ↔ C z", "BZkStep Q (BYdSpan Q e o A B j H s) T x",
                "BUFree Q e o A B C x", "∀ t", "∃ s", "BYdSpan Q e o A B i G s) i T",
                "∀ p", "BPySteps Q e o A B h p i C F G", "∀ n u y",
                "BKAt Q e o G n p y", "∀ v j z", "BMvRead Q e o A B p i F G n v",
                "am_mul Q e o j y z", "IntrinsicSum Q v z u ↔ SameRow Q j i")
        ordered("BYdAt", "∀ b k", "∃ n u z", "Within Q e o b n", "BMvRead", "BKAt Q e o G n p z",
                "¬ Box Q e o z k", "∀ r", "∀ x y", "BYdHit Q e o A B p i G n u k x y",
                "BYdChange", "BYdHit Q e o A B p i G n u k x y → BOFades Q e o (BUCoeff Q e o A B h) i",
                "∀ C t", "BZkRead Q e o r C (BYdHit Q e o A B p i G n u k) t")
        ordered("BYdAll", "∀ k", "∃ b", "∀ p F n u", "am_mul Q e o p b d", "Within Q e o d n",
                "BMvRead Q e o A B p i F G n u", "BEBox Q e o k e n u")
        ordered("BYdSpan", "∃ r", "∀ p", "¬ CountDvd Q e o p s", "∀ k n u z",
                "BKAt Q e o G n p z", "¬ Box Q e o z k", "BYdHit Q e o A B p i G n u k")
        ordered("BYdChange", "∀ k", "∃ b", "∀ n u v z", "BMvRead Q e o A B p i F G n u",
                "BMvRead Q e o A B p i (BVInsert Q F x y) G n v", "IntrinsicSum Q v z u",
                "BEBox Q e o k e n z")
        ordered("BYdHit", "BMvRead Q e o A B p i", "G n v", "IntrinsicSum Q v z u", "¬ Box Q e o z k")

    def test_exact_marks_and_competitor(self):
        from review_probe_return import bodies
        signatures = bodies({"byd_seeds", "byd_count"}, theorems=True)
        seeds = " ".join(signatures["byd_seeds"].split())
        self.assertIn("∃ T : X → Prop, (∀ x, T x ↔ ∃ y, F x y) ∧ ∀ j H s,", seeds)
        self.assertIn("BYdSpan Q e o A B j H s T z ↔ C z", seeds)
        self.assertIn("T x ↔ BULive Q e o A B x ∧ BUFree Q e o A B C x", seeds)
        count = " ".join(signatures["byd_count"].split())
        self.assertIn("IntrinsicSum Q b ι c", count)
        self.assertIn("BMvRead Q e o A B p i F G n v", count)
        self.assertIn("IntrinsicSum Q v z u ↔ SameRow Q j ι", count)
        defs = bodies({"BYdFlat", "BYdRecover"})
        flat = " ".join(defs["BYdFlat"].split())
        self.assertIn("∃ F, BCuList Q e o o B i F ∧ BYdRecover Q e o o B h i F", flat)
        self.assertIn("¬ BUFree Q e o o B (BUSpan Q e o o B (fun _ => False) x) u", flat)
        recover = " ".join(defs["BYdRecover"].split())
        self.assertIn("∀ j G, BORepeat Q e o (BUCoeff Q e o A B h) j G → BVOutside", recover)
        self.assertIn("BYdSmall Q e o A B p j F G ↔ BOFades Q e o (BUCoeff Q e o A B h) j", recover)
        self.assertIn("IntrinsicSum Q v z u ↔ SameRow Q l i", recover)

    def test_no_tail_premise_or_fitted_row(self):
        from review_probe_return import bodies, check_rank
        claim = bodies({"byd_rank"}, theorems=True)["byd_rank"]
        check_rank(claim)
        for changed in (claim.replace("i G s", "j G s"), claim.replace("j C", "i C"),
                        claim.replace("i G)", "i G) (bound : BOThin Q e o G)"),
                        claim.replace("A B h)", "A B g)")):
            with self.assertRaisesRegex(ValueError, "Changed hypotheses"):
                check_rank(changed)


class Readings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.d = run_path(str(audit.HERE / "readings.py"))

    def test_same_outputs_different_sets(self):
        d = self.d
        first, last = d["LEFT"], d["RIGHT"]
        self.assertTrue(set(first).isdisjoint(last))
        for x, y in first + last:
            self.assertEqual(d["base"]["error"](d["A"], d["B"], x, y), 0)
        for p in d["base"]["PRIMES"][2:24]:
            c, r = d["scan"](p, ())
            self.assertEqual(c+1, d["base"]["count"](d["A"], d["B"], p))
            for marks in (first, last):
                self.assertEqual(d["scan"](p, marks), (c-2, r-2-7*p))

    def test_exact_change(self):
        d = self.d
        mark = (d["MARK"],)
        for p in (5, 7, 11, 13, 17, 23):
            for i in range(5):
                read = lambda marks: d["read"](i, p, marks)
                unmarked, u = read(()), read(d["LEFT"])
                self.assertEqual(u, read(d["RIGHT"]))
                self.assertEqual(u, read(d["LEFT"]+mark))
                self.assertEqual(u, read(d["LEFT"]+(d["MISS"],)))
                v = read(d["RIGHT"]+mark)
                y = d["stride"](i, p)
                self.assertEqual(tuple(a-b for a, b in zip(u, v)), y)
                self.assertEqual(tuple(a-b for a, b in zip(unmarked, u)), tuple(2*z for z in y))
                self.assertEqual(y[p], 1)
                for n in (p-1, p, 2*p, 500, 1000):
                    self.assertEqual(y[n], sum((n+1-p*j)*d["layers"]()[i][j]
                                               for j in range(1, n//p+1)))

    def test_prime_square_and_second_differences(self):
        d = self.d
        h = d["base"]["omitted"](d["A"], d["B"])
        for i, layer in enumerate(d["layers"]()):
            totals = d["double"](layer)
            for p in d["base"]["PRIMES"]:
                if p*p > d["base"]["LIMIT"]:
                    break
                if h % p == 0:
                    continue
                self.assertEqual(layer[p*p]+p, (layer[p]-i)*layer[p]+layer[4])
                k = max(abs(layer[p]), abs(layer[p*p]))
                self.assertLessEqual(p, i*i+(k+i)*k+k)
                for n in (p, p*p):
                    self.assertEqual(totals[n]-2*totals[n-1]+totals[n-2], layer[n])


if __name__ == "__main__":
    unittest.main()
