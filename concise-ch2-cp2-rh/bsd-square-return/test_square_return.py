"""Check square readings, positions, unchanged input, dependencies and inherited proof."""
import gzip
import json
import re
import unittest

import check_square_return as audit
from check_square_return import BRANCH, NS, points


class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((audit.SAVED / "kernel.json.gz").read_bytes())
        cls.kinds = points.declarations(points.files(pkg=BRANCH), BRANCH)

    def setUp(self):
        self.kernel = json.loads(self.raw)
        self.data = {row[0]: row for row in self.kernel[0]}
        self.args = {row[0]: row[1] for row in self.kernel[1]}

    def rejected(self, error):
        with self.assertRaisesRegex(ValueError, error):
            points.inspect_kernel(self.kernel, self.kinds, BRANCH)

    def test_full(self):
        self.assertTrue(audit.ROUTES)
        self.assertTrue(audit.STATEMENTS)
        self.assertTrue(audit.INDEPENDENT)
        self.assertEqual(points.inventory(self.raw, BRANCH),
                         json.loads((audit.SAVED / "summary.json").read_text()))
        self.assertEqual(self.args[audit.ENTRY], self.args[points.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])

    def test_joint_statement_review(self):
        from review_long import measurements

        scopes = {name[len(NS):]: measurements(self.data, name)
                  for name in self.data if name.startswith(NS)}
        common = scopes["BUIndependent"] & (scopes["BOFades"] | scopes["BUCoeff"])
        self.assertEqual(common, {"BUError"})
        joint = {n for n, scope in scopes.items() if {"BUIndependent", "BOThin"} <= scope}
        first = {n for n in joint if not (scopes[n] - {n}) & joint}
        self.assertEqual((len(joint), len(first)), (187, 25))

        doc = (audit.HERE / "README.md").read_text().split("## Audit of the joint statements", 1)[1]
        reviewed = []
        for line in doc.splitlines():
            if not line.startswith("| ["):
                continue
            for label, file, number in re.findall(r"\[(\w+)\]\(([^)]+)#L(\d+)\)", line.split("|")[1]):
                source = (audit.HERE / file).read_text().splitlines()[int(number) - 1]
                self.assertRegex(source, rf"^(def|theorem) {label} ")
                reviewed.append(label)
        self.assertCountEqual(reviewed, first)

        targets = [row for row in self.data.values()
                   if row[1] == "theorem" and NS + "BUBSD" in row[4]]
        self.assertEqual(len(targets), 10)
        for row in targets:
            self.assertIn("(BUBSD Q e o ↔ ∀", " ".join(row[2].replace(NS, "").split()))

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
        self.data[NS+"bsq_result"][3].remove(NS+"bgb_result")
        self.rejected("Wrong closure|Missing supplier")

    def test_inherited_closure(self):
        self.assertNotIn(audit.supplier.ENTRY, self.data)
        self.assertNotIn(audit.supplier.MODEL, self.data)
        self.data.pop(NS+"bgb_result")
        with self.assertRaisesRegex(ValueError, "Changed inherited closure"):
            audit.check_predecessors(self.data, {row[0]: row for row in self.kernel[1]})

    def test_supplier_change(self):
        self.data[NS+"bgb_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


class Statements(unittest.TestCase):
    """Check that the quantifiers and the rows have not drifted apart."""

    def statement(self, file, name):
        source = (audit.HERE / ("BSq" + file + ".lean")).read_text().split(name, 1)[1]
        return " ".join(source.split("\ntheorem ")[0].split(":= by")[0].split("/--")[0].split("#print")[0].split())

    def test_single_endpoint(self):
        s = self.statement("Base", "def BSqCheck ")
        self.assertIn("BOTotal Q e o F n x → BOTotal Q e o (BAOnes Q e) n t", s)
        self.assertIn("am_mul Q e o u x a → am_mul Q e o v t z → "
                      "IntrinsicSum Q a z r → am_mul Q e o m r s → Box Q e o s t", s)
        self.assertNotIn("Within", s)
        s = self.statement("Base", "def BSqAt ")
        self.assertIn("BARead Q e o A B p F a s ∧ IntrinsicSum Q a e d ∧ "
                      "IntrinsicSum Q d k b ∧ am_mul Q e o b q u", s)
        self.assertIn("BSqCheck Q e o m v u n (BODiv Q e o (BFsKeep Q o "
                      "(fun x => ¬ BFsInside Q e o p x) G))", s)
        for name in ("BUIndependent", "BUPoint", "BOFades", "BCeTrial", "BUCount", "BOThin"):
            self.assertNotIn(name, s)

    def test_one_grid_for_two_insertions(self):
        s = self.statement("Face", "def BSqFace ")
        self.assertIn("∀ r, rc_count Q e o r → Box Q e o A r → Box Q e o B r → BCeWide Q e o r p →", s)
        self.assertIn("∀ k F, rc_count Q e o k → BCeList Q e o r k F", s)
        self.assertIn("BSqAt Q e o A B m q v l p n s (BVInsert Q F x y) G → "
                      "BSqAt Q e o A B m q v l p n t (BVInsert Q F a b) G → "
                      "(SameRow Q s t ↔ SameRow Q x a ∧ SameRow Q y b)", s)

    def test_later_depth_only(self):
        s = self.statement("ReturnGrid", "theorem bsq_recur ")
        self.assertIn("Within Q e o j l", s)
        self.assertEqual(s.count("BOFades"), 1)
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) l", s)
        self.assertIn("∀ c, rc_count Q e o c → ∃ x n,", s)
        self.assertIn("Within Q e o c x ∧ am_mul Q e o x x n ∧ BSqFace Q e o A B m q v p n G", s)

    def test_all_late_squares(self):
        s = self.statement("ReturnGrid", "theorem bsq_exact ")
        self.assertIn("BOFades Q e o (BUCoeff Q e o A B h) j ↔ ∀ p g q v,", s)
        self.assertIn("∃ b, rc_count Q e o b ∧ ∀ x n,", s)
        self.assertIn("Within Q e o b x → am_mul Q e o x x n → BSqFace Q e o A B m q v p n G", s)
        self.assertNotIn("BUIndependent", s)

    def test_list_after_square(self):
        s = self.statement("Rank", "def BSqTrials ")
        self.assertIn("∀ x n, rc_count Q e o x → ¬ SameRow Q x o → Within Q e o b x → "
                      "am_mul Q e o x x n → ∃ r C F s,", s)
        self.assertIn("BCeTrial Q e o A B k C F ∧ (∀ x y, F x y → BCeIn Q e o r x y) ∧ "
                      "BSqAt Q e o A B m q v k p n s F G", s)
        self.assertNotIn("BVPick", s)
        self.assertNotIn("BOFades", s)

    def test_no_free_span_in_growth_argument(self):
        s = self.statement("Reverse", "theorem bsq_reverse ")
        self.assertIn("am_mul Q e o x x n → ∃ l F s,", s)
        self.assertIn("Within Q e o l k ∧ BGbSplit Q e o A B p l F ∧ BSqAt Q e o A B m q v k p n s F G", s)
        self.assertTrue(s.endswith("BOFades Q e o (BUCoeff Q e o A B h) j"))
        for name in ("BUIndependent", "BUPoint", "BCeTrial", "BVPick"):
            self.assertNotIn(name, s)

    def test_joint_result_is_a_conjunction(self):
        s = self.statement("Joint", "theorem bsq_joint ")
        self.assertIn("∀ t, rc_count Q e o t → ∃ p,", s)
        self.assertTrue(s.endswith("BSqTrials Q e o A B i j m k p G) ↔ BUIndependent Q e o A B k ∧ "
                                   "BOFades Q e o (BUCoeff Q e o A B h) j"))

    def test_three_consecutive_endpoints(self):
        s = self.statement("Difference", "theorem bsq_twice ")
        for n in ("a", "b", "n"):
            self.assertIn(f"BSqCheck Q e o m v u {n} W", s)
        self.assertIn("IntrinsicSum Q v v y", s)
        self.assertTrue(s.endswith("Within Q e o y z"))
        s = self.statement("Cutoff", "theorem bsq_cutoff ")
        self.assertIn("IntrinsicSum Q s e c → IntrinsicSum Q c e d → IntrinsicSum Q d d t → "
                      "am_mul Q e o d t z → Within Q e o v z", s)
        self.assertNotIn("BOFades", s)
        self.assertNotIn("BUIndependent", s)


if __name__ == "__main__":
    unittest.main()
