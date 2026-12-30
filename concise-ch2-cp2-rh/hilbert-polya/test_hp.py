"""Negative controls for the finite Hilbert–Pólya comparisons. No Lean process is launched."""
import gzip
import json
import unittest

import check_hp as audit


def read_kernel(folder, filename="kernel.json.gz"):
    return gzip.decompress((folder / filename).read_bytes())


class ModeControls(unittest.TestCase):
    """Independent small examples in real coordinates with d = i k."""

    @staticmethod
    def pairings(left, right):
        (x, r), (y, t) = left, right
        dot = lambda a, b: sum(i * j for i, j in zip(a, b, strict=True))
        return dot(x, y), dot(r, t)

    def mode(self, k, trial, relation):
        if trial not in relation or not any(trial[0]):
            return False
        for other in relation:
            mass, response = self.pairings(trial, other)
            if response != k * k * mass:
                return False
        return True

    def test_two_modes_of_one_relation(self):
        a, b = ((1, 0), (1, 0)), ((0, 1), (0, 2))
        self.assertTrue(self.mode(1, a, (a, b)))
        self.assertTrue(self.mode(2, b, (a, b)))
        self.assertEqual(self.pairings(a, b), (0, 0))

    def test_opposite_shifts_need_not_be_orthogonal(self):
        a, b = ((1, 0), (1, 0)), ((1, 1), (1, 1))
        self.assertTrue(self.mode(1, a, (a, b)))
        self.assertTrue(self.mode(-1, b, (a, b)))
        self.assertEqual(self.pairings(a, b), (1, 1))

    def test_one_cross_comparison_does_not_suffice(self):
        # Both pass their self-comparisons. Only a is null against the other.
        a, b = ((1, 0), (1, 0)), ((2, 1), (2, 4))
        self.assertTrue(self.mode(1, a, (a, b)))
        self.assertTrue(self.mode(2, b, (b,)))
        self.assertFalse(self.mode(2, b, (a, b)))
        self.assertEqual(self.pairings(a, b), (2, 2))


class LockedBoundary(unittest.TestCase):
    """Exercise the dependency filters against the immutable reference."""

    @classmethod
    def setUpClass(cls):
        raw = read_kernel(audit.lock.SAVED, "direct-kernel.json.gz")
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.anchor = audit.lock.ANCHOR
        audit.lock.validate(cls.data, {r[0]: r[1] for r in records}, [cls.anchor])

    def check(self, data, root):
        return audit.foundation(data, [root], {root: audit.lock.closure(data, root)})

    def test_inherited_rules_are_listed(self):
        result = self.check(self.data, self.anchor)
        inherited = result["inherited"]
        for name in ("And", "Or", "Exists", "Eq", "Iff", "Eq.rec", "Bool"):
            self.assertEqual(inherited[name]["source"], "host")
        self.assertEqual(result["host_declarations"], 82)
        self.assertEqual(result["project_primitives"], 14)
        self.assertEqual(len(result["generated_recursors"]), 13)
        self.assertIn("Iff.rec", result["generated_recursors"])
        self.assertIn(audit.JOINT + "ag_laws.rec", result["generated_recursors"])

    def test_transitive_host_dependency(self):
        entry, helper = audit.NS + "candidate", audit.NS + "auxiliary"
        for dep in ("NewHost.elim", "Nat", "_private.Init.Example.0.helper"):
            with self.subTest(dep=dep):
                data = dict(self.data)
                data[entry] = [entry, "theorem", "", [self.anchor, helper], []]
                data[helper] = [helper, "theorem", "", [dep], []]
                data[dep] = [dep, "definition", "", [], []]
                with self.assertRaisesRegex(ValueError, "Additional host declarations"):
                    self.check(data, entry)

    def test_project_namespace_does_not_hide_new_primitives(self):
        entry = audit.NS + "candidate"
        for prefix in (audit.NS, "Contact."):
            for kind in ("inductive", "constructor", "recursor"):
                with self.subTest(prefix=prefix, kind=kind):
                    name = prefix + "NewRule"
                    data = dict(self.data)
                    data[entry] = [entry, "theorem", "", [self.anchor, name], []]
                    data[name] = [name, kind, "", [], []]
                    with self.assertRaisesRegex(ValueError, "Additional project primitives"):
                        self.check(data, entry)

    def test_import_headers(self):
        tail = "\n\nset_option autoImplicit false\n"
        approved = {"HPMode", "RHGraphPair"}
        audit.lock.local_header("import RHGraphPair" + tail, approved)
        for header in ("import Init", "import Mathlib", "import Std", "public import Lean",
                       "import Lean.Meta", "import Unknown", "import RHGraphPair\nimport Init"):
            with self.subTest(header=header), self.assertRaises(ValueError):
                audit.lock.local_header(header + tail, approved)


class HPInventory(unittest.TestCase):
    """Mutate only in-memory copies of the package's saved kernel output."""

    @classmethod
    def setUpClass(cls):
        cls.raw = read_kernel(audit.SAVED)
        cls.summary = audit.inventory(cls.raw)

    def setUp(self):
        self.kernel = json.loads(self.raw)
        self.rows, self.records, self.groups, _, _ = self.kernel
        self.data = {r[0]: r for r in self.rows}
        self.args = {r[0]: r[1] for r in self.records}

    def rejected(self, message):
        with self.assertRaisesRegex(ValueError, message):
            audit.inventory(json.dumps(self.kernel).encode())

    def test_saved_sources_and_inventory(self):
        self.assertEqual(self.summary, json.loads((audit.SAVED / "summary.json").read_text()))
        self.assertEqual(self.summary["other_helpers"], [])
        self.assertEqual(self.args[audit.ENTRY], self.args[audit.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])
        self.assertGreater(self.summary["model_nat_declarations"], 0)
        self.assertIn(audit.ENTRY, audit.lock.closure(self.data, audit.MODEL))

    def reached(self, short):
        return {n.split(".")[-1] for n in audit.lock.closure(self.data, audit.NS + short)}

    def graph_scopes(self):
        return {n: audit.lock.closure(self.data, n)
                for n in (audit.ENTRY, audit.ORTHOGONAL, audit.MODE, audit.EXAMPLE)}

    def test_same_datum_for_each_public_theorem(self):
        for name in audit.PUBLIC:
            self.assertEqual(self.args[name], self.args[audit.lock.ANCHOR])

    def test_predecessor_is_the_incidence_proof(self):
        self.assertEqual(audit.incidence.HERE, audit.ROOT / "incidence-line")
        self.assertEqual(audit.files()[:len(audit.prelude())], audit.incidence.files())
        self.assertIn(audit.ROOT / "incidence-line/RHGraphPair.lean", audit.prelude())

    def test_mode_construction_and_orthogonality(self):
        self.assertTrue({"GraphPair", "hs_decode"} <= self.reached("HPMode"))
        self.assertFalse({"Critical", "hp_orthogonal", "hp_example", "hp_return"}
                         & self.reached("HPMode"))
        self.assertTrue({"HPMode", "graph_pair_iff", "hs_decode_pair"}
                        <= self.reached("hp_orthogonal"))
        self.assertTrue({"hp_example", "hp_orthogonal", "polar_select"} <= self.reached("hp_return"))
        self.assertTrue({"hp_return", "polar_recover", "polar_closed"} <= self.reached("hp_model"))

    def test_public_conclusion(self):
        self.data[audit.ENTRY][4].remove(audit.MODE)
        self.rejected("Missing mode in the public statement")

    def test_witness_and_orthogonality_are_both_checked(self):
        scopes = self.graph_scopes()
        for n in (audit.ORTHOGONAL, audit.EXAMPLE):
            with self.subTest(name=n):
                short = {**scopes, audit.ENTRY: scopes[audit.ENTRY] - {n}}
                with self.assertRaisesRegex(ValueError, "Missing simultaneous pair or orthogonality"):
                    audit.graph_route(self.data, short)

    def test_no_assumed_conclusion_in_mode(self):
        scopes = self.graph_scopes()
        scopes[audit.MODE].add(audit.NS + "Critical")
        with self.assertRaisesRegex(ValueError, "Mode assumes a conclusion"):
            audit.graph_route(self.data, scopes)

    def test_both_adjoints_and_disagreement_are_required(self):
        scopes = self.graph_scopes()
        for name in ("hp_same_square", "hp_action_iff", "hp_undo_turn", "graph_skew", "turn_star", "pulls_column_iff"):
            with self.subTest(name=name):
                changed = {**scopes, audit.ENTRY: scopes[audit.ENTRY] - {audit.NS + name}}
                with self.assertRaisesRegex(ValueError, "Missing independent signed comparison"):
                    audit.graph_route(self.data, changed)

    def test_missing_mixed_comparison(self):
        scopes = self.graph_scopes()
        scopes[audit.ORTHOGONAL].remove(audit.NS + "graph_pair_iff")
        with self.assertRaisesRegex(ValueError, "Missing mixed kernel comparison"):
            audit.graph_route(self.data, scopes)

    def test_changed_return_equation(self):
        row = self.data[audit.ENTRY]
        self.assertIn("Q k t ↔", row[2])
        row[2] = row[2].replace("Q k t ↔", "Q t k ↔", 1)
        self.rejected("Changed input")

    def test_extra_premise(self):
        self.args[audit.ENTRY].append(["extra", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_changed_support(self):
        self.data[audit.NS + "SameViews"][3].append("And")
        self.rejected("Changed selection dependency")

    def test_model_is_closed(self):
        self.args[audit.MODEL].append(["given", True, "Exists", ["Exists"]])
        self.rejected("Model must be closed")

    def test_missing_theorem(self):
        self.records.pop()
        self.rejected("Duplicate or missing entry")

    def test_new_type_dependency(self):
        self.data[audit.ENTRY][4].append("NewHost.hidden")
        self.rejected("Untraced dependency")

    def test_new_dependency_in_helper(self):
        self.data[audit.ORTHOGONAL][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_recursors_are_counted(self):
        self.groups[0][3] += 1
        self.rejected("Wrong recursor count")

    def test_missing_example_supplier(self):
        self.data[audit.EXAMPLE][3].append(audit.NS + "absent_proof")
        self.rejected("Missing dependency")


if __name__ == "__main__":
    unittest.main()
