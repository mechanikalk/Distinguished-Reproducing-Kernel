"""Negative controls for the signed transport. No Lean process is launched."""
import gzip
import json
import unittest
from fractions import Fraction

import check_transport as audit


def read_kernel(folder, filename="kernel.json.gz"):
    return gzip.decompress((folder / filename).read_bytes())


class SignedSlots(unittest.TestCase):
    """Small exact examples. The Python values provide no proof data."""

    @staticmethod
    def state(h, x, r):
        return (x, Fraction(r, h) if h else 0)

    @staticmethod
    def pair(left, right):
        return left[0] * right[0] + left[1] * right[1]

    def test_opposite_signs(self):
        # Same original member x = 1, r = 2 and same squared shift.
        u = self.state(2, 1, 2)
        v = self.state(-2, 1, 2)
        self.assertEqual(self.pair(u, v), 0)
        self.assertEqual(self.pair(u, u), 2)
        self.assertNotEqual(self.pair(u, (1, -2)), 0)

    def test_zero_shift_preserves_live_input(self):
        x, r, h = 1, 0, 0
        old = (r, h * x)
        self.assertEqual(self.pair(old, old), 0)
        u = self.state(h, x, r)
        self.assertEqual(self.pair(u, u), 1)

    def test_independent_weights(self):
        for p in range(-3, 4):
            for q in range(-3, 4):
                self.assertEqual(p * 6 == q * 6, p == q)
                self.assertEqual(p * 0, q * 0)

    def test_domain_can_miss_an_output(self):
        # The empty initial relation permits every reverse column.
        # The paired domain then consists of (0,b) and outputs (c,0).
        v, z = (1, 0), (2, 0)
        for b in range(-4, 5):
            self.assertEqual(self.pair(v, (0, b)), self.pair(z, (0, b)))
        self.assertNotEqual(self.pair(v, (1, 0)), self.pair(z, (1, 0)))

    def test_repeated_edge_blind_directions(self):
        # Exact Gaussian integers for p = 1+i. Multiplication by p*
        # sends (a,b) to (a+b,b-a). The two discrepancies of (0,x,0)
        # are x and -p*x with p* the conjugate.
        def pair(v, w):
            (a, b), (c, d) = v, w
            return a * c + b * d, b * c - a * d

        def total(v, w):
            (a, b), (c, d) = pair(v[0], w[0]), pair(v[1], w[1])
            return a + c, b + d

        zero, one, p = (0, 0), (1, 0), (1, 1)
        first = (one, zero)
        missed = (p, one)
        self.assertEqual(total(first, first), one)
        self.assertEqual(total(missed, missed), (3, 0))
        for a in range(-3, 4):
            for b in range(-3, 4):
                x = a, b
                trial, response = (zero, x), (x, (-a - b, a - b))
                self.assertEqual(total(first, trial), zero)
                self.assertEqual(total(missed, response), zero)
                self.assertEqual(total(response, response), (3 * (a * a + b * b), 0))
                self.assertEqual(total(response, response) == zero, x == zero)

    def test_both_mixed_equations(self):
        for k in range(-3, 4):
            for l in range(-3, 4):
                for m in range(-4, 5):
                    a = k * k * m
                    if a == l * l * m and k != l and k and l:
                        self.assertEqual(m + Fraction(a, k * l), 0)
        # Here only the first equation holds.
        self.assertNotEqual(2 + Fraction(2, 1 * 2), 0)

    def test_hp_predecessor(self):
        sources = audit.prelude()
        self.assertEqual(len(sources), 101)
        self.assertEqual(sources, audit.hp.files())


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


class TransportInventory(unittest.TestCase):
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

    def scopes(self):
        return {n: audit.lock.closure(self.data, n)
                for n in (audit.ENTRY, audit.ACTION, audit.SELF, audit.LIFT, audit.ORTHOGONAL,
                          audit.DOMAIN, audit.REAL, audit.RECOVER, audit.SIGNS, audit.EXAMPLE,
                          audit.BALANCE, audit.FORCED, audit.EDGE, audit.NS + "HTEdge")}

    def test_predecessor(self):
        self.assertEqual(audit.files()[:101], audit.prelude())
        self.assertEqual(self.summary["hp_summary_sha256"], audit.HP_LEDGER)

    def test_increment_over_the_previous_public_proof(self):
        before = {r[0]: r for r in json.loads(read_kernel(audit.hp.SAVED))[0]}
        previous = audit.lock.closure(before, audit.hp.ENTRY)
        current = audit.lock.closure(self.data, audit.ENTRY)
        local = set(audit.declarations(audit.files()))
        self.assertEqual(current - previous - local,
                         {audit.NS + "index_total", audit.NS + "index_axis"})
        for name in current & previous:
            self.assertEqual(self.data[name], before[name], name)

    def test_missing_signed_action(self):
        self.data[audit.ENTRY][4].remove(audit.ACTION)
        self.rejected("Missing action or mode")

    def test_no_modes_in_action_or_orthogonality(self):
        for stage in (audit.ACTION, audit.SELF, audit.DOMAIN, audit.REAL, audit.ORTHOGONAL, audit.BALANCE):
            scopes = self.scopes()
            scopes[stage].add(audit.hp.MODE)
            with self.subTest(stage=stage), self.assertRaisesRegex(ValueError, "assume"):
                audit.transport_route(self.data, scopes)

    def test_weights_do_not_presuppose_paired_rule(self):
        for name in (audit.ACTION, audit.NS + "HTPair", audit.NS + "HTEigen", audit.ORTHOGONAL):
            scopes = self.scopes()
            scopes[audit.FORCED].add(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Relative weights"):
                audit.transport_route(self.data, scopes)

    def test_no_critical_line_in_the_construction(self):
        for name in (audit.SELF, audit.DOMAIN, audit.ORTHOGONAL, audit.REAL, audit.BALANCE):
            scopes = self.scopes()
            scopes[name].add(audit.NS + "incidence_line")
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "line theorem"):
                audit.transport_route(self.data, scopes)

    def test_both_boundary_claims_are_needed(self):
        for name in (audit.MISSED, audit.EXCLUDE, audit.NS + "pulls_column_iff"):
            scopes = self.scopes()
            scopes[audit.EDGE].remove(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "boundary"):
                audit.transport_route(self.data, scopes)
        scopes = self.scopes()
        scopes[audit.NS + "HTEdge"].add(audit.NS + "HTEigen")
        with self.assertRaisesRegex(ValueError, "Edge assumes"):
            audit.transport_route(self.data, scopes)

    def test_routes_and_witness(self):
        for name in (audit.SELF, audit.LIFT, audit.ORTHOGONAL, audit.hp.EXAMPLE, audit.hp.MODE,
                     audit.DOMAIN, audit.REAL, audit.RECOVER, audit.SIGNS, audit.EXAMPLE,
                     audit.BALANCE, audit.FORCED,
                     audit.NS + "hp_mixed", audit.NS + "hp_skew", audit.NS + "graph_pair_iff"):
            scopes = self.scopes()
            scopes[audit.ENTRY].remove(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Missing"):
                audit.transport_route(self.data, scopes)

    def test_no_trace_or_zeta_input(self):
        for name in ("ProbeTrace", "incidence_trace_return", "zeta_return"):
            scopes = self.scopes()
            scopes[audit.ENTRY].add(audit.NS + name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Unexpected trace"):
                audit.transport_route(self.data, scopes)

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

    def test_missing_lift_supplier(self):
        self.data[audit.LIFT][3].append(audit.NS + "absent_proof")
        self.rejected("Missing dependency")


if __name__ == "__main__":
    unittest.main()
