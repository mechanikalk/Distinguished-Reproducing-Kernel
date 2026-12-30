"""Offline controls for join proofs, their inherited suppliers and the shared guard."""
import json
import sys
import unittest
from itertools import product
from contextlib import nullcontext
from types import SimpleNamespace
from unittest.mock import patch

import check_join as audit
import test_prime

sys.path.insert(0, str(audit.ho.HERE))
from test_observable import GuardControls, LockedBoundary, read_kernel


class FiniteJoin(unittest.TestCase):
    """Small exact controls, using Gaussian integers with integral coordinates."""

    @staticmethod
    def pair(x, y):
        return sum(a * b.conjugate() for a, b in zip(x, y, strict=True))

    @staticmethod
    def discrepancy(p, x):
        return [b - a * r.conjugate() for r, a, b in zip(p, x, x[1:] + [0], strict=True)]

    @staticmethod
    def reverse(p, y):
        return [0] + [y[j-1] - p[j] * y[j] for j in range(1, len(p))]

    def test_reverse_and_gap(self):
        for p in ((1+1j, 2-1j), (1+1j, 2-1j, 3j, 1-1j), (1+1j,) * 6):
            for tail in product((0, 1, 1j), repeat=len(p)-1):
                x = [0, *tail]
                z = [0, *reversed(tail)]
                y = [1-1j, *tail]
                lhs = self.pair(y, self.discrepancy(p, x))
                rhs = self.pair(self.reverse(p, y), x)
                self.assertEqual(lhs, rhs)
                gap = (self.pair(x, x) + self.pair(z, z)
                       - self.pair(x, z) - self.pair(z, x))
                self.assertEqual(gap == 0, x == z)
                self.assertGreaterEqual(gap.real, 0)

    def test_cannot_close_before_join(self):
        p = [1+1j, 2-1j, 1+1j, 2-1j]
        x = [0, 0, 1, 0]
        self.assertNotEqual(self.discrepancy(p, x),
                            self.discrepancy(p[:2], x[:2]) + self.discrepancy(p[2:], x[2:]))
        self.assertEqual(self.discrepancy(p, x)[1], x[2])

    def test_visible_and_invisible_stationary_trials(self):
        # The norm-two prime has first signed square 3. Solve D*D x = 3x
        # on 2, 4 and 6 edges. Exactly the length-four trial misses its middle.
        for x in ([0, 1], [0, 1, 0, 1j], [0, 1, 0, 1j, 0, -1]):
            for p in (1+1j, 1-1j):
                trial = x if p == 1+1j else [v.conjugate() for v in x]
                word = [p] * len(x)
                d = self.discrepancy(word, trial)
                self.assertEqual(self.reverse(word, d), [3 * v for v in trial])
                self.assertEqual(trial[len(x)//2] == 0, len(x) == 4)

    @staticmethod
    def doubled_trial(norms, square):
        # Solve the interior D*D equations from a blank and a unit.
        # Clearing p[1] ... p[j-1] at position j keeps the entries integral.
        n = norms * 2
        y = [0, 1]
        for j in range(1, len(n)):
            y.append((1 + n[j] - square) * y[-1] - n[j-1] * y[-2])
        return y

    def test_midpoint_and_final_position(self):
        # Compare two different recurrences. Keep the midpoint factor even
        # when it vanishes, as in weak_double_position.
        for length in range(1, 5):
            for norms in product((2, 5, 13), repeat=length):
                for square in range(19):
                    y = self.doubled_trial(norms, square)
                    trace = test_prime.PrimeEndpoints.walk(-square, norms)
                    self.assertEqual(y[-1], y[length] * trace)
                    self.assertEqual(y[-1] == 0 and y[length] != 0, trace == 0)

    def test_same_endpoint_different_visibility(self):
        p, q, r = 1+1j, 2+1j, 3+2j
        first, second = [p, q, r, q], [p, q, q, r]
        self.assertEqual(p*q*r*q, p*q*q*r)
        for factors, expected in ((first, (25, 0, 0)), (second, (-23, -3864, 168))):
            norms = [int((a * a.conjugate()).real) for a in factors]
            y = self.doubled_trial(norms, 7)
            trace = test_prime.PrimeEndpoints.walk(-7, norms)
            self.assertEqual((y[4], y[8], trace), expected)
            # Use one common multiplier to undo all the cleared denominators.
            word = factors * 2
            x, suffix = [0] * len(word), 1
            for j in range(len(word)-1, 0, -1):
                suffix *= word[j]
                x[j] = y[j] * suffix
            self.assertNotEqual(x[4], 0)
            output = self.reverse(word, self.discrepancy(word, x))
            target = [7 * v for v in x]
            self.assertEqual(output[:-1], target[:-1])
            self.assertEqual(output == target, trace == 0)


class PinnedSources(unittest.TestCase):
    def test_predecessor(self):
        sources = audit.prelude()
        self.assertEqual(len(sources), 146)
        self.assertEqual(sources, audit.hj.files())
        with patch.object(audit, "HJ_LEDGER", "changed"):
            with self.assertRaisesRegex(ValueError, "Changed prime reference"):
                audit.prelude()
        with patch.object(audit.hj, "files", return_value=sources[:-1]):
            with self.assertRaisesRegex(ValueError, "Changed prime sources"):
                audit.prelude()

    def test_prior_declarations_and_recordings(self):
        for name in (audit.hj.ENTRY, audit.hj.PROBE_TRACE, audit.ho.LIVE, audit.ho.ht.DOMAIN, audit.ho.hp.ENTRY):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "inherited declaration"):
                audit.check_predecessors({name: [name, "definition", "changed", [], []]}, {})
        with self.assertRaisesRegex(ValueError, "inherited recording"):
            audit.check_predecessors({}, {audit.ho.LIVE: [audit.ho.LIVE, [], []]})

    def test_public_input_and_corrupt_proof_hooks(self):
        writes = {}
        kinds = [audit.NS + "hk_aux", audit.ENTRY, audit.MODEL]
        # Exercise the same driver in a clean checkout without preparing Lean.
        pivot = audit.prior.pivot
        original = audit.ROOT.parent / "concise-ch2-cp2-modular/tools/Audit.lean"
        template = original if original.is_file() else pivot.AUDIT
        self.assertEqual(audit.sha(template.read_bytes()), pivot.AUDIT_SHA)
        with patch.object(pivot, "AUDIT", template), patch.object(
                audit.Path, "write_text", lambda p, s: writes.update({p.name: s})):
            path = audit.driver(audit.HERE, [audit.HERE / "HKRead.lean"], kinds)
        script = writes[path.name]
        self.assertIn("import HKRead", script)
        self.assertIn("Corrupted hk_return proof rejected", script)
        self.assertIn("Corrupted proof accepted", script)
        self.assertIn(audit.lock.kernel_probe(audit.PUBLIC), script)
        self.assertEqual(writes["roots"].splitlines(), [*kinds[:-1], audit.WRITE, audit.MODEL])
        general = script.split("let general ← collect src [", 1)[1].split("]", 1)[0]
        for n in audit.general_roots(kinds):
            self.assertIn(n, general)
        self.assertNotIn(audit.MODEL, general)
        self.assertIn("replay general", script)
        self.assertIn("replay input", script)
        self.assertIn("replay part", script)

    def test_no_other_external_imports(self):
        for dep in ("Mathlib", "Init", "Lean", "Std", "RHProbeWalk", "HOEigen", "HTReturn"):
            src = f"import {dep}\nset_option autoImplicit false\n"
            with self.subTest(dep=dep), self.assertRaisesRegex(ValueError, "Unapproved"):
                audit.lock.local_header(src, {"HOReturn"})


class QueueControls(unittest.TestCase):
    """Simulate a long guard wait without locking, writing a file or starting Lean."""

    def test_recheck_sources_before_copying(self):
        base = SimpleNamespace(BUDGET=9536)
        with (patch.object(audit, "setup", return_value=(base, {})),
              patch.object(audit, "fingerprints", side_effect=[{"x": "before"}, {"x": "after"}]),
              patch.object(audit.Path, "mkdir"),
              patch.object(audit, "TemporaryDirectory", return_value=nullcontext(str(audit.HERE))),
              patch.object(audit, "guarded", return_value=nullcontext(3)),
              patch.object(audit.shutil, "copyfile") as copy,
              patch("builtins.print"), self.assertRaisesRegex(ValueError, "changed while waiting")):
            audit.run([audit.HERE / "HKRead.lean"], False)
        copy.assert_not_called()

    def test_long_wait_rechecks_archive(self):
        base = SimpleNamespace(BUDGET=9536)
        with (patch.object(audit, "setup", side_effect=[(base, {}), ValueError("changed archive")]),
              patch.object(audit, "fingerprints", return_value={}),
              patch.object(audit.Path, "mkdir"),
              patch.object(audit, "TemporaryDirectory", return_value=nullcontext(str(audit.HERE))),
              patch.object(audit, "guarded", return_value=nullcontext(3)),
              patch.object(audit.time, "monotonic", side_effect=[0, 900, 900]),
              patch.object(audit.shutil, "copyfile") as copy,
              patch("builtins.print"), self.assertRaisesRegex(ValueError, "changed archive")):
            audit.run([audit.HERE / "HKRead.lean"], False)
        copy.assert_not_called()


class JoinInventory(unittest.TestCase):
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

    def test_increment_and_import_boundary(self):
        sources = audit.files()
        self.assertEqual(sources[:146], audit.prelude())
        self.assertEqual(self.summary["hj_summary_sha256"], audit.HJ_LEDGER)
        local = set(audit.declarations(sources)) - {audit.MODEL}
        entry = audit.lock.closure(self.data, audit.ENTRY)
        self.assertTrue(local <= entry)
        self.assertEqual(len(local), 101)
        remaining = entry - local
        for folder, count in ((audit.hj.SAVED, 3580), (audit.ho.SAVED, 24),
                              (audit.ho.ht.SAVED, 2), (audit.ho.hp.SAVED, 0),
                              (audit.ho.hp.incidence.SAVED, 0)):
            older = {r[0] for r in json.loads(read_kernel(folder))[0]}
            self.assertFalse(local & older)
            self.assertEqual(len(remaining & older), count, folder.name)
            if folder == audit.ho.ht.SAVED:
                self.assertEqual(remaining & older, {audit.ho.ht.DOMAIN, audit.ho.ht.SELF})
            remaining -= older
        # These two earlier results were available through the original
        # prepared modules, but absent from all five predecessor ledgers.
        gap = audit.ROOT / "RHPlaneGap.lean"
        self.assertEqual(remaining, {audit.NS + "plane_gap", audit.NS + "plane_distance"})
        self.assertEqual(audit.ho.hp.external(sources)[gap.stem], gap)
        self.assertEqual(audit.sha(gap.read_bytes()),
                         "00072af0b74272a36be9d578662490085263bcb4f13085d4b536162a4fe0bc3c")
        self.assertTrue(remaining <= audit.lock.closure(self.data, audit.NS + "hk_read_gap"))
        original = audit.imports

        def duplicate(path):
            deps = original(path)
            return deps + ["HOReturn"] if path.stem == "HKRead" else deps

        with patch.object(audit, "imports", side_effect=duplicate):
            with self.assertRaisesRegex(ValueError, "import"):
                audit.files()

    def test_no_model_dependency(self):
        scopes = {n: audit.lock.closure(self.data, n)
                  for n in audit.declarations(audit.files())}
        for name in (audit.MODEL, audit.hj.MODEL, audit.ho.MODEL, audit.FIELD):
            scopes[audit.ENTRY].add(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Model used"):
                audit.join_route(scopes)
            scopes[audit.ENTRY].remove(name)

    def test_every_comparison_path(self):
        scopes = {n: audit.lock.closure(self.data, n) for n in audit.declarations(audit.files())}
        for name, suppliers in audit.ROUTES.items():
            for supplier in suppliers:
                scope = scopes[audit.NS + name]
                scope.remove(audit.NS + supplier)
                with self.subTest(name=name, supplier=supplier), self.assertRaisesRegex(
                        ValueError, "Missing comparison"):
                    audit.join_route(scopes)
                scope.add(audit.NS + supplier)

    def test_construction_precedes_comparison(self):
        scopes = {n: audit.lock.closure(self.data, n) for n in audit.declarations(audit.files())}
        for name, supplier, message in (
                ("hk_family", "HTEigen", "assumes spectral data"),
                ("hk_total", "PrimeProbe", "Premature arithmetic"),
                ("hk_ready_join", "ho_roots", "assumes spectral data"),
                ("hk_self", "JoinedMode", "assumes spectral data"),
                ("hk_mode", "ProbeTrace", "Premature arithmetic"),
                ("hk_exact", "hj_recur", "Premature arithmetic"),
                ("hk_law", "WeakEdge", "displacement comparison"),
                ("HKVisible", "JoinedMode", "Spectral test"),
                ("HKEigen", "ProbeTrace", "Spectral test"),
                ("hk_return", "zeta_zero", "External identification")):
            scope = scopes[audit.NS + name]
            scope.add(audit.NS + supplier)
            with self.subTest(name=name, supplier=supplier), self.assertRaisesRegex(ValueError, message):
                audit.join_route(scopes)
            scope.remove(audit.NS + supplier)

    def test_weakened_conclusions(self):
        for name, supplier in (("hk_return", "Diagonal"), ("hk_model", "HKExample"),
                               ("hk_exact", "JoinedMode"), ("hk_unique", "HKSame")):
            body = self.data[audit.NS + name][4]
            old = list(body)
            body.remove(audit.NS + supplier)
            with self.subTest(name=name, supplier=supplier):
                self.rejected("Missing public statement component")
            body[:] = old

    def test_all_three_model_suppliers(self):
        for name in (audit.ENTRY, audit.FIELD, audit.NS + "polar_recover"):
            self.assertIn(name, self.data[audit.MODEL][3])

    def helper(self):
        return next(n for n in audit.declarations(audit.files()) if n not in (audit.ENTRY, audit.MODEL))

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

    def test_model_instantiates_the_public_result(self):
        self.data[audit.MODEL][3].remove(audit.ENTRY)
        self.rejected("Model must instantiate")

    def test_model_cannot_bypass_closed_field(self):
        # Already reachable via polar_closed, so recorded group sizes stay fixed.
        self.data[audit.MODEL][3].append("Nat")
        self.rejected("Additional supplier")

    def test_missing_theorem(self):
        self.records.pop()
        self.rejected("Duplicate or missing entry")

    def test_new_type_dependency(self):
        self.data[audit.ENTRY][4].append("NewHost.hidden")
        self.rejected("Untraced dependency")

    def test_new_dependency_in_helper(self):
        self.data[self.helper()][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_recursors_are_counted(self):
        self.groups[0][3] += 1
        self.rejected("Wrong recursor count")

    def test_missing_input_supplier(self):
        self.data[self.helper()][3].append(audit.NS + "absent_proof")
        self.rejected("Missing dependency")


if __name__ == "__main__":
    unittest.main()
