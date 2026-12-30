"""Offline controls for midpoint proofs, their inherited suppliers and the shared guard."""
import json
import re
import sys
import unittest
from contextlib import nullcontext
from itertools import product, zip_longest
from types import SimpleNamespace
from unittest.mock import patch

import check_midpoint as audit
import test_join

sys.path.insert(0, str(audit.ho.HERE))
from test_observable import GuardControls, LockedBoundary, read_kernel


class FiniteMidpoint(unittest.TestCase):
    """Exploratory finite calculations. No values here enter the proof."""

    @staticmethod
    def square(word, x):
        trial = test_join.FiniteJoin
        return trial.reverse(word, trial.discrepancy(word, x))

    @staticmethod
    def columns(factors):
        """Coefficients of the old diagonal sum at z = -X, constant first."""
        def add(a, b):
            return [v + w for v, w in zip_longest(a, b, fillvalue=0)]

        def step(a, b, n):
            next_b = add([0] + [-v for v in a], b)
            return add([n * v for v in a], next_b), next_b

        u, b, v, g = [1], [0], [0], [1]
        for p in factors:
            n = int((p * p.conjugate()).real)
            u, b = step(u, b, n)
            v, g = step(v, g, n)
        return add(u, g)

    def orbit(self, factors, position=None):
        m = len(factors)
        x = [0] * (2 * m)
        x[m if position is None else position] = 1
        states = [x]
        for _ in factors:
            x = self.square(factors * 2, x)
            states.append(x)
        return states

    def evaluate(self, coeffs, states):
        out = []
        for row in zip(*states, strict=True):
            terms = [a * b for a, b in zip(coeffs, row, strict=True)]
            self.assertLess(sum(abs(t.real) + abs(t.imag) for t in terms), 2**53)
            out.append(sum(terms))
        return out

    def test_first_relation_on_midpoint(self):
        for m in range(1, 5):
            for factors in product((1+1j, 1-1j, 2+1j, 3+2j), repeat=m):
                states = self.orbit(factors)
                for k, x in enumerate(states[:-1]):
                    self.assertFalse(any(x[:m-k]))
                    self.assertNotEqual(x[m-k], 0)
                coeffs = self.columns(factors)
                self.assertEqual(coeffs[-1], (-1)**m)
                self.assertFalse(any(self.evaluate(coeffs, states)))

    def test_divided_difference_produces_seen_state(self):
        p, q, r = 1+1j, 2+1j, 3+2j
        for factors, a, trace in (((p,), 3, 0), ((p,)*2, 3, -4), ((p,)*3, 3, 0),
                                  ((p,q,r,q), 7, 0), ((p,q,q,r), 7, 168)):
            # Divide the column polynomial by X-a before forming a state.
            coeffs = self.columns(factors)
            quotient = [coeffs[-1]]
            for v in reversed(coeffs[1:-1]):
                quotient.insert(0, v + a * quotient[0])
            self.assertEqual(coeffs[0] + a * quotient[0], trace)
            states = self.orbit(factors)
            y = self.evaluate(quotient, states[:-1])
            self.assertNotEqual(y[1], 0)
            residual = [v - a * u for v, u in zip(self.square(factors * 2, y), y, strict=True)]
            self.assertEqual(residual, [-trace * v for v in states[0]])
            if trace == 0:
                self.assertNotEqual(y[len(factors)], 0)

    def test_stationary_trial_hidden_from_all_sampled_readings(self):
        trial = test_join.FiniteJoin
        factors = (1+1j,) * 2
        word = factors * 2
        y = [0, 1, 0, 1j]
        self.assertEqual(self.square(word, y), [3 * v for v in y])
        self.assertNotEqual(trial.pair(y, [0, 1, 0, 0]), 0)
        x = self.orbit(factors)[0]
        for _ in range(10):
            self.assertEqual(trial.pair(y, x), 0)
            x = self.square(word, x)

    def test_two_half_recurrences_for_missed_observers(self):
        # Make a hidden input from the first interior test, then recover
        # each half from its own first reading, using the same shift.
        for m in range(2, 5):
            for factors in product((1+1j, 2+1j, 3+2j), repeat=m):
                x = self.evaluate(self.columns(factors), self.orbit(factors, 1))
                self.assertTrue(any(x))
                rows = [x]
                for _ in range(m):
                    rows.append(self.square(factors * 2, rows[-1]))
                for row in rows:
                    self.assertEqual(row[m], 0)
                    self.assertTrue(all(abs(a.real) + abs(a.imag) < 2**43 for a in row))
                for start in (0, m):
                    u = [0] * len(rows)
                    b = [factors[0] * row[start + 1] for row in rows]
                    prefix = 1
                    for j, p in enumerate(factors):
                        n = int((p * p.conjugate()).real)
                        # The next observation takes the place of -z u.
                        b = [v - w for v, w in zip(b[:-1], u[1:], strict=True)]
                        u = [n * v + w for v, w in zip(u[:-1], b, strict=True)]
                        prefix *= p
                        index = start + j + 1
                        self.assertEqual(u, [prefix * (row + [0])[index] for row in rows[:len(u)]])
                    self.assertEqual(u, [0])


class PinnedSources(unittest.TestCase):
    def test_predecessor(self):
        sources = audit.prelude()
        self.assertEqual(len(sources), 167)
        self.assertEqual(sources, audit.hk.files())
        with patch.object(audit, "HK_LEDGER", "changed"):
            with self.assertRaisesRegex(ValueError, "Changed join reference"):
                audit.prelude()
        with patch.object(audit.hk, "files", return_value=sources[:-1]):
            with self.assertRaisesRegex(ValueError, "Changed join sources"):
                audit.prelude()

    def test_prior_declarations_and_recordings(self):
        for name in (audit.hk.ENTRY, audit.hj.ENTRY, audit.hj.PROBE_TRACE, audit.ho.LIVE, audit.ho.ht.DOMAIN, audit.ho.hp.ENTRY):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "inherited declaration"):
                audit.check_predecessors({name: [name, "definition", "changed", [], []]}, {})
        with self.assertRaisesRegex(ValueError, "inherited recording"):
            audit.check_predecessors({}, {audit.ho.LIVE: [audit.ho.LIVE, [], []]})

    def test_public_input_and_corrupt_proof_hooks(self):
        writes = {}
        kinds = [audit.NS + "hm_aux", audit.ENTRY, audit.MODEL]
        # Exercise the same driver in a clean checkout without preparing Lean.
        pivot = audit.prior.pivot
        original = audit.ROOT.parent / "concise-ch2-cp2-modular/tools/Audit.lean"
        template = original if original.is_file() else pivot.AUDIT
        self.assertEqual(audit.sha(template.read_bytes()), pivot.AUDIT_SHA)
        with patch.object(pivot, "AUDIT", template), patch.object(
                audit.Path, "write_text", lambda p, s: writes.update({p.name: s})):
            path = audit.driver(audit.HERE, [audit.HERE / "HMOrbit.lean"], kinds)
        script = writes[path.name]
        self.assertIn("import HMOrbit", script)
        self.assertIn("Corrupted hm_return proof rejected", script)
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
        for dep in ("Mathlib", "Init", "Lean", "Std", "RHProbeWalk", "HOEigen", "HTReturn",
                    "HOReturn", "HJReturn", "HKRead"):
            src = f"import {dep}\nset_option autoImplicit false\n"
            with self.subTest(dep=dep), self.assertRaisesRegex(ValueError, "Unapproved"):
                audit.lock.local_header(src, {"HKReturn"})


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
            audit.run([audit.HERE / "HMRead.lean"], False)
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
            audit.run([audit.HERE / "HMRead.lean"], False)
        copy.assert_not_called()


def contract(data):
    """Preserve the reviewed types and the definitions inside their conclusions."""
    sources = audit.files()
    checked = {n: data[n][2] for n in audit.declarations(sources)}
    definitions = {}
    for source in sources:
        if source.parent == audit.HERE:
            for item in re.finditer(r"^def (\w+)\b.*?(?=\n\n|\n#print)", source.read_text(), re.M | re.S):
                definitions[audit.NS + item[1]] = " ".join(item[0].split())
    if definitions.keys() != {n for n in checked if data[n][1] == "definition"}:
        raise ValueError("Incomplete definition coverage")
    return audit.sha(json.dumps([checked, definitions], sort_keys=True).encode())


class MidpointInventory(unittest.TestCase):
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
        self.assertEqual(sources[:167], audit.prelude())
        self.assertEqual(self.summary["hk_summary_sha256"], audit.HK_LEDGER)
        local = set(audit.declarations(sources)) - {audit.MODEL}
        entry = audit.lock.closure(self.data, audit.ENTRY)
        self.assertTrue(local <= entry)
        self.assertEqual(len(local), 60)
        remaining = entry - local
        for folder in (audit.hk.SAVED, audit.hj.SAVED, audit.ho.SAVED, audit.ho.ht.SAVED,
                       audit.ho.hp.SAVED, audit.ho.hp.incidence.SAVED):
            older = {r[0] for r in json.loads(read_kernel(folder))[0]}
            self.assertFalse(local & older)
            if folder == audit.hk.SAVED:
                self.assertEqual(len(remaining & older), 3645)
                self.assertEqual(remaining - older, {audit.NS + "hj_compare"})
            if folder == audit.hj.SAVED:
                self.assertEqual(remaining & older, {audit.NS + "hj_compare"})
            remaining -= older
        self.assertFalse(remaining)
        modules = [p for p in sources if p.parent == audit.HERE]
        names = {p.stem for p in modules}
        self.assertEqual({d for p in modules for d in audit.imports(p)} - names, {"HKReturn"})
        original = audit.imports

        def unapproved(path):
            deps = original(path)
            return deps + ["HJReturn"] if path == modules[0] else deps

        with patch.object(audit, "imports", side_effect=unapproved):
            with self.assertRaisesRegex(ValueError, "import"):
                audit.files()

    def test_reviewed_conclusions_and_definitions(self):
        expected = "bba2fab15fdbae8880bb60fc335979462c74b9d3252c6e14f32c9c0f4b5f2645"
        self.assertEqual(contract(self.data), expected)
        # Preserve the input and all the same component names, but make
        # the result depend on every diagonal entry being positive.
        row = self.data[audit.ENTRY]
        result = "∃ o K L,"
        self.assertIn(result, row[2])
        row[2] = row[2].replace(result, "(∀ x, Q x x) → " + result, 1)
        audit.lock.validate(self.data, self.args, audit.PUBLIC)
        audit.check_statements(self.data)
        self.assertNotEqual(contract(self.data), expected)

    def test_no_model_dependency(self):
        scopes = {n: audit.lock.closure(self.data, n)
                  for n in audit.declarations(audit.files())}
        for name in (audit.MODEL, audit.hk.MODEL, audit.hj.MODEL, audit.ho.MODEL, audit.FIELD):
            scopes[audit.ENTRY].add(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Model used"):
                audit.midpoint_route(scopes)
            scopes[audit.ENTRY].remove(name)

    def test_every_comparison_path(self):
        scopes = {n: audit.lock.closure(self.data, n) for n in audit.declarations(audit.files())}
        for name, suppliers in audit.ROUTES.items():
            for supplier in suppliers:
                scope = scopes[audit.NS + name]
                scope.remove(audit.NS + supplier)
                with self.subTest(name=name, supplier=supplier), self.assertRaisesRegex(
                        ValueError, "Missing comparison"):
                    audit.midpoint_route(scopes)
                scope.add(audit.NS + supplier)
        scopes[audit.NS + "hm_simple"].remove(audit.JOINT + "ap_divide")
        with self.assertRaisesRegex(ValueError, "Missing division"):
            audit.midpoint_route(scopes)

    def test_separate_construction_and_spectral_comparison(self):
        scopes = {n: audit.lock.closure(self.data, n) for n in audit.declarations(audit.files())}
        for name, extra, message in (
                ("HMCore", "HMEigen", "assumes spectral"),
                ("hm_family", "HKVisible", "assumes spectral"),
                ("hm_core_axis", "HKValue", "assumes spectral"),
                ("hm_detect", "HMProbe", "assumes visibility"),
                ("HMEigen", "HMNeedle", "assumes visibility"),
                ("hm_simple", "HKVisible", "assumes visibility"),
                ("hm_law", "ProbeTrace", "Premature trace"),
                ("hm_edge_exact", "hj_compare", "Premature trace"),
                ("hm_return", "incidence_line", "prior line"),
                ("hm_return", "zeta_zero", "External identification")):
            scope = scopes[audit.NS + name]
            scope.add(audit.NS + extra)
            with self.subTest(name=name, extra=extra), self.assertRaisesRegex(ValueError, message):
                audit.midpoint_route(scopes)
            scope.remove(audit.NS + extra)

    def test_weakened_conclusions(self):
        for name, required in audit.STATEMENTS.items():
            body = self.data[audit.NS + name][4]
            old = list(body)
            for supplier in required:
                body.remove(audit.NS + supplier)
                with self.subTest(name=name, supplier=supplier), self.assertRaisesRegex(
                        ValueError, "Missing public statement component"):
                    audit.check_statements(self.data)
                body[:] = old
        self.data[audit.ENTRY][4].remove(audit.NS + "HMCore")
        self.rejected("Missing public statement component")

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
