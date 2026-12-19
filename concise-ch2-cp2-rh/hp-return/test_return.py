"""Offline controls for return proofs, their inherited suppliers and the shared guard."""
import json
import re
import sys
import unittest
from contextlib import nullcontext
from itertools import product
from math import prod
from types import SimpleNamespace
from unittest.mock import patch

import check_return as audit
import test_join

sys.path.insert(0, str(audit.ho.HERE))
from test_observable import GuardControls, LockedBoundary, read_kernel


class FiniteReturn(unittest.TestCase):
    """Small coordinate checks. No computation here supplies proof terms."""

    @staticmethod
    def readings(norms, square):
        v, g = 0, 1
        for n in norms:
            v, g = n * v + (g - square * v), g - square * v
        return test_join.test_prime.PrimeEndpoints.walk(-square, norms), v

    def test_zero_shift_and_hidden_middle(self):
        for length in range(1, 5):
            for norms in product((2, 5, 13), repeat=length):
                self.assertEqual(self.readings(norms, 0)[0], 1 + prod(norms))
                for a in range(19):
                    trace, v = self.readings(norms, a)
                    trial = test_join.FiniteJoin.doubled_trial(norms, a)
                    self.assertEqual(trial[length], v)
                    self.assertNotEqual((trace, v), (0, 0))
                    self.assertEqual(trial[-1] == 0 and v != 0, trace == 0)
        self.assertEqual([self.readings((2,) * m, 3) for m in (1, 2, 3)],
                         [(0, 1), (-4, 0), (0, -2)])

    @staticmethod
    def forced_trial(norms, square, start, load):
        # Both position readings and the jump are cleared of denominators.
        n = norms * 2
        y = [0, start]
        for j in range(1, len(n)):
            force = load if j == len(norms) else 0
            y.append((1 + n[j] - square) * y[-1] - n[j-1] * y[-2] - force)
        return y

    def test_midpoint_source(self):
        for length in range(1, 5):
            for norms in product((2, 5, 13), repeat=length):
                for a in range(19):
                    trace, v = self.readings(norms, a)
                    for start, load in ((1, 0), (0, 1), (-7, 5), (1, trace)):
                        y = self.forced_trial(norms, a, start, load)
                        self.assertEqual(y[-1] + v * load, trace * y[length])
                        if start == 1 and load == trace:
                            self.assertEqual(y[-1], 0)

    def test_same_trace_different_response(self):
        for a in range(19):
            first, second = (self.readings(order, a) for order in ((2, 5), (5, 2)))
            self.assertEqual(first[0], second[0])
            self.assertEqual(first[1] - second[1], 3)
        self.assertEqual(self.readings((2, 5), 0), (11, 6))
        self.assertEqual(self.readings((5, 2), 0), (11, 3))

    @staticmethod
    def pass_once(norms, square, x, h):
        # Position and boundary reading, scaled by the prefix product.
        for n in norms:
            h -= square * x
            x = n * x + h
        return x, h

    def test_both_boundary_readings_detect_the_trace(self):
        for length in range(1, 5):
            for norms in product((2, 5, 13), repeat=length):
                area = prod(norms)
                for a in range(19):
                    trace, v = self.readings(norms, a)
                    x, h = self.pass_once(norms, a, 0, 1)
                    u, _ = self.pass_once(norms, a, 1, 0)
                    self.assertEqual((x, u + h), (v, trace))
                    for c in (0, 1, trace - 1, trace, trace + 1):
                        y, j = self.pass_once(norms, a, x, h - c)
                        self.assertEqual((y, j + area), ((trace - c) * x, (trace - c) * h))
                        self.assertEqual((y, j) == (0, -area), c == trace)
        # The position test alone would accept any source on the square here.
        x, h = self.pass_once((2, 2), 3, 0, 1)
        self.assertEqual(self.pass_once((2, 2), 3, x, h), (0, 4))
        self.assertEqual(self.pass_once((2, 2), 3, x, h + 4), (0, -4))


class PinnedSources(unittest.TestCase):
    def test_predecessor(self):
        sources = audit.prelude()
        self.assertEqual(len(sources), 182)
        self.assertEqual(sources, audit.hm.files())
        with patch.object(audit, "HM_LEDGER", "changed"):
            with self.assertRaisesRegex(ValueError, "Changed midpoint reference"):
                audit.prelude()
        with patch.object(audit.hm, "files", return_value=sources[:-1]):
            with self.assertRaisesRegex(ValueError, "Changed midpoint sources"):
                audit.prelude()

    def test_prior_declarations_and_recordings(self):
        for name in (audit.hm.ENTRY, audit.hk.ENTRY, audit.hj.ENTRY, audit.hj.PROBE_TRACE,
                     audit.ho.LIVE, audit.ho.ht.DOMAIN, audit.ho.hp.ENTRY):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "inherited declaration"):
                audit.check_predecessors({name: [name, "definition", "changed", [], []]}, {})
        with self.assertRaisesRegex(ValueError, "inherited recording"):
            audit.check_predecessors({}, {audit.ho.LIVE: [audit.ho.LIVE, [], []]})

    def test_public_input_and_corrupt_proof_hooks(self):
        writes = {}
        kinds = [audit.NS + "hn_aux", audit.ENTRY, audit.MODEL]
        # Exercise the same driver in a clean checkout without preparing Lean.
        pivot = audit.prior.pivot
        original = audit.ROOT.parent / "concise-ch2-cp2-modular/tools/Audit.lean"
        template = original if original.is_file() else pivot.AUDIT
        self.assertEqual(audit.sha(template.read_bytes()), pivot.AUDIT_SHA)
        with patch.object(pivot, "AUDIT", template), patch.object(
                audit.Path, "write_text", lambda p, s: writes.update({p.name: s})):
            path = audit.driver(audit.HERE, [audit.HERE / "HNRead.lean"], kinds)
        script = writes[path.name]
        self.assertIn("import HNRead", script)
        self.assertIn("Corrupted hn_return proof rejected", script)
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
                    "HOReturn", "HJReturn", "HKReturn", "HMOrbit"):
            src = f"import {dep}\nset_option autoImplicit false\n"
            with self.subTest(dep=dep), self.assertRaisesRegex(ValueError, "Unapproved"):
                audit.lock.local_header(src, {"HMReturn"})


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
            audit.run([audit.HERE / "HNRead.lean"], False)
        copy.assert_not_called()

    def test_failed_sources_are_never_reused(self):
        # A failed compiler can still leave an object. Only a successful
        # independent compile may enter the incremental cache.
        with audit.TemporaryDirectory() as temp:
            base = SimpleNamespace(BUDGET=9536, COMPILER="test", FLAGS=[], LEAN="test",
                                   digest=lambda p: audit.sha(p.read_bytes()),
                                   guard=SimpleNamespace(command=lambda exe, args: args))
            root = audit.Path(temp)
            sources = [root / (name + ".lean") for name in ("HNFailed", "HNChild", "HNGood")]
            for source in sources:
                source.write_text("import HNFailed\n" if source == sources[1] else "")
            seen = []

            def compile_source(base, fd, source, cmd):
                seen.append(source.stem)
                source.with_suffix(".olean").write_bytes(b"test")
                return 1 if source.stem == "HNFailed" else 0

            cache = root / "cache"
            with (patch.object(audit, "CACHE", cache),
                  patch.object(audit, "setup", return_value=(base, {})),
                  patch.object(audit, "fingerprints", return_value={}),
                  patch.object(audit, "guarded", return_value=nullcontext(3)),
                  patch.object(audit.ho, "compile_guarded", side_effect=compile_source),
                  patch.object(audit, "declarations", return_value={}), patch("builtins.print")):
                with self.assertRaisesRegex(ValueError, "Failed or skipped: HNChild, HNFailed"):
                    audit.run(sources, False)
                self.assertEqual(seen, ["HNFailed", "HNGood"])
                self.assertEqual({p.name for p in cache.iterdir()}, {"HNGood.olean", "HNGood.json"})
                seen.clear()
                with self.assertRaisesRegex(ValueError, "Failed HNFailed.lean"):
                    audit.run(sources, True)
                self.assertEqual(seen, ["HNFailed"])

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
            audit.run([audit.HERE / "HNRead.lean"], False)
        copy.assert_not_called()


def contract(data):
    """Fingerprint all local types and the definitions inside their conclusions."""
    sources = audit.files()
    checked = {n: data[n][2] for n in audit.declarations(sources)}
    definitions = {}
    for source in sources:
        if source.parent == audit.HERE:
            for item in re.finditer(r"^(?:abbrev|def) (\w+)\b.*?(?=\n\n|\n#print)", source.read_text(), re.M | re.S):
                definitions[audit.NS + item[1]] = " ".join(item[0].split())
    if definitions.keys() != {n for n in checked if data[n][1] == "definition"}:
        raise ValueError("Incomplete definition coverage")
    return audit.sha(json.dumps([checked, definitions], sort_keys=True).encode())


class ReturnInventory(unittest.TestCase):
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
        self.assertEqual(sources[:182], audit.prelude())
        self.assertEqual(self.summary["hm_summary_sha256"], audit.HM_LEDGER)
        local = set(audit.declarations(sources)) - {audit.MODEL}
        entry = audit.lock.closure(self.data, audit.ENTRY)
        self.assertTrue(local <= entry)
        self.assertEqual(len(local), 103)
        remaining = entry - local
        for folder in (audit.hm.SAVED, audit.hk.SAVED, audit.hj.SAVED, audit.ho.SAVED,
                       audit.ho.ht.SAVED, audit.ho.hp.SAVED, audit.ho.hp.incidence.SAVED):
            older = {r[0] for r in json.loads(read_kernel(folder))[0]}
            self.assertFalse(local & older)
            if folder == audit.hm.SAVED:
                self.assertEqual(len(remaining & older), 3690)
            if folder == audit.hk.SAVED:
                self.assertEqual(len(remaining & older), 59)
            remaining -= older
        self.assertFalse(remaining)
        modules = [p for p in sources if p.parent == audit.HERE]
        names = {p.stem for p in modules}
        self.assertEqual({d for p in modules for d in audit.imports(p)} - names, {"HMReturn"})
        original = audit.imports

        def unapproved(path):
            deps = original(path)
            return deps + ["HKReturn"] if path == modules[0] else deps

        with patch.object(audit, "imports", side_effect=unapproved):
            with self.assertRaisesRegex(ValueError, "import"):
                audit.files()

    def test_extra_condition_changes_contract(self):
        # A premise inside the conclusion can leave the input telescope and
        # the set of named components intact. Exercise the full type digest.
        expected = "2de5c5c7167664f32a0af58f4e3a522911c46706a994351204ddf9e8d2b89dca"
        self.assertEqual(contract(self.data), expected)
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
        for name in (audit.MODEL, audit.hm.MODEL, audit.hk.MODEL, audit.hj.MODEL, audit.ho.MODEL, audit.FIELD):
            scopes[audit.ENTRY].add(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Model used"):
                audit.return_route(scopes)
            scopes[audit.ENTRY].remove(name)

    def test_every_comparison_path(self):
        scopes = {n: audit.lock.closure(self.data, n) for n in audit.declarations(audit.files())}
        for name, suppliers in audit.ROUTES.items():
            for supplier in suppliers:
                scope = scopes[audit.NS + name]
                scope.remove(audit.NS + supplier)
                with self.subTest(name=name, supplier=supplier), self.assertRaisesRegex(
                        ValueError, "Missing comparison"):
                    audit.return_route(scopes)
                scope.add(audit.NS + supplier)

    def test_premature_or_external_comparisons(self):
        scopes = {n: audit.lock.closure(self.data, n) for n in audit.declarations(audit.files())}
        for name, dependency, reason in (
                ("hn_family", "HKVisible", "Construction assumes spectral"),
                ("hn_family", "HNWave", "Construction assumes spectral"),
                ("hn_lift", "ProbeTrace", "Premature trace"),
                ("hn_columns", "JoinedMode", "Column calculation assumes"),
                ("hn_origin", "HMEigen", "Column calculation assumes"),
                ("hn_return", "trace_zero", "distinct-axis"),
                ("hn_return", "incidence_line", "External identification"),
                ("hn_return", "zeta_axis", "External identification")):
            scope = scopes[audit.NS + name]
            added = audit.NS + dependency
            self.assertNotIn(added, scope)
            scope.add(added)
            with self.subTest(name=name, dependency=dependency), self.assertRaisesRegex(ValueError, reason):
                audit.return_route(scopes)
            scope.remove(added)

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
