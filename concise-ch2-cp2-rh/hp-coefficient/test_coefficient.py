"""Offline controls for coefficient proofs, their inherited suppliers and the shared guard."""
import json
import re
import sys
import unittest
from contextlib import nullcontext
from types import SimpleNamespace
from unittest.mock import patch

import check_coefficient as audit

sys.path.insert(0, str(audit.ho.HERE))
from test_observable import GuardControls, LockedBoundary, read_kernel


class PinnedSources(unittest.TestCase):
    def test_predecessor(self):
        sources = audit.prelude()
        self.assertEqual(len(sources), 239)
        self.assertEqual(sources, audit.hr.files())
        with patch.object(audit, "HR_LEDGER", "changed"):
            with self.assertRaisesRegex(ValueError, "Changed boundary reference"):
                audit.prelude()
        with patch.object(audit.hr, "files", return_value=sources[:-1]):
            with self.assertRaisesRegex(ValueError, "Changed boundary sources"):
                audit.prelude()

    def test_prior_declarations_and_recordings(self):
        for name in (audit.hr.ENTRY, audit.hq.ENTRY, audit.hn.ENTRY, audit.hm.ENTRY, audit.hk.ENTRY, audit.hj.ENTRY, audit.hj.PROBE_TRACE,
                     audit.ho.LIVE, audit.ho.ht.DOMAIN, audit.ho.hp.ENTRY):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "inherited declaration"):
                audit.check_predecessors({name: [name, "definition", "changed", [], []]}, {})
        with self.assertRaisesRegex(ValueError, "inherited recording"):
            audit.check_predecessors({}, {audit.ho.LIVE: [audit.ho.LIVE, [], []]})

    def test_public_input_and_corrupt_proof_hooks(self):
        writes = {}
        kinds = [audit.NS + "hv_aux", audit.ENTRY, audit.MODEL]
        # Exercise the same driver in a clean checkout without preparing Lean.
        pivot = audit.prior.pivot
        original = audit.ROOT.parent / "concise-ch2-cp2-modular/tools/Audit.lean"
        template = original if original.is_file() else pivot.AUDIT
        self.assertEqual(audit.sha(template.read_bytes()), pivot.AUDIT_SHA)
        with patch.object(pivot, "AUDIT", template), patch.object(
                audit.Path, "write_text", lambda p, s: writes.update({p.name: s})):
            path = audit.driver(audit.HERE, [audit.HERE / "HVStep.lean"], kinds)
        script = writes[path.name]
        self.assertIn("import HVStep", script)
        self.assertIn("Corrupted hv_return proof rejected", script)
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
                    "HOReturn", "HJReturn", "HKReturn", "HMReturn", "HNReturn", "HQReturn", "HRSide"):
            src = f"import {dep}\nset_option autoImplicit false\n"
            with self.subTest(dep=dep), self.assertRaisesRegex(ValueError, "Unapproved"):
                audit.lock.local_header(src, {"HRReturn"})


class QueueControls(unittest.TestCase):
    """Test queueing and disposable compiler outputs without running Lean."""

    def test_exclusive_worker_and_release(self):
        guard = SimpleNamespace(LOCK="shared-lock", Stopped=RuntimeError)
        base = SimpleNamespace(guard=guard, BUILD=audit.ROOT)
        old = audit.os.environ.get("LEAN_PATH")
        cwd = audit.Path.cwd()
        with (patch.object(guard, "exclusive", create=True,
                           side_effect=[RuntimeError("Another guarded process is active."), 37,
                                        RuntimeError("Cannot monitor.")]) as take,
              patch.object(audit.os, "close") as close, patch.object(audit.time, "sleep") as pause):
            with self.assertRaisesRegex(ValueError, "compiler failed"):
                with audit.guarded(base, audit.HERE) as fd:
                    self.assertEqual(fd, 37)
                    self.assertEqual(audit.Path.cwd(), audit.HERE)
                    self.assertEqual(audit.os.environ["LEAN_PATH"].split(audit.os.pathsep),
                                     [str(audit.HERE), str(audit.ROOT)])
                    raise ValueError("compiler failed")
            with self.assertRaisesRegex(RuntimeError, "Cannot monitor"):
                with audit.guarded(base, audit.HERE):
                    self.fail("Unmonitored worker started")
            self.assertEqual([x.args for x in take.call_args_list], [(guard.LOCK,)] * 3)
            close.assert_called_once_with(37)
            pause.assert_called_once_with(0.25)
        self.assertEqual(audit.Path.cwd(), cwd)
        self.assertEqual(audit.os.environ.get("LEAN_PATH"), old)

    def test_repeated_exit_snapshots(self):
        lost = "Resident memory is unavailable or above the guard threshold."
        with audit.TemporaryDirectory() as temp:
            for stop, peak, obj, name, failures, attempts in (
                    (lost, 900, True, "HVStep", 2, 3),
                    (lost, 900, True, "HVStep", 4, 4),
                    (lost, 9536, True, "HVStep", 1, 1),
                    (lost, 0, True, "HVStep", 1, 1),
                    (lost, 900, False, "HVStep", 1, 1),
                    (lost, 900, True, "CheckCoefficient", 1, 1),
                    ("Another job", 900, True, "HVStep", 1, 1)):
                with (self.subTest(peak=peak, name=name, stop=stop, failures=failures),
                      audit.TemporaryDirectory(dir=temp) as stage, patch("builtins.print"),
                      patch.object(audit.ho, "peak_mib", return_value=peak)):
                    source = audit.Path(stage) / (name + ".lean")
                    source.write_text("test")
                    out = source.with_suffix(".olean")
                    calls = []

                    def supervise(cmd, fd):
                        self.assertEqual(source.read_text(), "test")
                        self.assertFalse(out.exists())
                        self.assertFalse(source.with_suffix(".ilean").exists())
                        calls.append((cmd, fd))
                        if len(calls) <= failures:
                            if obj:
                                out.write_text("failed")
                                source.with_suffix(".ilean").write_text("failed")
                            raise RuntimeError(stop)
                        out.write_text("success")
                        return 0

                    guard = SimpleNamespace(supervise=supervise, Stopped=RuntimeError, RSS_MB=9536)
                    base = SimpleNamespace(guard=guard)
                    if attempts > failures:
                        self.assertEqual(audit.compile_source(base, 3, source, "test"), 0)
                        self.assertEqual(out.read_text(), "success")
                    else:
                        with self.assertRaises(RuntimeError):
                            audit.compile_source(base, 3, source, "test")
                    self.assertEqual(calls, [("test", 3)] * attempts)

    def test_recheck_coefficients_before_copying(self):
        base = SimpleNamespace(BUDGET=9536)
        with (patch.object(audit, "setup", return_value=(base, {})),
              patch.object(audit, "fingerprints", side_effect=[{"x": "before"}, {"x": "after"}]),
              patch.object(audit.Path, "mkdir"),
              patch.object(audit, "TemporaryDirectory", return_value=nullcontext(str(audit.HERE))),
              patch.object(audit, "guarded", return_value=nullcontext(3)),
              patch.object(audit.shutil, "copyfile") as copy,
              patch("builtins.print"), self.assertRaisesRegex(ValueError, "changed while waiting")):
            audit.run([audit.HERE / "HVStep.lean"], False)
        copy.assert_not_called()

    def test_failed_sources_are_never_reused(self):
        # A failed compiler can still leave an object. Only a successful
        # independent compile may enter the incremental cache.
        with audit.TemporaryDirectory() as temp:
            base = SimpleNamespace(BUDGET=9536, COMPILER="test", FLAGS=[], LEAN="test",
                                   digest=lambda p: audit.sha(p.read_bytes()),
                                   guard=SimpleNamespace(command=lambda exe, args: args))
            root = audit.Path(temp)
            sources = [root / (name + ".lean") for name in ("HVFailed", "HVChild", "HVGood")]
            for source in sources:
                source.write_text("import HVFailed\n" if source == sources[1] else "")
            seen = []

            def compile_source(base, fd, source, cmd):
                seen.append(source.stem)
                source.with_suffix(".olean").write_bytes(b"test")
                return 1 if source.stem == "HVFailed" else 0

            cache = root / "cache"
            with (patch.object(audit, "CACHE", cache),
                  patch.object(audit, "setup", return_value=(base, {})),
                  patch.object(audit, "fingerprints", return_value={}),
                  patch.object(audit, "guarded", return_value=nullcontext(3)),
                  patch.object(audit, "compile_source", side_effect=compile_source),
                  patch.object(audit, "declarations", return_value={}), patch("builtins.print")):
                with self.assertRaisesRegex(ValueError, "Failed or skipped: HVChild, HVFailed"):
                    audit.run(sources, False)
                self.assertEqual(seen, ["HVFailed", "HVGood"])
                self.assertEqual({p.name for p in cache.iterdir()}, {"HVGood.olean", "HVGood.json"})
                seen.clear()
                with self.assertRaisesRegex(ValueError, "Failed HVFailed.lean"):
                    audit.run(sources, True)
                self.assertEqual(seen, ["HVFailed"])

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
            audit.run([audit.HERE / "HVStep.lean"], False)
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


class CoefficientInventory(unittest.TestCase):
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
        self.assertEqual(sources[:239], audit.prelude())
        self.assertEqual(self.summary["hr_summary_sha256"], audit.HR_LEDGER)
        local = set(audit.declarations(sources)) - {audit.MODEL}
        entry = audit.lock.closure(self.data, audit.ENTRY)
        self.assertTrue(local <= entry)
        self.assertEqual(len(local), 62)
        remaining = entry - local
        for folder in (audit.hr.SAVED, audit.hq.SAVED, audit.hn.SAVED, audit.hm.SAVED, audit.hk.SAVED, audit.hj.SAVED, audit.ho.SAVED,
                       audit.ho.ht.SAVED, audit.ho.hp.SAVED, audit.ho.hp.incidence.SAVED):
            older = {r[0] for r in json.loads(read_kernel(folder))[0]}
            self.assertFalse(local & older)
            if folder == audit.hr.SAVED:
                self.assertEqual(len(remaining & older), 3823)
                self.assertNotIn(audit.hr.ENTRY, entry)
                self.assertEqual(remaining - older,
                                 {audit.NS + "hj_axes", audit.NS + "hj_step_unique"})
            remaining -= older
        self.assertEqual(remaining, set())
        self.assertIn("hp-variation/HRReturn.lean", self.summary["sources"])
        modules = [p for p in sources if p.parent == audit.HERE]
        names = {p.stem for p in modules}
        self.assertEqual({d for p in modules for d in audit.imports(p)} - names, {"HRReturn"})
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
        expected = "742cdb28e78b0fd11519c0c4cde95c39c188954fc52425e7162ee84c9de12bd9"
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
        for name in (audit.MODEL, audit.hr.MODEL, audit.hq.MODEL, audit.hn.MODEL, audit.hm.MODEL, audit.hk.MODEL, audit.hj.MODEL, audit.ho.MODEL, audit.FIELD):
            scopes[audit.ENTRY].add(name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Model used"):
                audit.coefficient_route(scopes)
            scopes[audit.ENTRY].remove(name)

    def test_measured_relations(self):
        profile = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
        for name, operators in {
            "HVWalk": ("am_mul",),
            "HVSequence": ("am_mul",),
            "HVGap": ("am_mul",),
            "HVPort": ("am_mul",),
            "hv_live": ("am_star",),
            "hv_return": ("am_star", "am_mul"),
        }.items():
            row = self.data[audit.NS + name]
            used = set(row[3 if row[1] == "definition" else 4])
            self.assertTrue({audit.JOINT + n for n in operators} <= used, name)
        for name in ("HVDelta", "HVStep", "HVGap", "HVCoefficient", "HVAt"):
            self.assertIn(profile + "IntrinsicSum", self.data[audit.NS + name][3])
        deps = audit.lock.closure(self.data, audit.NS + "hv_live")
        self.assertFalse(deps & {audit.NS + name for name in
                                 ("HMEigen", "weak_midpoint_live", "ProbeTrace", "HVFound", "HVLaw")})

    def test_coefficient_and_boundary_mutations(self):
        # These changes preserve the set of named components.
        expected = contract(self.data)
        for filename, before, after in (
            ("HVStep.lean", "IntrinsicSum Q H u a", "IntrinsicSum Q H U a"),
            ("HVSequence.lean", "NormStep Q e o s n U a Y J", "NormStep Q e o z n U a Y J"),
            ("HVStep.lean", "IntrinsicSum Q U G t", "IntrinsicSum Q H V t"),
            ("HVReturnPair.lean", "      SameRow Q y' o ∧ SameRow Q j' o", "      SameRow Q y' o"),
            ("HVReturnPair.lean", "z Φ o t x' y' j' Ψ Ω ∧\n      SameRow", "z Φ t o x' y' j' Ψ Ω ∧\n      SameRow"),
        ):
            path = audit.HERE / filename
            read = audit.Path.read_text
            original = read(path)
            self.assertEqual(original.count(before), 1)
            revised = original.replace(before, after)
            with patch.object(audit.Path, "read_text", lambda p: revised if p == path else read(p)):
                self.assertNotEqual(expected, contract(self.data))

    def test_every_comparison_path(self):
        scopes = {n: audit.lock.closure(self.data, n) for n in audit.declarations(audit.files())}
        for name, suppliers in audit.ROUTES.items():
            for supplier in suppliers:
                scope = scopes[audit.NS + name]
                scope.remove(audit.qualified(supplier))
                with self.subTest(name=name, supplier=supplier), self.assertRaisesRegex(
                        ValueError, "Missing comparison"):
                    audit.coefficient_route(scopes)
                scope.add(audit.qualified(supplier))

    def test_premature_or_external_comparisons(self):
        scopes = {n: audit.lock.closure(self.data, n) for n in audit.declarations(audit.files())}
        for name, dependency, reason in (
                ("hv_first", "Diagonal", "Construction assumes the boundary"),
                ("hv_copy", "hv_both", "Construction assumes the boundary"),
                ("hv_arithmetic", "HRSide", "Arithmetic depends on graph"),
                ("hv_arithmetic", "hv_area", "Dependent comparison"),
                ("hv_slope", "hv_both", "Dependent comparison"),
                ("hv_mass", "hr_real", "Dependent comparison"),
                ("hv_both", "hv_slope", "Dependent comparison"),
                ("hv_trace", "hv_live", "Dependent comparison"),
                ("hv_live", "ProbeTrace", "Premature spectral"),
                ("hv_live", "weak_midpoint_live", "Premature spectral"),
                ("hv_live", "HMEigen", "Premature spectral"),
                ("hv_match", "hv_live", "Dependent comparison"),
                ("hv_return", "trace_zero", "distinct-axis"),
                ("hv_return", "incidence_line", "External identification"),
                ("hv_return", "zeta_axis", "External identification")):
            scope = scopes[audit.NS + name]
            added = audit.NS + dependency
            self.assertNotIn(added, scope)
            scope.add(added)
            with self.subTest(name=name, dependency=dependency), self.assertRaisesRegex(ValueError, reason):
                audit.coefficient_route(scopes)
            scope.remove(added)

    def test_weakened_conclusions(self):
        for name, required in audit.STATEMENTS.items():
            row = self.data[audit.NS + name]
            body = row[3 if row[1] == "definition" else 4]
            old = list(body)
            for supplier in required:
                body.remove(audit.qualified(supplier))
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
