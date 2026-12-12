#!/usr/bin/env python3
"""Exercise the real Lake cache in an isolated project without mathlib.

Run explicitly with:
    python3 scripts/test_incremental_lean_checks.py --integration

Normal unittest discovery skips these tests. The fixture uses the repository's
installed Lean toolchain, creates no repository artifacts, and needs no network.
"""
from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

from lean_check_runner import AuditError, run


ROOT = Path(__file__).resolve().parents[1]
INTEGRATION = "--integration" in sys.argv
if INTEGRATION:
    sys.argv.remove("--integration")

CHECKS = [("checks/ACheck.lean", 1), ("checks/BCheck.lean", 1)]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
A_SOURCE = "namespace Source\ntheorem a : True := True.intro\nend Source\n"


@unittest.skipUnless(INTEGRATION, "enable real Lake tests with --integration")
class IncrementalLeanChecks(unittest.TestCase):
    def setUp(self):
        if shutil.which("lake") is None:
            self.skipTest("Lake is not installed")
        self.temporary = tempfile.TemporaryDirectory(prefix="lean-check-cache-")
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.write("lean-toolchain", (ROOT / "lean-toolchain").read_text())
        self.write(
            "lakefile.lean",
            'import Lake\nopen Lake DSL\n\n'
            'package auditFixture where\n'
            '  moreLeanArgs := #["-DwarningAsError=true"]\n\n'
            'lean_lib Source where\n\n'
            'lean_lib CheckSuite where\n'
            '  roots := #[`checks]\n'
            '  globs := #[.submodules `checks]\n'
            '  moreLeanArgs := #["-j1"]\n',
        )
        self.write("Source/A.lean", A_SOURCE)
        self.write(
            "Source/Mid.lean",
            "import Source.A\nnamespace Source\n"
            "theorem mid : True := a\nend Source\n",
        )
        self.write(
            "Source/B.lean",
            "namespace Source\ntheorem b : True := True.intro\nend Source\n",
        )
        self.write("Source/Unrelated.lean", "def unrelated : Nat := 0\n")
        self.write(
            "checks/ACheck.lean",
            "import Source.Mid\ntheorem aCheck : True := Source.mid\n"
            "#print axioms aCheck\n",
        )
        self.write(
            "checks/BCheck.lean",
            "import Source.B\ntheorem bCheck : True := Source.b\n"
            "#print axioms bCheck\n",
        )

    def write(self, relative, content):
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)
        return path

    def audit(self, **kwargs):
        # Keep unittest output readable while retaining failures from the runner.
        with redirect_stdout(io.StringIO()):
            return run(
                self.root,
                kwargs.pop("checks", CHECKS),
                kwargs.pop("allowed", ALLOWED),
                jobs=2,
                **kwargs,
            )

    def expect_status(self, result, a, b):
        expected = {"checks/ACheck.lean": a, "checks/BCheck.lean": b}
        self.assertEqual(result["status"], "passed")
        self.assertEqual(result["reports"], 2)
        self.assertEqual(result["checked"], [a, b].count("checked"))
        self.assertEqual(result["cached"], [a, b].count("cached"))
        self.assertEqual(len(result["results"]), 2)
        self.assertEqual(
            {item["path"]: item["status"] for item in result["results"]},
            expected,
        )
        self.assertTrue(all(item["reports"] == 1 for item in result["results"]))

    def artifact(self, name, suffix="olean"):
        return self.root / ".lake/build/lib/lean/checks" / f"{name}.{suffix}"

    def artifact_times(self):
        return {name: self.artifact(name).stat().st_mtime_ns
                for name in ("ACheck", "BCheck")}

    def test_dependency_invalidation_and_fresh(self):
        with self.subTest(stage="cold and warm"):
            self.expect_status(self.audit(), "checked", "checked")
            cold_times = self.artifact_times()
            self.expect_status(self.audit(), "cached", "cached")
            self.assertEqual(self.artifact_times(), cold_times)

        with self.subTest(stage="timestamp-only change remains cached"):
            source = self.root / "Source/A.lean"
            original = source.stat()
            os.utime(source, ns=(original.st_atime_ns,
                                 original.st_mtime_ns + 2_000_000_000))
            self.expect_status(self.audit(), "cached", "cached")
            self.assertEqual(self.artifact_times(), cold_times)

        with self.subTest(stage="transitive content change with preserved mtime"):
            original = source.stat()
            source.write_text(A_SOURCE + "def revision : Nat := 1\n")
            os.utime(source, ns=(original.st_atime_ns, original.st_mtime_ns))
            self.expect_status(self.audit(), "checked", "cached")
            changed_times = self.artifact_times()
            self.assertNotEqual(changed_times["ACheck"], cold_times["ACheck"])
            self.assertEqual(changed_times["BCheck"], cold_times["BCheck"])
            self.expect_status(self.audit(), "cached", "cached")

        with self.subTest(stage="unrelated source change remains cached"):
            self.write("Source/Unrelated.lean", "def unrelated : Nat := 1\n")
            self.expect_status(self.audit(), "cached", "cached")
            self.assertEqual(self.artifact_times(), changed_times)

        with self.subTest(stage="changed check recompiles only itself"):
            check = self.root / "checks/ACheck.lean"
            check.write_text(check.read_text() + "def localRevision : Nat := 1\n")
            self.expect_status(self.audit(), "checked", "cached")
            check_times = self.artifact_times()
            self.assertNotEqual(check_times["ACheck"], changed_times["ACheck"])
            self.assertEqual(check_times["BCheck"], changed_times["BCheck"])

        with self.subTest(stage="fresh recompiles both checks"):
            self.expect_status(self.audit(fresh=True), "checked", "checked")
            fresh_times = self.artifact_times()
            for name in fresh_times:
                self.assertNotEqual(fresh_times[name], check_times[name])
            self.expect_status(self.audit(), "cached", "cached")

    def test_imported_axiom_is_rejected(self):
        self.expect_status(self.audit(), "checked", "checked")
        before = self.artifact_times()
        self.write("Source/A.lean", "namespace Source\naxiom a : True\nend Source\n")
        with self.assertRaisesRegex(AuditError, r"Source\.a"):
            self.audit()
        self.assertEqual(self.artifact("BCheck").stat().st_mtime_ns, before["BCheck"])
        self.write("Source/A.lean", A_SOURCE)
        self.expect_status(self.audit(), "checked", "cached")
        self.expect_status(self.audit(), "cached", "cached")

    def test_compiler_argument_change_invalidates_checks(self):
        self.expect_status(self.audit(), "checked", "checked")
        self.expect_status(self.audit(), "cached", "cached")
        before = self.artifact_times()
        source_dir = self.root / ".lake/build/lib/lean/Source"
        source_times = {name: (source_dir / f"{name}.olean").stat().st_mtime_ns
                        for name in ("A", "Mid", "B")}

        config = self.root / "lakefile.lean"
        original = config.read_text()
        updated = original.replace('moreLeanArgs := #["-j1"]',
                                   'moreLeanArgs := #["-j1", "-DmaxRecDepth=1024"]')
        self.assertNotEqual(updated, original)
        config.write_text(updated)
        self.expect_status(self.audit(), "checked", "checked")
        after = self.artifact_times()
        for name in after:
            self.assertNotEqual(after[name], before[name])
            trace = json.loads(self.artifact(name, "trace").read_text())
            self.assertTrue(any("-DmaxRecDepth=1024" in entry["message"]
                                for entry in trace["log"]))
        self.assertEqual(
            {name: (source_dir / f"{name}.olean").stat().st_mtime_ns
             for name in source_times},
            source_times,
        )
        self.expect_status(self.audit(), "cached", "cached")

    def test_imported_olean_replacement_with_stale_hash_is_rejected(self):
        # Build a valid replacement for the same module, then return the source
        # and all its cached dependents to the ordinary axiom-free state.
        self.write("Source/A.lean", "namespace Source\naxiom a : True\nend Source\n")
        self.expect_status(self.audit(allowed=ALLOWED | {"Source.a"}),
                           "checked", "checked")
        source_dir = self.root / ".lake/build/lib/lean/Source"
        imported = source_dir / "A.olean"
        sidecar = source_dir / "A.olean.hash"
        replacement = imported.read_bytes()
        self.write("Source/A.lean", A_SOURCE)
        self.expect_status(self.audit(), "checked", "cached")
        clean = imported.read_bytes()
        original_hash = sidecar.read_bytes()
        original_stat = imported.stat()
        mid_time = (source_dir / "Mid.olean").stat().st_mtime_ns
        before = self.artifact_times()
        self.assertNotEqual(replacement, clean)

        # Only the physical artifact changes. Its old timestamp and .hash are
        # deliberately retained, so a timestamp/sidecar-only check would miss it.
        imported.write_bytes(replacement)
        os.utime(imported, ns=(original_stat.st_atime_ns, original_stat.st_mtime_ns))
        self.assertEqual(sidecar.read_bytes(), original_hash)
        self.assertEqual(imported.stat().st_mtime_ns, original_stat.st_mtime_ns)
        self.assertEqual((self.root / "Source/A.lean").read_text(), A_SOURCE)
        with self.assertRaisesRegex(AuditError, r"Source\.a"):
            self.audit()
        self.assertNotEqual((source_dir / "Mid.olean").stat().st_mtime_ns, mid_time)
        self.assertEqual(self.artifact("BCheck").stat().st_mtime_ns, before["BCheck"])
        self.assertFalse(self.artifact("ACheck").exists())
        self.assertEqual(
            json.loads((self.root / ".lake/check-audit/last-run.json").read_text())["status"],
            "failed",
        )

        # Restoring the known clean artifact must repair the audit even though
        # Lake's sidecar now describes the rejected replacement.
        imported.write_bytes(clean)
        os.utime(imported, ns=(original_stat.st_atime_ns, original_stat.st_mtime_ns))
        self.expect_status(self.audit(), "checked", "cached")
        self.expect_status(self.audit(), "cached", "cached")

    def test_imported_sorry_is_rejected(self):
        self.expect_status(self.audit(), "checked", "checked")
        # Suppress the source warning locally so the audit must reject the actual
        # transitive sorryAx dependency, rather than merely a compiler warning.
        self.write(
            "Source/A.lean",
            "set_option warn.sorry false\nnamespace Source\n"
            "theorem a : True := by sorry\nend Source\n",
        )
        with self.assertRaisesRegex(AuditError, r"sorryAx"):
            self.audit()

    def test_expected_report_count_is_rechecked_on_cache_hit(self):
        self.expect_status(self.audit(), "checked", "checked")
        with self.assertRaises(AuditError):
            self.audit(checks=[("checks/ACheck.lean", 2), CHECKS[1]])
        self.expect_status(self.audit(), "checked", "cached")

    def test_axiom_policy_is_rechecked_on_cache_hit(self):
        self.write(
            "Source/A.lean",
            "namespace Source\naxiom a : True\nend Source\n",
        )
        permissive = ALLOWED | {"Source.a"}
        self.expect_status(self.audit(allowed=permissive), "checked", "checked")
        self.expect_status(self.audit(allowed=permissive), "cached", "cached")
        with self.assertRaisesRegex(AuditError, r"Source\.a"):
            self.audit()

    def test_missing_cached_axiom_report_is_rejected_and_rebuilt(self):
        self.expect_status(self.audit(), "checked", "checked")
        trace_path = self.artifact("ACheck", "trace")
        trace = json.loads(trace_path.read_text())
        original_logs = trace["log"]
        trace["log"] = [entry for entry in original_logs
                        if "does not depend on any axioms" not in entry["message"]
                        and "depends on axioms:" not in entry["message"]]
        self.assertLess(len(trace["log"]), len(original_logs))
        trace_path.write_text(json.dumps(trace))
        with self.assertRaises(AuditError):
            self.audit()
        self.expect_status(self.audit(), "checked", "cached")
        self.expect_status(self.audit(), "cached", "cached")


if __name__ == "__main__":
    unittest.main(verbosity=2)
