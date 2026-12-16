#!/usr/bin/env python3
"""Check the cubic core directly with pinned Lean, without Lake or Mathlib.

The exact core source is compiled first, then compiled again with freshly
generated axiom queries. Both public and private source theorem declarations
must have empty declared-axiom sets. Lean's kernel and type theory remain trusted.
"""

from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import fcntl
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

from check_concise import AuditError, source_code


ROOT = Path(__file__).resolve().parents[1]
REPORTS = ROOT / "verification"
SOURCE = ROOT / "Concise/CompactCubicCore.lean"
NAMESPACE = "Concise.CompactCubicCore"


def inventory(source):
    """Fail closed if the simple, single-namespace source format changes."""
    code = source_code(source)
    imports = re.findall(r"^\s*import\s+([^\n]+)$", code, re.M)
    if [i.strip() for i in imports] != ["Init"] or len(re.findall(r"\bimport\b", code)) != 1:
        raise AuditError("Cubic core must import only Init")
    namespaces = re.findall(r"^\s*namespace\s+(\S+)\s*$", code, re.M)
    ends = re.findall(r"^\s*end(?:\s+([^\n]+))?\s*$", code, re.M)
    if namespaces != [NAMESPACE] or [e.strip() for e in ends] != [NAMESPACE]:
        raise AuditError("Expected one explicitly closed CompactCubicCore namespace")
    bad = re.search(r"\b(sorry|admit|axiom|opaque|native_decide|unsafe|run_tac|run_cmd|macro|elab|syntax)\b", code)
    if bad or re.search(r"^\s*#", code, re.M):
        raise AuditError("Core source contains a disallowed axiom, proof escape, or metaprogramming command")
    declarations = re.findall(
        r"^\s*(?:(private|protected)\s+)?(?:theorem|lemma)\s+([\w']+)\b", code, re.M)
    if not declarations or len(declarations) != len(re.findall(r"\b(?:theorem|lemma)\b", code)):
        raise AuditError("Theorem parser does not account for every source theorem declaration")
    rows = [{"name": f"{NAMESPACE}.{name}", "private": modifier == "private"}
            for modifier, name in declarations]
    if len({row["name"] for row in rows}) != len(rows):
        raise AuditError("Duplicate theorem declarations")
    return rows


def run(command, log):
    environment = dict(os.environ, LEAN_PATH="", LEAN_SRC_PATH="")
    log.write("$ " + " ".join(command) + "\n")
    log.flush()
    result = subprocess.run(command, cwd=ROOT, env=environment, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    log.write(result.stdout + "\n")
    log.flush()
    if result.returncode:
        raise AuditError(f"Direct Lean command failed ({result.returncode}): {' '.join(command)}")
    if re.search(r"\bwarning:", result.stdout, re.I):
        raise AuditError("Direct Lean compiler emitted a warning")
    return result.stdout


def audit(result, log):
    source_bytes = SOURCE.read_bytes()
    source = source_bytes.decode("utf-8")
    rows = inventory(source)
    result["source"] = str(SOURCE.relative_to(ROOT))
    result["source_sha256"] = hashlib.sha256(source_bytes).hexdigest()
    result["imports"] = ["Init"]
    result["theorems"] = rows
    pinned = (ROOT / "lean-toolchain").read_text().strip()
    match = re.fullmatch(r"leanprover/lean4:v(\d+\.\d+\.\d+)", pinned)
    if not match:
        raise AuditError(f"Unsupported pinned toolchain format: {pinned}")
    lean = shutil.which("lean")
    if not lean:
        raise AuditError("lean executable not found on PATH")
    version = run([lean, "--version"], log).strip()
    if not re.search(r"\bversion " + re.escape(match[1]) + r"(?:,|\s|\))", version):
        raise AuditError(f"Installed Lean does not match {pinned}: {version}")
    result["toolchain"] = pinned
    result["lean_version"] = version
    result["lean_command"] = lean
    run([lean, "-DwarningAsError=true", str(SOURCE)], log)
    generated = REPORTS / "CompactCubicCoreStandalone.lean"
    generated.write_text(source + "\n\n" + "".join(f"#print axioms {row['name']}\n" for row in rows))
    output = run([lean, "-DwarningAsError=true", str(generated)], log)
    reports = re.findall(
        r"'([^\n]+?)' (does not depend on any axioms|depends on axioms:\s*\[[^\]]*\])",
        output, re.S)
    parsed = []
    actual_names = {}
    for reported, text in reports:
        candidates = [row["name"] for row in rows if reported == row["name"] or
                      (row["private"] and reported.startswith("_private.") and
                       reported.endswith("." + row["name"]))]
        if len(candidates) != 1:
            raise AuditError(f"Unexpected axiom report declaration: {reported}")
        name = candidates[0]
        parsed.append(name)
        actual_names[name] = reported
        if text != "does not depend on any axioms":
            raise AuditError(f"Core theorem has declared axiom dependencies: {name}: {text}")
    if Counter(parsed) != Counter(row["name"] for row in rows) or "sorryAx" in output:
        raise AuditError("Core axiom report count/names do not match source theorem inventory")
    if SOURCE.read_bytes() != source_bytes:
        raise AuditError("Cubic core source changed during verification")
    result["theorem_count"] = len(rows)
    result["public_theorem_count"] = sum(not row["private"] for row in rows)
    result["private_theorem_count"] = sum(row["private"] for row in rows)
    result["axiom_union"] = []
    result["actual_report_names"] = actual_names
    result["scope"] = "Every public/private source theorem; direct pinned Lean; Init only; " \
                      "empty declared-axiom sets, with Lean kernel/type theory still trusted"


def main():
    REPORTS.mkdir(exist_ok=True)
    result = {"status": "failed", "time_utc": datetime.now(timezone.utc).isoformat()}
    try:
        with (REPORTS / ".cubic-core-audit.lock").open("w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            with (REPORTS / "cubic-core-audit.log").open("w") as log:
                audit(result, log)
            result["status"] = "passed"
    except (AuditError, OSError, ValueError) as error:
        result["error"] = str(error)
    temporary = REPORTS / "cubic-core-audit.json.tmp"
    temporary.write_text(json.dumps(result, indent=2) + "\n")
    temporary.replace(REPORTS / "cubic-core-audit.json")
    print(json.dumps({key: result[key] for key in
                      ("status", "theorem_count", "public_theorem_count", "private_theorem_count",
                       "axiom_union", "error") if key in result}))
    return 0 if result["status"] == "passed" else 1


if __name__ == "__main__":
    sys.exit(main())
