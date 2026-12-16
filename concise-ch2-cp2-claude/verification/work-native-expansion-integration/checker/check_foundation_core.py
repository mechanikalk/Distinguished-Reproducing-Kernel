#!/usr/bin/env python3
"""Compile and audit the local constructive modules without Lake or Mathlib.

Sources are copied into an isolated temporary module tree. Every public,
private and generated declaration owned by those modules is inventoried from the
checked Lean environment and must have no declared axiom dependencies.
"""

from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

from check_concise import AuditError, source_code

ROOT = Path(__file__).resolve().parents[1]
REPORTS = ROOT / "verification"
MODULES = ['Concise.CompactCubicCore',
 'Concise.PolynomialSemanticsCore',
 'Concise.CubicCheckerCore',
 'Concise.ProductCertificateCore',
 'Concise.IncidenceCertificateCore',
 'Concise.IncidenceNegSubCore',
 'Concise.IncidenceReciprocalCore',
 'Concise.ProjectionCoefficientCore',
 'Concise.PowerCertificateCore',
 'Concise.OptionLeafCore',
 'Concise.ProjectorCertificateCore',
 'Concise.NativeGeometryCore',
 'Concise.NativeQuadranceCore',
 'Concise.NativeGeometryCodecs',
 'Concise.NativeIdealCore',
 'Concise.NativeUniquePairCore',
 'Concise.NativeUniquePairCodecs',
 'Concise.NativeCompanionCore',
 'Concise.NativeEqualityCore',
 'Concise.NativeEqualityProblemCore',
 'Concise.NativeKernelReturnCore',
 'Concise.NativeKernelReturnProblemCore',
 'Concise.NativeFrameKernelCore',
 'Concise.NativeEqualityCodecs',
 'Concise.NativeAdjointKernelCore',
 'Concise.NativeFiniteSumCore',
 'Concise.NativeExpansionCore',
 'Concise.NativeFiniteSumCodecs']


def run(command, cwd, env, log):
    log.write("$ " + " ".join(command) + "\n")
    log.flush()
    proc = subprocess.run(command, cwd=cwd, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write(proc.stdout + "\n")
    log.flush()
    if proc.returncode or re.search(r"\bwarning:", proc.stdout, re.I):
        raise AuditError(f"Direct Lean command failed: {' '.join(command)}")
    return proc.stdout


def audit(result, log):
    lean = shutil.which("lean")
    if not lean:
        raise AuditError("lean executable not found")
    pinned = (ROOT / "lean-toolchain").read_text().strip()
    match = re.fullmatch(r"leanprover/lean4:v(\d+\.\d+\.\d+)", pinned)
    if not match:
        raise AuditError("Unsupported pinned toolchain")
    source_bytes = {}
    allowed = {"Init"}
    for module in MODULES:
        relative = module.replace(".", "/") + ".lean"
        data = (ROOT / relative).read_bytes()
        code = source_code(data.decode())
        imports = re.findall(r"^\s*import\s+([^\n]+)$", code, re.M)
        if not imports or any(i.strip() not in allowed for i in imports):
            raise AuditError(f"Unexpected import in foundation module {relative}")
        if len(imports) != len(re.findall(r"\bimport\b", code)):
            raise AuditError(f"Unparsed import in {relative}")
        if re.search(r"\b(sorry|admit|axiom|opaque|native_decide|unsafe|run_tac|run_cmd|macro|elab|syntax)\b", code):
            raise AuditError(f"Disallowed proof escape in {relative}")
        if re.search(r"^\s*#", code, re.M):
            raise AuditError(f"Unexpected command in {relative}")
        source_bytes[relative] = data
        allowed.add(module)
    result["source_sha256"] = {p: hashlib.sha256(b).hexdigest() for p, b in source_bytes.items()}
    raw = REPORTS / "foundation-core-axioms.json"
    raw.unlink(missing_ok=True)
    with tempfile.TemporaryDirectory(prefix="foundation-core-", dir=REPORTS) as tmp:
        build = Path(tmp)
        (build / "lean-toolchain").write_text(pinned + "\n")
        env = dict(os.environ, LEAN_PATH=str(build), LEAN_SRC_PATH="",
                   FOUNDATION_AUDIT_OUTPUT=str(raw))
        version = run([lean, "--version"], build, env, log).strip()
        if not re.search(r"\bversion " + re.escape(match[1]) + r"(?:,|\s|\))", version):
            raise AuditError(f"Lean version does not match {pinned}: {version}")
        result["toolchain"] = pinned
        result["lean_version"] = version
        for relative, data in source_bytes.items():
            source = build / relative
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(data)
            output = str(Path(relative).with_suffix(".olean"))
            run([lean, "-DwarningAsError=true", "-o", output, relative], build, env, log)
        modules = ", ".join(json.dumps(m) for m in MODULES)
        inventory = "\n".join("import " + m for m in MODULES) + "\nimport Lean\n\n"
        inventory += """open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules : Array String := #[MODULES]
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx]!.toString
    unless modules.contains owner do continue
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | .quotInfo _ => "quotient"
    let axioms ← collectAxioms name
    rows := rows.push (Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner),
      ("kind", toJson kind), ("axioms", toJson (axioms.map Name.toString))])
  let some path ← IO.getEnv "FOUNDATION_AUDIT_OUTPUT" | throwError "Missing audit output"
  IO.FS.writeFile path (Json.pretty (toJson rows))
  logInfo m!"Audited {rows.size} foundation-core declarations"
""".replace("MODULES", modules)
        (build / "Inventory.lean").write_text(inventory)
        run([lean, "-DwarningAsError=true", "Inventory.lean"], build, env, log)
    rows = json.loads(raw.read_text())
    names = [row["name"] for row in rows]
    if not names or len(set(names)) != len(names):
        raise AuditError("Empty or duplicate checked declaration inventory")
    if {row["module"] for row in rows} != set(MODULES):
        raise AuditError("Missing foundation module in compiled inventory")
    if any(row["axioms"] for row in rows):
        bad = [row for row in rows if row["axioms"]]
        raise AuditError(f"Foundation declaration axiom dependencies: {bad}")
    for relative, data in source_bytes.items():
        if (ROOT / relative).read_bytes() != data:
            raise AuditError("Foundation source changed during verification")
    result["declaration_count"] = len(rows)
    result["theorem_count"] = sum(row["kind"] == "theorem" for row in rows)
    result["module_counts"] = {
        m: {"declarations": sum(row["module"] == m for row in rows),
            "theorems": sum(row["module"] == m and row["kind"] == "theorem" for row in rows)}
        for m in MODULES}
    result["axiom_union"] = []
    result["scope"] = "Every compiled declaration owned by the listed modules, including definitions, constructors, private and generated declarations; direct pinned Lean with no Mathlib/Lake; Lean kernel rules remain trusted."


def main():
    REPORTS.mkdir(exist_ok=True)
    result = {"status": "failed", "time_utc": datetime.now(timezone.utc).isoformat()}
    try:
        with (REPORTS / "foundation-core-audit.log").open("w") as log:
            audit(result, log)
        result["status"] = "passed"
    except (AuditError, OSError, ValueError, KeyError) as error:
        result["error"] = str(error)
    (REPORTS / "foundation-core-audit.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
    return 0 if result["status"] == "passed" else 1


if __name__ == "__main__":
    sys.exit(main())
