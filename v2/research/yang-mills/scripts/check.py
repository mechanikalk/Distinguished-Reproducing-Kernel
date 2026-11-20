#!/usr/bin/env python3
"""Verify the isolated source snapshot, build and audit the declared theorem roots."""
from pathlib import Path
from datetime import datetime
from zoneinfo import ZoneInfo
import hashlib
import json
import os
import re
import subprocess
import time
import premises

if not __debug__:
    raise RuntimeError("Run the verification without Python optimization (-O/PYTHONOPTIMIZE).")

ROOT = Path(__file__).resolve().parents[1]
VERIFY = ROOT / "verification"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_snapshot():
    data = json.loads((ROOT / "docs/source-manifest.json").read_text())
    for entry in data["files"]:
        path = ROOT / entry["path"]
        assert path.resolve().is_relative_to(ROOT), f"Snapshot outside module: {path}"
        assert path.is_file() and not path.is_symlink(), entry["path"]
        assert digest(path) == entry["sha256"], f"Changed snapshot: {entry['path']}"
    return len(data["files"])


def verify_isolation():
    """Check write destinations before invoking Lake or creating verification files."""
    assert ROOT.parent.name == "research" and ROOT.parent.parent.name == "v2", ROOT
    for rel in ["upstream", "YangMills", "checks", "verification", ".lake",
                ".lake/packages", ".lake/build", "output", "tmp"]:
        path = ROOT / rel
        assert not path.is_symlink() and path.resolve().is_relative_to(ROOT), path
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    assert manifest["name"] == "yang_mills"
    assert manifest["packagesDir"] == ".lake/packages"
    assert manifest["lakeDir"] == ".lake"
    for package in manifest["packages"]:
        path = ROOT / manifest["packagesDir"] / package["name"]
        for local in [path, path / ".lake", path / ".lake/build"]:
            assert not local.is_symlink() and local.resolve().is_relative_to(ROOT), local


def verify_v2_basis():
    """Enforce v2 provenance; report live drift without changing pinned sources."""
    data = json.loads((ROOT / "docs/source-manifest.json").read_text())
    origin = Path(data["workspace"]["v2_root"]).resolve()
    assert origin == ROOT.parent.parent, f"Different v2 checkout: {origin}"
    supplier = (origin / data["workspace"]["lean_supplier"]).resolve()
    assert origin.name == "v2" and supplier.is_relative_to(origin), supplier
    assert ROOT.relative_to(ROOT.parent.parent).as_posix() == data["workspace"]["module"]
    sources = [e for e in data["files"] if e["path"].endswith(".lean")]
    drift = []
    for entry in sources:
        source = Path(entry["source"]).resolve()
        assert source.is_relative_to(supplier), f"Non-v2 Lean origin: {source}"
        if not source.is_file() or digest(source) != entry["sha256"]:
            drift.append(str(source))
    return {"supplier": str(supplier), "lean_files": len(sources),
            "all_origins_inside_v2": True, "current_supplier_matches": not drift,
            "current_supplier_drift": drift}


def main():
    start = time.monotonic()
    started_at = datetime.now(ZoneInfo("America/Chicago"))
    verify_isolation()
    VERIFY.mkdir(exist_ok=True)
    (VERIFY / "result.json").write_text(json.dumps({
        "status": "running", "started_at": started_at.isoformat(),
        "project_root": str(ROOT)}, indent=2) + "\n")
    v2_basis = verify_v2_basis()
    snapshot_count = verify_snapshot()
    new_files = [ROOT / "YangMills.lean", *sorted((ROOT / "YangMills").rglob("*.lean"))]
    for path in new_files:
        # Check source tokens in addition to the transitive kernel axiom reports.
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", path.read_text()), path
    env = os.environ.copy()
    for key in ["LEAN_PATH", "LEAN_SRC_PATH"]:
        env.pop(key, None)
    lean_path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT,
                              env=env, text=True, capture_output=True, check=True)
    prefix = subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=ROOT,
                            env=env, text=True, capture_output=True, check=True)
    # Lean's installed standard library is read-only compiler input, not a
    # source checkout or a project build destination.
    toolchain_library = (Path(prefix.stdout.strip()) / "lib/lean").resolve()
    for entry in lean_path.stdout.strip().split(os.pathsep):
        if entry:
            path = Path(entry)
            if not path.is_absolute():
                path = ROOT / path
            resolved = path.resolve()
            assert (resolved.is_relative_to(ROOT) or resolved == toolchain_library), \
                f"External project Lean build path: {path}"
    log = subprocess.run(["lake", "build", "YangMills", "+checks.All", "+checks.NoPremiseContracts"], cwd=ROOT, env=env,
                         text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (VERIFY / "build.log").write_text(log.stdout)
    if log.returncode:
        print(log.stdout[-12000:])
        raise SystemExit(log.returncode)
    audit = subprocess.run(["lake", "env", "lean", "checks/All.lean"], cwd=ROOT, env=env,
                           text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (VERIFY / "axioms.log").write_text(audit.stdout)
    if audit.returncode:
        print(audit.stdout[-12000:])
        raise SystemExit(audit.returncode)
    names = re.findall(r"^#print axioms (\S+)", (ROOT / "checks/All.lean").read_text(), re.M)
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", audit.stdout)
    none = re.findall(r"'([^']+)' does not depend on any axioms", audit.stdout)
    found = {name for name, _ in reports} | set(none)
    assert found == set(names), ("Missing/extra axiom reports", set(names) ^ found)
    for name, axioms in reports:
        used = {a.strip() for a in axioms.split(",") if a.strip()}
        assert used <= ALLOWED, (name, used - ALLOWED)
    premise_audit = subprocess.run(["lake", "env", "lean", "scripts/PremiseAudit.lean"],
                                  cwd=ROOT, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (VERIFY / "premises.log").write_text(premise_audit.stdout)
    if premise_audit.returncode:
        print(premise_audit.stdout[-12000:])
        raise SystemExit(premise_audit.returncode)
    premise_result = premises.verify(ROOT, names, ALLOWED)
    verify_snapshot()
    verify_isolation()
    result = {
        "status": "passed", "date": started_at.date().isoformat(),
        "started_at": started_at.isoformat(), "project_root": str(ROOT),
        "seconds": round(time.monotonic()-start, 3),
        "v2_basis": v2_basis, "build_isolation": "verified before and after build",
        "toolchain_library": str(toolchain_library),
        "snapshot_files_verified": snapshot_count,
        "axiom_reports": len(names),
        "new_theorem_reports": sum(n.startswith("YangMills.") for n in names),
        "premise_audit": premise_result,
        "allowed_axioms": sorted(ALLOWED),
        "theorems": names,
        "new_source_hashes": {str(p.relative_to(ROOT)): digest(p) for p in new_files},
        "audit_source_hashes": {str(p.relative_to(ROOT)): digest(p) for p in
            [ROOT / "checks/All.lean", ROOT / "checks/NoPremiseContracts.lean",
             ROOT / "checks/premise-contract.json", ROOT / "scripts/check.py",
             ROOT / "scripts/premises.py", ROOT / "scripts/PremiseAudit.lean"]},
        "scope": "Finite native rate and radial coercivity; selected upstream theorem paths. No continuum Yang--Mills theorem.",
    }
    (VERIFY / "result.json").write_text(json.dumps(result, indent=2)+"\n")
    print(f"PASS: {len(names)} theorem types and axiom reports; {premise_result['typed_contracts']} premise contracts; "
          f"{snapshot_count} frozen source files verified.")


if __name__ == "__main__":
    try:
        main()
    except BaseException as error:
        # Never leave a previous successful result looking like this run's
        # result. Recheck the write destination before recording a failure.
        try:
            verify_isolation()
            VERIFY.mkdir(exist_ok=True)
            (VERIFY / "result.json").write_text(json.dumps({
                "status": "failed", "failed_at": datetime.now(ZoneInfo("America/Chicago")).isoformat(),
                "project_root": str(ROOT), "error": f"{type(error).__name__}: {error}"
            }, indent=2) + "\n")
        except Exception:
            pass
        raise
