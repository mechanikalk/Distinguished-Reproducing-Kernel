"""Fresh same-collector audit binding all import sidecar presence and hashes."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

A = Path(__file__).resolve().parent
M = A.parent
J = M.parent
P = M / "fixed-audit-code3"
B = M / "fixed-build-3"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
def write(p, value):
    assert not p.exists(), p
    p.write_text(json.dumps(value, indent=2) + "\n")

assert not (A / "inputs.json").exists()
br = read(B / "result.json")
assert br["exit_code"] == 0 and br["bound_inputs_unchanged"]
assert br["inputs_sha256"] == sha(B / "inputs.json")
source = M / "NativeJointSpecificationSolutionMembership.lean"
assert br["source_sha256"] == sha(source)
assert br["artifact_sha256"] == sha(source.with_suffix(".olean"))
pr = read(P / "result.json")
assert pr["status"] == "passed" and pr["inputs_sha256"] == sha(P / "inputs.json")
files = dict(read(P / "inputs.json")["files"])
assert all(sha(Path(p)) == h for p, h in files.items())
lp = (B / "LEAN_PATH").read_text().strip()
assert lp == read(P / "inputs.json")["LEAN_PATH"]
assert (P / "Audit.lean").read_text().replace(str(P), str(A)) == (A / "Audit.lean").read_text()
probe = read(P / "imported-modules.json")
assert len(probe) == len(set(probe))
resolved_probe = read(P / "resolved-import-artifacts.json")
assert not resolved_probe["missing"]
rows = {row["module"]: row for row in resolved_probe["rows"]}
assert set(rows) == set(probe)
sidecars = []
for name in probe:
    rel = name.replace(".", "/") + ".olean"
    art = next(Path(h) / rel for h in lp.split(":") if (Path(h) / rel).is_file())
    assert str(art) == rows[name]["artifact"]
    assert sha(art) == rows[name]["sha256"] == files[str(art)]
    for ext in [".olean.private", ".olean.server", ".ilean", ".ir"]:
        p = art.with_suffix(ext)
        item = {"module": name, "path": str(p), "exists": p.is_file()}
        if item["exists"]:
            item["sha256"] = sha(p)
            files[str(p)] = item["sha256"]
        sidecars.append(item)
write(A / "import-sidecars.json", sidecars)
environment = Path("/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/src/lean/Lean/Environment.lean")
for p in [A / "Audit.lean", A / "prepare.py", A / "run.py", A / "check_routes.py",
          A / "collector-provenance.json", A / "import-sidecars.json", environment,
          P / "result.json", P / "inputs.json", P / "imported-modules.json",
          P / "resolved-import-artifacts.json", P / "summary.json"]:
    files[str(p)] = sha(p)
exports = ["full-graph.json", "compiled-inventory.json", "owned-axioms.json",
           "owned-expression-fingerprints.json", "imported-drk-theorem-inventory.json",
           "imported-modules.json"]
for name in exports:
    files[str(P / name)] = sha(P / name)
cmd = ["/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean",
       "-DwarningAsError=true", "-s", "65536", str(A / "Audit.lean")]
write(A / "inputs.json", {"files": files, "command": cmd, "LEAN_PATH": lp,
    "membership_build": str(B),
    "scope": "Same compiled fixed membership, all TYPE/BODY/inductive closures and builtin/memo axiom equality."
        " Every selected imported primary artifact and all four sidecar locations are bound, including absence."
        " Source admission, history laws and semantic foundations remain explicit."})
start = time.monotonic()
with (A / "output.log").open("x") as f:
    proc = subprocess.run(cmd, cwd=M, env={**os.environ, "LEAN_PATH": lp}, stdout=f, stderr=subprocess.STDOUT)
unchanged = all(sha(Path(p)) == h for p, h in files.items())
actual = read(A / "imported-modules.json") if (A / "imported-modules.json").exists() else []
resolved, missing = [], []
for name in actual:
    rel = name.replace(".", "/") + ".olean"
    p = next((Path(h) / rel for h in lp.split(":") if (Path(h) / rel).is_file()), None)
    if p is None or str(p) not in files:
        missing.append({"module": name, "artifact": str(p)})
    else:
        resolved.append({"module": name, "artifact": str(p), "sha256": files[str(p)]})
same = set(actual) == set(probe) and len(actual) == len(probe)
sidecars_unchanged = all(Path(r["path"]).is_file() == r["exists"] and
    (not r["exists"] or sha(Path(r["path"])) == r["sha256"]) for r in sidecars)
comparison = {name: {"prior_sha256": sha(P / name),
    "fresh_sha256": sha(A / name) if (A / name).is_file() else None,
    "equal": (A / name).is_file() and sha(P / name) == sha(A / name)} for name in exports}
exports_equal = all(row["equal"] for row in comparison.values())
write(A / "unchanged-code3-exports.json", comparison)
write(A / "resolved-import-artifacts.json", {"rows": resolved, "missing": missing})
result = {"status": "passed" if proc.returncode == 0 and unchanged and not missing and same
    and sidecars_unchanged and exports_equal else "failed",
    "exit_code": proc.returncode, "seconds": time.monotonic() - start,
    "inputs_sha256": sha(A / "inputs.json"), "command": cmd,
    "bound_sources_artifacts_unchanged": unchanged,
    "all_actual_import_artifacts_bound": not missing, "actual_imported_modules": len(actual),
    "prior_and_actual_import_sets_equal": same,
    "import_sidecar_present_count": sum(r["exists"] for r in sidecars),
    "import_sidecar_absent_count": sum(not r["exists"] for r in sidecars),
    "all_import_sidecars_presence_and_hashes_unchanged": sidecars_unchanged,
    "all_six_prior_collector_exports_byte_identical": exports_equal}
write(A / "result.json", result)
print(json.dumps(result), flush=True)
print((A / "output.log").read_text()[-8000:], flush=True)
sys.exit(0 if result["status"] == "passed" else 1)
