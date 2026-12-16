"""Run only after a strict current fixed-membership build: run.py ATTEMPT."""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys, time

A = Path(__file__).resolve().parent
M = A.parent
J = M.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
attempt, = sys.argv[1:]
assert re.fullmatch(r"[A-Za-z0-9-]+", attempt)
B = M / attempt
br = read(B / "result.json")
assert br["exit_code"] == 0 and br["bound_inputs_unchanged"]
assert br["inputs_sha256"] == sha(B / "inputs.json")
source = M / "NativeJointSpecificationSolutionMembership.lean"
assert br["source_sha256"] == sha(source)
assert br["artifact_sha256"] == sha(source.with_suffix(".olean"))
files = dict(read(B / "inputs.json")["files"])
for p, h in files.items():
    assert sha(Path(p)) == h, p
for p in [source, source.with_suffix(".olean"), A / "Audit.lean", A / "prepare.py",
          A / "run.py", A / "collector-provenance.json", B / "result.json", B / "inputs.json",
          J / "membership-checkpoint/manifest.json", J / "membership-audit/context-sets.json"]:
    files[str(p)] = sha(p)
lp = (B / "LEAN_PATH").read_text().strip()
cmd = ["/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean",
       "-DwarningAsError=true", "-s", "65536", str(A / "Audit.lean")]
assert not (A / "inputs.json").exists()
(A / "inputs.json").write_text(json.dumps({"files": files, "command": cmd, "LEAN_PATH": lp,
    "membership_build": str(B), "scope": "Fixed member only; source admission contexts remain explicit."}, indent=2) + "\n")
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
(A / "resolved-import-artifacts.json").write_text(json.dumps({"rows": resolved, "missing": missing}, indent=2) + "\n")
result = {"status": "passed" if proc.returncode == 0 and unchanged and not missing else "failed",
    "exit_code": proc.returncode, "seconds": time.monotonic() - start,
    "inputs_sha256": sha(A / "inputs.json"), "command": cmd,
    "bound_sources_artifacts_unchanged": unchanged,
    "all_actual_import_artifacts_bound": not missing, "actual_imported_modules": len(actual)}
(A / "result.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result), flush=True)
print((A / "output.log").read_text()[-12000:], flush=True)
sys.exit(0 if result["status"] == "passed" else 1)
