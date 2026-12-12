"""Build the fixed membership instance only after a current strict Code build.

Usage: python3 build_fixed.py CODE_BUILD_DIRECTORY ATTEMPT
No prerequisite is compiled, weakened, or synthesized by this helper.
"""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys, time

D = Path(__file__).resolve().parent
J = D.parent
R = J.parents[1]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
code_attempt, attempt = sys.argv[1:]
assert re.fullmatch(r"[A-Za-z0-9-]+", code_attempt)
assert re.fullmatch(r"[A-Za-z0-9-]+", attempt)
C = J / "joint-proof" / code_attempt
cr = read(C / "result.json")
assert cr["exit_code"] == 0 and cr["bound_inputs_unchanged"]
assert cr["inputs_sha256"] == sha(C / "inputs.json")
code = J / "joint-proof/NativeJointSpecificationCode.lean"
assert cr["source_sha256"] == sha(code)
assert cr["artifact_sha256"] == sha(code.with_suffix(".olean"))
cpins = read(C / "inputs.json")
cpins = cpins.get("files", cpins)
for p, h in cpins.items():
    assert sha(Path(p)) == h, f"Code input changed: {p}"

# Do not promote the pending source until all acceptance prerequisites pass.
pending = D / "pending-fixed/NativeJointSpecificationSolutionMembership.lean"
source = D / pending.name
contents = pending.read_text().replace(
    "Pending concrete instance. This module must not be promoted or counted as\n"
    "compiled until the complete raw joint certificate has kernel acceptance.",
    "Concrete checked-certificate instance. The supplied source admission and\n"
    "the complex scalar interpretation remain explicit prerequisites.")
if source.exists():
    assert source.read_text() == contents, "Refusing to replace a different fixed source"
else:
    source.write_text(contents)
artifact = source.with_suffix(".olean")
B = D / attempt
B.mkdir()

base = (D / "arbitrary-target-build-2/LEAN_PATH").read_text().strip().split(":")
extra = [J / "compositional-accepted/candidate", J / "compositional-checker",
         J / "proof-expansion", J / "structural-checker", J / "codec-dependencies"]
folders = list(dict.fromkeys([D, *extra, *map(Path, base),
    *map(Path, (C / "LEAN_PATH").read_text().strip().split(":"))]))
assert all("/fpl/v2" not in str(p) for p in folders)
private = {p for p in folders if p == J or p.parent == J}
private.add(J / "compositional-accepted/candidate")
cohort_path = J / "compositional-accepted/cohort.json"
assert sha(cohort_path) == "68d42a61aa97e479fcb9efc806a119c368ac71f8da01891e96d64e00229b42e9"
cohort = read(cohort_path)
assert len(cohort["audit_modules"]) == 39
files = {}
for p, h in cohort["bound_files"].items():
    assert sha(Path(p)) == h, f"Compositional cohort input changed: {p}"
    files[p] = h
for p in [cohort_path, J / "compositional-checker/source-cohort.json"]:
    files[str(p)] = sha(p)
resolved = {}
for home in folders:
    artifacts = home.glob("*.olean") if home in private else home.rglob("*.olean")
    for p in sorted(artifacts):
        rel = str(p.relative_to(home))
        if rel in resolved:
            continue
        resolved[rel] = str(p)
        for q in [p, Path(str(p) + ".private"), Path(str(p) + ".server"), p.with_suffix(".lean")]:
            if q.is_file():
                files[str(q)] = sha(q)
for p in [Path(__file__), source, pending, C / "result.json", C / "inputs.json"]:
    files[str(p)] = sha(p)
lean = Path("/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean")
files[str(lean)] = sha(lean)
for ext in [".olean", ".olean.private", ".olean.server"]:
    files.pop(str(source.with_suffix(ext)), None)
lp = ":".join(map(str, folders))
cmd = [str(lean), "-DwarningAsError=true", "-R", str(D), "-o", str(artifact), str(source)]
inputs = {"files": files, "resolved_primary_artifacts": resolved, "command": cmd,
    "code_build": str(C), "compositional_cohort_sha256": sha(cohort_path), "scope": "Fixed certificate membership; original source admission retained."}
(B / "source.lean").write_bytes(source.read_bytes())
(B / "helper.py").write_bytes(Path(__file__).read_bytes())
(B / "LEAN_PATH").write_text(lp + "\n")
(B / "inputs.json").write_text(json.dumps(inputs, indent=2) + "\n")
start = time.monotonic()
with (B / "compile.log").open("x") as f:
    proc = subprocess.run(cmd, cwd=D, env={**os.environ, "LEAN_PATH": lp}, stdout=f, stderr=subprocess.STDOUT)
unchanged = all(sha(Path(p)) == h for p, h in files.items())
result = {"exit_code": proc.returncode, "seconds": time.monotonic() - start, "command": cmd,
    "inputs_sha256": sha(B / "inputs.json"), "bound_inputs_unchanged": unchanged,
    "source_sha256": sha(source), "code_build_result_sha256": sha(C / "result.json")}
if proc.returncode == 0:
    result["artifact_sha256"] = sha(artifact)
(B / "result.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result), flush=True)
print((B / "compile.log").read_text()[-12000:], flush=True)
sys.exit(0 if proc.returncode == 0 and unchanged else 1)
