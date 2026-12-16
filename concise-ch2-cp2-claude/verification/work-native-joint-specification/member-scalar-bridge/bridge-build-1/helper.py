"""Strict isolated build; no prerequisite module is modified or rebuilt."""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys, time

D = Path(__file__).resolve().parent
J = D.parent
R = J.parents[1]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
module, attempt = sys.argv[1:]
assert module in {"NativeJointMemberScalarConclusions", "NativeJointMemberScalarBridge"}
assert re.fullmatch(r"[A-Za-z0-9-]+", attempt)
source = D / (module + ".lean")
artifact = source.with_suffix(".olean")
base = (J / "membership/arbitrary-target-build-2/LEAN_PATH").read_text().strip().split(":")
folders = list(dict.fromkeys([D, J / "reflection-certificate", J / "scalar-reconstruction", J / "operator-cubic",
    J / "operator-certificate", J / "quarter-turn-certificate",
    *map(Path, base)]))
assert all("/fpl/v2" not in str(p) for p in folders)
private = {p for p in folders if p == J or p.parent == J}
files = {str(Path(__file__)): sha(Path(__file__)), str(source): sha(source)}
resolved, sidecars = {}, []
for home in folders:
    for p in sorted(home.glob("*.olean") if home in private else home.rglob("*.olean")):
        rel = str(p.relative_to(home))
        if rel in resolved or p == artifact:
            continue
        resolved[rel] = str(p)
        files[str(p)] = sha(p)
        if p.with_suffix(".lean").is_file():
            files[str(p.with_suffix(".lean"))] = sha(p.with_suffix(".lean"))
        for ext in [".olean.private", ".olean.server", ".ilean", ".ir"]:
            q = p.with_suffix(ext)
            row = {"module": rel[:-6].replace("/", "."), "path": str(q), "exists": q.is_file()}
            if row["exists"]:
                row["sha256"] = sha(q)
                files[str(q)] = row["sha256"]
            sidecars.append(row)
for name in ["raw-build-1", "meaning-build-1"]:
    b = J / "operator-certificate" / name
    result = read(b / "result.json")
    assert result["exit_code"] == 0 and result["bound_inputs_unchanged"]
    assert result["inputs_sha256"] == sha(b / "inputs.json")
    stem = "NativeJointOperatorCertificate" if name == "raw-build-1" else "NativeJointOperatorMeaning"
    assert result["source_sha256"] == sha(J / "operator-certificate" / (stem + ".lean"))
    assert result["artifact_sha256"] == sha(J / "operator-certificate" / (stem + ".olean"))
    files[str(b / "result.json")] = sha(b / "result.json")
    files[str(b / "inputs.json")] = sha(b / "inputs.json")
for folder in [J / "reflection-certificate", J / "scalar-reconstruction"]:
    p = folder / "source-cohort.json"
    cohort = read(p)
    files[str(p)] = sha(p)
    for stem, row in cohort["modules"].items():
        assert row["source_sha256"] == sha(folder / (stem + ".lean"))
        assert row["artifact_sha256"] == sha(folder / (stem + ".olean"))
    manifest = folder / "checkpoint/manifest.json"
    files[str(manifest)] = sha(manifest)
C = J / "operator-cubic/build-1"
cr = read(C / "result.json")
assert cr["exit_code"] == 0 and cr["bound_inputs_unchanged"]
assert cr["source_sha256"] == sha(J / "operator-cubic/NativeJointOperatorCubic.lean")
assert cr["artifact_sha256"] == sha(J / "operator-cubic/NativeJointOperatorCubic.olean")
for p in [C / "result.json", C / "inputs.json", J / "operator-cubic/checkpoint/manifest.json"]:
    files[str(p)] = sha(p)
lean = Path("/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean")
files[str(lean)] = sha(lean)
lp = ":".join(map(str, folders))
cmd = [str(lean), "-DwarningAsError=true", "-R", str(D), "-o", str(artifact), str(source)]
B = D / attempt
B.mkdir()
(B / "source.lean").write_bytes(source.read_bytes())
(B / "helper.py").write_bytes(Path(__file__).read_bytes())
(B / "LEAN_PATH").write_text(lp + "\n")
(B / "import-sidecars.json").write_text(json.dumps(sidecars, indent=2) + "\n")
files[str(B / "import-sidecars.json")] = sha(B / "import-sidecars.json")
(B / "inputs.json").write_text(json.dumps({"files": files,
    "resolved_primary_artifacts": resolved, "command": cmd, "LEAN_PATH": lp,
    "scope": "Constructive extraction of quotient operator scalars from actual reflection membership; pointGroup ops/I and original source admission retained."}, indent=2) + "\n")
start = time.monotonic()
with (B / "compile.log").open("x") as f:
    proc = subprocess.run(cmd, cwd=D, env={**os.environ, "LEAN_PATH": lp}, stdout=f, stderr=subprocess.STDOUT)
unchanged = all(sha(Path(p)) == h for p, h in files.items())
sidecars_same = all(Path(r["path"]).is_file() == r["exists"] and
    (not r["exists"] or sha(Path(r["path"])) == r["sha256"]) for r in sidecars)
result = {"exit_code": proc.returncode, "seconds": time.monotonic() - start, "command": cmd,
    "inputs_sha256": sha(B / "inputs.json"), "bound_inputs_unchanged": unchanged,
    "all_bound_sidecars_presence_hashes_unchanged": sidecars_same, "source_sha256": sha(source)}
if proc.returncode == 0:
    result["artifact_sha256"] = sha(artifact)
(B / "result.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result), flush=True)
print((B / "compile.log").read_text()[-12000:], flush=True)
sys.exit(0 if proc.returncode == 0 and unchanged and sidecars_same else 1)
