"""Audit the existing accepted component without rebuilding its certificate."""
from pathlib import Path
import hashlib, json, re, shutil

A = Path(__file__).resolve().parent
J = A.parent
M = J / "certificates"
B = M / "output-existence-build-1"
L = Path("/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct")
F = A / "imports"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
module = "NativeJointOutputExistenceCertificate"
source = M / (module + ".lean")
artifact = source.with_suffix(".olean")
br = read(B / "result.json")
assert br["exit_code"] == 0 and br["bound_inputs_unchanged"]
assert br["source_sha256"] == sha(source) == "3ff6a50b05057da69bd4a4a29f1ea29e1358d446b2731033c6c952c7976358b9"
assert br["artifact_sha256"] == sha(artifact) == "bab9536dc09b0ca0803391ab24635e5107beb08d4601f901c9e96a6b27cdb09d"
assert br["inputs_sha256"] == sha(B / "inputs.json")
assert "-DwarningAsError=true" in br["command"]
oldpins = read(B / "inputs.json")
drift = [{"path": p, "then": h, "now": sha(Path(p)) if Path(p).is_file() else None}
         for p, h in oldpins.items() if not Path(p).is_file() or sha(Path(p)) != h]
folders = list(map(Path, (B / "LEAN_PATH").read_text().strip().split(":")))
assert all("/fpl/v2" not in str(p) for p in folders)
assert not F.exists()
F.mkdir()
origins, dependencies = {}, {}
pending = [module]
while pending:
    name = pending.pop()
    if name in dependencies:
        continue
    rel = Path(name.replace(".", "/"))
    p = next((home / rel.with_suffix(".lean") for home in folders
              if (home / rel.with_suffix(".olean")).exists()), None)
    if p is None:
        assert (L / "lib/lean" / rel.with_suffix(".olean")).is_file(), name
        continue
    assert p.is_file(), f"Local import has no source: {name}"
    assert not name.startswith(("Mathlib", "Drk")), name
    imports = []
    for line in p.read_text().splitlines():
        match = re.match(r"^(?:(?:public|private)\s+)?import\s+(.+?)\s*$", line)
        if match:
            imports += match.group(1).split("--", 1)[0].split()
    dependencies[name] = {"source": str(p), "source_sha256": sha(p), "imports": imports}
    for q in [p, p.with_suffix(".olean"), Path(str(p.with_suffix(".olean")) + ".private"),
              Path(str(p.with_suffix(".olean")) + ".server")]:
        if not q.exists():
            continue
        ext = q.name[len(p.stem):]
        dest = F / Path(str(rel) + ext)
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(q, dest)
        assert sha(q) == sha(dest)
        origins[str(dest.relative_to(F))] = {"path": str(q), "sha256": sha(q)}
    pending += imports
actual_local = {row["path"] for row in origins.values()}
assert not [row for row in drift if row["path"] in actual_local], drift
(A / "historical-pin-status.json").write_text(json.dumps({"total_pins": len(oldpins),
    "changed_pins": drift, "source_artifact_dependency_pins_changed": [],
    "overbound_historical_pins": sorted(set(oldpins) - actual_local),
    "historical_helper_snapshot_present": (B / "helper.py").exists(),
    "exact_bound_helper_current_sha256": sha(M / "build_existence.py"),
    "scope": "Changes, if any, to non-imported overbound paths are recorded separately."}, indent=2) + "\n")
(A / "source-dependencies.json").write_text(json.dumps(dependencies, indent=2) + "\n")
shutil.copytree(B, A / "source-builds/output-existence-build-1")
assert sha(M / "build_existence.py") == oldpins[str(M / "build_existence.py")]
shutil.copy2(M / "build_existence.py", A / "source-builds/output-existence-build-1/recovered-exact-bound-helper.py")
cohort = {"modules": [{"module": module, "source_sha256": sha(source),
    "artifact_sha256": sha(artifact), "build_result_sha256": sha(B / "result.json"),
    "build": str(B)}], "scope": "Raw full-output construction from admitted/generated input and a supplied companion."}
(A / "source-cohort.json").write_text(json.dumps(cohort, indent=2) + "\n")
template = J / "membership-audit/Audit.lean"
s = template.read_text().replace("import NativeJointSpecificationMembership\n", "import " + module + "\n")
s = s.replace("NativeJointMembershipAudit", "NativeJointOutputExistenceAudit")
s = s.replace(str(J / "membership-audit"), str(A))
s = s.replace("#[ `NativeJointSectionInterpretation, `NativeJointMembership, `NativeJointSpecificationMembership ]",
              "#[ `" + module + " ]")
assert "#[ `NativeJointOutputExistenceCertificate ].contains" in s
(A / "Audit.lean").write_text(s)
runner = J / "joint-proof/uniqueness-audit/run.py"
s = runner.read_text().replace("exactly three fixed pure-logical uniqueness modules", "the fixed raw output-existence component")
(A / "run.py").write_text(s)
prep = {"modules": [module], "source_origins": origins,
    "source_cohort_path": str(A / "source-cohort.json"), "source_cohort_sha256": sha(A / "source-cohort.json"),
    "template_audit_sha256": sha(template), "template_runner_sha256": sha(runner),
    "preparation_helper_sha256": sha(Path(__file__)), "local_modules": len(dependencies)}
(A / "preparation.json").write_text(json.dumps(prep, indent=2) + "\n")
print(json.dumps({"source_dependencies": len(dependencies), "physical_files": len(origins), "historical_pin_drift": drift}))
