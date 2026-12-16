from pathlib import Path
import hashlib
import json
import os
import subprocess
import time

D = Path(__file__).resolve().parent
Q = D.parent
R = D.parents[2]
C = Q / "canonical-candidate"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
cohort = json.loads((Q / "canonical-source-cohort.json").read_text())
assert cohort["status"] == "private-source-cohort-fixed" and cohort["source_count"] == 119
assert {str(p.relative_to(C)) for p in C.rglob("*.lean")} == set(cohort["sources"])
for rel, digest in cohort["sources"].items():
    assert sha(C / rel) == digest, rel
paths = [C / rel for rel in cohort["sources"]]
paths += sorted(C.rglob("*.olean*"))
paths += sorted(C.rglob("*.ilean"))
paths += [Q / "CANONICAL_LEAN_PATH", Q / "canonical-source-cohort.json"]
paths += [D / f for f in ("Audit.lean", "audit-head.txt", "audit-tail.txt", "expected-inventory.json", "run_audit.py")]
baseline = [R / "Concise.lean", *sorted((R / "Concise").glob("*.lean"))]
assert len(baseline) == 112
pins = {str(p.relative_to(R)): sha(p) for p in paths}
basepins = {str(p.relative_to(R)): sha(p) for p in baseline}
inputs = {"status": "bound-before-execution", "files": pins, "main112_source_files": basepins,
          "canonical_source_count": 119, "queried_owner_count": 91,
          "scope": "Actual private119 umbrella, complete physical candidate source/artifact forest, stable package/toolchain library paths. Main112 sources are additionally bound read-only. Global4339 AX freshness is not claimed."}
(D / "run-inputs.json").write_text(json.dumps(inputs, indent=2) + "\n")
command = ["/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean",
           "-DwarningAsError=true", "-R", str(D), str(D / "Audit.lean")]
start = time.monotonic()
with (D / "Audit.log").open("w") as log:
    proc = subprocess.run(command, cwd=D,
                          env=dict(os.environ, LEAN_PATH=(Q / "CANONICAL_LEAN_PATH").read_text().strip(),
                                   LEAN_NUM_THREADS="1"),
                          stdout=log, stderr=subprocess.STDOUT)
for rel, digest in {**pins, **basepins}.items():
    assert sha(R / rel) == digest, rel
assert {str(p.relative_to(C)) for p in C.rglob("*.lean")} == set(cohort["sources"])
result = {"returncode": proc.returncode, "elapsed_seconds": time.monotonic() - start,
          "command": command, "inputs_sha256": sha(D / "run-inputs.json"),
          "candidate119_sources_and_bound_artifacts_unchanged": True,
          "main112_sources_unchanged": True, "full_main_axiom_audit_claimed": False}
(D / "Audit-result.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result), flush=True)
print((D / "Audit.log").read_text()[-4000:], flush=True)
raise SystemExit(proc.returncode)
