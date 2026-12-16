from pathlib import Path
import hashlib
import json
import os
import subprocess
import time

D = Path(__file__).resolve().parent
Q = D.parent
R = D.parents[2]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
before = json.loads((Q / "phase-canonical-preservation/inputs.json").read_text())
pins = {rel: sha(R / rel) for rel in before["files"]}
helpers = {f: sha(D / f) for f in ("Compare.lean", "OLD_LEAN_PATH", "NEW_LEAN_PATH", "run_comparison.py")}
inputs = {"files": pins, "helpers": helpers,
          "header_correction_build_sha256": sha(Q / "header-correction/build-result.json"),
          "source_cohort_sha256": sha(Q / "canonical-source-cohort.json"),
          "scope": "Fresh final36 raw declaration preservation after the canonical module comment correction. Earlier33 preservation remains separate and unchanged."}
(D / "inputs.json").write_text(json.dumps(inputs, indent=2) + "\n")
command = ["/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean",
           "-DwarningAsError=true", str(D / "Compare.lean")]
start = time.monotonic()
with (D / "comparison.log").open("w") as log:
    proc = subprocess.run(command, cwd=D,
        env=dict(os.environ, LEAN_PATH=(Q / "CANONICAL_LEAN_PATH").read_text().strip(), LEAN_NUM_THREADS="1"),
        stdout=log, stderr=subprocess.STDOUT)
for rel, digest in pins.items():
    assert sha(R / rel) == digest, rel
for name, digest in helpers.items():
    assert sha(D / name) == digest, name
result = {"exit_code": proc.returncode, "seconds": time.monotonic() - start,
          "all_bound_files_unchanged": True, "command": command,
          "inputs_sha256": sha(D / "inputs.json")}
(D / "comparison-result.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result), flush=True)
print((D / "comparison.log").read_text()[-2000:], flush=True)
raise SystemExit(proc.returncode)
