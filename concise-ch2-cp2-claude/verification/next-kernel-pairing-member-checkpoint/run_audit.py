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
paths = [D / "PairingMember.lean", D / "PairingMember.olean", D / "Audit.lean", D / "LEAN_PATH",
         Q / "pairing-recovery/PairingRecovery.lean", Q / "pairing-recovery/PairingRecovery.olean",
         *sorted((Q / "concise-candidate").glob("*.olean*")),
         *sorted((Q / "concise-candidate/Concise").glob("*.olean*"))]
pins = {str(p.relative_to(R)): sha(p) for p in paths}
inputs = {"files": pins,
          "exporter_memo_source_sha256": sha(R / "scripts/verification/ExportConciseDependencies.lean"),
          "scope": "Private PairingMember and frozen recovery/Concise artifacts; stable existing Mathlib and toolchain libraries read through recorded LEAN_PATH."}
(D / "audit-inputs.json").write_text(json.dumps(inputs, indent=2) + "\n")
command = ["/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean",
           "-DwarningAsError=true", "-R", str(D), str(D / "Audit.lean")]
start = time.monotonic()
with (D / "audit-4.log").open("w") as log:
    proc = subprocess.run(command, cwd=D,
                          env=dict(os.environ, LEAN_PATH=(D / "LEAN_PATH").read_text().strip(),
                                   LEAN_NUM_THREADS="1"),
                          stdout=log, stderr=subprocess.STDOUT)
for path, digest in pins.items():
    assert sha(R / path) == digest, path
result = {"returncode": proc.returncode, "elapsed_seconds": time.monotonic() - start,
          "command": command, "inputs_sha256": sha(D / "audit-inputs.json"),
          "all_bound_sources_and_artifacts_unchanged": True}
(D / "audit-4-result.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result), flush=True)
print((D / "audit-4.log").read_text()[-4000:], flush=True)
raise SystemExit(proc.returncode)
