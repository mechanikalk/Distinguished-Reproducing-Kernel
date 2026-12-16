from pathlib import Path
import hashlib
import json
import os
import subprocess
import time

D = Path(__file__).resolve().parent
R = D.parents[2]
Q = R / "verification/work-construction-validity"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
paths = [D / name for name in ("PhasePairingMember.lean", "PhasePairingMember.olean",
                              "Audit.lean", "LEAN_PATH", "run_audit.py")]
paths += [Q / directory / name for directory, name in (
    ("pairing-recovery", "PairingRecovery.lean"), ("pairing-recovery", "PairingRecovery.olean"),
    ("pairing-member", "PairingMember.lean"), ("pairing-member", "PairingMember.olean"))]
paths += [D.parent / "noncompact" / name for name in ("NoncompactPairing.lean", "NoncompactPairing.olean")]
paths += [D.parent / "phase-recovery" / name for name in ("PhaseRecovery.lean", "PhaseRecovery.olean")]
paths += sorted((Q / "concise-candidate").glob("*.olean*"))
paths += sorted((Q / "concise-candidate/Concise").glob("*.olean*"))
pins = {str(p.relative_to(R)): sha(p) for p in paths}
inputs = {"files": pins,
          "scope": "Private phase member, frozen phase/compact/noncompact recovery and compact member, and complete private canonical112 Concise artifact forest. Stable Mathlib/toolchain libraries are read through the recorded LEAN_PATH."}
(D / "audit-inputs.json").write_text(json.dumps(inputs, indent=2) + "\n")
command = ["/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean",
           "-DwarningAsError=true", "-R", str(D), str(D / "Audit.lean")]
start = time.monotonic()
with (D / "audit-1.log").open("w") as log:
    proc = subprocess.run(command, cwd=D,
                          env=dict(os.environ, LEAN_PATH=(D / "LEAN_PATH").read_text().strip(),
                                   LEAN_NUM_THREADS="1"),
                          stdout=log, stderr=subprocess.STDOUT)
for path, digest in pins.items():
    assert sha(R / path) == digest, path
result = {"returncode": proc.returncode, "elapsed_seconds": time.monotonic() - start,
          "command": command, "inputs_sha256": sha(D / "audit-inputs.json"),
          "all_bound_sources_and_artifacts_unchanged": True}
(D / "audit-1-result.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result), flush=True)
print((D / "audit-1.log").read_text()[-4000:], flush=True)
raise SystemExit(proc.returncode)
