"""Strict private compilation; never writes main sources or build artifacts."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import time

Q = Path(__file__).resolve().parent
candidate = Q / "candidate"
source = candidate / "Concise/ConstructionValiditySolution.lean"
output = source.with_suffix(".olean")
evidence = Q / "solution"
evidence.mkdir(exist_ok=True)
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
pins = {str(p.relative_to(Q)): sha(p) for p in candidate.glob("Concise/ConstructionValidity*.lean")}
env = os.environ.copy()
env["LEAN_PATH"] = (Q / "LEAN_PATH").read_text().strip()
env["LEAN_NUM_THREADS"] = "4"
command = ["/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean",
           "-DwarningAsError=true", "-o", str(output), str(source)]
attempt = 1
while (evidence / f"compile-{attempt}-result.json").exists():
    attempt += 1
start = time.monotonic()
log = evidence / f"compile-{attempt}.log"
with log.open("w") as handle:
    process = subprocess.run(command, env=env, cwd=candidate, stdout=handle, stderr=subprocess.STDOUT)
unchanged = all(sha(Q / name) == digest for name, digest in pins.items())
result = {"command": command, "returncode": process.returncode,
          "elapsed_seconds": time.monotonic() - start, "source_sha256": pins,
          "sources_unchanged": unchanged, "main_files_written": False}
if process.returncode == 0:
    result["artifact_sha256"] = sha(output)
(evidence / f"compile-{attempt}-result.json").write_text(json.dumps(result, indent=2) + "\n")
print(log.read_text())
print(json.dumps(result, indent=2))
raise SystemExit(process.returncode if unchanged else 1)
