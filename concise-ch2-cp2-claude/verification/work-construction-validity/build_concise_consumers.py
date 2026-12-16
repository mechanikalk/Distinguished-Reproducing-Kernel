"""Build only affected modules in an isolated complete Concise package."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import os
import subprocess
import time

Q = Path(__file__).resolve().parent
R = Q.parents[1]
C = Q / "concise-candidate"
E = Q / "concise-build"
E.mkdir(exist_ok=True)
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
plan = json.loads((Q / "concise-affected-modules-v2.json").read_text())
baseline = json.loads((Q / "status.json").read_text())["baseline_source_sha256"]
assert all(sha(R / n) == h for n, h in baseline.items())
pins = {n: sha(C / "Concise" / (n + ".lean")) for n in plan["affected"]}
pins["IncidenceValidity"] = sha(C / "Concise/IncidenceValidity.lean")
env = os.environ.copy()
env["LEAN_PATH"] = (Q / "CONCISE_LEAN_PATH").read_text().strip()
env["LEAN_NUM_THREADS"] = "2"
binary = "/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean"


def compile_module(name):
    source = C / "Concise" / (name + ".lean")
    output = source.with_suffix(".olean")
    attempt = 1
    while (E / f"{name}-{attempt}-result.json").exists():
        attempt += 1
    command = [binary, "-DwarningAsError=true", "-o", str(output), str(source)]
    log = E / f"{name}-{attempt}.log"
    start = time.monotonic()
    with log.open("w") as handle:
        result = subprocess.run(command, cwd=C, env=env, stdout=handle, stderr=subprocess.STDOUT)
    data = {"module": "Concise." + name, "command": command, "returncode": result.returncode,
            "source_sha256": pins[name], "elapsed_seconds": time.monotonic() - start}
    if result.returncode == 0:
        data["artifact_sha256"] = sha(output)
    (E / f"{name}-{attempt}-result.json").write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps({"module": name, "returncode": result.returncode,
                      "elapsed_seconds": round(data["elapsed_seconds"], 2)}), flush=True)
    if result.returncode:
        print(log.read_text(), flush=True)
    return data


results = []
for layer in plan["layers"]:
    with ThreadPoolExecutor(max_workers=2) as pool:
        current = list(pool.map(compile_module, layer))
    results.extend(current)
    if any(row["returncode"] for row in current):
        break
unchanged = all(sha(R / n) == h for n, h in baseline.items())
candidate_unchanged = all(sha(C / "Concise" / (n + ".lean")) == h for n, h in pins.items())
passed = (len(results) == len(plan["affected"]) and all(row["returncode"] == 0 for row in results)
          and unchanged and candidate_unchanged)
summary = {"status": "passed" if passed else "failed", "results": results,
           "main_sources_unchanged": unchanged, "candidate_sources_unchanged": candidate_unchanged,
           "candidate_source_sha256": pins, "main_files_written": False}
target = E / "build-result.json"
assert not target.exists(), "Preserve a previous run before replacing its summary"
target.write_text(json.dumps(summary, indent=2) + "\n")
raise SystemExit(0 if passed else 1)
