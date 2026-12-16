"""Rebuild the reproduction modules from source and audit every declaration they own.

    python3 -B check_entrypoint.py            # axiom-free core
    python3 -B check_entrypoint.py --mathlib  # also the real, complex and measure comparison
"""
from pathlib import Path
import collections
import hashlib
import json
import subprocess
import sys

D = Path(__file__).resolve().parent
MODULES = ["ClaudeReproduce", "ClaudeRing", "ClaudeDesign", "ClaudeTable", "ClaudeBridge"]
ENTRY = ["Q_iff_kernel", "real_no_reproduction", "real_no_positive_reproduction",
         "positive_reproduction", "conj_not_id", "dual_iff", "table_zero", "table_average",
         "reproduction_selects", "reproduction_exists", "model_bridge"]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()


def lean(script, *args):
    r = subprocess.run([str(script), *args], cwd=D, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"lean failed on {args}\n{r.stdout[-3000:]}{r.stderr[-3000:]}")
    return r.stdout


for m in MODULES:
    out = lean(D / "lean.sh", f"{m}.lean", "-o", f"{m}.olean")
    bad = [l for l in out.splitlines() if "depends on axioms" in l or "error" in l]
    assert not bad, bad

rows = [json.loads(l) for l in lean(D / "lean.sh", "ClaudeAudit.lean").splitlines()
        if l.startswith("{")]
tactic = [r for r in rows if ".RingFast." in r["name"] or "_aux_" in r["name"]]
core = [r for r in rows if r not in tactic]
theorems = [r for r in core if r["kind"] == "theorem"]
with_axioms = [r["name"] for r in core if r["axioms"]]
assert not with_axioms, with_axioms
names = {r["name"].removeprefix("Concise.ClaudeModel."): r for r in core}
for e in ENTRY:
    assert e in names and names[e]["kind"] == "theorem" and not names[e]["axioms"], e

report = {
    "status": "passed",
    "modules": {m: sha(D / f"{m}.lean") for m in MODULES},
    "owned_declarations": len(core),
    "kinds": dict(collections.Counter(r["kind"] for r in core)),
    "theorems": len(theorems),
    "theorems_without_axioms": sum(not r["axioms"] for r in theorems),
    "theorems_without_Nat_Int_Bool_List": sum(not r["reaches"] for r in theorems),
    "theorems_reaching_Bool": sorted(r["name"].removeprefix("Concise.ClaudeModel.")
                                     for r in theorems if r["reaches"]),
    "tactic_declarations_excluded": len(tactic),
    "entry_theorems": ENTRY,
}

if "--mathlib" in sys.argv:
    out = lean(D / "mathlib-comparison/lean.sh", "mathlib-comparison/ClaudeComplexBridge.lean")
    found = {}
    for l in " ".join(out.split()).split("'Concise.")[1:]:
        name = l.split("'")[0].rsplit(".", 1)[-1]
        found[name] = sorted(a.strip() for a in l.split("[")[1].split("]")[0].split(","))
    for t in ["complex_positive_reproduction", "real_no_linear_reproduction",
              "complex_measure_reproduction"]:
        assert t in found and set(found[t]) <= STANDARD, (t, found.get(t))
    report["mathlib_comparison"] = {
        "source": sha(D / "mathlib-comparison/ClaudeComplexBridge.lean"), "axioms": found}

(D / "audit.json").write_text(json.dumps(report, indent=2) + "\n")
(D / "core-owners.json").write_text(json.dumps(core, indent=1) + "\n")
print(json.dumps({k: v for k, v in report.items() if k != "modules"}, indent=1))
