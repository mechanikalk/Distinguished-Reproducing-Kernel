"""Check the field model in a fresh temporary directory, leaving both inputs untouched."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

W = Path(__file__).resolve().parent
M = W.parents[2] / "concise-ch2-cp2-claude/verification/work-claude-model"
H = W.parent / "work-native-incidence-height"
model = ["ClaudeField", "ClaudePlane", "ClaudeStart", "ClaudeSource"]
inputs = [n + ".lean" for n in model] + ["ClaudeAudit.lean", "check_entrypoint.py", "lean.sh",
          "lean_path.txt", "mathlib-comparison/ClaudeComplex.lean", "mathlib-comparison/lean.sh",
          "mathlib-comparison/lean_path.txt"]


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def prepare(t):
    (t / "mathlib-comparison").mkdir()
    for path in inputs:
        if path.endswith("lean_path.txt"):
            dirs = (M / path).read_text().strip().split(":")
            assert dirs[0] == str(M)
            (t / path).write_text(":".join([str(t), *dirs[1:]]))
        else:
            shutil.copy2(M / path, t / path)


def check(t):
    command = [sys.executable, "-B", "check_entrypoint.py"]
    if "--mathlib" in sys.argv:
        command.append("--mathlib")
    subprocess.run(command, cwd=t, check=True)
    audit = json.loads((t / "audit.json").read_text())
    owners = json.loads((t / "core-owners.json").read_text())
    assert audit["theorems_without_axioms"] == audit["theorems"] == 126
    assert audit["owned_declarations"] == len(owners) == 165
    assert all(audit["modules"][n] == sha(M / (n + ".lean")) for n in model)
    assert owners == json.loads((M / "core-owners.json").read_text())
    return audit, owners

def replay(t, owners):
    for name in ["ModelGeometry.lean", "ModelReplay.lean"]:
        shutil.copy2(W / name, t / name)
    # Load the extra incidence theorems only after the four model modules have
    # been recompiled and checked against their original dependencies.
    path = t / "lean_path.txt"
    path.write_text(str(H) + ":" + path.read_text())
    for name in ["ModelGeometry", "ModelReplay"]:
        args = ["-o", name + ".olean"] if name == "ModelGeometry" else []
        subprocess.run([str(t / "lean.sh"), name + ".lean", *args], cwd=t, check=True)
    result = json.loads((t / "replay.json").read_text())
    model_roots = {r["name"] for r in owners if r["kind"] == "theorem"}
    assert set(result["user_theorems"]["roots"]) == model_roots
    for run in result.values():
        assert run["trust_level"] == run["initial_size"] == run["import_count"] == 0
        assert len(set(run["submitted"])) + len(run["generated_recursors"]) == run["checked_size"]
        assert not any(n.startswith(("Mathlib.", "Drk.")) or ".RingNF." in n for n in run["submitted"])
    assert len([n for n in result["start"]["submitted"] if n.startswith("Concise.") and not n.endswith(".mk")]) == 19
    return result


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are enabled.")
    files = [M / f for f in inputs + ["core-owners.json"]] + [
        W / "ModelGeometry.lean", W / "ModelReplay.lean", W / "verify_model.py",
        H / "checkpoint.json", H / "NativeIncidenceHeightEntry.olean",
    ]
    hashes = {str(f): sha(f) for f in files}
    with tempfile.TemporaryDirectory(dir=W) as folder:
        t = Path(folder)
        prepare(t)
        audit, owners = check(t)
        result = replay(t, owners)
    assert hashes == {str(f): sha(f) for f in files}
    out = W / "replay.json"
    if out.exists():
        assert result == json.loads(out.read_text())
    else:
        out.write_text(json.dumps(result, indent=2) + "\n")
    summary = dict(source_sha256=hashes, replay_sha256=sha(out), audit=audit,
                   families={k: dict(roots=len(v["roots"]), checked=v["checked_size"],
                                     submitted=len(v["submitted"])) for k,v in result.items()})
    if "--mathlib" in sys.argv:
        standard = {"propext", "Quot.sound", "Classical.choice"}
        assert all(set(v) == standard for v in audit["mathlib_comparison"]["axioms"].values())
        (W / "verified.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("PASS  Four model modules, the Start definition, 126 theorem roots and both connections")


if __name__ == "__main__":
    main()

