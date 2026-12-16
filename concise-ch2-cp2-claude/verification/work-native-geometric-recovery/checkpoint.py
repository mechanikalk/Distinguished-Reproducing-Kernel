"""Assemble a snapshot of only the geometric recovery continuation and verify prerequisites."""
from collections import Counter
from datetime import datetime, timezone
import json
from pathlib import Path

from check_entrypoint import W, V, R, ENTRY, LEGACY, LEAN, require, read, sha, sources

evidence = {}


def pin(p, expected=None):
    p = str((R / p).resolve())
    if p not in evidence:
        evidence[p] = sha(p)
    if expected is not None:
        require(evidence[p] == expected, p)
    return evidence[p]


def record(src):
    artifact = src.with_suffix(".olean")
    hs, ha = sha(src), sha(artifact)
    for receipt in sorted((src.parent / "builds" / src.stem).glob("*/result.json"), reverse=True):
        b = read(receipt)
        if b["status"] == "passed" and b["source_sha256"] == hs and b["artifact_sha256"] == ha:
            break
    else:
        raise ValueError(f"No matching successful build for {src}")
    folder = receipt.parent
    inputs = read(folder / "inputs.json")
    require(b["source"] == str(src) and b["exit_code"] == 0 and b["inputs_unchanged"], receipt)
    require(inputs["command"] == b["command"] and inputs["LEAN_PATH"] == b["LEAN_PATH"], receipt)
    require(inputs["command"] == [str(LEAN), "-DwarningAsError=true", "-R", str(src.parent),
                                  "-o", str(folder / artifact.name), str(src)], receipt)
    require(inputs["source_sha256"] == hs and inputs["compiler_sha256"] == sha(LEAN), receipt)
    pin(inputs["source_snapshot"], hs)
    pin(folder / artifact.name, ha)
    pin(folder / "inputs.json", b["inputs_sha256"])
    pin(folder / "output.log", b["output_log_sha256"])
    pin(folder / "deps.stdout")
    pin(folder / "deps.stderr")
    require(set((folder / "deps.stdout").read_text().splitlines()) == set(b["dependencies"]), receipt)
    for p, digest in b["dependencies"].items():
        pin(p, digest)
    return dict(module=src.stem, source=str(src), source_sha256=hs, artifact=str(artifact),
                artifact_sha256=ha, build_result=str(receipt), build_result_sha256=sha(receipt),
                legacy_comparison=src.parent.name in LEGACY)


def inventory(which, expected):
    path = W / f"{which}-owners.json"
    pin(path)
    d = read(path)
    require(d["status"] == "passed" and set(d["owned_modules"]) == expected, path)
    imports = d["actual_imports"]
    require(expected <= set(imports), path)
    require(any(m.startswith(("Mathlib", "Drk")) for m in imports) == (which == "legacy"), path)
    require(d["owned_count"] == len(d["rows"]) == len({r["name"] for r in d["rows"]}), path)
    require(d["theorem_count"] == sum(r["is_theorem"] for r in d["rows"]), path)
    require({r["module"] for r in d["rows"]} == expected - {ENTRY.stem}, path)
    distribution = Counter()
    for row in d["rows"]:
        require(set(row["axioms"]) <= {"propext", "Quot.sound", "Classical.choice"}, row)
        distribution[", ".join(sorted(row["axioms"])) or "none"] += 1
    return dict(declarations=d["owned_count"], theorems=d["theorem_count"], modules=len(expected),
                axiom_distribution=dict(distribution), audit_import_count_including_Lean=len(imports))


def main():
    records = [record(p) for p in sources()]
    names = {r["module"] for r in records}
    require(len(names) == len(records), "Duplicate source modules")
    for probe in ["GeometricRecoveryAxioms", "GeometricComparisonAxioms"]:
        rec = record(W / (probe + ".lean"))
        for item in ["source", "artifact", "build_result"]:
            pin(rec[item], rec[item + "_sha256"])
    native = {r["module"] for r in records if not r["legacy_comparison"]}
    core = inventory("core", native)
    legacy = inventory("legacy", names - native)
    entry = next(r for r in records if r["module"] == ENTRY.stem)
    roots = [R / p for p in read(entry["build_result"])["LEAN_PATH"].split(":")]
    imported = read(W / "core-owners.json")["actual_imports"]
    external = {}
    for name in imported:
        if name in native or name.split(".")[0] in {"Lean", "Std", "Init", "Lake"}:
            continue
        file = Path(*name.split(".")).with_suffix(".olean")
        found = next((d / file for d in roots if (d / file).is_file()), None)
        require(found is not None and not found.resolve().is_relative_to(W), name)
        external[name] = str(found.resolve())
        pin(found)
    reviewed = set()
    for p in sorted((W / "reviews").glob("*.json")):
        pin(p)
        d = read(p)
        require(d["status"].endswith("passed") and not d["unresolved"], p)
        for path, digest in d["reviewed_files"].items():
            pin(path, digest)
        for m in d.get("modules", []):
            name = Path(m["source"]).stem if isinstance(m, dict) else m
            source = next(r["source"] for r in records if r["module"] == name)
            require(source in d["reviewed_files"], (p, name))
            reviewed.add(name)
    require(reviewed == names - {ENTRY.stem}, names - reviewed)
    pin(V / "checkpoint.json", "2a1bdd7bcd8a9ad969f08c4d355f7f2cd87299fb72465e187a95e452aae6c9f2")
    pin(V / "reviews/checkpoint-review.json", "d8488540e7819c8a6c1ae4c231797cb2b4932746f231f59b7ce88e98023f5490")
    for pattern in ["*.py", "*/*.py", "*.md", "*/*.md", "foundation-progress.json"]:
        for path in W.glob(pattern):
            pin(path)
    for doc in ["README.md", "foundation-progress.json"]:
        require(str(W / doc) in evidence, doc)
    payload = dict(status="strict-builds-and-ownership-audits-passed",
                   time_utc=datetime.now(timezone.utc).isoformat(), compiler_sha256=sha(LEAN),
                   entrypoint=str(ENTRY), modules=records, core=core, legacy=legacy,
                   native_external_artifacts=external, reviewed_mathematical_modules=len(reviewed),
                   entrypoint_Mathlib_Drk_imports_absent=True, original_written=False, goal_complete=False,
                   scope=read(W / "foundation-progress.json"), evidence=dict(sorted(evidence.items())))
    with (W / "checkpoint.json").open("x") as out:
        json.dump(payload, out, indent=2)
        out.write("\n")
    print(json.dumps(dict(core=core, legacy=legacy, evidence=len(evidence),
                          checkpoint_sha256=sha(W / "checkpoint.json")), indent=2))


if __name__ == "__main__":
    main()
