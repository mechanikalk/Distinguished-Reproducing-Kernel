"""Assemble a snapshot of the incidence calculus and checked recovery and verify prerequisites."""
from collections import Counter
from datetime import datetime, timezone
import json
import sys
from pathlib import Path

from check_entrypoint import W, V, R, ENTRY, LEAN, require, read, sha, sources

evidence = {}
finder_change = {
    "path": str(R.parent / "v2/papers/no-free-parameters/.DS_Store"),
    "prior_sha256": "ff27664f9bb4c3b45242b00613ec80bb3e98ff5d07c4b2cb39c032e22939d604",
    "current_sha256": "9d53087462a66b263cc44d1a3239121356e17529ca712104a470be132f9fe11e",
}


def pin(p, expected=None):
    p = str((R / p).resolve())
    if p not in evidence:
        evidence[p] = sha(p)
    if expected is not None:
        require(evidence[p] == expected, p)
    return evidence[p]


def inherit(files):
    # The predecessor and its review include a Finder metadata file in v2.
    # Bind both observations explicitly. No source or proof hash is replaced.
    path = finder_change["path"]
    require(files[path] == finder_change["prior_sha256"], path)
    for p, digest in files.items():
        pin(p, finder_change["current_sha256"] if p == path else digest)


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
                artifact_sha256=ha, build_result=str(receipt), build_result_sha256=sha(receipt))


def inventory(which, expected):
    path = W / f"{which}-owners.json"
    pin(path)
    d = read(path)
    require(d["status"] == "passed" and set(d["owned_modules"]) == expected, path)
    imports = d["actual_imports"]
    require(expected <= set(imports), path)
    require(not any(m.startswith(("Mathlib", "Drk")) for m in imports), path)
    require(d["owned_count"] == len(d["rows"]) == len({r["name"] for r in d["rows"]}), path)
    require(d["theorem_count"] == sum(r["is_theorem"] for r in d["rows"]), path)
    require({r["module"] for r in d["rows"]} == expected, path)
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
    for probe in ["IncidenceCalculusAxioms"]:
        rec = record(W / (probe + ".lean"))
        for item in ["source", "artifact", "build_result"]:
            pin(rec[item], rec[item + "_sha256"])
    native = names
    core = inventory("core", native)
    complete = read(W / "core-owners.json")
    checks = complete["dependency_checks"]
    require(len(checks) == 4 and len(complete["excluded_theorems"]) == 15, "Dependency checks")
    for check in checks:
        deps = set(check["project_dependencies"])
        require(check["root"] in deps, check["root"])
        require(not deps.intersection(complete["excluded_theorems"]), check["root"])
    entry = next(r for r in records if r["module"] == ENTRY.stem)
    roots = [R / p for p in read(entry["build_result"])["LEAN_PATH"].split(":")]
    imported = complete["actual_imports"]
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
    require(reviewed == names, names - reviewed)
    base = V
    pin(base / "checkpoint.json", "db5c673299adb1b01a018c573fb8f21eabda6c18381b1e0c406dd7344c51c560")
    pin(base / "reviews/checkpoint-review.json", "f6ccca3d90d3ace0909ed72df1f463e2840928cc189d8af5235963403c4de924")
    previous = read(base / "checkpoint.json")
    for row in previous["modules"]:
        for key in ("source", "artifact", "build_result"):
            pin(row[key], row[key + "_sha256"])
    inherit(previous["evidence"])
    inherit(read(base / "reviews/checkpoint-review.json")["reviewed_files"])
    for pattern in ["*.py", "*/*.py", "*.md", "*/*.md", "foundation-progress.json", "claims.json"]:
        for path in W.glob(pattern):
            pin(path)
    for doc in ["README.md", "foundation-progress.json", "claims.json"]:
        require(str(W / doc) in evidence, doc)
    payload = dict(status="strict-builds-and-ownership-audits-passed",
                   time_utc=datetime.now(timezone.utc).isoformat(), compiler_sha256=sha(LEAN),
                   entrypoint=str(ENTRY), modules=records, core=core,
                   native_external_artifacts=external, reviewed_mathematical_modules=len(reviewed),
                   original_metadata_differences=[finder_change],
                   entrypoint_Mathlib_Drk_imports_absent=True, original_written=False, goal_complete=False,
                   scope=read(W / "foundation-progress.json"), evidence=dict(sorted(evidence.items())))
    if sys.argv[1:] == ["--dry-run"]:
        print(json.dumps(dict(core=core, evidence=len(evidence)), indent=2))
        return
    with (W / "checkpoint.json").open("x") as out:
        json.dump(payload, out, indent=2)
        out.write("\n")
    print(json.dumps(dict(core=core, evidence=len(evidence),
                          checkpoint_sha256=sha(W / "checkpoint.json")), indent=2))


if __name__ == "__main__":
    main()
