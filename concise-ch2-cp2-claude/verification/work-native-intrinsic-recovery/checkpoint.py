"""Assemble a snapshot of the intrinsic incidence recovery and verify prerequisites."""
from collections import Counter
from datetime import datetime, timezone
import json
import sys
from pathlib import Path

from check_entrypoint import W, V, R, ENTRY, LEAN, require, read, sha, sources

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
    for probe in ["LocalAxioms"]:
        rec = record(W / (probe + ".lean"))
        for item in ["source", "artifact", "build_result"]:
            pin(rec[item], rec[item + "_sha256"])
    native = names
    core = inventory("core", native)
    complete = read(W / "core-owners.json")
    rows = {r["name"]: r for r in complete["rows"]}
    require(len(complete["language_checks"]) == 24, "Language audit")
    for item in complete["language_checks"]:
        require(rows[item["name"]]["axioms"] == [] and item["name"] in item["dependencies"], item["name"])
    require({it["name"].split("LocalBook.")[-1] for it in complete["statement_checks"]} ==
            {"equation_iff", "nonempty_iff", "unique_nonempty", "force_separation",
             "equation_full", "certified_iff", "repairs_full", "repairs_equation", "Repairs.three",
             "Three.ground", "Three.inverse", "Three.norm", "Three.measure", "Three.full",
             "three_iff", "three_equation", "Three.certified", "independent"}, "Statements")
    require(len(set(complete["constructive"])) == 52, "Constructive proof coverage")
    for name in complete["constructive"]:
        require(rows[name]["axioms"] == [] and rows[name]["is_theorem"], name)
    require(len(complete["point_criteria"]) == 39 and len(complete["arithmetic_exclusions"]) == 12,
            "Point arithmetic exclusions")
    checks = complete["dependency_checks"]
    require(len(checks) == 35 and len(complete["excluded_theorems"]) == 23, "Dependency checks")
    geometric = set(complete["geometric_roots"])
    exclusions = set(complete["geometric_exclusions"])
    require(len(geometric) == 30 and len(exclusions) == 8, "Geometry audit")
    require(geometric <= {c["root"] for c in checks}, "Missing geometry root")
    local = {"Three.inverse", "Three.norm", "Three.measure", "Three.full",
             "three_equation", "Three.certified"}
    direct = {"Concise.NativeIncidenceDiagram.LocalBook." + name for name in local}
    require(direct <= geometric, "Missing local proof dependency check")
    excluded = ("Concise.NativeCauchy", "Concise.NativeCompleted", "Concise.NativeGaussianRational",
                "Concise.NativeSelection.", "Concise.NativeRelationSelection.",
                "Concise.NativeIncidencePlane.ChartMap", "Concise.NativeIncidenceDiagram.AxisData",
                "Concise.NativeIncidenceDiagram.MarkedChart", "Concise.NativeIncidenceDiagram.Journal.",
                "Concise.NativeIncidenceDiagram.TransferBook.meaning")
    for check in checks:
        deps = set(check["project_dependencies"])
        require(check["root"] in deps, check["root"])
        if check["root"] in direct:
            require(rows[check["root"]]["axioms"] == [], check["root"])
            require(not any(name.startswith(excluded) for name in deps), check["root"])
        if check["root"] in geometric:
            require(not deps.intersection(exclusions), check["root"])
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
    for label in ("geometry","arithmetic","logical","recovery","solution"):
        p = W / "reviews" / (label + "-review.json")
        pin(p)
        d = read(p)
        require(d["status"].endswith("passed") and not d["unresolved"], p)
        for path, digest in d["reviewed_files"].items():
            pin(W / path, digest)
        direct = {r["module"] for r in records if Path(r["source"]).name in d["reviewed_files"]}
        require(direct, p)
        reviewed.update(direct)
    require(reviewed == names and len(names) == 29, names - reviewed)
    base = V
    pin(base / "checkpoint.json", "9c277415d92fa1679cd0e883e4122902408295f1e375c3ddb50f9daef74d76cf")
    pin(base / "reviews/checkpoint-review.json", "b432b301000b0208abd21367d9cabe0d422f8245ae9235a8c8bb847e96555227")
    previous = read(base / "checkpoint.json")
    for row in previous["modules"]:
        for key in ("source", "artifact", "build_result"):
            pin(row[key], row[key + "_sha256"])
    for p, digest in previous["evidence"].items():
        pin(p, digest)
    for p, digest in read(base / "reviews/checkpoint-review.json")["reviewed_files"].items():
        pin(p, digest)
    from check_theorems import inventory as statements
    require(read(W / "theorems.json") == statements(), "Theorem statements")
    for pattern in ["*.py", "*/*.py", "*.md", "*/*.md", "foundation-progress.json", "theorems.json", "ledger.json", "three.json"]:
        for path in W.glob(pattern):
            pin(path)
    for doc in ["README.md", "foundation-progress.json", "ledger.json", "three.json"]:
        require(str(W / doc) in evidence, doc)
    from check_ledger import inventory as ledger
    require(read(W / "ledger.json") == ledger(), "Ledger crosscheck")
    from check_three import inventory as three
    require(read(W / "three.json") == three(), "Joint implications crosscheck")
    known = set(previous["evidence"]) | {row["artifact"] for row in previous["modules"]}
    require(set(external.values()) <= known, set(external.values()) - known)
    payload = dict(status="strict-builds-and-ownership-audits-passed",
                   time_utc=datetime.now(timezone.utc).isoformat(), compiler_sha256=sha(LEAN),
                   entrypoint=str(ENTRY), modules=records, core=core,
                   native_external_artifacts=external, reviewed_mathematical_modules=len(reviewed),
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
