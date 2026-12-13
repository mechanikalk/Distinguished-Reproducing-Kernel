"""Assemble a snapshot of the fixed tables and projective arithmetic and verify prerequisites."""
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
    require("PANIC" not in (folder / "output.log").read_text(), folder)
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
        require(not row["axioms"], row)
        distribution[", ".join(sorted(row["axioms"])) or "none"] += 1
    return dict(declarations=d["owned_count"], theorems=d["theorem_count"], modules=len(expected),
                axiom_distribution=dict(distribution), audit_import_count_including_Lean=len(imports))


def check_kernel(d):
    """Match all four empty-environment runs to exact theorem and declaration sets."""
    report = read(W / "kernel-replay.json")
    require(set(report) == {"initial", "definitions", "intrinsic", "all_public"}, "Kernel runs")
    closures = {row["root"]: set(row["all_dependencies"]) for row in d["dependency_checks"]}
    by_name = {row["name"]: row for row in d["transitive_inventory"]}
    from check_boundary import raw_graphs, initial_graph, PRIMITIVES, PROFILE
    special = {"definitions": set(raw_graphs()), "initial": set(initial_graph())}
    for family, roots, expected, count, extra in (
            ("initial", [PROFILE + "Seed.InitialTable"], 314, 40, 29),
            ("definitions", [PROFILE + n for n in PRIMITIVES], 92, 12, 9),
            ("intrinsic", d["intrinsic_proofs"], 750, 33, 25),
            ("all_public", d["constructive"], 3874, 131, 95)):
        family_run = report[family]
        require(all(family_run[key] == 0 for key in ("trust_level", "initial_size", "import_count")),
                (family, "Nonempty start, imports or trust level"))
        names = special[family] if family in special else set().union(*(closures[root] for root in roots))
        inds = {n for n in names if by_name[n]["kind"] == "inductive"}
        require(len(names) == expected and len(inds) == count, family)
        for field, required in (("roots", set(roots)), ("submitted", names), ("inductives", inds)):
            actual = family_run[field]
            require(len(actual) == len(required) and set(actual) == required, (family, field))
        generated = family_run["generated_recursors"]
        require(len(generated) == len(set(generated)) == extra and
                not names.intersection(generated) and
                family_run["checked_size"] == len(names) + extra, (family, "Recursors"))
    return report


def main():
    records = [record(p) for p in sources()]
    names = {r["module"] for r in records}
    require(len(names) == len(records), "Duplicate source modules")
    for probe in ["SeedAxioms", "KernelReplay"]:
        rec = record(W / (probe + ".lean"))
        if probe == "KernelReplay":
            log = Path(rec["build_result"]).parent / "output.log"
            require(log.read_text().splitlines() == [
                "Replayed 1 definitions from 314 declarations, kernel generated 29 additional recursors",
                "Replayed 35 definitions from 92 declarations, kernel generated 9 additional recursors",
                "Replayed 36 proofs from 750 declarations, kernel generated 25 additional recursors",
                "Replayed 488 proofs from 3874 declarations, kernel generated 95 additional recursors"
            ], log)
        for item in ["source", "artifact", "build_result"]:
            pin(rec[item], rec[item + "_sha256"])
    native = names
    core = inventory("core", native)
    complete = read(W / "core-owners.json")
    check_kernel(complete)
    from check_boundary import inventory as boundary
    require(read(W / "boundary.json") == boundary(), "Boundary comparison")
    require(len(names) == 55 and core["declarations"] == 942 and core["theorems"] == 631, core)
    entry = next(r for r in records if r["module"] == ENTRY.stem)
    roots = [R / p for p in read(entry["build_result"])["LEAN_PATH"].split(":")]
    imported = complete["actual_imports"]
    for module in native:
        collisions = [str(d) for d in roots if (d / (module + ".olean")).is_file() and
                      not d.resolve().is_relative_to(W)]
        require(not collisions, (module, collisions))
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
    for label in ("incidence","orbits","kernel","iteration","solution","writing","initial","feedback"):
        p = W / "reviews" / (label + "-review.json")
        pin(p)
        d = read(p)
        require(d["status"].endswith("passed") and not d["unresolved"], p)
        for path, digest in d["reviewed_files"].items():
            pin(W / path, digest)
        direct = {r["module"] for r in records if Path(r["source"]).name in d["reviewed_files"]}
        require(len(direct) == len(d["reviewed_files"]) and direct and not direct.intersection(reviewed), p)
        reviewed.update(direct)
    require(reviewed == names and len(names) == 55, names - reviewed)
    base = V
    pin(base / "checkpoint.json", "32d717b49df93db93160639a52f9f4e06cd45c30a71aca2b1cbb6881fd20a496")
    pin(base / "reviews/checkpoint-review.json", "cf0b257a450ed9c33627f0554b1f13dadcad161cbcd210a91e0f286c7a4c7a07")
    previous = read(base / "checkpoint.json")
    for row in previous["modules"]:
        for key in ("source", "artifact", "build_result"):
            pin(row[key], row[key + "_sha256"])
    for p, digest in previous["evidence"].items():
        pin(p, digest)
    for p, digest in read(base / "reviews/checkpoint-review.json")["reviewed_files"].items():
        pin(p, digest)
    from check_theorems import inventory as statements
    explicit = statements()
    require(read(W / "theorems.json") == explicit, "Theorem statements")
    scope = read(W / "foundation-progress.json")
    require(scope["explicit_theorems"] == explicit["source_theorems"] == 505 and
            explicit["private"] == 17 and not scope["goal_complete"], "Proof scope")
    require(explicit["axiom_distribution"] == {
        "none": scope["explicit_theorems_without_axioms"]}, "Axiom counts")
    for pattern in ["*.py", "*/*.py", "*.md", "*/*.md", "foundation-progress.json", "theorems.json", "boundary.json", "kernel-replay.json"]:
        for path in W.glob(pattern):
            pin(path)
    for doc in ["README.md", "projective-closure.md", "foundation-progress.json", "boundary.json", "kernel-replay.json"]:
        require(str(W / doc) in evidence, doc)
    replay = W / "builds" / "fresh-replay.log"
    for msg in ["PASS  Fresh strict compilation of 55 modules", "PASS  Fresh inventory agrees with core-owners.json",
                "PASS  Fresh inventory agrees with kernel-replay.json"]:
        require(msg in replay.read_text(), msg)
    require("PANIC" not in replay.read_text(), replay)
    pin(replay)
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
