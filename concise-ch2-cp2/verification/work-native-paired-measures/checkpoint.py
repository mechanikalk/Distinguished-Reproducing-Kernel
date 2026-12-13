"""Assemble a snapshot of paired measures and verify prerequisites."""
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
    require(inputs["cwd"] == str(R) and inputs["source_snapshot"] == str(folder / src.name)
            and b["artifact"] == str(folder / artifact.name), receipt)
    require(inputs["LEAN_PATH"].split(":")[:2] == [str(W), str(V)], receipt)
    pin(inputs["source_snapshot"], hs)
    pin(folder / artifact.name, ha)
    pin(folder / "inputs.json", b["inputs_sha256"])
    pin(folder / "output.log", b["output_log_sha256"])
    require("PANIC" not in (folder / "output.log").read_text(), folder)
    pin(folder / "deps.stdout")
    pin(folder / "deps.stderr")
    require(not (folder / "deps.stderr").read_bytes(), receipt)
    require((folder / "deps.stdout").read_text().splitlines() == list(b["dependencies"]), receipt)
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


def check_kernel(d, scope, limits):
    """Match the empty-environment runs to the boundary and owner inventories."""
    report = read(W / "kernel-replay.json")
    counts = scope["empty_kernel_replay"]
    require(set(report) == set(counts) == {"initial", "intrinsic", "all"}, "Kernel runs")
    closures = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    by_name = {row["name"]: row for row in d["transitive_inventory"]}
    require(len(closures) == len(d["dependency_checks"]) == scope["public_theorems"]
            and set(closures) == set(d["constructive"]), "Proof coverage")
    require(len(by_name) == len(d["transitive_inventory"])
            and set(by_name) == set().union(*closures.values()), "Dependency inventory")
    require(all(r["kind"] not in {"axiom", "opaque", "quotient"} for r in by_name.values()),
            "Unsupported kernel declaration")
    initial = set(limits["families"]["initial"])
    for family, roots in (("initial", report["initial"]["roots"]),
                          ("intrinsic", d["intrinsic_proofs"]), ("all", d["constructive"])):
        run = report[family]
        require(all(run[k] == 0 for k in ("trust_level", "initial_size", "import_count")),
                (family, "Nonempty start, imports or trust level"))
        names = initial if family == "initial" else set().union(*(closures[root] for root in roots))
        kind = "definition" if family == "initial" else "theorem"
        require(roots and set(roots) <= names <= set(by_name)
                and all(by_name[n]["kind"] == kind for n in roots), (family, "Root kinds"))
        inds = {n for n in names if by_name[n]["kind"] == "inductive"}
        generated = {n + ".rec" for n in inds} - names
        for field, expected in (("roots", set(roots)), ("submitted", names),
                                ("inductives", inds), ("generated_recursors", generated)):
            actual = run[field]
            require(len(actual) == len(expected) and set(actual) == expected, (family, field))
        require(run["checked_size"] == len(names) + len(generated), (family, "Replay size"))
        expected = dict(roots=len(roots), submitted=len(names), extra_recursors=len(generated))
        if "inductives" in counts[family]:
            expected["inductives"] = len(inds)
        require(counts[family] == expected, (family, "Replay scope"))
    return report


def replay_log(runs):
    lines = []
    for family in ("initial", "intrinsic", "all"):
        run = runs[family]
        kind = "definitions" if family == "initial" else "proofs"
        lines.append(f"Replayed {len(run['roots'])} {kind} from {len(run['submitted'])} declarations, "
                     f"kernel generated {len(run['generated_recursors'])} additional recursors")
    return lines


def main():
    scope = read(W / "foundation-progress.json")
    require(set(W.glob("*.lean")) == set(sources()) | {W / "PairedAxioms.lean", W / "KernelReplay.lean"},
            "Unexpected paired measures source")
    records = [record(p) for p in sources()]
    names = {r["module"] for r in records}
    require(len(names) == len(records) == scope["modules"] == 3, "Module count")
    for probe in ("PairedAxioms", "KernelReplay"):
        rec = record(W / (probe + ".lean"))
        if probe == "KernelReplay":
            log = Path(rec["build_result"]).parent / "output.log"
        for item in ["source", "artifact", "build_result"]:
            pin(rec[item], rec[item + "_sha256"])
    native = names
    core = inventory("core", native)
    complete = read(W / "core-owners.json")
    from check_boundary import inventory as boundary
    limits = boundary()
    require(read(W / "boundary.json") == limits, "Boundary comparison")
    runs = check_kernel(complete, scope, limits)
    require(log.read_text().splitlines() == replay_log(runs), log)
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
    review_path = W / "reviews" / "geometry-review.json"
    pin(review_path)
    review = read(review_path)
    require(review["status"].endswith("passed") and not review["unresolved"], review_path)
    reviewed = review["reviewed_files"]
    require(set(reviewed) == {p.name for p in sources()}, "Geometry review coverage")
    for path, digest in reviewed.items():
        pin(W / path, digest)
    previous_digest = pin(V / "checkpoint.json", "62eb684892ee76e90c7b56bdaf7241daffa904836a9f07fcc90430bc075e25a7")
    prior_review = V / "reviews" / "checkpoint-review.json"
    pin(prior_review, "0402dafb5463deddbf4239a8bf3a5b1c9f603330c53a2eb8c61c4b0030d381f9")
    previous = read(V / "checkpoint.json")
    prior = read(prior_review)
    require(previous["compiler_sha256"] == sha(LEAN) and prior["checkpoint_sha256"] == previous_digest,
            "Predecessor checkpoint")
    require(prior["status"].endswith("passed") and not prior["unresolved"] and
            prior["reviewed_files"] == {**previous["evidence"], str(V / "checkpoint.json"): previous_digest},
            "Predecessor review")
    for row in previous["modules"]:
        for key in ("source", "artifact", "build_result"):
            pin(row[key], row[key + "_sha256"])
    for p, digest in previous["evidence"].items():
        pin(p, digest)
    for p, digest in prior["reviewed_files"].items():
        pin(p, digest)
    from check_theorems import inventory as statements
    explicit = statements()
    require(read(W / "theorems.json") == explicit, "Theorem statements")
    require(scope["entrypoint"] == ENTRY.name and scope["previous"] == "../" + V.name and
            scope["modules"] == core["modules"] and scope["owned_declarations"] == core["declarations"]
            and scope["elaborated_theorems"] == core["theorems"] and not scope["mathlib"]
            and scope["assumed_lean_axioms"] == [] and scope["open_problems"], "Scope metadata")
    require(scope["public_theorems"] == limits["public_roots"] and
            scope["public_without_Nat"] == len(limits["roots_without_Nat"]) and
            scope["public_without_Nat_Int_List_Bool"] == len(limits["roots_without_Bool_Nat_Int_List"]) and
            scope["public_without_Nat_or_coverage_or_settling"] == len(limits["route_exclusions"]),
            "Scope dependency summary")
    require(scope["explicit_theorems"] == explicit["source_theorems"] == scope["public_theorems"] and
            explicit["private"] == scope["private_theorems"] == 0 and not scope["goal_complete"], "Proof scope")
    require(explicit["axiom_distribution"] == {
        "none": scope["explicit_theorems_without_axioms"]}, "Axiom counts")
    for pattern in ["*.py", "*/*.py", "*.md", "*/*.md", "foundation-progress.json", "theorems.json", "boundary.json", "kernel-replay.json"]:
        for path in W.glob(pattern):
            pin(path)
    for doc in ["README.md", "foundation-progress.json", "boundary.json", "kernel-replay.json"]:
        require(str(W / doc) in evidence, doc)
    replay = W / "builds" / "fresh-replay.log"
    for msg in [f"PASS  Fresh strict compilation of {len(names)} modules", "PASS  Fresh inventory agrees with core-owners.json",
                "PASS  Fresh inventory agrees with kernel-replay.json"]:
        require(msg in replay.read_text().splitlines(), msg)
    require([l for l in replay.read_text().splitlines() if l.startswith("Replayed ")] == replay_log(runs), replay)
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

