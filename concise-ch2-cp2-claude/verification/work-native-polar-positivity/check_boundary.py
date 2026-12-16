"""Compare actual theorem closure with the scope of the feedback construction."""
from check_entrypoint import W, read, require
import json
import sys

BASE = "Concise.NativeIncidenceDiagram."
BOOK = BASE + "LocalBook."
STANDARD = {"Classical.choice", "Quot.sound", "propext"}


def inventory():
    report = read(W / "core-owners.json")
    rows = {r["name"]: r for r in report["rows"]}
    roots = {r["root"]: set(r["project_dependencies"]) for r in report["dependency_checks"]}
    require(len(roots) == len(report["dependency_checks"]) == 280, "Transitive proof checks")
    public = {r["name"] for r in read(W / "theorems.json")["theorems"] if not r["private"]}
    statements = {r["name"] for r in report["statement_checks"]}
    require(len(public) == 284 and public == statements, "Public statements")
    exceptions = {BOOK + n for n in ["Three.row_laws", "Three.metric_iff_stable",
                                     "solution_exists", "solution_isomorphism"]}
    require(set(roots) == public - exceptions, "Public proof coverage")
    require(set(roots) == set(report["constructive"]) == set(report["geometric_roots"]), "Coverage")
    for name, row in rows.items():
        require(set(row["axioms"]) == (STANDARD if name in exceptions else set()), name)
    require(len(report["arithmetic_exclusions"]) == 12 and len(report["point_criteria"]) == 26,
            "Arithmetic checks")
    require(set(report["point_criteria"]) <= roots.keys(), "Point criteria")
    require(len(report["language_checks"]) == 31, "Language checks")
    for item in report["language_checks"]:
        require(rows[item["name"]]["axioms"] == [] and item["name"] in item["dependencies"], item["name"])
    blocked = set(report["excluded_theorems"]) | set(report["geometric_exclusions"])
    require(len(blocked) == 31, "Prior model and shortcut exclusions")
    prefixes = ("Concise.NativeCompleted", "Concise.NativeCauchy", "Concise.NativeGaussianRational",
                "Concise.NativeSelection.", "Concise.NativeRelationSelection.", BASE + "MarkedChart",
                BASE + "Journal.", BASE + "TransferBook.meaning", "Concise.NativeIncidencePlane.ChartMap")
    for root, path in roots.items():
        require(root in path and not path.intersection(blocked | exceptions), root)
        require(not any(n.startswith(prefixes) for n in path), root)
    for name in ("Pressure.twenty", "Pressure.valid"):
        require(not any(n.startswith((BASE + "LocalCheck.", BOOK + "Three"))
                        for n in roots[BOOK + name]), name)
    for name in ("ReplayRules.check_iff", "Three.forced_check"):
        require(not roots[BOOK + name].intersection({BASE + "LocalCheck.sound",
                                                    BASE + "LocalCheck.run_sound"}), name)
    required = {
        "Pressure.valid": "Pressure.twenty Pressure.separation Pressure.sparse",
        "ReplayRules.check_iff": "ReplayRules.saturate ReplayRules.carry",
        "Three.forced_check": "ReplayRules.saturate ReplayRules.carry Three.forced_iff proof_iff_check",
        "Three.forced_rules": "Conflict.resolve rule_provable sequent_iff Three.forced_iff",
        "Adequate.extension_rule": "Adequate.justified Three.certificate ReplayRules.check_iff",
        "Three.fold_back": "Three.certificate Three.forced_check Three.forced_rules",
        "geometric_fixed_iff": "union_complete union_inhabited pressure_iff force_separation",
        "InfiniteEquation.finite_recovery": "Certificate.recover Three.certificate union_certificate",
        "InfiniteEquation.rule_recovery": "listed_iff Three.certificate union_certificate",
        "InfiniteEquation.split_of_representations": "InfiniteEquation.address_iff split_of_principles",
        "Three.finite_row_bounds": "Three.drawn_bounds Three.gram_energy Three.real_square",
        "feedback": "Three.finite_row_bounds Three.row_laws_iff Three.metric_iff_clean_stable "
                    "Three.no_loop_iff_triple Three.forced_rules Three.certificate geometric_fixed_iff",
    }
    for name, needed in required.items():
        missing = {BOOK + part for part in needed.split()} - roots[BOOK + name]
        require(not missing, (name, missing))
    return dict(status="passed", public_statements=len(public), public_proofs_without_axioms=len(roots),
                language_checks=len(report["language_checks"]), declarations=len(rows),
                exceptions={n: rows[n]["axioms"] for n in sorted(exceptions)},
                arithmetic_exclusions=report["arithmetic_exclusions"],
                checked_for_arithmetic=report["point_criteria"], required_proof_dependencies=required,
                independent_original_recovery=["Pressure.twenty", "Pressure.valid"],
                note="Dependency checks describe Lean proof terms. They do not eliminate the kernel, "
                     "the types of the statements or their quantified premises.")


if __name__ == "__main__":
    data = inventory()
    dest = W / "boundary.json"
    if sys.argv[1:] == ["--create"]:
        with dest.open("x") as out:
            json.dump(data, out, ensure_ascii=False, indent=2)
            out.write("\n")
    require(read(dest) == data, "Boundary index out of date")
    print("PASS  Complete axiom classification and proof dependency checks")
