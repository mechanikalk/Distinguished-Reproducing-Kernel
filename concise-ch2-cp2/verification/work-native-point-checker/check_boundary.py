"""Compare actual theorem closure with the scope of the feedback construction."""
from check_entrypoint import W, read, require
import json
import sys

BASE = "Concise.NativeIncidenceDiagram."
BOOK = BASE + "LocalBook.PointCheck."


def inventory():
    report = read(W / "core-owners.json")
    rows = {r["name"]: r for r in report["rows"]}
    roots = {r["root"]: set(r["project_dependencies"]) for r in report["dependency_checks"]}
    require(len(roots) == len(report["dependency_checks"]) == 65, "Transitive proof checks")
    public = {r["name"] for r in read(W / "theorems.json")["theorems"] if not r["private"]}
    statements = {r["name"] for r in report["statement_checks"]}
    require(len(public) == 65 and public == statements, "Public statements")
    exceptions = set()
    require(set(roots) == public - exceptions, "Public proof coverage")
    require(set(roots) == set(report["constructive"]) == set(report["geometric_roots"]), "Coverage")
    for name, row in rows.items():
        require(not row["axioms"], name)
    require(len(report["arithmetic_exclusions"]) == 12 and len(report["point_criteria"]) == 47,
            "Arithmetic checks")
    require(set(report["point_criteria"]) <= roots.keys(), "Point criteria")
    require(len(report["language_checks"]) == 21, "Language checks")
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
    independent = ["pencil_gates", "sound_of_gates", "point_iff", "direct_gates", "direct_sound", "criterion"]
    for name in independent:
        path = roots[BOOK + name]
        require(not any(n.startswith((BASE + "LocalCheck.", BASE + "LocalBook.Three"))
                        for n in path), name)
        require(not path.intersection({BOOK + n for n in
            ("Aligned", "Line", "Encoded", "Coded", "accepts_iff", "locate_iff")}), name)
        if name in independent[:3]:
            require("Concise.NativeIncidencePlane.Numeral" not in path, name)
    required = {
        "direct_sound": "pencil_gates direct_gates sound_of_gates",
        "point_iff": "gather replay_weaken reached_closed locate_exists sound_of_gates pencil_gates",
        "accepts_iff": "covers_iff locate_iff code_line",
        "exact_replay": "accepts_iff keys",
        "Repair.conclusion": "direct_sound name_iff",
        "restore": "repair names_valid direct_sound Repair.conclusion verified",
        "criterion": "point_iff reached_closed",
        "fixed_iff": "comparable same_solutions verified criterion",
        "fold": "restore Repair.conclusion direct_sound criterion accepts_iff",
        "feedback": "criterion every_instruction repair same_solutions",
    }
    for name, needed in required.items():
        missing = {BOOK + part for part in needed.split()} - roots[BOOK + name]
        require(not missing, (name, missing))
    return dict(status="passed", public_statements=len(public), public_proofs_without_axioms=len(roots),
                language_checks=len(report["language_checks"]), declarations=len(rows),
                exceptions={n: rows[n]["axioms"] for n in sorted(exceptions)},
                arithmetic_exclusions=report["arithmetic_exclusions"],
                checked_for_arithmetic=report["point_criteria"], required_proof_dependencies=required,
                independent_point_calculus=independent,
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
