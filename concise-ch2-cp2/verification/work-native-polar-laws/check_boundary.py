"""Compare full Lean statements, proof dependencies, and the three local substitutes."""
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
    require(len(roots) == len(report["dependency_checks"]) == 51, "51 transitive proof checks")
    require(len(report["statement_checks"]) == 48, "statement coverage")
    require(len(report["arithmetic_exclusions"]) == 12 and len(report["point_criteria"]) == 22,
            "arithmetic exclusions")
    require(len(report["language_checks"]) == 17, "language checks")
    for item in report["language_checks"]:
        require(rows[item["name"]]["axioms"] == [] and item["name"] in item["dependencies"], item["name"])
    strict = set(report["constructive"])
    require(len(strict) == 33 and strict <= roots.keys(), "axiom-free checks")
    require(set(report["geometric_roots"]) == roots.keys(), "model exclusions")
    require(len(report["excluded_theorems"]) == 23 and len(report["geometric_exclusions"]) == 8,
            "previous model selectors")
    blocked = set(report["excluded_theorems"]) | set(report["geometric_exclusions"])
    prefixes = ("Concise.NativeCompleted", "Concise.NativeCauchyScalarInverse.",
                "Concise.NativeCauchyScalars.Scalar", "Concise.NativeCauchyScalars.ofSequence",
                "Concise.NativeCauchyScalars.sequenceSetoid", "Concise.NativeCauchyScalars.embed",
                "Concise.NativeSelection.", "Concise.NativeRelationSelection.",
                "Concise.NativeIncidencePlane.ChartMap", BASE + "AxisData", BASE + "MarkedChart",
                BASE + "Journal.", BASE + "TransferBook.meaning")
    for root, deps in roots.items():
        require(root in deps and not deps.intersection(blocked), root)
        require(not any(n.startswith(prefixes) for n in deps), root)
        require(rows[root]["is_theorem"], root)
        if root in strict:
            require(rows[root]["axioms"] == [], root)
            require(not any(n.startswith(("Concise.NativeGaussianRational", "Concise.NativeCauchy"))
                            for n in deps), root)
    pairs = []
    for early, direct in [("mul_comm", "drawing_comm"), ("arithmetic", "drawing_arithmetic")]:
        a, b = [BOOK + "Three." + suffix for suffix in (early, direct)]
        require(rows[a]["type"] == rows[b]["type"], (a, b))
        require(set(rows[a]["axioms"]) == STANDARD and rows[b]["axioms"] == [], (a, b))
        require(a not in roots[b] and b in roots[BOOK + "Three.direct"], (a, b))
        pairs.append(dict(sequence_proof=a, drawing_proof=b, statement=rows[a]["type"],
                          sequence_axioms=rows[a]["axioms"], drawing_axioms=rows[b]["axioms"]))
    members = {"17": ["PencilMoves.finite_readings", "PencilMoves.relational_operators"],
               "18": ["PencilMoves.radial_extensionality"], "19": ["PencilMoves.row_representation"]}
    for ns in members.values():
        for name in ns:
            require(BASE + name in roots[BOOK + "Three.membership"], name)
    for short in ("Three.membership", "Three.direct", "single_iff_three", "membership_iff",
                  "direct_iff", "twenty_iff", "Three.orientations"):
        require(BOOK + short in strict, short)
    residual = {}
    for short in ("witness", "marked_unique", "Three.anisotropy", "Three.compact_total",
                  "Three.point_laws", "Three.metric_laws", "Three.separates", "Realized.recovered", "laws"):
        r = rows[BOOK + short]
        require(set(r["axioms"]) == STANDARD, short)
        residual[short] = r["axioms"]
    return dict(status="passed", same_statement_comparisons=pairs, new_addresses=members,
                language_checks=17, theorem_statement_checks=48, dependency_checks=len(roots),
                axiom_free_roots=len(strict), remaining_dependencies=residual,
                universal_axioms_proved=False, original_assumptions_replaced_by_new_assumptions=False)


if __name__ == "__main__":
    result = inventory()
    file = W / "boundary.json"
    if sys.argv[1:] == ["--create"]:
        with file.open("x") as f:
            json.dump(result, f, ensure_ascii=False, indent=2)
            f.write("\n")
    require(read(file) == result, file)
    print("PASS  Matching arithmetic theorems, new proof addresses and residual dependencies")
