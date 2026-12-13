"""Compare the positional implication proofs with the full feedback paths."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import json
import sys

AXIS = "Concise.NativeIncidenceDiagram.LocalBook.Axis."
DIRECT = ["earlier_key", "position", "visible", "Serial.at_position", "Back.input", "Six.read",
          "selected_bound", "RowEquation.back", "ThreeBack.pressure", "Six.pressure"]
EXCLUDE = ["Axis.Hit", "Axis.EqualSignal", "Axis.Frame", "Axis.Bare", "Axis.Solution", "Axis.Statement",
           "Axis.Machine", "LocalBook.Pressure.", "LocalBook.Three", "LocalBook.PointCheck.",
           "LocalCheck.", "NativeClosureProof.check", "Axis.Accept", "Axis.Holds", "Axis.NoReturn",
           "Axis.Strengthened", "Axis.Support", "Axis.Returned", "Axis.UniqueMachine"]
LINKS = {
    "ThreeBack.pressure": ["Serial.at_position", "Back.input", "earlier_key", "initial_iff", "Locate"],
    "Six.pressure": ["position", "visible", "Six.read", "earlier_key", "Locate"],
    "pressure_rows": ["from_pressure", "locate_hit", "entry_iff", "hit_iff"],
    "verification": ["threeBack_iff", "rows_iff_solution", "six_iff_inputs", "recover_inputs"],
    "strengthened_iff": ["returned_iff", "verification"],
    "fold_by_location": ["recover_inputs", "same_models", "fold", "accepted_output", "statement_lift"],
    "all_steps": ["fold_by_location", "ThreeBack.pressure", "Six.pressure", "pressure_six"],
    "one_certificate_iff": ["strengthened_iff", "strengthened_values"],
    "recovered_support": ["internal", "same_support", "Solution.unique", "strengthened_iff"],
    "close_rows": ["all_steps", "recovered_support", "verification", "RowEquation.back"]
}


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"]}
    require(len(names) == len(d["constructive"]) == 34 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 58 and d["theorem_count"] == 39, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 34, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 1731 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient") and r["type"]
                for r in types.values()), "Unsupported primitive")
    direct = {AXIS + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 10, "Positional roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 405, "Positional closure")
    for n in closure:
        require(not any(part in n for part in EXCLUDE), n)
    for root, required in LINKS.items():
        missing = {AXIS + x for x in required} - paths[AXIS + root]
        require(not missing, (root, missing))
    for root, count in [("ThreeBack.pressure",364), ("Six.pressure",339)]:
        require(len(paths[AXIS + root]) == count, root)
    return dict(status="passed", explicit_theorems=len(names), owned=len(d["rows"]), axiom_dependencies=[],
                positional_proofs=DIRECT, positional_closure=len(closure), exclusions=EXCLUDE,
                transitive_closure=len(types), required_paths=LINKS,
                sizes={n: len(paths[AXIS+n]) for n in LINKS})


if __name__ == "__main__":
    data = inventory()
    dest = W / "boundary.json"
    if sys.argv[1:] == ["--create"]:
        with dest.open("x") as f:
            json.dump(data, f, indent=2)
            f.write("\n")
    require(read(dest) == data, "Boundary comparison")
    print("PASS  34 theorem paths including 10 positional paths with 405 dependencies")
