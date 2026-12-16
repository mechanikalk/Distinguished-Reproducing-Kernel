"""Verify mathematical comparison paths and the complete fold-back proof."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
DIRECT = ["axis_tests","comparison_iff","Compares.exact","Compares.agree","rows_unique",
          "Covers.onto_iff","SameTable.rows","two_actions"]
EXCLUDE = ["LocalBook.Axis.", "LocalBook.PointCheck.", "LocalBook.Pressure.",
           "LocalBook.Profile.Uniform", "LocalBook.Profile.WeakLifts"]
BLOCKED = ["Three.irreflexive", "Three.row_laws", "Three.metric_iff_stable", "Three.rigidity",
           "solution_isomorphism", "solution_exists", "marked_unique"]
LINKS = {
    "axis_tests": ["reached_equal", "polar_single"],
    "comparison_iff": ["axis_tests", "Covers.incident", "Compares.covers", "SameTable.compare",
                       "ScalarMap.plus", "ScalarMap.times", "star_tests"],
    "Compares.agree": ["Matches.unique", "matches_iff_row"],
    "two_actions": ["unique_rows", "unique_axis", "action_cases"],
    "Covers.upgrade": ["Covers.pull", "Covers.arrivals_iff", "Covers.limits", "Covers.preimage",
                       "Covers.encoded", "Covers.rapid", "Covers.int_equal", "Covers.nat_le"],
    "function_iff": ["Selects.bundle", "Marked.graph", "comparison_iff"],
    "metric_iff": ["loop_iff_obstruction", "finite_coverage", "path_of_loop", "rapid_path_nonzero"],
    "criterion": ["Preserves.read", "earlier_stage", "attach_models"],
    "criterion_preserved": ["criterion"],
    "depths_iff": ["Preserves.iterate","Preserves.justified"],
    "family_closed": ["depths_iff", "AllDepths.read"],
    "checked_original": ["checked_iff", "checks"],
    "fold_back": ["all_replays", "read_back", "family_closed", "criterion_preserved",
                  "results", "comparisons", "metric_iff", "Covers.upgrade", "function_iff", "two_actions"]
}
AXIS_LINKS = {
    "Preserves.read": ["accepted_output", "all_steps", "hit_iff", "fold_by_location"],
    "fold_back": ["internal", "recovered_support", "accepted_output", "support_congr",
                  "verification", "ThreeBack.pressure", "recover_inputs"]
}


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 188 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 319 and d["theorem_count"] == 224, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 188, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 2106 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient") and r["type"]
                for r in types.values()), "Unsupported primitive")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 8, "Comparison roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 781, "Comparison closure")
    for n in closure:
        require(not any(part in n for part in EXCLUDE), n)
    for root, required in LINKS.items():
        missing = {PROFILE + x for x in required} - paths[PROFILE + root]
        require(not missing, (root, missing))
    for root, required in AXIS_LINKS.items():
        missing = {BOOK + "Axis." + x for x in required} - paths[PROFILE + root]
        require(not missing, (root, missing))
    for root, count in [("axis_tests",398), ("comparison_iff",562), ("two_actions",684),
                        ("criterion",1731), ("fold_back",2079)]:
        require(len(paths[PROFILE + root]) == count, root)
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    older = sorted(n for n in closure if "LocalCheck." in n or "NativeClosureProof." in n)
    require(len(older) == 21, older)
    for root in direct:
        require(set(older) <= paths[root] and {BOOK + "Three.ground", BOOK + "Restore"} <= paths[root], root)
    return dict(status="passed", explicit_theorems=idx["source_theorems"], public_roots=len(names),
                owned=len(d["rows"]), axiom_dependencies=[], comparison_proofs=DIRECT,
                comparison_closure=len(closure), comparison_exclusions=EXCLUDE,
                inherited_checker_dependencies=older, blocked_global_theorems=BLOCKED,
                transitive_closure=len(types), required_paths=LINKS, required_axis_paths=AXIS_LINKS,
                sizes={n: len(paths[PROFILE+n]) for n in LINKS})


if __name__ == "__main__":
    data = inventory()
    dest = W / "boundary.json"
    if sys.argv[1:] == ["--create"]:
        with dest.open("x") as f:
            json.dump(data, f, indent=2)
            f.write("\n")
    require(read(dest) == data, "Boundary comparison")
    print("PASS  188 public paths cover all 197 explicit theorems, 8 comparison paths with 781 dependencies")
