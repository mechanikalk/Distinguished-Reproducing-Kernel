"""Verify the geometry, observation and recovery proof paths."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
DIRECT = ["two_phases","coordinate_turn_excluded","SelectedMotion.read","Central.contact","phase_order_four","phase_invariant","mirror_counterexample","phase_distinct_turn","kernel_readback","measure_readback","opaque_readback","loses_direction","drawn_return","constant_row","measured_metric"]
EXCLUDE = ["LocalBook.Axis.", "LocalBook.PointCheck.", "LocalBook.Pressure.",
           "LocalBook.Profile.Uniform", "LocalBook.Profile.WeakLifts"]
BLOCKED = ["Three.irreflexive", "Three.row_laws", "Three.metric_iff_stable", "Three.rigidity",
           "solution_isomorphism", "solution_exists", "marked_unique"]
LINKS = {
    "kernel_edges": ["compact_zero", "constant_row", "cube_zero", "pair_zero", "compact_value"],
    "measured_pair": ["diagonal_labels"],
    "measurement_return": ["measured_edges", "measured_pair", "diagonal_iff"],
    "label_tests": ["labelled_quadrance", "labelled_edges", "diagonal_labels"],
    "drawn_return": ["measured_pair"],
    "kernel_readback": ["readback","kernel_edges"],
    "opaque_readback": ["label_tests","readback"],
    "RealizesKernel.unique": ["constant_row","RealizesKernel.read"],
    "kernel_recognition": ["transfer_three", "recover","RealizesKernel.read","Readback.restore"],
    "measure_recognition": ["transfer_three", "recover","RealizesMeasures.read","diagonal_iff"],
    "all_returns": ["repeat_recovery","repeat_read","measurement_return","kernel_edges","clean_iff"],
    "two_phases": ["Central.contact", "Central.period_at", "Central.equal", "Central.root",
                   "Central.mark", "phase_reverse", "phase_invariant", "SelectedMotion.read"],
    "coordinate_turn_excluded": ["turn_not_invariant","mirror_counterexample"],
    "loses_direction": ["reversal", "two_actions", "phase_reverse", "phase_iff_scale"],
    "measured_metric": ["faithful_iff", "values_iff", "diagonal_iff"],
    "Orbit.entire_return": ["Orbit.complete", "Orbit.generated_iff", "Orbit.pair_complete",
                            "Orbit.fiber", "Orbit.no_state_book","Orbit.returned"],
    "joint_obstruction": ["infinite_test","Many.pencils_iff","Many.infinite_rows","Many.no_book"],
    "finite_agreement": ["CommonPoint.compact", "CommonPoint.quadrance", "CommonPoint.spread",
                         "CommonPoint.incident","cadd_agree","cmul_agree","cinv_agree",
                         "sample_codes_agree","quick_samples_iff","rapid_iff","common_limit"],
    "rapid_path_iff_codes": ["all_samples", "path_codes", "outputs_iff_quick","quick_iff_rapid",
                             "compute_inv","compute_mul","compute_star","compute_add"],
    "supported_report": ["expanded_justified","expanded_read","run","fold_back","family_closed",
                         "criterion","Preserves.read","earlier_stage","report","finite_agreement",
                         "two_phases","rapid_path_iff_codes","all_returns","opaque_readback"],
    "select_and_recover": ["SelectedMotion.read","supported_report","PresentsPhase.selected"],
    "kernel_certificate": ["supported_report","kernel_recognition"],
    "measure_certificate": ["supported_report","measure_recognition"]
}
AXIS_LINKS = {
    "supported_report": ["internal", "recovered_support","accepted_output","support_congr",
                         "verification","recover_inputs","all_steps","fold_by_location"]
}
PURE = ["constant_row","kernel_edges","measured_pair","diagonal_iff","measurement_return",
        "label_tests","drawn_return","two_phases"]
OPS = ["Nat.add", "Nat.mul", "Nat.sub", "Nat.pow", "Int.add", "Int.mul", "Int.sub"]


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 400 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 992 and d["theorem_count"] == 611, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 400, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 3037 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient") and r["type"]
                for r in types.values()), "Unsupported primitive")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 15, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 1005, "Geometry closure")
    for n in closure:
        require(not any(part in n for part in EXCLUDE), n)
    for root, required in LINKS.items():
        missing = {PROFILE + x for x in required} - paths[PROFILE + root]
        require(not missing, (root, missing))
    for root, required in AXIS_LINKS.items():
        missing = {BOOK + "Axis." + x for x in required} - paths[PROFILE + root]
        require(not missing, (root, missing))
    for root, count in [("two_phases",682), ("phase_invariant",41), ("kernel_edges",548),
                        ("measurement_return",562), ("label_tests",601), ("finite_agreement",1209),
                        ("supported_report",2576), ("kernel_certificate",2583), ("measure_certificate",2583)]:
        require(len(paths[PROFILE + root]) == count, root)
    for root in PURE:
        require(not set(OPS).intersection(paths[PROFILE + root]), root)
    for root in ("kernel_certificate","measure_certificate"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic","idempotent_iff","inverse",
                 "mixed_metric")} <= paths[PROFILE + root], root)
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    older = sorted(n for n in closure if "LocalCheck." in n or "NativeClosureProof." in n)
    require(len(older) == 21, older)
    for root in direct - {PROFILE + "phase_invariant"}:
        require(set(older) <= paths[root] and {BOOK + "Three.ground", BOOK + "Restore"} <= paths[root], root)
    require(not set(older).intersection(paths[PROFILE+"phase_invariant"]), "Unexpected checker")
    return dict(status="passed", explicit_theorems=idx["source_theorems"], public_roots=len(names),
                owned=len(d["rows"]), axiom_dependencies=[], geometric_proofs=DIRECT,
                geometric_closure=len(closure), geometric_exclusions=EXCLUDE,
                inherited_checker_dependencies=older, blocked_global_theorems=BLOCKED,
                roots_without_builtin_operations=PURE, excluded_operations_in_those_roots=OPS,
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
    print("PASS  400 public paths cover all 486 explicit theorems, 15 geometric paths with 1005 dependencies")
