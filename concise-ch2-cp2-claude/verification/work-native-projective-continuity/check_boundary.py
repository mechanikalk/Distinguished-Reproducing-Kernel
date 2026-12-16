"""Check exact kernel replay families, mathematical frontiers and continuity from incidence."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
INDEXED = [
    "Continuity.Balance",
    "Continuity.Generator",
    "Continuity.Intersects",
    "Continuity.Radius",
    "Continuity.Retains"
]
SIGNALS = [
    "Continuity.Cover",
    "Continuity.Filled",
    "Continuity.Realized",
    "Continuity.Settled",
    "Continuity.Source"
]
WHOLE = [
    "Continuity.Reproducing"
]
PROBE = [
    "Continuity.pass_slice",
    "Continuity.probe_iff",
    "Continuity.stable_iff"
]
PRIMITIVES = [
    "Continuity.Bound",
    "Continuity.Common",
    "Continuity.Finish",
    "Continuity.Finite",
    "Continuity.OneEnd",
    "Continuity.PreservesThree",
    "Continuity.PreservesTwo",
    "Continuity.RatioPair",
    "Continuity.Separated",
    "Continuity.SignedRatio",
    "Continuity.Small",
    "Continuity.Tail",
    "Continuity.reverseExpr"
]
DIRECT = [
    "Continuity.add_end",
    "Continuity.at_end",
    "Continuity.balance_at",
    "Continuity.balance_iff",
    "Continuity.ball_from",
    "Continuity.ball_iff",
    "Continuity.ball_reverse",
    "Continuity.ball_to",
    "Continuity.basis_all",
    "Continuity.both_tails",
    "Continuity.bound_exact",
    "Continuity.bound_mul",
    "Continuity.bound_opp",
    "Continuity.bound_quarter",
    "Continuity.bound_sum",
    "Continuity.bound_zero",
    "Continuity.close_add",
    "Continuity.close_chain",
    "Continuity.close_mul",
    "Continuity.close_three",
    "Continuity.control_end",
    "Continuity.control_iff",
    "Continuity.control_star_axis",
    "Continuity.cover_generator",
    "Continuity.cover_iff",
    "Continuity.coverage_iff",
    "Continuity.end_of_intersection",
    "Continuity.endpoint_equal",
    "Continuity.expr_finite",
    "Continuity.feedback_basis",
    "Continuity.feedback_iff",
    "Continuity.filled_settled",
    "Continuity.finish_iff",
    "Continuity.finite_add",
    "Continuity.finite_axis",
    "Continuity.finite_near",
    "Continuity.fixed_iff",
    "Continuity.follow",
    "Continuity.generator_action",
    "Continuity.generator_basis",
    "Continuity.generator_iff",
    "Continuity.generator_pair",
    "Continuity.generator_reading",
    "Continuity.graph_iff",
    "Continuity.intersection_contact",
    "Continuity.intersection_iff",
    "Continuity.intersection_of_end",
    "Continuity.limit_iff",
    "Continuity.limits_of_finish",
    "Continuity.limits_one_end",
    "Continuity.limits_unique",
    "Continuity.local_bound",
    "Continuity.map_ball",
    "Continuity.map_end_axis",
    "Continuity.map_live_term",
    "Continuity.map_mark",
    "Continuity.map_norm",
    "Continuity.map_opposite",
    "Continuity.map_plus",
    "Continuity.map_positive",
    "Continuity.map_radial",
    "Continuity.map_sample_axis",
    "Continuity.map_star",
    "Continuity.map_times",
    "Continuity.mate_factor",
    "Continuity.mirror_skew",
    "Continuity.mul_end",
    "Continuity.norm_parallelogram",
    "Continuity.now",
    "Continuity.on_turn",
    "Continuity.opposite_norm",
    "Continuity.orient_limits",
    "Continuity.orient_limits_iff",
    "Continuity.orient_printed",
    "Continuity.orient_uniqueness",
    "Continuity.orient_visits",
    "Continuity.panel_limits_one_end",
    "Continuity.param_end",
    "Continuity.param_finite",
    "Continuity.param_sample_axis",
    "Continuity.pass_add",
    "Continuity.pass_contact",
    "Continuity.pass_inverse",
    "Continuity.pass_mul",
    "Continuity.pass_slice",
    "Continuity.pass_star",
    "Continuity.pos_add",
    "Continuity.pos_axis",
    "Continuity.pos_div",
    "Continuity.pos_half",
    "Continuity.pos_inv",
    "Continuity.pos_mark_product",
    "Continuity.pos_mark_rep",
    "Continuity.pos_mark_sum",
    "Continuity.pos_mul",
    "Continuity.pos_nonzero",
    "Continuity.pos_rep",
    "Continuity.pos_unit",
    "Continuity.preserves_probe",
    "Continuity.printed_iff",
    "Continuity.probe_iff",
    "Continuity.probe_pair",
    "Continuity.radius_cofinal",
    "Continuity.radius_exists",
    "Continuity.radius_extend",
    "Continuity.radius_fast",
    "Continuity.radius_near",
    "Continuity.radius_positive",
    "Continuity.radius_unique",
    "Continuity.range_iff",
    "Continuity.ratio_bound",
    "Continuity.ratio_pair_add",
    "Continuity.ratio_pair_mate",
    "Continuity.ratio_pair_norm",
    "Continuity.ratio_pair_real",
    "Continuity.ratio_pair_scale",
    "Continuity.ratio_sum",
    "Continuity.realized_iff",
    "Continuity.reproducing_iff",
    "Continuity.reproduction_test",
    "Continuity.reverse_expr",
    "Continuity.reverse_imag",
    "Continuity.run_iff",
    "Continuity.run_intersection",
    "Continuity.separated_iff_still",
    "Continuity.separated_of_contact",
    "Continuity.separated_of_one",
    "Continuity.separated_of_still",
    "Continuity.settled_filled",
    "Continuity.settled_iff",
    "Continuity.settled_point",
    "Continuity.settled_separated",
    "Continuity.settled_stable",
    "Continuity.site_finite",
    "Continuity.site_ratio_pair",
    "Continuity.skew_match",
    "Continuity.skew_norm_iff",
    "Continuity.skew_quotient",
    "Continuity.source_iff",
    "Continuity.sr_add",
    "Continuity.sr_axis",
    "Continuity.sr_div_pos",
    "Continuity.sr_fixed",
    "Continuity.sr_mark",
    "Continuity.sr_mark_gap",
    "Continuity.sr_mixed",
    "Continuity.sr_mul",
    "Continuity.sr_mul_pos",
    "Continuity.sr_neg",
    "Continuity.sr_opp_flip",
    "Continuity.sr_opp_unique",
    "Continuity.sr_pos_fixed",
    "Continuity.sr_pos_gap",
    "Continuity.sr_square",
    "Continuity.sr_unit",
    "Continuity.stable_at",
    "Continuity.stable_iff",
    "Continuity.star_ball",
    "Continuity.star_end",
    "Continuity.still_ball",
    "Continuity.still_common",
    "Continuity.still_end_iff",
    "Continuity.still_of_one",
    "Continuity.still_offset",
    "Continuity.still_source",
    "Continuity.sum_estimate",
    "Continuity.table_limit_iff",
    "Continuity.tail_map",
    "Continuity.take_sample",
    "Continuity.unique_end",
    "Continuity.unique_iff",
    "Continuity.Reproducing.output"
]
LINKS = {
    "Continuity.expr_finite": [
        "Continuity.ratio_bound",
        "Continuity.ratio_pair_norm",
        "Continuity.site_finite",
        "Continuity.mate_factor",
        "Continuity.sr_square"
    ],
    "Continuity.pass_mul": [
        "Continuity.mul_end",
        "Continuity.close_mul",
        "Continuity.endpoint_equal",
        "Continuity.param_finite",
        "Continuity.bound_mul",
        "Continuity.bound_sum",
        "Continuity.expr_finite"
    ],
    "Continuity.pass_slice": [
        "Continuity.pass_star",
        "Continuity.pass_mul",
        "Continuity.pass_add",
        "Continuity.map_ball",
        "Continuity.star_ball"
    ],
    "Continuity.generator_iff": [
        "Continuity.skew_quotient",
        "Continuity.skew_match"
    ],
    "Continuity.end_of_intersection": [
        "Continuity.radius_fast",
        "Continuity.radius_cofinal",
        "Continuity.close_three"
    ],
    "Continuity.run_intersection": [
        "Continuity.intersection_iff",
        "Continuity.printed_iff",
        "Continuity.reverse_expr"
    ],
    "Continuity.probe_iff": [
        "Continuity.separated_of_contact",
        "Continuity.still_offset",
        "Continuity.preserves_probe",
        "Continuity.stable_at",
        "Continuity.pass_mul",
        "Continuity.pass_contact",
        "Continuity.pass_inverse",
        "Continuity.pass_star",
        "Continuity.pass_add"
    ],
    "Continuity.stable_iff": [
        "Continuity.probe_iff",
        "Continuity.probe_pair",
        "Continuity.preserves_probe"
    ],
    "Continuity.settled_stable": [
        "Continuity.stable_iff",
        "Continuity.intersection_contact"
    ],
    "Continuity.limit_iff": [
        "Continuity.pass_slice",
        "Continuity.still_end_iff",
        "Continuity.limits_of_finish",
        "Continuity.separated_of_one"
    ],
    "Continuity.feedback_iff": [
        "Continuity.settled_stable",
        "Continuity.filled_settled"
    ],
    "Continuity.generator_basis": [
        "Continuity.generator_iff",
        "Continuity.cover_iff",
        "Continuity.settled_iff",
        "Direction.selected_phase"
    ],
    "Continuity.feedback_basis": [
        "Continuity.generator_basis",
        "Continuity.feedback_iff",
        "Continuity.cover_generator"
    ],
    "Continuity.Reproducing.output": [
        "Continuity.generator_pair",
        "Continuity.generator_reading",
        "Continuity.settled_filled",
        "Continuity.generator_basis",
        "Continuity.stable_iff"
    ],
    "Continuity.Reproducing.solution": [
        "Continuity.generator_pair",
        "Continuity.generator_basis",
        "supported_continuity",
        "continuity_report",
        "Continuity.graph_iff",
        "generation_report"
    ],
    "Continuity.exact_table": [
        "Continuity.reproducing_iff",
        "supported_continuity",
        "Generation.exact_table"
    ],
    "supported_continuity": [
        "continuity_report",
        "runContinuity",
        "continuityBook_justified",
        "Continuity.probe_iff",
        "Continuity.pass_slice",
        "Continuity.graph_iff",
        "Continuity.reverse_expr"
    ]
}
AXIS_LINKS = {
    "supported_continuity": ["internal", "recovered_support", "accepted_output", "support_congr",
                        "verification", "recover_inputs", "all_steps", "fold_by_location"],
}
BLOCKED = ["Three.irreflexive", "Three.row_laws", "Three.metric_iff_stable", "Three.rigidity",
           "solution_isomorphism", "solution_exists", "marked_unique"]
EXCLUDE = ["LocalBook.Axis.", "LocalBook.PointCheck.", "LocalBook.Pressure",
           "LocalBook.Profile.Uniform", "LocalBook.Profile.WeakLifts", "LocalBook.Three",
           "LocalBook.Restore", "LocalCheck.", "NativeClosureProof.", "GaussianCode",
           "PointTests", "ArithmeticLaws", "Projective.power", "Profile.Seed.Limits"]


def family(label, roots, count, digest):
    row = read(W / "kernel-replay.json")[label]
    names = set(row["submitted"])
    require(set(row["roots"]) == {PROFILE + n for n in roots}, label)
    require(len(names) == len(row["submitted"]) == count, label)
    data = ("\n".join(sorted(names)) + "\n").encode()
    require(hashlib.sha256(data).hexdigest() == digest, "Changed raw dependencies")
    for n in names:
        require(not any(part in n for part in EXCLUDE), n)
        require(not n.startswith(("Nat", "Int", "List", "Float", "Rat")), n)
    return sorted(names)


def raw_families():
    entries = {
        "initial": family("initial", INDEXED, 39, "35dcdc3a8ecc8c9dba6a862cbe652b9d5ba91c039608dd71ee508a67867ab6c5"),
        "signals": family("signals", SIGNALS, 57, "c1604765342154e6061186c4600d36187ee6626c86b26261cf0dfe1c58c13c2e"),
        "whole": family("whole", WHOLE, 130, "c105f4f7b5e90e82f3ae82d2aaba4e6cc0ca91e1118a93c63582e3688478f3d0"),
        "probe": family("probe", PROBE, 1074, "92edf219cf238c3d8cc5c134b9b22b25bbe379b542b6ff25f29c87279f79be7c"),
        "definitions": family("definitions", PRIMITIVES, 88, "08b93296a9a006fb02bc67b00a3af6a2a9162e1126e4dfb2aa00c8d54d52c1ef"),
    }
    for label in ["initial", "signals", "definitions"]:
        require(not any(n.startswith("Bool") for n in entries[label]), "External truth values")
    for label in ["initial", "signals", "whole"]:
        banned = ["Flow.End", "Basis.Turning", "Basis.SelectedLimits", "Basis.Coverage",
                  "Basis.Intrinsic", "Seed.Cube", "Seed.Dual", "Generation.Equator",
                  "Generation.Verified", "Continuity.Separated", "Continuity.OneEnd",
                  "Flow.TableLimits", "Flow.GraphClosed", "Continuity.Finish"]
        require(not set(entries[label]).intersection(PROFILE + n for n in banned), label)
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 183 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 246 and d["theorem_count"] == 199, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 183, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 5206 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 172, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 1603, "Geometry closure")
    for n in closure:
        require(not any(part in n for part in EXCLUDE), n)
        require(not n.startswith(("Nat", "Int", "List", "Float", "Rat")), n)
    for root, required in LINKS.items():
        missing = {PROFILE + x for x in required} - paths[PROFILE + root]
        require(not missing, (root, missing))
    for root, required in AXIS_LINKS.items():
        missing = {BOOK + "Axis." + x for x in required} - paths[PROFILE + root]
        require(not missing, (root, missing))
    families = raw_families()
    for name, members in families.items():
        require(set(members) <= set(types), name)
    require(set(families["probe"]) == set().union(*(paths[PROFILE + n] for n in PROBE)),
            "Contact and continuity proof replay")

    # Explicit comparisons, including inputs or outputs stated using prior criteria.
    compare = {"Continuity." + s for s in [
        "basis_all", "cover_iff", "coverage_iff", "feedback_basis", "generator_basis",
        "graph_iff", "limit_iff", "limits_of_finish", "limits_one_end", "limits_unique",
        "orient_limits", "orient_limits_iff", "panel_limits_one_end", "range_iff",
        "reproducing_iff", "settled_iff", "table_limit_iff", "Reproducing.output"]}
    geometric = ["Basis.SelectedLimits", "Basis.Coverage", "Basis.Basic", "Flow.GraphClosed",
                 "Flow.TableLimits", "Flow.Sample", "Seed.ReachedStep", "Flow.Continuity",
                 "Seed.InitialRows", "Seed.Limits", "Flow.Ready", "Flow.ClosedTable"]
    route_exclusions = {name: geometric for name in DIRECT if name not in compare}
    require(len(route_exclusions) == 154, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    test = {"Continuity." + n for n in
            ["Cover", "Settled", "Filled", "Finish", "OneEnd", "Realized", "Reproducing"]}
    require(not set(families["probe"]).intersection(PROFILE + n for n in test), "Circular test")
    for root in ("supported_continuity", "Continuity.Reproducing.solution", "Continuity.exact_table"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[PROFILE + root], root)
    for root, count in [("Continuity.probe_iff",1060), ("Continuity.stable_iff",1068),
                        ("Continuity.pass_slice",996), ("Continuity.end_of_intersection",851),
                        ("Continuity.generator_basis",1114), ("Continuity.settled_point",874),
                        ("Continuity.Reproducing.output",1565), ("Continuity.Reproducing.solution",5166)]:
        require(len(paths[PROFILE + root]) == count, root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 172 and set(independent) == direct and len(pure) == 75, "Arithmetic boundary")
    return dict(status="passed", families=families, route_exclusions=route_exclusions,
                explicit_theorems=idx["source_theorems"], public_roots=len(names),
                owned=len(d["rows"]), axiom_dependencies=[], geometric_proofs=DIRECT,
                geometric_closure=len(closure), geometric_exclusions=EXCLUDE,
                blocked_global_theorems=BLOCKED, roots_without_Nat=independent,
                roots_without_Bool_Nat_Int_List=pure, transitive_closure=len(types),
                required_paths=LINKS, required_axis_paths=AXIS_LINKS,
                sizes={n: len(paths[PROFILE+n]) for n in LINKS})


if __name__ == "__main__":
    data = inventory()
    dest = W / "boundary.json"
    if sys.argv[1:] == ["--create"]:
        with dest.open("x") as out:
            json.dump(data, out, ensure_ascii=False, indent=2)
            out.write("\n")
    require(read(dest) == data, "Dependency inventory out of date")
    print("PASS  24 definitions, 172 proofs free of Nat, 183 public proof dependencies cover 186 explicit theorems")
