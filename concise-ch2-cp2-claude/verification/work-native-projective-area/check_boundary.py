"""Check exact kernel replay families, mathematical frontiers and area ratios from incidence."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
INDEXED = [
    "AreaLaw.ChartAt",
    "AreaLaw.Measured",
    "AreaLaw.Ratio",
    "AreaLaw.Regular",
    "AreaLaw.Secant"
]
SIGNALS = [
    "AreaLaw.AreaQuadrance",
    "AreaLaw.AreaSpread",
    "AreaLaw.FromMetric",
    "AreaLaw.GramAreas",
    "AreaLaw.RepeatArea",
    "AreaLaw.SignedRatio"
]
WHOLE = [
    "AreaLaw.FiniteRatio",
    "AreaLaw.RealizedTable",
    "AreaLaw.Reflects",
    "AreaLaw.Samples",
    "AreaLaw.Survey"
]
PROBE = [
    "AreaLaw.any_pair",
    "AreaLaw.gram_iff",
    "AreaLaw.sample_iff",
    "AreaLaw.survey_iff",
    "AreaLaw.volume_iff"
]
PRIMITIVES = [
    "AreaLaw.AreaBit",
    "AreaLaw.AreaBoth",
    "AreaLaw.AreaDifference",
    "AreaLaw.AreaEither",
    "AreaLaw.AreaInverse",
    "AreaLaw.AreaPower",
    "AreaLaw.AreaProduct",
    "AreaLaw.AreaSum"
]
DIRECT = [
    "AreaLaw.any_pair",
    "AreaLaw.area_arithmetic",
    "AreaLaw.area_bit_iff",
    "AreaLaw.area_both_iff",
    "AreaLaw.area_by_columns",
    "AreaLaw.area_difference_iff",
    "AreaLaw.area_either_iff",
    "AreaLaw.area_gates",
    "AreaLaw.area_input_reading",
    "AreaLaw.area_inverse_iff",
    "AreaLaw.area_inverse_laws",
    "AreaLaw.area_minus",
    "AreaLaw.area_operations",
    "AreaLaw.area_plus",
    "AreaLaw.area_power_add",
    "AreaLaw.area_power_exists",
    "AreaLaw.area_power_iff",
    "AreaLaw.area_power_mul",
    "AreaLaw.area_power_unique_iff",
    "AreaLaw.area_power_value",
    "AreaLaw.area_product_iff",
    "AreaLaw.area_replay",
    "AreaLaw.area_sign",
    "AreaLaw.area_state_iff",
    "AreaLaw.area_sum_columns",
    "AreaLaw.area_sum_iff",
    "AreaLaw.area_times",
    "AreaLaw.area_truth",
    "AreaLaw.bootstrap_areas",
    "AreaLaw.builds",
    "AreaLaw.chart_domain",
    "AreaLaw.chart_total",
    "AreaLaw.chord_column",
    "AreaLaw.complement",
    "AreaLaw.cube_odd",
    "AreaLaw.dual_odd",
    "AreaLaw.finite_complete",
    "AreaLaw.finite_sound",
    "AreaLaw.from_metric",
    "AreaLaw.from_metric_replay",
    "AreaLaw.gram_iff",
    "AreaLaw.gram_quadrance",
    "AreaLaw.gram_spread",
    "AreaLaw.measure_forces",
    "AreaLaw.measure_frame",
    "AreaLaw.mirror_form",
    "AreaLaw.mirror_read",
    "AreaLaw.mirror_reverse",
    "AreaLaw.mirror_value",
    "AreaLaw.normalise",
    "AreaLaw.odd_fixed",
    "AreaLaw.pole_forced",
    "AreaLaw.probe_row",
    "AreaLaw.ratio_iff",
    "AreaLaw.realized_table",
    "AreaLaw.reciprocal_odd",
    "AreaLaw.regular_iff",
    "AreaLaw.repeat_area",
    "AreaLaw.sample_column",
    "AreaLaw.sample_exists",
    "AreaLaw.sample_iff",
    "AreaLaw.scale_replace",
    "AreaLaw.secant_forces",
    "AreaLaw.secant_iff",
    "AreaLaw.secant_total",
    "AreaLaw.shift_add",
    "AreaLaw.shift_eq",
    "AreaLaw.shift_zero",
    "AreaLaw.shuffle",
    "AreaLaw.signed_ratio",
    "AreaLaw.signed_ratio_replay",
    "AreaLaw.signed_unique",
    "AreaLaw.signed_volume",
    "AreaLaw.signed_volume_channel",
    "AreaLaw.slope_iff",
    "AreaLaw.slope_pair",
    "AreaLaw.slope_single",
    "AreaLaw.solve_slope",
    "AreaLaw.step_exists",
    "AreaLaw.stretch_exists",
    "AreaLaw.stretch_pair",
    "AreaLaw.stretch_slope",
    "AreaLaw.survey_calibration",
    "AreaLaw.survey_iff",
    "AreaLaw.survey_replay",
    "AreaLaw.survey_sound",
    "AreaLaw.survey_state",
    "AreaLaw.survey_unique",
    "AreaLaw.symmetry_limit",
    "AreaLaw.transpose_actions",
    "AreaLaw.transpose_agree_iff",
    "AreaLaw.transpose_common_cube",
    "AreaLaw.transpose_constant",
    "AreaLaw.transpose_counterexample",
    "AreaLaw.transpose_cube",
    "AreaLaw.transpose_diagonal",
    "AreaLaw.transpose_distinct",
    "AreaLaw.transpose_dual",
    "AreaLaw.transpose_edges",
    "AreaLaw.transpose_entry",
    "AreaLaw.transpose_fails",
    "AreaLaw.transpose_generated_iff",
    "AreaLaw.transpose_incidence",
    "AreaLaw.transpose_keeps",
    "AreaLaw.transpose_kernel",
    "AreaLaw.transpose_label",
    "AreaLaw.transpose_movable",
    "AreaLaw.transpose_not_generated",
    "AreaLaw.transpose_obstruction",
    "AreaLaw.transpose_pole",
    "AreaLaw.transpose_probes",
    "AreaLaw.transpose_projects",
    "AreaLaw.transpose_recompute",
    "AreaLaw.transpose_rows",
    "AreaLaw.transpose_scale_iff",
    "AreaLaw.transpose_selected",
    "AreaLaw.transpose_shift_test",
    "AreaLaw.transpose_star",
    "AreaLaw.transpose_turn_cube",
    "AreaLaw.transpose_value",
    "AreaLaw.transpose_volume",
    "AreaLaw.transpose_witness",
    "AreaLaw.volume_area",
    "AreaLaw.volume_cross",
    "AreaLaw.volume_det",
    "AreaLaw.volume_entry",
    "AreaLaw.volume_factor",
    "AreaLaw.volume_iff",
    "AreaLaw.volume_opposite_shift",
    "AreaLaw.volume_shift_single",
    "AreaLaw.volume_stretch",
    "AreaLaw.volume_total",
    "AreaLaw.wedge_axes",
    "AreaLaw.wedge_axis",
    "AreaLaw.wedge_change",
    "AreaLaw.wedge_columns",
    "AreaLaw.wedge_comp",
    "AreaLaw.wedge_expand",
    "AreaLaw.wedge_flip",
    "AreaLaw.wedge_frame",
    "AreaLaw.wedge_image",
    "AreaLaw.wedge_left",
    "AreaLaw.wedge_mix_add",
    "AreaLaw.wedge_mix_diff",
    "AreaLaw.wedge_mix_mul",
    "AreaLaw.wedge_mix_single",
    "AreaLaw.wedge_mix_total",
    "AreaLaw.wedge_right",
    "AreaLaw.wedge_self",
    "AreaLaw.wedge_shift_single",
    "AreaLaw.wedge_single",
    "AreaLaw.wedge_stretch",
    "AreaLaw.wedge_total",
    "AreaLaw.wedge_vec_add",
    "AreaLaw.wedge_vec_fixed",
    "AreaLaw.wedge_vec_frame",
    "AreaLaw.wedge_vec_intro",
    "AreaLaw.wedge_vec_pair",
    "AreaLaw.wedge_vec_scale",
    "AreaLaw.RealizedTable.output"
]
LINKS = {
    "AreaLaw.sample_iff": [
        "AreaLaw.chord_column",
        "AreaLaw.slope_iff",
        "AreaLaw.solve_slope"
    ],
    "AreaLaw.any_pair": [
        "AreaLaw.wedge_change",
        "AreaLaw.wedge_image",
        "AreaLaw.sample_iff",
        "AreaLaw.step_exists"
    ],
    "AreaLaw.gram_iff": [
        "AreaLaw.area_by_columns",
        "AreaLaw.area_product_iff",
        "AreaLaw.normalise"
    ],
    "AreaLaw.area_arithmetic": [
        "AreaLaw.area_power_iff",
        "AreaLaw.area_minus",
        "AreaLaw.area_times",
        "AreaLaw.area_plus"
    ],
    "AreaLaw.survey_iff": [
        "AreaLaw.odd_fixed",
        "AreaLaw.dual_odd",
        "AreaLaw.pole_forced",
        "AreaLaw.mirror_read",
        "AreaLaw.finite_complete",
        "AreaLaw.signed_volume",
        "AreaLaw.step_exists",
        "AreaLaw.sample_iff",
        "AreaLaw.volume_iff",
        "AreaLaw.wedge_image"
    ],
    "AreaLaw.bootstrap_areas": [
        "AreaLaw.gram_iff",
        "AreaLaw.from_metric",
        "AreaLaw.area_arithmetic",
        "AreaLaw.area_power_unique_iff",
        "AreaLaw.survey_iff",
        "AreaLaw.signed_ratio"
    ],
    "AreaLaw.RealizedTable.output": [
        "AreaLaw.bootstrap_areas",
        "AreaLaw.area_replay",
        "AreaLaw.survey_iff"
    ],
    "AreaLaw.symmetry_limit": [
        "AreaLaw.transpose_counterexample",
        "AreaLaw.survey_calibration",
        "AreaLaw.realized_table"
    ],
    "AreaLaw.RealizedTable.solution": [
        "AreaLaw.RealizedTable.output",
        "AreaLaw.symmetry_limit"
    ],
    "AreaLaw.generated_by_area": [
        "AreaLaw.RealizedTable.output",
        "AreaLaw.survey_sound"
    ],
    "supported_area": [
        "AreaLaw.bootstrap_areas",
        "AreaLaw.survey_iff",
        "AreaLaw.symmetry_limit",
        "area_report",
        "areaBook_read",
        "runArea"
    ],
    "AreaLaw.exact_table": [
        "supported_area",
        "supported_continuity",
        "AreaLaw.realized_table"
    ]
}
AXIS_LINKS = {
    "supported_area": ["internal", "recovered_support", "accepted_output", "support_congr",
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
        "initial": family("initial", INDEXED, 35, "f3e6e6f3269f6830e8168a50099720bd13cf3f0e17fc82cb3d85c789bb702bed"),
        "signals": family("signals", SIGNALS, 105, "f8e1e42472b441720cd380b6d9bdcf1c09d84691d66e1f9d1bafebf8ee4e3f5a"),
        "whole": family("whole", WHOLE, 138, "6eb6bc48d64631559da0c95ee2407282890b1d65964bec06ccee7caa85c0c3a2"),
        "probe": family("probe", PROBE, 537, "f16955483a722480d509d61372afb85f9aac7c19830a661b57e3e6f9f11e1102"),
        "definitions": family("definitions", PRIMITIVES, 30, "04648bf300bbe0a82b2278e210ca049cd93a8f862fecf34c44478541e739e2b7"),
    }
    for label in ["initial", "definitions"]:
        require(not any(n.startswith("Bool") for n in entries[label]), "External truth values")
    for label in ["initial", "signals", "whole", "definitions"]:
        blocked = ["Seed.Cube", "Seed.Dual", "Generation.Curve", "Generation.Calibration",
                   "Projective.metric", "Projective.quadrance", "Projective.spread",
                   "Projective.exponent", "Seed.Recompute", "Generation.Verified",
                   "Continuity.Reproducing", "AreaLaw.Slope", "AreaLaw.AreaArithmetic"]
        names = set(entries[label])
        require(not names.intersection(PROFILE + n for n in blocked), label)
        require(not names.intersection("Concise.NativeIncidenceDiagram." + n for n in
                ("SignedVolume", "Volume", "Stretch", "Metric")), label)
    require(not set(entries["whole"]).intersection(PROFILE + "AreaLaw." + n for n in
            ("SignedRatio", "Ratio", "FromMetric", "RepeatArea")), "Exceptional response supplied")
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 172 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 274 and d["theorem_count"] == 209, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 172, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 5419 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 160, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 1846, "Geometry closure")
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
            "Secants and area proof replay")

    compare = {"AreaLaw.RealizedTable.output", "AreaLaw.symmetry_limit"}
    geometric = ["Basis.SelectedLimits", "Basis.Coverage", "Basis.Basic", "Flow.GraphClosed",
                 "Flow.TableLimits", "Flow.Sample", "Seed.ReachedStep", "Flow.Continuity",
                 "Seed.InitialRows", "Seed.Limits", "Flow.Ready", "Flow.ClosedTable"]
    route_exclusions = {name: geometric for name in DIRECT if name not in compare}
    require(len(route_exclusions) == 158, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    test = ["AreaLaw.SignedRatio", "AreaLaw.FromMetric", "AreaLaw.Ratio", "AreaLaw.AreaReplay",
            "Generation.Calibration", "Generation.Curve", "Direction.Mobile", "Continuity.Settled"]
    require(not paths[PROFILE + "AreaLaw.survey_iff"].intersection(PROFILE + n for n in test),
            "Survey proof may not rely on totalised ratios or the old calibration")
    require(not set(families["probe"]).intersection(PROFILE + n for n in
            ["Direction.Mobile", "Generation.Planar", "Generation.Curve", "Continuity.Settled",
             "Basis.Coverage", "Seed.Recompute"]), "Strong assumptions in local geometry")
    for root in ("supported_area", "AreaLaw.RealizedTable.solution", "AreaLaw.exact_table"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[PROFILE + root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 160 and set(independent) == direct and len(pure) == 78, "Arithmetic boundary")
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
    print("PASS  24 definitions, 160 proofs free of Nat, all 172 named theorems replayed")
