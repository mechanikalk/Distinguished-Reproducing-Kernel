"""Check exact kernel replay families, mathematical frontiers and projective proportions."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
DIRECT = [
    "Generation.anchor_edge",
    "Generation.anchor_of_panel",
    "Generation.angle",
    "Generation.angle_iff",
    "Generation.antipode",
    "Generation.axis_of_first",
    "Generation.bend_axes",
    "Generation.bend_even",
    "Generation.bend_exists",
    "Generation.bend_fill",
    "Generation.bend_linear",
    "Generation.bend_read",
    "Generation.bend_scale",
    "Generation.bend_total",
    "Generation.bend_transfer",
    "Generation.bend_unique",
    "Generation.calibrate_probes",
    "Generation.calibration_channel",
    "Generation.calibration_iff",
    "Generation.candidates",
    "Generation.chain",
    "Generation.channel_half",
    "Generation.chart_compact_iff",
    "Generation.chart_entries",
    "Generation.chart_exact",
    "Generation.chart_form",
    "Generation.chart_iff",
    "Generation.chart_line",
    "Generation.chart_of_scale",
    "Generation.chart_single_iff",
    "Generation.chord_spread",
    "Generation.column_iff",
    "Generation.column_transitive",
    "Generation.common_hit_iff",
    "Generation.corner_separates",
    "Generation.cube_axes",
    "Generation.cube_bend",
    "Generation.cube_bend_iff",
    "Generation.cube_curve",
    "Generation.cube_curve_fresh",
    "Generation.cube_curve_iff",
    "Generation.cube_product",
    "Generation.cube_slope",
    "Generation.curve_cube",
    "Generation.curve_iff",
    "Generation.curve_labels",
    "Generation.curve_of_cube",
    "Generation.curve_transfer",
    "Generation.diameter",
    "Generation.dilation_times",
    "Generation.distance",
    "Generation.distance_iff",
    "Generation.double_curved",
    "Generation.double_step",
    "Generation.equator_iff",
    "Generation.equator_selection",
    "Generation.extend_axis",
    "Generation.flip_axes",
    "Generation.four_of_panel",
    "Generation.four_of_plane",
    "Generation.frame",
    "Generation.frame_iff",
    "Generation.half_division",
    "Generation.half_test",
    "Generation.identity_dilation",
    "Generation.identity_probe",
    "Generation.intrinsic_reversible",
    "Generation.intrinsic_single",
    "Generation.label_nonzero",
    "Generation.label_unique",
    "Generation.measure_iff",
    "Generation.mirror_at_zero",
    "Generation.mirror_of_transpose",
    "Generation.movements",
    "Generation.neg_pair",
    "Generation.on_axis",
    "Generation.opposite_chords",
    "Generation.opposite_outputs",
    "Generation.parallel_orbit",
    "Generation.parallel_scale",
    "Generation.planar_iff",
    "Generation.plane_maps_iff",
    "Generation.plane_orbit_iff",
    "Generation.plane_slides_iff",
    "Generation.polar",
    "Generation.probe_hit",
    "Generation.probes_cases",
    "Generation.probes_pairing",
    "Generation.produced_iff",
    "Generation.project_column",
    "Generation.projects_iff",
    "Generation.projects_iff_rules",
    "Generation.projects_of_probes",
    "Generation.raw_iff_probes",
    "Generation.read_reverse",
    "Generation.read_single",
    "Generation.read_value",
    "Generation.reading_independent",
    "Generation.reads",
    "Generation.rearrange",
    "Generation.response",
    "Generation.reversible",
    "Generation.reversible_of_origin",
    "Generation.rules_iff",
    "Generation.same_probes_iff",
    "Generation.scale_axis",
    "Generation.scale_single",
    "Generation.selected_by_reading",
    "Generation.shared_axis",
    "Generation.shifted_norm",
    "Generation.silent_iff",
    "Generation.slides_iff",
    "Generation.slides_of_motion",
    "Generation.slides_of_reversible",
    "Generation.state_iff",
    "Generation.sum_rows",
    "Generation.switch_action",
    "Generation.symmetric_products",
    "Generation.times_square",
    "Generation.total_of_probes",
    "Generation.transpose_iff_thin",
    "Generation.transpose_of_panel",
    "Generation.transpose_respects",
    "Generation.triangle_at",
    "Generation.triangle_iff",
    "Generation.triangle_selection",
    "Generation.two_chords",
    "Generation.unit_reading",
    "Generation.verified_iff",
    "Generation.verify_by_spread",
    "Generation.Frame.along",
    "Generation.Frame.at_second",
    "Generation.Frame.axis_of_low",
    "Generation.Frame.bottom",
    "Generation.Frame.calibration",
    "Generation.Frame.column",
    "Generation.Frame.corner",
    "Generation.Frame.cross",
    "Generation.Frame.first_zero",
    "Generation.Frame.height",
    "Generation.Frame.horizontal",
    "Generation.Frame.incidence",
    "Generation.Frame.low",
    "Generation.Frame.movements_of_maps",
    "Generation.Frame.movements_of_orbit",
    "Generation.Frame.normal",
    "Generation.Frame.on_axis",
    "Generation.Frame.plane",
    "Generation.Frame.pull",
    "Generation.Frame.rank",
    "Generation.Frame.right_zero",
    "Generation.Frame.rows",
    "Generation.Frame.split",
    "Generation.Frame.strip",
    "Generation.Frame.symmetric",
    "Generation.Frame.transfer_high",
    "Generation.Frame.transitive",
    "Generation.Frame.unit",
    "Generation.Frame.upright",
    "Generation.Frame.vanish",
    "Generation.Frame.vertical",
    "Generation.Planar.bootstrap",
    "Generation.Planar.read",
    "Generation.Planar.recover",
    "Generation.ShiftFrame.at_unit",
    "Generation.ShiftFrame.axis_chain",
    "Generation.ShiftFrame.axis_unique",
    "Generation.ShiftFrame.change_probe",
    "Generation.ShiftFrame.chord",
    "Generation.ShiftFrame.column_maps_iff",
    "Generation.ShiftFrame.column_nonzero",
    "Generation.ShiftFrame.column_of_dilation",
    "Generation.ShiftFrame.columns_of_parallel",
    "Generation.ShiftFrame.compare",
    "Generation.ShiftFrame.decide_axis",
    "Generation.ShiftFrame.detect_axis",
    "Generation.ShiftFrame.detect_unit",
    "Generation.ShiftFrame.dilation",
    "Generation.ShiftFrame.first_line",
    "Generation.ShiftFrame.first_probe",
    "Generation.ShiftFrame.movements_of_column",
    "Generation.ShiftFrame.probe_line",
    "Generation.ShiftFrame.probe_reduction",
    "Generation.ShiftFrame.radial_image",
    "Generation.ShiftFrame.reaches",
    "Generation.ShiftFrame.reciprocity",
    "Generation.ShiftFrame.separate",
    "Generation.ShiftFrame.stays",
    "Generation.ShiftFrame.unit_neighbor",
    "Generation.ShiftFrame.zero_or",
    "Generation.State.arithmetic",
    "Generation.State.solution",
    "Generation.Verified.state"
]
PRIMITIVES = [
    "Generation.Angle",
    "Generation.Calibration",
    "Generation.Chart",
    "Generation.CubeSlope",
    "Generation.Distance",
    "Generation.Measure",
    "Generation.Produced",
    "Generation.ReadLabel",
    "Generation.ReadQ",
    "Generation.ReadS",
    "Generation.State",
    "Generation.Verified"
]
INDEXED = [
    "Generation.Anchor",
    "Generation.Bend",
    "Generation.ColumnMaps",
    "Generation.CommonHit",
    "Generation.Crossing",
    "Generation.Equator",
    "Generation.FlipAxes",
    "Generation.Four",
    "Generation.HitRule",
    "Generation.LineAxis",
    "Generation.LineSingle",
    "Generation.LineTotal",
    "Generation.ParallelOrbit",
    "Generation.PreservesProbes",
    "Generation.ProbeHit",
    "Generation.SameProbes",
    "Generation.Separates",
    "Generation.ShiftSum",
    "Generation.Silent",
    "Generation.SilentRule",
    "Generation.Slides",
    "Generation.Switch",
    "Generation.Transpose",
    "Generation.Triangle"
]
PROPORTION = [
    "Generation.Angle",
    "Generation.Distance",
    "Generation.Measure"
]
TABLE = [
    "Generation.ReadQ",
    "Generation.ReadS",
    "Generation.State"
]
LINKS = {
    "Generation.planar_iff": [
        "Generation.plane_maps_iff",
        "Generation.reversible_of_origin",
        "Generation.transpose_iff_thin",
        "Generation.frame_iff"
    ],
    "Generation.measure_iff": [
        "Generation.Measure",
        "Seed.ReciprocalPanel.metric_iff",
        "Seed.ReciprocalPanel.signed_hermitian"
    ],
    "Generation.curve_iff": [
        "Generation.cube_curve",
        "Generation.bend_scale",
        "Generation.polar",
        "Generation.double_step",
        "Generation.curve_cube"
    ],
    "Generation.equator_iff": [
        "Generation.two_chords",
        "Generation.axis_of_first",
        "Basis.Turning"
    ],
    "Generation.calibration_iff": [
        "Generation.chart_exact",
        "Generation.calibrate_probes",
        "Generation.curve_iff"
    ],
    "Generation.Planar.bootstrap": [
        "Generation.Planar.read",
        "Generation.calibration_iff",
        "Generation.measure_iff",
        "Direction.Observed.compute",
        "Direction.Observed.counting"
    ],
    "Generation.State.arithmetic": [
        "Generation.State.solution",
        "Generation.reads",
        "Generation.equator_iff",
        "Generation.measure_iff",
        "Generation.calibration_iff",
        "Direction.Observed.compute"
    ],
    "Generation.verified_iff": [
        "Generation.equator_selection",
        "Generation.state_iff",
        "Direction.unit_unique",
        "Basis.SelectedLimits",
        "Basis.Coverage"
    ],
    "Generation.verify_by_spread": [
        "Generation.State.arithmetic",
        "Generation.Verified"
    ],
    "generation_report": [
        "Generation.candidates",
        "Generation.curve_iff",
        "Generation.measure_iff",
        "Generation.verified_iff",
        "direction_report"
    ],
    "supported_generation": [
        "generation_report",
        "runGeneration",
        "generationBook_justified"
    ],
    "Generation.Verified.solution": [
        "supported_generation",
        "Generation.reads",
        "Generation.verified_iff",
        "Direction.Returns.output"
    ],
    "Generation.exact_table": [
        "Generation.Verified.solution",
        "supported_generation"
    ]
}
AXIS_LINKS = {
    "supported_generation": ["internal", "recovered_support", "accepted_output", "support_congr",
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


def raw_graphs():
    roots = family("definitions", PRIMITIVES, 151, "aa04d8e3371120519c078bc29d5c524046ebc1c0b3f1468b21c9dacedfe4bce4")
    return roots


def initial_graph():
    roots = family("initial", INDEXED, 64, "54bb02e20175cb89751ef1f47382594fddae16c18b040387f77683d23cf165ae")
    require(not any(n.startswith("Bool") for n in roots), "Incidence uses external truth values")
    return roots


def proportion_graph():
    roots = family("proportion", PROPORTION, 58, "4e532aeb4438aac97202413ccbc04d5fb18e365c9b02d18f49e1312213bb8059")
    forbidden = ["Seed.Cube", "Seed.Dual", "Projective.star", "Projective.metric",
                 "Projective.quadrance", "Projective.spread", "Generation.CubeSlope",
                 "Direction.PlaneData", "Basis.SelectedLimits", "Basis.Turning", "TableSelected"]
    forbidden += ["Projective.inverse", "Generation.Curve", "Generation.State"]
    require(not set(roots).intersection(PROFILE + n for n in forbidden), "proportion")
    return roots


def table_graph():
    roots = family("table", TABLE, 107, "fb9f5fec003168656e1ce8a3a10758206e596ec99a03ce8fcdb43e1ae0002e46")
    forbidden = ["Seed.Cube", "Seed.Dual", "Projective.star", "Projective.metric",
                 "Projective.quadrance", "Projective.spread", "Generation.CubeSlope",
                 "Direction.PlaneData", "Basis.SelectedLimits", "Basis.Turning", "TableSelected"]
    require(not set(roots).intersection(PROFILE + n for n in forbidden), "table")
    return roots


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 203 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 363 and d["theorem_count"] == 257, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 203, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 5018 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 193, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 1469, "Geometry closure")
    for n in closure:
        require(not any(part in n for part in EXCLUDE), n)
        require(not n.startswith(("Nat", "Int", "List", "Float", "Rat")), n)
    for root, required in LINKS.items():
        missing = {PROFILE + x for x in required} - paths[PROFILE + root]
        require(not missing, (root, missing))
    for root, required in AXIS_LINKS.items():
        missing = {BOOK + "Axis." + x for x in required} - paths[PROFILE + root]
        require(not missing, (root, missing))
    raw = raw_graphs()
    earlier = initial_graph()
    ratio = proportion_graph()
    table = table_graph()
    require(set(raw) | set(earlier) | set(ratio) | set(table) <= set(types), "Unreplayed definition")

    # Only the comparisons to the preceding stream criteria can use
    # the coverage and selected-limit hypotheses in the intrinsic family.
    compare = {"Generation.verified_iff", "Generation.verify_by_spread", "Generation.Verified.state"}
    geometric = ["Basis.SelectedLimits", "Basis.Coverage", "Basis.Basic", "Flow.GraphClosed",
                 "Flow.TableLimits", "Flow.Sample", "Seed.ReachedStep", "Flow.Continuity",
                 "Seed.InitialRows", "Seed.Limits", "Flow.Ready", "Flow.ClosedTable"]
    route_exclusions = {name: geometric for name in DIRECT if name not in compare}
    require(len(route_exclusions) == 190, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    for name in ["Generation.planar_iff", "Generation.Planar.bootstrap", "Generation.measure_iff",
                 "Generation.curve_iff", "Generation.calibration_iff", "Generation.state_iff"]:
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in
            ["Basis.Turning", "Seed.Directions", "Direction.Returns", "Direction.turning_of_selected"])
        require(not bad, (name, bad))
    for name in ["Generation.planar_iff", "Generation.produced_iff", "Generation.measure_iff",
                 "Generation.curve_iff", "Generation.equator_iff"]:
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in
            ["SelectedMotion", "TableSelected", "Direction.selected_iff"])
        require(not bad, (name, bad))
    for root in ("supported_generation", "Generation.Verified.solution", "Generation.exact_table"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[PROFILE + root], root)
    for root, count in [("Generation.measure_iff",393), ("Generation.curve_iff",843),
                        ("Generation.equator_iff",942), ("Generation.Planar.bootstrap",1254),
                        ("Generation.State.arithmetic",1376), ("Generation.verified_iff",1343),
                        ("Generation.Verified.solution",4965)]:
        require(len(paths[PROFILE + root]) == count, root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 193 and set(independent) == direct and len(pure) == 138, "Arithmetic boundary")
    return dict(status="passed", raw_definitions=PRIMITIVES, raw_closure=raw,
                initial_closure=earlier, proportion_closure=ratio, table_closure=table,
                 route_exclusions=route_exclusions,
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
    print("PASS  36 definitions, 193 proofs free of Nat, 203 public proof dependencies cover 218 explicit theorems")
