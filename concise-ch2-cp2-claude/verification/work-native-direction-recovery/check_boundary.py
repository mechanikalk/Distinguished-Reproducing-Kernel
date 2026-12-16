"""Check exact kernel replay families, mathematical frontiers and measurement reconstruction."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
DIRECT = [
    "Direction.row_cases",
    "Direction.difference_nonzero",
    "Direction.slopes",
    "Direction.align_radial",
    "Direction.align_rows",
    "Direction.orbit_iff",
    "Direction.row_to_axis",
    "Direction.Observed.compute",
    "Direction.clear_from_column",
    "Direction.fixed_diagonal",
    "Direction.form_cancel",
    "Direction.Reading.next",
    "Direction.Reading.count",
    "Direction.Count.induction",
    "Direction.mark_power",
    "Direction.Observed.counting",
    "Direction.column_nonzero",
    "Direction.norm_at",
    "Direction.column_value",
    "Direction.increment",
    "Direction.clean",
    "Direction.centered",
    "Direction.centered_motion",
    "Direction.transitive_iff",
    "Direction.sweep_iff",
    "Direction.all_iff",
    "Direction.rays_iff",
    "Direction.column_iff",
    "Direction.bootstrap",
    "Direction.directed",
    "Direction.cube_factor",
    "Direction.cube_defect",
    "Direction.cube_gap",
    "Direction.ray_two_zero",
    "Direction.fixed_cube",
    "Direction.fixed_cube_definite",
    "Direction.diagonal_of_action",
    "Direction.orbits",
    "Direction.labels_iff",
    "Direction.period_iff",
    "Direction.selected_iff_fresh",
    "Direction.selected_iff",
    "Direction.shift_form",
    "Direction.form_pair_eq",
    "Direction.motion_sum",
    "Direction.moved_cubes",
    "Direction.moved_pair_eq",
    "Direction.pair_of_action_fresh",
    "Direction.pair_of_action",
    "Direction.action_iff_fresh",
    "Direction.action_iff",
    "Direction.Mobile.recover",
    "Direction.PlaneData.recover",
    "Direction.geometry_iff",
    "Direction.Raw.recover",
    "Direction.midpoint_panel",
    "Direction.midpoint_iff",
    "Direction.half",
    "Direction.half_unique",
    "Direction.Observed.midpoint_iff",
    "Direction.Observed.half",
    "Direction.swap_radial",
    "Direction.normalized_transport",
    "Direction.pull_unit",
    "Direction.Sweep.rays",
    "Direction.relabel_directions",
    "Direction.relabel_sweep",
    "Direction.all_transfer",
    "Direction.line_transfer",
    "Direction.sweep_transfer",
    "Direction.unit_iff",
    "Direction.normalized_unit",
    "Direction.bridge_of_pair",
    "Direction.Interpolation.crossed",
    "Direction.Interpolation.shift_product",
    "Direction.Interpolation.four",
    "Direction.Interpolation.middle",
    "Direction.interpolate_fresh",
    "Direction.interpolate",
    "Direction.table_bridge",
    "Direction.label_bridge",
    "Direction.label_rows",
    "Direction.action_of_pair",
    "Direction.reciprocal_single",
    "Direction.label_forms",
    "Direction.column_motions_iff",
    "Direction.full_motions_iff",
    "Direction.same_actions",
    "Direction.movable_iff",
    "Direction.joint_motions_iff",
    "Direction.joint_full_iff",
    "Direction.transport_selection",
    "Direction.inverse_selected",
    "Direction.opposite_turning",
    "Direction.turning_cases",
    "Direction.unit_unique",
    "Direction.two_orientations",
    "Direction.compare_selected",
    "Direction.selection_exact",
    "Direction.selection_asymmetric",
    "Direction.mobile_of_directed",
    "Direction.Mobile.symmetric",
    "Direction.Mobile.displacement",
    "Direction.Mobile.vertical_of_zero",
    "Direction.Mobile.no_box",
    "Direction.Mobile.panel",
    "Direction.opposite_product",
    "Direction.mirror_action",
    "Direction.mirror_axis",
    "Direction.fixed_axis",
    "Direction.central_axis",
    "Direction.basis_unique",
    "Direction.central_phase",
    "Direction.pair_first",
    "Direction.pair_second",
    "Direction.phase_coordinates",
    "Direction.phase_scale",
    "Direction.phase_unit",
    "Direction.phase_inverse",
    "Direction.phase_reverse",
    "Direction.phase_second",
    "Direction.pairing_transport",
    "Direction.phase_action",
    "Direction.thin",
    "Direction.mobile_iff",
    "Direction.Mobile.transfer",
    "Direction.Homogeneous.transitive",
    "Direction.Homogeneous.thin",
    "Direction.Mobile.homogeneous",
    "Direction.PlaneData.mobile",
    "Direction.Mobile.plane",
    "Direction.plane_iff",
    "Direction.Mobile.bootstrap",
    "Direction.PlaneData.bootstrap",
    "Direction.exponent_axis",
    "Direction.add_paths",
    "Direction.multiply_paths",
    "Direction.power_add",
    "Direction.power_mul",
    "Direction.power_add_iff",
    "Direction.power_mul_iff",
    "Direction.phase_product",
    "Direction.phase_identity",
    "Direction.phase_return",
    "Direction.selected_square",
    "Direction.reflection_of_opposite",
    "Direction.turning_of_square",
    "Direction.turning_of_selected",
    "Direction.selected_unit",
    "Direction.selected_phase",
    "Direction.origin_value",
    "Direction.matches_movable_clean",
    "Direction.movable_diagonal",
    "Direction.matches_movable",
    "Direction.movable_readings",
    "Direction.joint_radius",
    "Direction.Observed.orbits",
    "Direction.factor_reading",
    "Direction.ratio_row",
    "Direction.repeatable",
    "Direction.origin_range",
    "Direction.ratio_iff",
    "Direction.norm_prod",
    "Direction.unit_step",
    "Direction.Gap.ungroup",
    "Direction.Gap.swap",
    "Direction.Gap.expand",
    "Direction.Gap.cross_sum",
    "Direction.Gap.scalar",
    "Direction.axis_gap",
    "Direction.axis_row",
    "Direction.gap_ratio",
    "Direction.unit_nonzero",
    "Direction.scale_unit",
    "Direction.unit_ray",
    "Direction.scale_same",
    "Direction.scale_ray",
    "Direction.scale_ray_nonunit",
    "Direction.scale_ray_iff",
    "Direction.Mobile.read",
    "Direction.Mobile.decode",
    "Direction.exact_reading",
    "Direction.observed_iff",
    "Direction.Observed.solution",
    "Direction.paired",
    "Direction.Returns.output",
    "Direction.returns_iff",
    "Direction.Raw.at_axis",
    "Direction.orientation",
    "Direction.turn_iff",
    "Direction.Raw.orient",
    "Direction.Raw.two",
    "Direction.reading_turn",
    "Direction.SignComparison.distinct",
    "Direction.compare_signs",
    "Direction.PlaneData.signs",
    "Direction.Reading.signs",
    "Direction.Observed.signs",
    "Direction.calibrate",
    "Direction.raw_iff",
    "Direction.projective_iff",
    "Direction.Raw.output",
    "Direction.raw_signed",
    "Direction.single_channel",
    "Direction.Raw.solution"
]
PRIMITIVES = [
    "Direction.Next",
    "Direction.Count",
    "Direction.ScalarAt",
    "Direction.Returns",
    "Direction.Projects",
    "Direction.ScaleTest",
    "Direction.Raw",
    "Direction.Diagonal",
    "Direction.AxialLabels",
    "Direction.Movable",
    "Direction.ColumnMotions",
    "Direction.FullMotions",
    "Direction.JointMotions",
    "Direction.JointFull",
    "Direction.Observed",
    "Direction.AxisAt"
]
INDEXED = [
    "Direction.Normalized",
    "Direction.HasUnit",
    "Direction.AllRays",
    "Direction.ColumnRays",
    "Direction.ReachesLine",
    "Direction.Sweep",
    "Direction.Transitive",
    "Direction.Homogeneous",
    "Direction.Thin",
    "Direction.MirrorAt"
]
LINKS = {
    "Direction.PlaneData.recover": [
        "Direction.PlaneData.mobile",
        "Direction.Mobile.panel",
        "Direction.Mobile.no_box",
        "Direction.Mobile.recover",
        "Direction.PlaneData.signs",
        "Direction.paired",
        "Direction.half",
        "Direction.midpoint_iff",
        "Direction.Observed.compute",
        "Direction.Observed.counting",
        "Direction.mark_power",
        "Direction.power_add_iff",
        "Direction.power_mul_iff",
        "Direction.joint_radius",
        "Direction.repeatable",
        "Direction.Mobile.read",
        "Direction.transitive_iff",
        "Direction.centered",
        "Direction.norm_at",
        "Direction.unit_ray",
        "Direction.clean",
        "Seed.ReciprocalPanel.ring",
        "Basis.bootstrap",
        "Basis.centered_iff",
        "Basis.derive",
        "Flow.decode",
        "Flow.arithmetic",
        "Basis.origin_spread"
    ],
    "Direction.geometry_iff": [
        "Direction.PlaneData.recover",
        "Direction.sweep_iff",
        "Direction.bootstrap"
    ],
    "Direction.Observed.half": [
        "Direction.half",
        "Direction.half_unique",
        "Direction.Observed.solution"
    ],
    "Direction.Observed.compute": [
        "Direction.Observed.counting",
        "Direction.Reading.count",
        "Direction.Reading.next",
        "Direction.power_mul_iff",
        "Direction.power_add_iff"
    ],
    "Direction.Observed.orbits": [
        "Direction.joint_radius",
        "Direction.movable_diagonal",
        "Direction.movable_readings",
        "Direction.matches_movable",
        "Direction.orbits"
    ],
    "Direction.Observed.signs": [
        "Direction.compare_signs",
        "Direction.same_actions",
        "Direction.selected_iff"
    ],
    "Direction.column_motions_iff": [
        "Direction.sweep_iff",
        "Direction.label_bridge",
        "Direction.row_to_axis",
        "Direction.action_of_pair"
    ],
    "Direction.joint_motions_iff": [
        "Direction.column_motions_iff",
        "Direction.row_to_axis"
    ],
    "Direction.pair_of_action_fresh": [
        "Direction.interpolate_fresh",
        "Direction.label_bridge"
    ],
    "Direction.labels_iff": [
        "Direction.clear_from_column",
        "Direction.fixed_cube",
        "Direction.align_radial",
        "Direction.sweep_iff"
    ],
    "Direction.orbits": [
        "Direction.fixed_cube_definite",
        "Direction.form_cancel",
        "Direction.align_rows"
    ],
    "Direction.Raw.recover": [
        "Direction.Raw.solution",
        "Direction.PlaneData.recover",
        "Direction.raw_iff",
        "Direction.calibrate",
        "Direction.orbits",
        "Direction.action_iff",
        "Direction.joint_full_iff",
        "Seed.Recognized.again"
    ],
    "Direction.single_channel": [
        "Direction.raw_signed",
        "Direction.observed_iff",
        "Direction.Raw.output"
    ],
    "Direction.orientation": [
        "Direction.turning_of_selected",
        "Direction.selected_iff",
        "Direction.selected_square",
        "Direction.central_phase",
        "Direction.selection_exact"
    ],
    "Direction.returns_iff": [
        "Direction.Returns.output",
        "Direction.Raw.orient",
        "Direction.orientation",
        "Direction.selected_phase"
    ],
    "Direction.Returns.solution": [
        "direction_report",
        "supported_direction",
        "Direction.Returns.output",
        "Direction.PlaneData.recover",
        "Direction.Raw.two"
    ],
    "Direction.exact_table": [
        "Direction.Returns.solution",
        "supported_direction",
        "direction_report"
    ],
    "supported_direction": [
        "direction_report",
        "directionBook_justified",
        "directionBook_read",
        "runDirection",
        "basis_report",
        "Basis.Intrinsic.inputs"
    ]
}
AXIS_LINKS = {
    "supported_direction": ["internal", "recovered_support", "accepted_output", "support_congr",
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
    return family("definitions", PRIMITIVES, 147, "ed026c36899bd9d34761c5e7220e345c9d3b60bedbc09232f423eace3ec9deeb")


def initial_graph():
    roots = family("initial", INDEXED, 41, "66b7fa26715fa72b7510d716c3e144886dab5ed8d4b2557206b98b6807487e56")
    require(not any(n.startswith("Bool") for n in roots), "Incidence uses external truth values")
    return roots


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 216 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 367 and d["theorem_count"] == 276, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 216, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 4750 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 205, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 1294, "Geometry closure")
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
    require(set(raw) | set(earlier) <= set(types), "Unreplayed definition")

    # Only the comparisons to the preceding stream criteria can use
    # the coverage and selected-limit hypotheses in the intrinsic family.
    compare = {"Direction.returns_iff", "Direction.Returns.output"}
    geometric = ["Basis.SelectedLimits", "Basis.Coverage", "Basis.Basic", "Flow.GraphClosed",
                 "Flow.TableLimits", "Flow.Sample", "Seed.ReachedStep", "Flow.Continuity",
                 "Seed.InitialRows", "Seed.Limits", "Flow.Ready", "Flow.ClosedTable"]
    route_exclusions = {name: geometric for name in DIRECT if name not in compare}
    require(len(route_exclusions) == 203, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    for name in ["Direction.PlaneData.recover", "Direction.Observed.compute",
                 "Direction.Raw.recover", "Direction.geometry_iff", "Direction.Observed.half"]:
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in
            ["Basis.Turning", "Seed.Directions", "Direction.Returns", "DirectionReport", "Direction.turning_of_selected"])
        require(not bad, (name, bad))
    # SignComparison also compares which motions pass the selection test.
    # The number and arithmetic proofs are independent of that comparison.
    for name in ["Direction.PlaneData.bootstrap", "Direction.Mobile.read", "Direction.Observed.compute",
                 "Direction.Observed.counting", "Direction.Observed.half"]:
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in
            ["SelectedMotion", "TableSelected", "Direction.selected_iff", "Basis.Turning"])
        require(not bad, (name, bad))
    for root in ("supported_direction", "Direction.Returns.solution", "Direction.exact_table"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[PROFILE + root], root)
    for root, count in [("Direction.PlaneData.recover",1017), ("Direction.geometry_iff",1024),
                        ("Direction.Raw.recover",1043), ("Direction.Observed.compute",930),
                        ("Direction.Observed.half",903), ("Direction.Observed.counting",910),
                        ("Direction.returns_iff",1066), ("Direction.Returns.solution",4696)]:
        require(len(paths[PROFILE + root]) == count, root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 205 and set(independent) == direct and len(pure) == 112, "Arithmetic boundary")
    return dict(status="passed", raw_definitions=PRIMITIVES, raw_closure=raw,
                initial_closure=earlier, route_exclusions=route_exclusions,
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
    print("PASS  26 definitions, 205 proofs free of Nat, 216 public proof dependencies cover 218 explicit theorems")
