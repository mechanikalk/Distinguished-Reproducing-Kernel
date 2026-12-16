"""Check exact kernel replay families, mathematical frontiers and reconstruction from one projective reading."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
INDEXED = [
    "OrbitPlane.Polar.Reproduction.Advance",
    "OrbitPlane.Polar.Reproduction.LineRule",
    "OrbitPlane.Polar.Reproduction.PencilData",
    "OrbitPlane.Polar.Reproduction.Return"
]
SIGNALS = [
    "OrbitPlane.Polar.Reproduction.Flat",
    "OrbitPlane.Polar.Reproduction.FreeData",
    "OrbitPlane.Polar.Reproduction.Reference",
    "OrbitPlane.Polar.Reproduction.Reproduces",
    "OrbitPlane.Polar.Reproduction.Sample",
    "OrbitPlane.Polar.Reproduction.Silent"
]
WHOLE = [
    "OrbitPlane.Polar.Reproduction.FromQuadrance",
    "OrbitPlane.Polar.Reproduction.FromSpread",
    "OrbitPlane.Polar.Reproduction.Reading",
    "OrbitPlane.Polar.Reproduction.Remeasure"
]
PROBE = [
    "OrbitPlane.Polar.Reproduction.arbitrary_comm",
    "OrbitPlane.Polar.Reproduction.MotionData.comm",
    "OrbitPlane.Polar.Reproduction.MotionData.functional",
    "OrbitPlane.Polar.Reproduction.MotionData.rigid",
    "OrbitPlane.Polar.Reproduction.MotionData.total",
    "OrbitPlane.Polar.Reproduction.PencilData.anchor",
    "OrbitPlane.Polar.Reproduction.PencilData.comm",
    "OrbitPlane.Polar.Reproduction.Reproduces.comm",
    "OrbitPlane.Polar.Reproduction.Uncalibrated.anchor"
]
PRIMITIVES = [
    "OrbitPlane.Polar.Reproduction.Candidate",
    "OrbitPlane.Polar.Reproduction.Functional",
    "OrbitPlane.Polar.Reproduction.MotionData",
    "OrbitPlane.Polar.Reproduction.Path",
    "OrbitPlane.Polar.Reproduction.Responds",
    "OrbitPlane.Polar.Reproduction.Uncalibrated"
]
DIRECT = [
    "OrbitPlane.Polar.Reproduction.abelian_flat",
    "OrbitPlane.Polar.Reproduction.advance_identity",
    "OrbitPlane.Polar.Reproduction.advance_iff",
    "OrbitPlane.Polar.Reproduction.advance_under",
    "OrbitPlane.Polar.Reproduction.anchor_under",
    "OrbitPlane.Polar.Reproduction.arbitrary_comm",
    "OrbitPlane.Polar.Reproduction.at_line",
    "OrbitPlane.Polar.Reproduction.at_unit",
    "OrbitPlane.Polar.Reproduction.axial_iff",
    "OrbitPlane.Polar.Reproduction.axial_images",
    "OrbitPlane.Polar.Reproduction.axial_response",
    "OrbitPlane.Polar.Reproduction.axial_response_iff",
    "OrbitPlane.Polar.Reproduction.central_under",
    "OrbitPlane.Polar.Reproduction.choice_advance",
    "OrbitPlane.Polar.Reproduction.choice_run",
    "OrbitPlane.Polar.Reproduction.choice_sync",
    "OrbitPlane.Polar.Reproduction.choice_unit",
    "OrbitPlane.Polar.Reproduction.clock_value",
    "OrbitPlane.Polar.Reproduction.column_live",
    "OrbitPlane.Polar.Reproduction.common_probes",
    "OrbitPlane.Polar.Reproduction.commute_difference",
    "OrbitPlane.Polar.Reproduction.commutes_cancel",
    "OrbitPlane.Polar.Reproduction.commutes_start",
    "OrbitPlane.Polar.Reproduction.commutes_step",
    "OrbitPlane.Polar.Reproduction.commutes_unshift",
    "OrbitPlane.Polar.Reproduction.depth",
    "OrbitPlane.Polar.Reproduction.depth_advance",
    "OrbitPlane.Polar.Reproduction.depth_forward",
    "OrbitPlane.Polar.Reproduction.depth_unit",
    "OrbitPlane.Polar.Reproduction.diagonal_exists",
    "OrbitPlane.Polar.Reproduction.difference_comm",
    "OrbitPlane.Polar.Reproduction.dual_probes",
    "OrbitPlane.Polar.Reproduction.edges_change",
    "OrbitPlane.Polar.Reproduction.extract_label",
    "OrbitPlane.Polar.Reproduction.extract_readings",
    "OrbitPlane.Polar.Reproduction.extract_unit",
    "OrbitPlane.Polar.Reproduction.first_constant",
    "OrbitPlane.Polar.Reproduction.first_distinct",
    "OrbitPlane.Polar.Reproduction.first_edges",
    "OrbitPlane.Polar.Reproduction.first_motions",
    "OrbitPlane.Polar.Reproduction.first_not_data",
    "OrbitPlane.Polar.Reproduction.first_not_sample",
    "OrbitPlane.Polar.Reproduction.first_observations",
    "OrbitPlane.Polar.Reproduction.first_panel",
    "OrbitPlane.Polar.Reproduction.first_probes",
    "OrbitPlane.Polar.Reproduction.first_step",
    "OrbitPlane.Polar.Reproduction.first_sync",
    "OrbitPlane.Polar.Reproduction.first_uncalibrated",
    "OrbitPlane.Polar.Reproduction.fixed_quadrance",
    "OrbitPlane.Polar.Reproduction.fixed_spread",
    "OrbitPlane.Polar.Reproduction.flat_comm",
    "OrbitPlane.Polar.Reproduction.flat_iff",
    "OrbitPlane.Polar.Reproduction.flat_value",
    "OrbitPlane.Polar.Reproduction.flipped_constant",
    "OrbitPlane.Polar.Reproduction.flipped_distinct",
    "OrbitPlane.Polar.Reproduction.flipped_keeps",
    "OrbitPlane.Polar.Reproduction.flipped_kernel",
    "OrbitPlane.Polar.Reproduction.flipped_same",
    "OrbitPlane.Polar.Reproduction.flipped_twice",
    "OrbitPlane.Polar.Reproduction.flipped_value",
    "OrbitPlane.Polar.Reproduction.flipped_witness",
    "OrbitPlane.Polar.Reproduction.free_anchor",
    "OrbitPlane.Polar.Reproduction.free_iff",
    "OrbitPlane.Polar.Reproduction.free_pair",
    "OrbitPlane.Polar.Reproduction.free_response",
    "OrbitPlane.Polar.Reproduction.keep_flipped",
    "OrbitPlane.Polar.Reproduction.line_pair",
    "OrbitPlane.Polar.Reproduction.line_response",
    "OrbitPlane.Polar.Reproduction.line_tangent",
    "OrbitPlane.Polar.Reproduction.linear",
    "OrbitPlane.Polar.Reproduction.marked_double_ne_unit",
    "OrbitPlane.Polar.Reproduction.marks_under",
    "OrbitPlane.Polar.Reproduction.mixed_comm",
    "OrbitPlane.Polar.Reproduction.mixed_iff",
    "OrbitPlane.Polar.Reproduction.mixed_shift",
    "OrbitPlane.Polar.Reproduction.mixed_sub",
    "OrbitPlane.Polar.Reproduction.motion_iff",
    "OrbitPlane.Polar.Reproduction.observations",
    "OrbitPlane.Polar.Reproduction.opposite_factors",
    "OrbitPlane.Polar.Reproduction.path_identity",
    "OrbitPlane.Polar.Reproduction.path_one",
    "OrbitPlane.Polar.Reproduction.path_return",
    "OrbitPlane.Polar.Reproduction.path_single",
    "OrbitPlane.Polar.Reproduction.path_step",
    "OrbitPlane.Polar.Reproduction.path_three",
    "OrbitPlane.Polar.Reproduction.path_under",
    "OrbitPlane.Polar.Reproduction.path_unit",
    "OrbitPlane.Polar.Reproduction.pencil_agree",
    "OrbitPlane.Polar.Reproduction.pencil_anchor",
    "OrbitPlane.Polar.Reproduction.pencil_comm",
    "OrbitPlane.Polar.Reproduction.pencil_data_iff",
    "OrbitPlane.Polar.Reproduction.pencil_hit_iff",
    "OrbitPlane.Polar.Reproduction.pencil_response",
    "OrbitPlane.Polar.Reproduction.polar_column",
    "OrbitPlane.Polar.Reproduction.pole_change",
    "OrbitPlane.Polar.Reproduction.probe_adjoint",
    "OrbitPlane.Polar.Reproduction.probe_at",
    "OrbitPlane.Polar.Reproduction.probe_cases",
    "OrbitPlane.Polar.Reproduction.probe_equal",
    "OrbitPlane.Polar.Reproduction.probe_pair",
    "OrbitPlane.Polar.Reproduction.probe_unit",
    "OrbitPlane.Polar.Reproduction.project_label",
    "OrbitPlane.Polar.Reproduction.quadrance_iff",
    "OrbitPlane.Polar.Reproduction.radial_scale",
    "OrbitPlane.Polar.Reproduction.read_change",
    "OrbitPlane.Polar.Reproduction.reference_agree",
    "OrbitPlane.Polar.Reproduction.remeasure",
    "OrbitPlane.Polar.Reproduction.reproduce_iff",
    "OrbitPlane.Polar.Reproduction.reproduce_pair",
    "OrbitPlane.Polar.Reproduction.response_commutes",
    "OrbitPlane.Polar.Reproduction.response_line",
    "OrbitPlane.Polar.Reproduction.response_mixed",
    "OrbitPlane.Polar.Reproduction.return_iff",
    "OrbitPlane.Polar.Reproduction.reverse_label_back",
    "OrbitPlane.Polar.Reproduction.reverse_label_single",
    "OrbitPlane.Polar.Reproduction.reverse_label_unit",
    "OrbitPlane.Polar.Reproduction.reverse_label_value",
    "OrbitPlane.Polar.Reproduction.rules_iff",
    "OrbitPlane.Polar.Reproduction.sample_iff",
    "OrbitPlane.Polar.Reproduction.sandwich_cancel",
    "OrbitPlane.Polar.Reproduction.silent_anchor",
    "OrbitPlane.Polar.Reproduction.silent_bridge",
    "OrbitPlane.Polar.Reproduction.silent_exact",
    "OrbitPlane.Polar.Reproduction.silent_iff",
    "OrbitPlane.Polar.Reproduction.silent_origin",
    "OrbitPlane.Polar.Reproduction.silent_pair",
    "OrbitPlane.Polar.Reproduction.site_change",
    "OrbitPlane.Polar.Reproduction.site_spine",
    "OrbitPlane.Polar.Reproduction.site_under",
    "OrbitPlane.Polar.Reproduction.spread_iff",
    "OrbitPlane.Polar.Reproduction.start",
    "OrbitPlane.Polar.Reproduction.stop_iff",
    "OrbitPlane.Polar.Reproduction.summand_expand",
    "OrbitPlane.Polar.Reproduction.synchronized_includes",
    "OrbitPlane.Polar.Reproduction.tangent_unit",
    "OrbitPlane.Polar.Reproduction.time_anchor",
    "OrbitPlane.Polar.Reproduction.time_unit",
    "OrbitPlane.Polar.Reproduction.timed_iff",
    "OrbitPlane.Polar.Reproduction.zero_tangent_grid",
    "OrbitPlane.Polar.Reproduction.Candidate.anchor",
    "OrbitPlane.Polar.Reproduction.Candidate.arithmetic",
    "OrbitPlane.Polar.Reproduction.Candidate.comm",
    "OrbitPlane.Polar.Reproduction.Candidate.converge",
    "OrbitPlane.Polar.Reproduction.Candidate.diagonal",
    "OrbitPlane.Polar.Reproduction.Candidate.fixed",
    "OrbitPlane.Polar.Reproduction.Candidate.normalized",
    "OrbitPlane.Polar.Reproduction.Candidate.project",
    "OrbitPlane.Polar.Reproduction.Candidate.quadrance",
    "OrbitPlane.Polar.Reproduction.Candidate.readings",
    "OrbitPlane.Polar.Reproduction.Candidate.repeat",
    "OrbitPlane.Polar.Reproduction.Candidate.spine",
    "OrbitPlane.Polar.Reproduction.Candidate.spread",
    "OrbitPlane.Polar.Reproduction.Candidate.target",
    "OrbitPlane.Polar.Reproduction.Candidate.unique_fixed",
    "OrbitPlane.Polar.Reproduction.FreeData.depth",
    "OrbitPlane.Polar.Reproduction.FreeData.pencil",
    "OrbitPlane.Polar.Reproduction.FreeData.uncalibrated",
    "OrbitPlane.Polar.Reproduction.MotionData.anchor",
    "OrbitPlane.Polar.Reproduction.MotionData.column",
    "OrbitPlane.Polar.Reproduction.MotionData.comm",
    "OrbitPlane.Polar.Reproduction.MotionData.common",
    "OrbitPlane.Polar.Reproduction.MotionData.decode",
    "OrbitPlane.Polar.Reproduction.MotionData.diagonal",
    "OrbitPlane.Polar.Reproduction.MotionData.fixed",
    "OrbitPlane.Polar.Reproduction.MotionData.functional",
    "OrbitPlane.Polar.Reproduction.MotionData.identify",
    "OrbitPlane.Polar.Reproduction.MotionData.normalized",
    "OrbitPlane.Polar.Reproduction.MotionData.pair",
    "OrbitPlane.Polar.Reproduction.MotionData.projection",
    "OrbitPlane.Polar.Reproduction.MotionData.quadrance",
    "OrbitPlane.Polar.Reproduction.MotionData.radial",
    "OrbitPlane.Polar.Reproduction.MotionData.readings",
    "OrbitPlane.Polar.Reproduction.MotionData.repeat",
    "OrbitPlane.Polar.Reproduction.MotionData.rigid",
    "OrbitPlane.Polar.Reproduction.MotionData.shared",
    "OrbitPlane.Polar.Reproduction.MotionData.spine",
    "OrbitPlane.Polar.Reproduction.MotionData.spread",
    "OrbitPlane.Polar.Reproduction.MotionData.total",
    "OrbitPlane.Polar.Reproduction.MotionData.unique",
    "OrbitPlane.Polar.Reproduction.Path.cases",
    "OrbitPlane.Polar.Reproduction.Path.clock",
    "OrbitPlane.Polar.Reproduction.Path.initial",
    "OrbitPlane.Polar.Reproduction.Path.next",
    "OrbitPlane.Polar.Reproduction.PencilData.agree",
    "OrbitPlane.Polar.Reproduction.PencilData.anchor",
    "OrbitPlane.Polar.Reproduction.PencilData.candidate",
    "OrbitPlane.Polar.Reproduction.PencilData.change",
    "OrbitPlane.Polar.Reproduction.PencilData.comm",
    "OrbitPlane.Polar.Reproduction.PencilData.constant",
    "OrbitPlane.Polar.Reproduction.PencilData.first_alternative",
    "OrbitPlane.Polar.Reproduction.PencilData.inverted",
    "OrbitPlane.Polar.Reproduction.PencilData.motion",
    "OrbitPlane.Polar.Reproduction.PencilData.normalized",
    "OrbitPlane.Polar.Reproduction.PencilData.spine",
    "OrbitPlane.Polar.Reproduction.PencilData.unfixed",
    "OrbitPlane.Polar.Reproduction.PencilData.uniform",
    "OrbitPlane.Polar.Reproduction.PencilData.unique",
    "OrbitPlane.Polar.Reproduction.Reference.anchor",
    "OrbitPlane.Polar.Reproduction.Reference.form_edge",
    "OrbitPlane.Polar.Reproduction.Reference.origin_row",
    "OrbitPlane.Polar.Reproduction.Reproduces.anchor",
    "OrbitPlane.Polar.Reproduction.Reproduces.comm",
    "OrbitPlane.Polar.Reproduction.Reproduces.flat",
    "OrbitPlane.Polar.Reproduction.Reproduces.regenerate",
    "OrbitPlane.Polar.Reproduction.Reproduces.silent",
    "OrbitPlane.Polar.Reproduction.Reproduces.spine",
    "OrbitPlane.Polar.Reproduction.Reproduces.uniform",
    "OrbitPlane.Polar.Reproduction.Run.cases",
    "OrbitPlane.Polar.Reproduction.Run.initial",
    "OrbitPlane.Polar.Reproduction.Run.mark",
    "OrbitPlane.Polar.Reproduction.Run.next",
    "OrbitPlane.Polar.Reproduction.Run.path",
    "OrbitPlane.Polar.Reproduction.Run.peel",
    "OrbitPlane.Polar.Reproduction.Uncalibrated.anchor",
    "OrbitPlane.Polar.Reproduction.Uncalibrated.clock",
    "OrbitPlane.Polar.Reproduction.Uncalibrated.fixed",
    "OrbitPlane.Polar.Reproduction.Uncalibrated.mixed",
    "OrbitPlane.Polar.Reproduction.Uncalibrated.nonempty",
    "OrbitPlane.Polar.Reproduction.Uncalibrated.row",
    "OrbitPlane.Polar.Reproduction.Uncalibrated.unit"
]
LINKS = {
    "OrbitPlane.Polar.Reproduction.Reproduces.comm": [
        "OrbitPlane.Polar.Reproduction.Reproduces.flat",
        "OrbitPlane.Polar.Reproduction.Reproduces.silent",
        "OrbitPlane.Polar.Reproduction.flat_comm",
        "OrbitPlane.Polar.Reproduction.silent_bridge",
        "OrbitPlane.Polar.Reproduction.polar_column"
    ],
    "OrbitPlane.Polar.Reproduction.PencilData.comm": [
        "OrbitPlane.Polar.Reproduction.pencil_comm",
        "OrbitPlane.Polar.Reproduction.sandwich_cancel",
        "OrbitPlane.Polar.Reproduction.return_iff",
        "OrbitPlane.Polar.Reproduction.probe_equal"
    ],
    "OrbitPlane.Polar.Reproduction.FreeData.depth": [
        "OrbitPlane.Polar.Reproduction.path_three",
        "OrbitPlane.Polar.Reproduction.sample_iff",
        "OrbitPlane.Polar.Reproduction.path_step"
    ],
    "OrbitPlane.Polar.Reproduction.MotionData.comm": [
        "OrbitPlane.Polar.Reproduction.motion_iff",
        "OrbitPlane.Polar.Reproduction.Uncalibrated.nonempty",
        "OrbitPlane.Polar.Reproduction.response_mixed",
        "OrbitPlane.Polar.Reproduction.commutes_cancel",
        "OrbitPlane.Polar.Reproduction.mixed_shift",
        "OrbitPlane.Polar.Reproduction.commute_difference",
        "OrbitPlane.Polar.Reproduction.mixed_comm",
        "OrbitPlane.Polar.Reproduction.difference_comm"
    ],
    "OrbitPlane.Polar.Reproduction.MotionData.rigid": [
        "OrbitPlane.Polar.Reproduction.MotionData.column",
        "OrbitPlane.Polar.Reproduction.path_under",
        "OrbitPlane.Polar.Reproduction.advance_under",
        "OrbitPlane.Polar.Reproduction.probe_equal"
    ],
    "OrbitPlane.Polar.Reproduction.MotionData.functional": [
        "OrbitPlane.Polar.Reproduction.clock_value",
        "OrbitPlane.Polar.Reproduction.path_step",
        "OrbitPlane.Polar.Reproduction.Uncalibrated.anchor"
    ],
    "OrbitPlane.Polar.Reproduction.MotionData.total": [
        "OrbitPlane.Polar.Reproduction.clock_value",
        "OrbitPlane.Polar.Reproduction.MotionData.column"
    ],
    "OrbitPlane.Polar.Reproduction.MotionData.readings": [
        "OrbitPlane.Polar.Reproduction.Uncalibrated.unit",
        "OrbitPlane.Polar.Reproduction.Uncalibrated.anchor",
        "OrbitPlane.Polar.Reproduction.extract_readings",
        "OrbitPlane.Polar.measure_direct"
    ],
    "OrbitPlane.Polar.Reproduction.MotionData.normalized": [
        "OrbitPlane.Polar.Reproduction.MotionData.anchor",
        "OrbitPlane.Polar.direct_area_operations",
        "OrbitPlane.Polar.direct_area_power_value",
        "OrbitPlane.Polar.direct_gram",
        "OrbitPlane.Polar.anisotropic"
    ],
    "OrbitPlane.Polar.Reproduction.MotionData.decode": [
        "OrbitPlane.Polar.Reproduction.MotionData.comm",
        "OrbitPlane.Polar.Reproduction.MotionData.readings",
        "OrbitPlane.Polar.identify",
        "OrbitPlane.Polar.decode",
        "OrbitPlane.Polar.direct_area_arithmetic",
        "OrbitPlane.Polar.signed_equations",
        "OrbitPlane.Polar.Reproduction.remeasure"
    ],
    "OrbitPlane.Polar.Reproduction.MotionData.diagonal": [
        "OrbitPlane.Polar.Reproduction.MotionData.rigid",
        "OrbitPlane.Polar.Reproduction.MotionData.projection",
        "OrbitPlane.Polar.Reproduction.MotionData.fixed"
    ],
    "OrbitPlane.Polar.Reproduction.MotionData.unique": [
        "OrbitPlane.Polar.Reproduction.MotionData.shared",
        "OrbitPlane.Polar.Reproduction.MotionData.repeat",
        "OrbitPlane.Polar.Reproduction.MotionData.projection",
        "OrbitPlane.Polar.Reproduction.MotionData.decode",
        "OrbitPlane.Polar.regenerate"
    ],
    "OrbitPlane.Polar.Reproduction.MotionData.pair": [
        "OrbitPlane.Polar.Reproduction.MotionData.decode",
        "OrbitPlane.Polar.Reproduction.MotionData.projection",
        "OrbitPlane.Polar.bootstrap"
    ],
    "OrbitPlane.Polar.Reproduction.PencilData.unfixed": [
        "OrbitPlane.Polar.Reproduction.PencilData.first_alternative",
        "OrbitPlane.Polar.Reproduction.Candidate.target",
        "OrbitPlane.Polar.Reproduction.first_observations",
        "OrbitPlane.Polar.Reproduction.first_motions",
        "OrbitPlane.Polar.Reproduction.first_not_sample"
    ],
    "OrbitPlane.Polar.Reproduction.quadrance_iff": [
        "OrbitPlane.Polar.Reproduction.MotionData.fixed",
        "OrbitPlane.Polar.Reproduction.MotionData.quadrance"
    ],
    "OrbitPlane.Polar.Reproduction.spread_iff": [
        "OrbitPlane.Polar.Reproduction.MotionData.fixed",
        "OrbitPlane.Polar.Reproduction.MotionData.spread"
    ],
    "OrbitPlane.Polar.Reproduction.MotionData.solution": [
        "OrbitPlane.Polar.Reproduction.MotionData.pair",
        "OrbitPlane.Polar.Partners.solution",
        "tableResponse_report",
        "supported_tableResponse"
    ],
    "OrbitPlane.Polar.Reproduction.closed_solution": [
        "OrbitPlane.Polar.closed_solution",
        "OrbitPlane.Polar.Reproduction.quadrance_iff",
        "OrbitPlane.Polar.Reproduction.spread_iff",
        "tableResponse_report",
        "supported_tableResponse"
    ],
    "OrbitPlane.Polar.Reproduction.exact_table": [
        "OrbitPlane.Polar.exact_table",
        "supported_tableResponse"
    ],
    "supported_tableResponse": [
        "tableResponse_report",
        "runTableResponse",
        "tableResponseBook_read",
        "OrbitPlane.Polar.Reproduction.MotionData.unique",
        "OrbitPlane.Polar.Reproduction.MotionData.decode",
        "OrbitPlane.Polar.Reproduction.PencilData.unfixed"
    ]
}
AXIS_LINKS = {
    "supported_tableResponse": ["internal", "recovered_support", "accepted_output", "support_congr",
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
        "initial": family("initial", INDEXED, 43, "6fa66b5763d20dd4cfa095b95904ccaadc535ab6f901f8e2f1590a3301a0f6c5"),
        "signals": family("signals", SIGNALS, 92, "f8b898f236811b88ff0ff707f5920a02b739f73c225a6dbeecb786d317d60632"),
        "whole": family("whole", WHOLE, 104, "bf8876d107555bd616e52fbe820d88f7259aa23b282968fb24aab7c560d4d3a3"),
        "probe": family("probe", PROBE, 674, "39c4ea15f0a04466814e6afcd76c9fdcfc201289b6ae2c02023b0f7cbf7ba9c1"),
        "definitions": family("definitions", PRIMITIVES, 46, "cb552d97afbf3a571069da80653cf7301e1347fee3022269eb66b490c2472471"),
    }
    for label in ["initial", "definitions"]:
        require(not any(n.startswith("Bool") for n in entries[label]), "External truth values")
    for label in ["signals", "definitions", "initial", "whole"]:
        banned = ["Seed.Cube", "Seed.Dual", "Seed.Recompute", "Direction.Mobile", "Direction.MirrorAt",
                  "Generation.Anchor", "Generation.Transpose", "Generation.Planar", "Generation.Calibration",
                  "Seed.ReciprocalPanel", "Projective.metric", "Projective.quadrance", "Projective.spread",
                  "Projective.exponent", "AreaLaw.SignedRatio", "AreaLaw.AreaArithmetic", "AreaLaw.GramAreas",
                  "Continuity.Settled", "OrbitPlane.Contact", "OrbitPlane.Drawing", "OrbitPlane.Spine"]
        require(not {PROFILE + n for n in banned}.intersection(entries[label]), label)
    for label in ["signals", "whole"]:
        require(not any("Polar.Abelian" in n or "Polar.Consistent" in n for n in entries[label]), label)
    require(not any("Mirror" in n or "Reflection" in n or "Polar.Datum" in n or "Seed.Dual" in n or
                    "Polar.Tests" in n or "Polar.Flag" in n or "Generation.Planar" in n or
                    "ReciprocalPanel" in n or "TableAction" in n for n in entries["probe"]), "Motion proof")
    for label in ("initial", "definitions"):
        require(not any("Projective." in n or "AreaLaw." in n or "Polar.Tangent" in n or
                        "NativeIncidencePlane.Plus" in n or "NativeIncidencePlane.Times" in n
                        for n in entries[label]), "Supplied scalar or geometric measurement")
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 231 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 305 and d["theorem_count"] == 249, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 231, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 6168 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 220, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 2150, "Geometry closure")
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
            "Motion proof replay")

    compare = set()
    geometric = ["Continuity.Cover", "Continuity.Settled", "Basis.SelectedLimits", "Basis.Coverage", "Basis.Basic", "Flow.GraphClosed",
                 "Flow.TableLimits", "Flow.Sample", "Seed.ReachedStep", "Flow.Continuity",
                 "Seed.InitialRows", "Seed.Limits", "Flow.Ready", "Flow.ClosedTable"]
    route_exclusions = {name: geometric for name in DIRECT if name not in compare}
    require(len(route_exclusions) == 220, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    late = {PROFILE + n for n in ("Direction.Mobile", "Generation.Planar", "Seed.ReciprocalPanel",
                                  "AreaLaw.survey_iff", "Seed.Dual")}
    require(late <= set(types), ("Unknown guard", late - set(types)))
    for root in ("OrbitPlane.Polar.Reproduction." + x for x in ("MotionData.comm", "MotionData.anchor", "MotionData.functional", "MotionData.rigid", "MotionData.total", "MotionData.normalized", "MotionData.readings", "Reproduces.comm", "PencilData.comm")):
        require(not late.intersection(paths[PROFILE + root]), root)
    for root in ("supported_tableResponse", "OrbitPlane.Polar.Reproduction.closed_solution", "OrbitPlane.Polar.Reproduction.exact_table"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[PROFILE + root], root)
    local = PROFILE + "OrbitPlane.Polar.Reproduction."
    # The timing and output restrictions may be proved later, but are absent from these proofs.
    for theorem in ("comm", "anchor", "total", "functional", "rigid", "normalized", "readings", "decode"):
        route = paths[local + "MotionData." + theorem]
        banned = {"Sample", "FreeData", "Candidate", "LineRule", "PencilData", "AxialArea",
                  "Reproduces", "Return", "arbitrary_comm"}
        if theorem != "functional":
            banned.add("Functional")
        if theorem not in {"decode", "comm"}:
            require(PROFILE + "OrbitPlane.Polar.Abelian" not in route, theorem)
        require(not route.intersection(local + x for x in banned), theorem)
    commute = paths[local + "MotionData.comm"]
    require(not commute.intersection({"Bool", PROFILE + "Generation.Anchor"}), "Premature calibration")
    require(not any(n.startswith(PROFILE + "AreaLaw.") for n in commute), "Imported area law")
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 220 and set(independent) == direct and len(pure) == 115, "Arithmetic boundary")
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
    print("PASS  20 definitions, 220 proofs free of Nat, all 231 public theorems replayed")
