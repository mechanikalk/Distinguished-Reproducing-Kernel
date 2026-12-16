"""Check exact kernel replay families, mathematical frontiers and reconstruction from one projective reading."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
INDEXED = [
    "OrbitPlane.Polar.Reproduction.Paired.Active",
    "OrbitPlane.Polar.Reproduction.Paired.Apply",
    "OrbitPlane.Polar.Reproduction.Paired.Compose",
    "OrbitPlane.Polar.Reproduction.Paired.Move",
    "OrbitPlane.Polar.Reproduction.Paired.Orbit",
    "OrbitPlane.Polar.Reproduction.Paired.Reach",
    "OrbitPlane.Polar.Reproduction.Paired.ShiftBy",
    "OrbitPlane.Polar.Reproduction.Paired.Swap",
    "OrbitPlane.Polar.Reproduction.Paired.Test"
]
SIGNALS = [
    "OrbitPlane.Polar.Reproduction.Paired.BitPoint",
    "OrbitPlane.Polar.Reproduction.Paired.Conjunction",
    "OrbitPlane.Polar.Reproduction.Paired.Disjunction",
    "OrbitPlane.Polar.Reproduction.Paired.Projected",
    "OrbitPlane.Polar.Reproduction.Paired.Raise",
    "OrbitPlane.Polar.Reproduction.Paired.Ratios",
    "OrbitPlane.Polar.Reproduction.Paired.Reciprocal",
    "OrbitPlane.Polar.Reproduction.Paired.ShiftedTest",
    "OrbitPlane.Polar.Reproduction.Paired.StepMark",
    "OrbitPlane.Polar.Reproduction.Paired.Subtract"
]
WHOLE = [
    "OrbitPlane.Polar.Reproduction.Paired.Balance",
    "OrbitPlane.Polar.Reproduction.Paired.Calculates",
    "OrbitPlane.Polar.Reproduction.Paired.Chord",
    "OrbitPlane.Polar.Reproduction.Paired.Density",
    "OrbitPlane.Polar.Reproduction.Paired.From",
    "OrbitPlane.Polar.Reproduction.Paired.Join",
    "OrbitPlane.Polar.Reproduction.Paired.Reconstitute",
    "OrbitPlane.Polar.Reproduction.Paired.Reread",
    "OrbitPlane.Polar.Reproduction.Paired.Scan",
    "OrbitPlane.Polar.Reproduction.Paired.Send",
    "OrbitPlane.Polar.Reproduction.Paired.Width"
]
PROBE = [
    "OrbitPlane.Polar.Reproduction.Paired.density_iff",
    "OrbitPlane.Polar.Reproduction.Paired.visible_comm",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.anisotropy",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.composition",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.operations",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.reciprocal",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.reply",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.scalars",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.spine",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.undo",
    "OrbitPlane.Polar.Reproduction.Paired.Input.comm",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.anchor",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.repeat"
]
PRIMITIVES = [
    "OrbitPlane.Polar.Reproduction.Paired.Aperture",
    "OrbitPlane.Polar.Reproduction.Paired.AtUnit",
    "OrbitPlane.Polar.Reproduction.Paired.Input",
    "OrbitPlane.Polar.Reproduction.Paired.MeasureAt",
    "OrbitPlane.Polar.Reproduction.Paired.Occupied",
    "OrbitPlane.Polar.Reproduction.Paired.Rebuilds",
    "OrbitPlane.Polar.Reproduction.Paired.Reply"
]
DIRECT = [
    "OrbitPlane.Polar.Reproduction.Paired.action_id",
    "OrbitPlane.Polar.Reproduction.Paired.balance_iff",
    "OrbitPlane.Polar.Reproduction.Paired.balance_under",
    "OrbitPlane.Polar.Reproduction.Paired.bootstrap",
    "OrbitPlane.Polar.Reproduction.Paired.center_add",
    "OrbitPlane.Polar.Reproduction.Paired.center_cancel",
    "OrbitPlane.Polar.Reproduction.Paired.center_sub",
    "OrbitPlane.Polar.Reproduction.Paired.center_successive",
    "OrbitPlane.Polar.Reproduction.Paired.chord_balance",
    "OrbitPlane.Polar.Reproduction.Paired.chord_exists",
    "OrbitPlane.Polar.Reproduction.Paired.chord_under",
    "OrbitPlane.Polar.Reproduction.Paired.commute_cube",
    "OrbitPlane.Polar.Reproduction.Paired.commute_product",
    "OrbitPlane.Polar.Reproduction.Paired.conjugate_sum",
    "OrbitPlane.Polar.Reproduction.Paired.constant_origin",
    "OrbitPlane.Polar.Reproduction.Paired.constant_unit",
    "OrbitPlane.Polar.Reproduction.Paired.datum_columns",
    "OrbitPlane.Polar.Reproduction.Paired.datum_fixed",
    "OrbitPlane.Polar.Reproduction.Paired.datum_frame",
    "OrbitPlane.Polar.Reproduction.Paired.datum_identity",
    "OrbitPlane.Polar.Reproduction.Paired.datum_orbit",
    "OrbitPlane.Polar.Reproduction.Paired.datum_reach",
    "OrbitPlane.Polar.Reproduction.Paired.datum_row_action",
    "OrbitPlane.Polar.Reproduction.Paired.datum_rows",
    "OrbitPlane.Polar.Reproduction.Paired.datum_sound",
    "OrbitPlane.Polar.Reproduction.Paired.density_iff",
    "OrbitPlane.Polar.Reproduction.Paired.density_under",
    "OrbitPlane.Polar.Reproduction.Paired.first_actions",
    "OrbitPlane.Polar.Reproduction.Paired.first_example",
    "OrbitPlane.Polar.Reproduction.Paired.first_frame",
    "OrbitPlane.Polar.Reproduction.Paired.first_unit",
    "OrbitPlane.Polar.Reproduction.Paired.fixed_iff",
    "OrbitPlane.Polar.Reproduction.Paired.input_iff",
    "OrbitPlane.Polar.Reproduction.Paired.join_iff",
    "OrbitPlane.Polar.Reproduction.Paired.join_under",
    "OrbitPlane.Polar.Reproduction.Paired.make_action",
    "OrbitPlane.Polar.Reproduction.Paired.motion_actions",
    "OrbitPlane.Polar.Reproduction.Paired.motion_arithmetic",
    "OrbitPlane.Polar.Reproduction.Paired.motion_frame",
    "OrbitPlane.Polar.Reproduction.Paired.motion_of_fixed",
    "OrbitPlane.Polar.Reproduction.Paired.motion_probes",
    "OrbitPlane.Polar.Reproduction.Paired.motion_projected",
    "OrbitPlane.Polar.Reproduction.Paired.motion_projection_actions",
    "OrbitPlane.Polar.Reproduction.Paired.motion_ratios",
    "OrbitPlane.Polar.Reproduction.Paired.motion_reconstitute",
    "OrbitPlane.Polar.Reproduction.Paired.motion_site",
    "OrbitPlane.Polar.Reproduction.Paired.motion_transfer",
    "OrbitPlane.Polar.Reproduction.Paired.motion_transport",
    "OrbitPlane.Polar.Reproduction.Paired.move_scale",
    "OrbitPlane.Polar.Reproduction.Paired.of_central_cubes",
    "OrbitPlane.Polar.Reproduction.Paired.open_width",
    "OrbitPlane.Polar.Reproduction.Paired.pair_left",
    "OrbitPlane.Polar.Reproduction.Paired.pair_move",
    "OrbitPlane.Polar.Reproduction.Paired.pair_right",
    "OrbitPlane.Polar.Reproduction.Paired.paired_comm",
    "OrbitPlane.Polar.Reproduction.Paired.probes_under",
    "OrbitPlane.Polar.Reproduction.Paired.rebuilds_iff",
    "OrbitPlane.Polar.Reproduction.Paired.reread_under",
    "OrbitPlane.Polar.Reproduction.Paired.reverse_action",
    "OrbitPlane.Polar.Reproduction.Paired.scan_constant",
    "OrbitPlane.Polar.Reproduction.Paired.scan_dual",
    "OrbitPlane.Polar.Reproduction.Paired.scan_edges",
    "OrbitPlane.Polar.Reproduction.Paired.scan_iff",
    "OrbitPlane.Polar.Reproduction.Paired.scan_row",
    "OrbitPlane.Polar.Reproduction.Paired.scan_total",
    "OrbitPlane.Polar.Reproduction.Paired.scan_under",
    "OrbitPlane.Polar.Reproduction.Paired.scan_value",
    "OrbitPlane.Polar.Reproduction.Paired.scan_zero",
    "OrbitPlane.Polar.Reproduction.Paired.send_iff",
    "OrbitPlane.Polar.Reproduction.Paired.send_under",
    "OrbitPlane.Polar.Reproduction.Paired.shift_iff",
    "OrbitPlane.Polar.Reproduction.Paired.shift_sum",
    "OrbitPlane.Polar.Reproduction.Paired.sparse_actions",
    "OrbitPlane.Polar.Reproduction.Paired.sparse_column",
    "OrbitPlane.Polar.Reproduction.Paired.sparse_edges",
    "OrbitPlane.Polar.Reproduction.Paired.sparse_example",
    "OrbitPlane.Polar.Reproduction.Paired.sparse_frame",
    "OrbitPlane.Polar.Reproduction.Paired.sparse_gap",
    "OrbitPlane.Polar.Reproduction.Paired.sparse_observations",
    "OrbitPlane.Polar.Reproduction.Paired.sparse_pin",
    "OrbitPlane.Polar.Reproduction.Paired.sparse_restore",
    "OrbitPlane.Polar.Reproduction.Paired.sparse_row",
    "OrbitPlane.Polar.Reproduction.Paired.sparse_rows",
    "OrbitPlane.Polar.Reproduction.Paired.sparse_transports",
    "OrbitPlane.Polar.Reproduction.Paired.sparse_visible",
    "OrbitPlane.Polar.Reproduction.Paired.stay",
    "OrbitPlane.Polar.Reproduction.Paired.unique_reread",
    "OrbitPlane.Polar.Reproduction.Paired.unit_iff",
    "OrbitPlane.Polar.Reproduction.Paired.visible_comm",
    "OrbitPlane.Polar.Reproduction.Paired.visible_of_total",
    "OrbitPlane.Polar.Reproduction.Paired.width_iff",
    "OrbitPlane.Polar.Reproduction.Paired.width_under",
    "OrbitPlane.Polar.Reproduction.Paired.Action.compose",
    "OrbitPlane.Polar.Reproduction.Paired.Action.edge",
    "OrbitPlane.Polar.Reproduction.Paired.Action.inverse",
    "OrbitPlane.Polar.Reproduction.Paired.Action.origin",
    "OrbitPlane.Polar.Reproduction.Paired.Action.reverse",
    "OrbitPlane.Polar.Reproduction.Paired.Chord.formula",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.active",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.anisotropy",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.apply_iff",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.bit_points",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.bottom",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.composition",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.conjunction",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.disjunction",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.exchange",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.faithful",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.identity",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.image",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.localSpine",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.low",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.measure",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.member",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.occupied",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.operations",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.pencil",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.pencilOrbit",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.pin",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.reach",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.read",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.reciprocal",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.reply",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.reverse",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.same",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.same_calculations",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.same_projections",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.same_ratios",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.scalars",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.send",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.shifted_test",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.spine",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.step",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.step_mark",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.test",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.test_iff",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.times",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.total",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.turn",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.undo",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.unit",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.upright",
    "OrbitPlane.Polar.Reproduction.Paired.Frame.width",
    "OrbitPlane.Polar.Reproduction.Paired.Input.both_readings",
    "OrbitPlane.Polar.Reproduction.Paired.Input.calculates",
    "OrbitPlane.Polar.Reproduction.Paired.Input.channel",
    "OrbitPlane.Polar.Reproduction.Paired.Input.comm",
    "OrbitPlane.Polar.Reproduction.Paired.Input.complete",
    "OrbitPlane.Polar.Reproduction.Paired.Input.decode",
    "OrbitPlane.Polar.Reproduction.Paired.Input.edges",
    "OrbitPlane.Polar.Reproduction.Paired.Input.feedback",
    "OrbitPlane.Polar.Reproduction.Paired.Input.from_iff",
    "OrbitPlane.Polar.Reproduction.Paired.Input.full",
    "OrbitPlane.Polar.Reproduction.Paired.Input.identify",
    "OrbitPlane.Polar.Reproduction.Paired.Input.pair",
    "OrbitPlane.Polar.Reproduction.Paired.Input.rebuild",
    "OrbitPlane.Polar.Reproduction.Paired.Input.reconstitute",
    "OrbitPlane.Polar.Reproduction.Paired.Input.reflexive",
    "OrbitPlane.Polar.Reproduction.Paired.Input.reply",
    "OrbitPlane.Polar.Reproduction.Paired.Input.returned",
    "OrbitPlane.Polar.Reproduction.Paired.Input.same",
    "OrbitPlane.Polar.Reproduction.Paired.Input.scan",
    "OrbitPlane.Polar.Reproduction.Paired.Input.sound",
    "OrbitPlane.Polar.Reproduction.Paired.Input.survive",
    "OrbitPlane.Polar.Reproduction.Paired.Input.synchronized",
    "OrbitPlane.Polar.Reproduction.Paired.Input.unique",
    "OrbitPlane.Polar.Reproduction.Paired.Rebuilds.depth",
    "OrbitPlane.Polar.Reproduction.Paired.Rebuilds.input",
    "OrbitPlane.Polar.Reproduction.Paired.Rebuilds.occupied",
    "OrbitPlane.Polar.Reproduction.Paired.Rebuilds.recover",
    "OrbitPlane.Polar.Reproduction.Paired.Rebuilds.shared",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.anchor",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.angle",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.axial_test",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.comm",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.complete",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.constant",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.distance",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.dual",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.edges",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.fixed",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.from_reach",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.functional",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.measurements",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.normalized",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.only",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.operations",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.persists",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.preserved",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.projected",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.raise_value",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.ratios",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.reach",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.readings",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.recover",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.repeat",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.reread",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.row",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.rows",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.spine",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.survival",
    "OrbitPlane.Polar.Reproduction.Paired.Sound.value",
    "OrbitPlane.Polar.Reproduction.Paired.Width.nonzero",
    "OrbitPlane.Polar.Reproduction.Paired.Width.reverse"
]
LINKS = {
    "OrbitPlane.Polar.Reproduction.Paired.Frame.spine": [
        "OrbitPlane.Polar.Reproduction.Paired.Frame.localSpine",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.pencilOrbit",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.reverse",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.low"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.Frame.operations": [
        "OrbitPlane.Polar.Reproduction.Paired.shift_iff",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.apply_iff",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.step"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.Frame.anisotropy": [
        "OrbitPlane.Polar.Reproduction.Paired.Frame.test_iff",
        "OrbitPlane.Polar.anisotropic",
        "OrbitPlane.Polar.pair_grid"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.Frame.reciprocal": [
        "OrbitPlane.Polar.Reproduction.Paired.Frame.composition",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.undo",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.apply_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.Frame.reply": [
        "OrbitPlane.Polar.Reproduction.Paired.Frame.measure",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.width",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.test_iff",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.apply_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.density_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.chord_exists",
        "OrbitPlane.Polar.Reproduction.Paired.balance_iff",
        "OrbitPlane.Polar.Reproduction.Paired.Chord.formula"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.Sound.measurements": [
        "OrbitPlane.Polar.Reproduction.Paired.Sound.ratios",
        "OrbitPlane.Polar.Reproduction.Paired.Sound.axial_test",
        "OrbitPlane.Polar.metric_value"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.Sound.repeat": [
        "OrbitPlane.Polar.Reproduction.Paired.Sound.rows",
        "OrbitPlane.Polar.Reproduction.Paired.Sound.edges",
        "OrbitPlane.Polar.Reproduction.Paired.reread_under"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.Sound.survival": [
        "OrbitPlane.Polar.Reproduction.Paired.Sound.complete",
        "OrbitPlane.Polar.Reproduction.Paired.Sound.persists",
        "OrbitPlane.Polar.Reproduction.Paired.Sound.from_reach",
        "OrbitPlane.Polar.Reproduction.Paired.paired_comm"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.Input.comm": [
        "OrbitPlane.Polar.Reproduction.Paired.visible_comm",
        "OrbitPlane.Polar.Reproduction.Paired.of_central_cubes",
        "OrbitPlane.Polar.Reproduction.Paired.Action.inverse",
        "OrbitPlane.Polar.Reproduction.Paired.pair_move",
        "OrbitPlane.Polar.Reproduction.Paired.Sound.anchor",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.occupied"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.Input.calculates": [
        "OrbitPlane.Polar.Reproduction.Paired.Frame.operations",
        "OrbitPlane.Polar.Reproduction.Paired.Input.from_iff",
        "OrbitPlane.Polar.Reproduction.Paired.Input.edges",
        "OrbitPlane.Polar.Reproduction.Paired.Input.identify",
        "OrbitPlane.Polar.Reproduction.Paired.Input.reflexive"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.Input.feedback": [
        "OrbitPlane.Polar.Reproduction.Paired.Input.reflexive",
        "OrbitPlane.Polar.Reproduction.Paired.Input.same",
        "OrbitPlane.Polar.Reproduction.Paired.Input.unique",
        "OrbitPlane.Polar.Reproduction.Paired.Input.channel",
        "OrbitPlane.Polar.Reproduction.Paired.Input.scan"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.motion_arithmetic": [
        "OrbitPlane.Polar.Reproduction.Paired.motion_frame",
        "OrbitPlane.Polar.Reproduction.Paired.motion_site",
        "OrbitPlane.Polar.Reproduction.Paired.motion_projection_actions",
        "OrbitPlane.Polar.Reproduction.Paired.motion_reconstitute",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.same_calculations",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.same_projections",
        "OrbitPlane.Polar.Reproduction.Paired.Input.calculates",
        "OrbitPlane.Polar.Reproduction.Paired.Input.both_readings"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.unit_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.Frame.measure",
        "OrbitPlane.Polar.Reproduction.Paired.scan_iff",
        "OrbitPlane.Polar.Reproduction.Paired.rebuilds_iff",
        "OrbitPlane.Polar.Reproduction.MotionData.diagonal"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.first_unit": [
        "OrbitPlane.Polar.Reproduction.Paired.motion_arithmetic",
        "OrbitPlane.Polar.Reproduction.Paired.first_example",
        "OrbitPlane.Polar.Reproduction.Paired.unit_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.Rebuilds.depth": [
        "OrbitPlane.Polar.Reproduction.FreeData.depth",
        "OrbitPlane.Polar.Reproduction.path_three"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.sparse_example": [
        "OrbitPlane.Polar.Reproduction.Paired.sparse_actions",
        "OrbitPlane.Polar.Reproduction.Paired.sparse_visible",
        "OrbitPlane.Polar.Reproduction.Paired.sparse_frame",
        "OrbitPlane.Polar.Reproduction.Paired.sparse_gap",
        "OrbitPlane.Polar.Reproduction.Paired.sparse_observations"
    ],
    "pairedActions_report": [
        "OrbitPlane.Polar.Reproduction.Paired.motion_arithmetic",
        "OrbitPlane.Polar.Reproduction.Paired.unit_iff",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.reciprocal",
        "OrbitPlane.Polar.Reproduction.Paired.Input.feedback",
        "OrbitPlane.Polar.Reproduction.Paired.first_unit",
        "OrbitPlane.Polar.Reproduction.Paired.Sound.measurements"
    ],
    "supported_pairedActions": [
        "pairedActions_report",
        "runPairedActions",
        "pairedActionsBook_read",
        "pairedActionsBook_justified"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.closed_solution": [
        "supported_pairedActions",
        "pairedActions_report",
        "OrbitPlane.Polar.Reproduction.Paired.unit_iff",
        "OrbitPlane.Polar.Reproduction.closed_solution"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.Input.solution": [
        "supported_pairedActions",
        "pairedActions_report",
        "OrbitPlane.Polar.Reproduction.Paired.bootstrap",
        "OrbitPlane.Polar.Reproduction.Paired.Input.calculates"
    ]
}
AXIS_LINKS = {
    "supported_pairedActions": ["internal", "recovered_support", "accepted_output", "support_congr",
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
        "initial": family("initial", INDEXED, 33, "ee9f3a5eaab1ddccfb66ee0d7d00d5fbbf076a658848c386164f6c3e67db126c"),
        "signals": family("signals", SIGNALS, 39, "b5fd25a626f730c42d8179d947c01d29d815e21697debe886f479f6353ef7ab4"),
        "whole": family("whole", WHOLE, 64, "81424e33e147bb2b89f008351376e30593a466ae3a2155b6f1894f6e6be4834d"),
        "probe": family("probe", PROBE, 731, "a79a2a7a02de39879a4654f82b91efec2f989dcb86ea2d044e9eb18ce821b39a"),
        "definitions": family("definitions", PRIMITIVES, 45, "281240488786032744a060bb32adf7157b0f0d8d1ba01b54337111326a1bbd5b"),
    }
    for label in ["initial", "definitions", "signals", "whole", "probe"]:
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
    for label in ("initial", "definitions", "signals", "whole"):
        require(not any("Projective." in n or "AreaLaw." in n or "Polar.Tangent" in n or
                        "NativeIncidencePlane.Plus" in n or "NativeIncidencePlane.Times" in n
                        for n in entries[label]), "Supplied scalar or geometric measurement")
    for label in ("initial", "definitions", "signals"):
        require(not any(n.endswith((".IntrinsicSum", ".Dilation", ".SameProbes", ".Anchor",
                                    ".Spine", ".MotionData", ".Path", ".Return"))
                        for n in entries[label]), "Unexpected coordinate operation")
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 215 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 328 and d["theorem_count"] == 251, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 215, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 6420 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 204, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 2366, "Geometry closure")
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
    require(len(route_exclusions) == 204, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    late = {PROFILE + n for n in ("Direction.Mobile", "Generation.Planar", "Seed.ReciprocalPanel",
                                  "AreaLaw.survey_iff", "Seed.Dual")}
    require(late <= set(types), ("Unknown guard", late - set(types)))
    local = PROFILE + "OrbitPlane.Polar.Reproduction.Paired."
    for root in PROBE:
        require(not late.intersection(paths[PROFILE + root]), root)
    for root in ("supported_pairedActions", "OrbitPlane.Polar.Reproduction.Paired.closed_solution",
                 "OrbitPlane.Polar.Reproduction.Paired.exact_table"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[PROFILE + root], root)
    for root in ("Frame.spine", "Frame.anisotropy", "Frame.operations", "Frame.reciprocal",
                 "Frame.reply", "Frame.same_calculations", "density_iff", "Frame.bit_points"):
        route = paths[local + root]
        require(not route.intersection({PROFILE + "Generation.Anchor", PROFILE + "OrbitPlane.Polar.Abelian",
                                        "Bool", local + "AtUnit", local + "Input", local + "Rebuilds"}), root)
        require(not any(n.startswith(PROFILE + "AreaLaw.") for n in route), root)
    for root in ("Sound.ratios", "Sound.measurements", "Sound.angle", "Sound.distance",
                 "Sound.raise_value", "Sound.anchor", "Sound.repeat"):
        route = paths[local + root]
        require(not route.intersection({PROFILE + "OrbitPlane.Polar.Abelian", local + "Occupied",
                                        local + "Visible", local + "AtUnit", local + "Rebuilds"}), root)
    for root in ("motion_frame", "motion_arithmetic", "Input.calculates", "Input.feedback"):
        require(local + "AtUnit" not in paths[local + root], root)
    require(PROFILE + "OrbitPlane.Polar.Reproduction.MotionData" not in paths[local + "Input.comm"],
            "Imported motion law")
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 204 and set(independent) == direct and len(pure) == 120, "Arithmetic boundary")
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
    print("PASS  37 definitions, 204 proofs free of Nat, all 215 public theorems replayed")
