"""Check exact kernel replay families, mathematical frontiers and reconstruction from one projective reading."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
INDEXED = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Column",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.FixedAlong",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Local",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Meets",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Reached",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Step",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Track"
]
SIGNALS = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Extends",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Fixed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Reflects",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Reversal",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Reverses",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Survives",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Walk"
]
WHOLE = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.BinaryLabel",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Expand",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Extract",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Filtered",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Markable",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Recovered",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.ReproductionLaw",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns"
]
PROBE = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.local_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.pencil_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reversal_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.right_axes",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.right_partner",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.slots_probes",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.step_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.track_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.anchor"
]
PRIMITIVES = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Balanced",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Conserves",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.EqualLegs",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Leg",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Transfer",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Whole"
]
DIRECT = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.action_under",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.admits_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.balanced_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.base_leg",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.base_spread",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.completion_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.datum_balanced",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.datum_column",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.distinct_reference",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.endpoint",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.equal_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.equal_iff_frame",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.equal_of_pairs",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.equal_partner",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.extract_edges",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.extract_idempotent",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.extract_readings",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.extract_reread",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.extract_rows",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.extract_under",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_actions",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_balanced_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_datum_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_edges",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_edges_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_frame",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_frame_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_hit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_input",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_input_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_local",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_projected",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_reread",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_rows",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_transport",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.first_expansion",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.first_extract_actions",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.first_extract_frame",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.first_extract_rows",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.first_obstruction",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.fixed_datum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.fixed_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.form_origin",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.frame_ratios",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.frame_scan",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.frame_star",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.induced_frame",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.input_column",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.input_conserves",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.input_value",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.keep",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.lift_action",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.local_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.mandatory_labels",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.motion_stable",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.negative_label",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.origin_form",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.origin_pair",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.other_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.other_live",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.pair_origin",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.pencil_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.pencil_live",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reached_cube",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reached_null",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reached_three",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reciprocal_separates",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.recovered_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reference_mark",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reflecting_anchor",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reflects_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reproduction_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.returns_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reversal_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.right_axes",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.right_partner",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.scan_walk",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.self_transfer",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.slot_axes",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.slots_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.slots_probes",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.slots_unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.stable_actions",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.stable_exists",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.stable_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.stable_orbit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.step_advance",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.step_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.track_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.transfer_stop",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.unique_reference",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.walk_scan",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.walk_value",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.weight_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.weight_unique",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.whole_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.whole_motion",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.whole_pair",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.zero_form",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.zero_leg",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.zero_spread",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.agree",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.anchor",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.arithmetic",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.closes",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.complete",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.edges",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.expand",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.full",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.input",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.label",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.markable",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.null",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.repeat",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.returned",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.rows",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.silent",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.unique",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Balanced.at_unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Balanced.input",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Balanced.scans",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Balanced.stop",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Balanced.unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Balanced.value",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Extends.admits",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Extends.reverse",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Extract.subset",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Fixed.actions",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Fixed.admits",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Fixed.expand",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Fixed.extract",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Fixed.gap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Fixed.reproduction",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Fixed.reversal",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Fixed.seed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Fixed.stable",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.anchor",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.angle",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.column",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.constant",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.distance",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.measurements",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.normalized",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.probes",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.projected",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.ratios",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.readings",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.row",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.spine",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.stop",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.total",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.transfer",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.zero",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.zero_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Reached.track",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Recovered.returns",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Recovered.same",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.ReproductionLaw.fixed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.actions",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.admits",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.arithmetic",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.binary",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.both",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.full",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.gap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.recovers",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.shared",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.stable",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.unique",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Reverses.abelian",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Reverses.graph",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Reverses.single",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.arithmetic",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.both",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.closure",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.edges",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.fixed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.measurements",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.select",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.shared",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.unique",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Whole.commutative",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Whole.reproduces",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Whole.synchronized"
]
LINKS = {
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.anchor": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.zero_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.constant"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.slots_probes": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.slots_unit"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.measurements": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.frame_ratios",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Partial.anchor"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Balanced.unit": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.right_axes"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.whole_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Balanced.input",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.datum_balanced"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.whole_pair": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.whole_iff",
        "OrbitPlane.Polar.bootstrap"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.transfer_stop": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.weight_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.right_axes"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reversal_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Reverses.abelian",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.reciprocal"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.walk_scan": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.walk_value",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reached_three",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.transfer_stop"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.anchor": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.null",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.silent"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.fixed_datum": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.fixed_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.whole_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.completion_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.complete",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Extends.reverse"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_frame_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.filter_frame"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Fixed.expand": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.extract_reread",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.returned",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Fixed.extract"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reproduction_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.ReproductionLaw.fixed",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Fixed.reproduction",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.keep"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.returns_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Fixed.seed",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.full"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.both": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.arithmetic",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Admits.arithmetic",
        "OrbitPlane.Polar.Reproduction.Paired.motion_arithmetic"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.unique": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Recovered.same"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.first_obstruction": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.first_expansion",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.first_extract_actions",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.whole_motion"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reflecting_anchor": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.scan_walk",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reached_cube"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reflects_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reflecting_anchor",
        "OrbitPlane.Polar.Reproduction.Paired.scan_edges"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.fixed": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reflecting_anchor",
        "OrbitPlane.Polar.Reproduction.Paired.paired_comm",
        "OrbitPlane.Polar.regenerate"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.stable_actions": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.fixed",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.lift_action",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.reach"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.both": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.arithmetic",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.frame_ratios",
        "OrbitPlane.Polar.Reproduction.Paired.motion_arithmetic",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.same_calculations",
        "OrbitPlane.Polar.Reproduction.Paired.Frame.same_projections"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.measurements": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.reflecting_anchor",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.frame_ratios"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.closure": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.fixed",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.whole_pair"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.shared": [
        "OrbitPlane.Polar.Reproduction.Paired.Rebuilds.shared",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.fixed"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.select": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.fixed_iff"
    ],
    "projectiveBalance_report": [
        "pairedActions_report",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.stable_orbit",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.both",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.closure",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.first_obstruction",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.unique"
    ],
    "supported_projectiveBalance": [
        "projectiveBalance_report",
        "runProjectiveBalance",
        "projectiveBalanceBook_read"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.solution": [
        "supported_projectiveBalance",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.arithmetic",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.closure"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.solution": [
        "supported_projectiveBalance",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Returns.both"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.closed_solution": [
        "supported_projectiveBalance",
        "OrbitPlane.Polar.Reproduction.closed_solution",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Fixed.expand"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.exact_table": [
        "supported_pairedActions",
        "supported_projectiveBalance",
        "OrbitPlane.Polar.Reproduction.Paired.exact_table"
    ]
}
AXIS_LINKS = {
    "supported_projectiveBalance": ["internal", "recovered_support", "accepted_output", "support_congr",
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
        "initial": family("initial", INDEXED, 44, "bfb966711b5df84b2f506a7c2ebe8b16cb5d7c6b457c29157693d6a4d19eb227"),
        "signals": family("signals", SIGNALS, 57, "04eb614e9f6cc76de232f25f2d01914e8232cf2ab473d8b16bb25c067bc7a95d"),
        "whole": family("whole", WHOLE, 56, "e77099277fc73708e44c196b9e5f67b1e66ad44700205e0127b6522ad181dba6"),
        "probe": family("probe", PROBE, 588, "5eb0f325f251e866047153e088bed618340c2e8a0aed5edb90690dd2e80146ff"),
        "definitions": family("definitions", PRIMITIVES, 53, "2b47efbcd65cf45acce8e20e681503c16d0248b168aed74c26421d89fdb2b0f7"),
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
    for label in ("initial", "definitions", "signals", "whole"):
        require(not any(n.endswith((".IntrinsicSum", ".Dilation", ".SameProbes", ".Anchor",
                                    ".Spine", ".MotionData", ".Path", ".Return", ".Datum", ".AtUnit", ".Abelian",
                                    ".Occupied", ".Input", ".Rebuilds", ".Reconstitute", ".Scan", ".Cube"))
                        for n in entries[label]), "Unexpected coordinate operation")
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 196 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 272 and d["theorem_count"] == 214, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 196, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 6631 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 184, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 2557, "Geometry closure")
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
    require(len(route_exclusions) == 184, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    late = {PROFILE + n for n in ("Direction.Mobile", "Generation.Planar", "Seed.ReciprocalPanel",
                                  "AreaLaw.survey_iff", "Seed.Dual")}
    require(late <= set(types), ("Unknown guard", late - set(types)))
    paired = PROFILE + "OrbitPlane.Polar.Reproduction.Paired."
    local = paired + "ProjectiveBalance."
    for root in PROBE:
        require(not late.intersection(paths[PROFILE + root]), root)
    for root in ("supported_projectiveBalance", "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.closed_solution",
                 "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.exact_table"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[PROFILE + root], root)
    # These proofs precede compact calibration and commutativity.
    for root in ("local_iff", "Partial.anchor", "Partial.measurements", "Balanced.unit", "endpoint",
                 "equal_iff_frame", "reflecting_anchor", "scan_walk", "Admits.anchor", "Stable.measurements"):
        route = paths[local + root]
        require(not route.intersection({PROFILE + "OrbitPlane.Polar.Abelian", paired + "AtUnit",
                                        paired + "Input", paired + "Rebuilds", paired + "Occupied",
                                        PROFILE + "OrbitPlane.Polar.Datum",
                                        PROFILE + "OrbitPlane.Polar.Reproduction.MotionData"} | late), root)
    for root in ("endpoint", "transfer_stop", "scan_walk", "equal_iff_frame", "local_iff", "reversal_iff"):
        require(PROFILE + "Generation.Anchor" not in paths[local + root], root)
    for root in ("Stable.fixed", "stable_orbit", "reproduction_iff", "Stable.measurements"):
        require(PROFILE + "OrbitPlane.Polar.Reproduction.MotionData" not in paths[local + root], root)
    # On the stable route, the later decoder uses the motion theorem only
    # after deriving synchronization on the output.
    for root in ("Stable.both", "Stable.arithmetic"):
        route = paths[local + root]
        require({local + "Whole.synchronized", local + "Stable.fixed",
                 paired + "motion_arithmetic"} <= route, root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 184 and set(independent) == direct and len(pure) == 52, "Arithmetic boundary")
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
    print("PASS  31 definitions, 184 proofs free of Nat, all 196 public theorems replayed")
