"""Check exact kernel replay families, mathematical frontiers and reconstruction from one projective reading."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
INDEXED = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Detects",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Generates",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Identifies",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.ReciprocalHits",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Recognizes",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Section",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Seen",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace"
]
SIGNALS = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Pointed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Presents",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RestoreLabels",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RestoreTable"
]
WHOLE = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Maximal",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Minimal",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Residue",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Subtable"
]
PROBE = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.detects_row",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_returns",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.pin_unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.walk_rows",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.access",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.pin",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.reach",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.read",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.slide",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.spine"
]
PRIMITIVES = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Build",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Dense",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.DetectsZero",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Mask",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Overlap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Retains",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Shared"
]
DIRECT = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.apply_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.axis_decision",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.bit_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.build_anchor",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.build_dual",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.build_edges",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.build_labels",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.build_spine",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.calculation_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.calibrated",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.common_incidence",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.competing",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.completion_below",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.completion_fits",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.completion_interval",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.completion_residue",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.completion_restored",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.conjunction_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.contact_anchor",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.contains_row",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.datum_restored",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.datum_table",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.dense_comm",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.detected",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.detects_all",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.detects_datum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.detects_dense",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.detects_row",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.detects_spine",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.detects_zero",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.disjunction_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.extract_residue",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.fits_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.fits_unique",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.full_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.generates_fixed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.generates_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.has_edge",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.hits_datum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.identified",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.incidence_action",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.incidence_frame",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.incidence_frame_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.incidence_frame_possible",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.leg_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.leg_slide",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_action",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_along",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_edges",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_frame",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_frame_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_frame_possible",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_orbit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_reach",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_returns",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_row",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_structure",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_swap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_symm",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_transport",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.maximal_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.maximal_same",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.minimal_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.minimal_same",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.operations_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.origin_mask",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.overlap_agrees",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.overlap_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.overlap_reflects",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.pin_unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.pointed_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.presents_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.presents_unique",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.radial_motion",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.raise_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.ratios_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.reach_apply_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.reach_recognizes",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.reach_test_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.reach_walk_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.reached_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.reached_move",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.reads_self",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.reads_unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.reciprocal_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.recognized",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_action",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_edges",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_formula",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_gap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_idempotent",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_minimum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_reading",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_responds",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_return",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_rows",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_strict",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_subset",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.respond_self",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.responds_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.restore_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.retain_comm",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.retained_all",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.retained_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.retained_stable",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.scale_pair",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.scale_pair_weak",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.sees",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.shared_anchor",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.shared_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.shared_overlap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.shift_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.shift_rows",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.silence_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.slide_rows",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.spine_fixed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.spine_test",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.stable_zero",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.step_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.step_mark_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.subtable_decode",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.subtable_projected",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.subtable_readings",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.subtable_restore",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.subtable_unique",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.subtract_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.test_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.traced_contact",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.track_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.transfer_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.transpose_cube",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.transpose_datum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.transpose_entry",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.transpose_inverse",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.transpose_label",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.transpose_mark",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.transpose_origin",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.transpose_signed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.transpose_swap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.unit_level",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.unit_observe",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.visible_contact",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.visible_negative",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.visible_of_dual",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.visible_opposite",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.visible_shift",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.walk_change",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.walk_rows",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.walk_slide",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.weak_seen",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.complete",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.decode",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.endpoints",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.ends",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.gap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.interval",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.minimum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.restore",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.same",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Generates.datum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Generates.edge",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Generates.frame",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Generates.returned",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Generates.trace",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Identifies.edges",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Identifies.origin",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Identifies.symm",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Matches.identify",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Matches.responds",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Matches.response",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Matches.spine",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Matches.trace",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Pointed.bootstrap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Presents.bootstrap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Presents.mask",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Presents.realizes",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.anchor",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.dual",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.exact",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.independent",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.matches",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.presents",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.readings",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.reread",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.restore",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.shared",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.spine",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.unique",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.anchor",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.both",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.datum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.decode",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.edges",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.exact",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.matches",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.measures",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.metric",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.operations",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.projected",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.ratios",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.reach",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.returns",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.survives",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Subtable.edges",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.access",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.bottom",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.column",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.constant",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.distinguish",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.exchange",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.image",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.local",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.low",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.motion",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.orbit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.origin",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.pencil",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.pin",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.reach",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.read",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.slide",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.spine",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.symm",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.transverse",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.unique",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.upright"
]
LINKS = {
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.spine": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.local",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.pin",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.access",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.read",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.pencil",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.slide",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.unique",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.detects_row"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.access": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.column",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.reads_self"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.reach": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.orbit",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.access"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.generates_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Generates.datum",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.identified",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.hits_datum",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Generates.trace",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.spine",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.spine_fixed"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.incidence_frame": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_orbit",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.scale_pair",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_structure"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.overlap_reflects": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.overlap_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.stable_zero": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.detects_datum",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.calibrated",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.detected"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.detects_datum": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.dense_comm",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.detects_dense",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.axis_decision",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.visible_of_dual"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.datum": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.spine",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.reach",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.traced_contact",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.detects_datum"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.returns": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.datum",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.generates_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.exact": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.spine_fixed",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.fixed_datum"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.responds_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.matches",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Matches.responds"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.both": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.decode",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.metric"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.decode": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.calculation_change",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.datum",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Stable.arithmetic",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.projected"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.measures": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.ratios",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.datum"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.presents_unique": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.exact",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.presents",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_orbit"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.independent": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.mask_returns",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Trace.spine",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.build_dual"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.unit": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.unique",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.restore"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Presents.bootstrap": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable.readings",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.decode",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.projected"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Pointed.bootstrap": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Presents.bootstrap",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.subtable_decode",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.interval",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.pointed_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.maximal_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_return": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_responds",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.subtable_restore"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_minimum": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_edges"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.fits_unique": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.restore",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.completion_restored",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.completion_fits"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.complete": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.interval",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.gap",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.decode",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.minimum",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.maximal_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.interval": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.completion_interval",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.ends",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.subtable_readings"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Fits.decode": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.subtable_decode",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.decode",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.calculation_change"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.competing": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.full_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.first_obstruction",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Matches.responds"
    ],
    "relationalFrame_report": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Pointed.bootstrap",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.competing",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.responds_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.fits_unique",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_minimum",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_return"
    ],
    "supported_relationalFrame": [
        "relationalFrame_report",
        "runRelationalFrame",
        "relationalFrameBook_read"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.exact_table": [
        "supported_relationalFrame",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.exact_table"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.solution": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Responds.decode",
        "supported_relationalFrame"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.closed_solution": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.generates_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.maximal_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.residue_return",
        "supported_relationalFrame"
    ]
}
AXIS_LINKS = {
    "supported_relationalFrame": ["internal", "recovered_support", "accepted_output", "support_congr",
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
        "initial": family("initial", INDEXED, 51, "cbcfa190f6fd337cd856ca95c0b4e8db8138b7408da913f8323349b45c163b97"),
        "signals": family("signals", SIGNALS, 56, "5f6f6e581097189a339f1b46d42f7547efa43803ae0cd391f494220537918ae1"),
        "whole": family("whole", WHOLE, 61, "c5237ac8797a98b1e9ca3fd95457df12d31be3b0902395c81773a52b7a383688"),
        "probe": family("probe", PROBE, 181, "c8c27ab66d12fac14a8202929ecf09f8dad9d765e8a1e953b64bd271f0aeaf44"),
        "definitions": family("definitions", PRIMITIVES, 55, "165633587b7fdf77926a0709f345855f536831977d7ed57d265e6f9548cb6cf9"),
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
                                    ".Occupied", ".Input", ".Rebuilds", ".Reconstitute", ".Scan", ".Cube",
                                    ".Frame", ".Reach", ".Stable", ".Fixed", ".Calculates", ".Reading"))
                        for n in entries[label]), "Unexpected coordinate operation")
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 239 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 308 and d["theorem_count"] == 254, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 239, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 6868 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 228, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 2463, "Geometry closure")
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
    require(len(route_exclusions) == 228, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    paired = PROFILE + "OrbitPlane.Polar.Reproduction.Paired."
    local = paired + "ProjectiveBalance.Relational."
    later = {paired + n for n in ("AtUnit", "Rebuilds", "Occupied", "Input", "Calculates")}
    later.add(PROFILE + "OrbitPlane.Polar.Reproduction.MotionData")
    calibration = {PROFILE + n for n in ("Generation.Anchor", "Seed.Dual", "OrbitPlane.Polar.Abelian",
                                        "OrbitPlane.Polar.Datum")}
    coarse = {paired + "Frame", "Bool", "Concise.NativeIncidencePlane.Pairing",
              "Concise.NativeIncidencePlane.Times", "Concise.NativeIncidencePlane.Plus"}
    require((later | calibration | coarse) <= set(types), "Unrecognized exclusion")
    for root in PROBE:
        require(not (later | calibration | coarse).intersection(paths[PROFILE + root]), root)
    for root in ("Trace.slide", "Trace.access", "Trace.reach", "Trace.pin"):
        require(PROFILE + "OrbitPlane.Spine" not in paths[local + root], root)
    for root in ("scale_pair", "mask_orbit", "incidence_frame", "incidence_frame_iff"):
        require(not (later | calibration | {"Bool"}).intersection(paths[local + root]), root)
    for root in ("Responds.datum", "Responds.measures", "residue_minimum"):
        require(not later.intersection(paths[local + root]), root)
    # Returning to the earlier fixed-table characterization goes through
    # the proved equivalence with Input and Rebuilds.
    fixed = {paired + "Input", paired + "Rebuilds"}
    for root in ("Responds.exact", "presents_unique", "pointed_iff", "fits_unique",
                 "minimal_iff", "maximal_iff"):
        require(later.intersection(paths[local + root]) == fixed, root)
    for root in ("supported_relationalFrame", "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.closed_solution",
                 "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.exact_table"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[PROFILE + root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 228 and set(independent) == direct and len(pure) == 109, "Arithmetic boundary")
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
    print("PASS  25 definitions, 228 proofs free of Nat, all 239 public theorems replayed")
