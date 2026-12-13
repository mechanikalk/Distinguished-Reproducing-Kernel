"""Check exact kernel replay families, mathematical frontiers and reconstruction from one projective reading."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
INDEXED = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AlongColumn",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Deflect",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FeedsBack",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Follow",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.GeneratedPair",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Recorded",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Relay",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Replays"
]
SIGNALS = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnBit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnBoth",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnDifference",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnEither",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnInverse",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnPower",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnQ",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnRead",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnSum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnT",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OneColumn",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OtherScale",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rectangle"
]
WHOLE = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnPartner",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnStep",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnSteps",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FromColumn",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReverseValue"
]
PROBE = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generated_area",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generated_stable",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generated_total",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.propagate",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.seed_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Replays.active",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Replays.spine"
]
PRIMITIVES = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AdmitsPair",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MatchedPair",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reconstructs",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsPair",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SelfConsistent",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Separates",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ValueFrom"
]
DIRECT = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.add_opposite",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.add_scaled",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.admits_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.area_scale_first",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.area_scale_second",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.area_shear_first",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.area_shear_second",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.area_single",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.area_stable",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_arithmetic",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_axes",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_bit_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_both_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_difference_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_domains",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_either_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_inverse_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_metric",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_power_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_recovery",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_reverse",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_state",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_sum_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.columns_channel",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.columns_compact",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.columns_other",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.common_difference",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.deflect_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.direct_dual",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.fixed_scale",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.follow_form",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.form_follow",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.from_column",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generated_area",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generated_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generated_returns",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generated_stable",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generated_total",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generated_value",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.included_value",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.independent_pair",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.local_bootstrap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.matched_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.matched_unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.missing_condition",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.origin_probe",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.other_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_along",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_constant",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_counterexample",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_cube",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_edges",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_origin",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_probe",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_relay",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_rigid",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_scale",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_stable",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_sum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_value",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_zero",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pin_seed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.propagate",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.propagate_scale",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reach_column",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reach_multiple",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reach_pivot",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reconstructs_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reconstructs_recorded",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reconstructs_walk",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_build",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_dual",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_edges",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_feedback",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_separates",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_table",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_total",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_vanish",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_volume",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_zero",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.rectangle_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.relay_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.relay_total",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.relay_vanish",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.replays_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.restart_columns",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.returned_seed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reverse_at",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reverse_closure",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reverse_value",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reverse_volume",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.scale_full",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.scaled_axes",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.scaled_value",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.seed_commute",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.seed_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.seed_radial",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.seed_row",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.seed_zero",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.self_consistent",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shear_build",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shear_laws",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shear_repeat",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shear_state",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.start_equiv",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.step_again",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.step_edges",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.steps_edges",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sum_full",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_feedback",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_separates",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_single",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.turn_pair",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.undo_scale",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.undo_sum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unmarked_columns",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.value_forced",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FeedsBack.restrict",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reconstructs.both",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reconstructs.other_edges",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reconstructs.replace",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reconstructs.under",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reconstructs.unique",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Replays.active",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Replays.determinant",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Replays.spine",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Replays.start",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsPair.replays",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsPair.zero",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Separates.feedback",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Separates.restrict",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Start.from_contact"
]
LINKS = {
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.seed_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.seed_commute",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.area_stable"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generated_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generated_total",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generated_area",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.seed_commute"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.propagate": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.propagate_scale",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_reverse",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.undo_scale"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Replays.start": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pin_seed",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Replays.active",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.seed_commute"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.replays_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Replays.start",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_feedback"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_dual": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_volume",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.relay_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generated_area"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.value_forced": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsPair.zero",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.propagate",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_vanish"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reconstructs_recorded": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.value_forced",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generated_returns"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.independent_pair": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.value_forced",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsPair.replays"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reconstructs_walk": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reconstructs_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_build"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reconstructs.unique": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reconstructs.both",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reverse_value"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.missing_condition": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_counterexample",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_edges",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.padded_constant"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_metric": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generated_area",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.rectangle_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_arithmetic": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_sum_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_difference_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_inverse_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_power_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_both_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_either_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_recovery": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_unit",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_arithmetic",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.from_column",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.columns_compact",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.columns_other",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reconstructs.both"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.local_bootstrap": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_state",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_domains",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_recovery",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.replays_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unmarked_columns": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.local_bootstrap"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.restart_columns": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.steps_edges",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_state",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.step_again"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shear_repeat": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.restart_columns",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shear_laws"
    ],
    "shear_report": [
        "polarReturn_report",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shear_repeat",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reconstructs_walk",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.independent_pair",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.missing_condition"
    ],
    "supported_shear": [
        "shear_report",
        "runShear"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shear_table": [
        "supported_shear",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shear_table"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Start.shear_solution": [
        "supported_shear",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_recovery",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shear_build"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shear_closed": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shear_laws",
        "supported_shear"
    ]
}
AXIS_LINKS = {
    "supported_shear": ["internal", "recovered_support", "accepted_output", "support_congr",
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
        "initial": family("initial", INDEXED, 51, "82f91a05872c3de05533346f2bcb96cc8d8c65959f28c1f7500a14cf33e150c7"),
        "signals": family("signals", SIGNALS, 51, "527e7db3c9b47c355a3158cb3bacace57fecf46812a35170014dad1a86a3cf7e"),
        "whole": family("whole", WHOLE, 74, "cad3d213e93d7b78a5f857dcc14d9bc2635517ff1fb226019752ed183c123aaa"),
        "probe": family("probe", PROBE, 570, "7469950b43d2a2028dd9fef95602099e71f72ef7e18326e529be25cf330d35d9"),
        "definitions": family("definitions", PRIMITIVES, 59, "b36d9c3dc091e89103ad106f1cf7887dd8199904525a875dfca91924e98b45b6"),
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
                    "ReciprocalPanel" in n or "TableAction" in n for n in entries["probe"]), "Column proof")
    for label in ("initial", "definitions", "signals", "whole"):
        require(not any("Projective." in n or "AreaLaw." in n or "Polar.Tangent" in n or
                        "NativeIncidencePlane.Plus" in n or "NativeIncidencePlane.Times" in n
                        for n in entries[label]), "Supplied scalar or geometric measurement")
    for label in ("initial", "definitions", "signals", "whole"):
        require(not any(n.endswith((".Area", ".Volume", ".Dual", ".Anchor",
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
    require(len(names) == len(d["constructive"]) == 144 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 235 and d["theorem_count"] == 169, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 144, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 7526 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 133, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 2791, "Geometry closure")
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
            "Column proof replay")

    compare = set()
    geometric = ["Continuity.Cover", "Continuity.Settled", "Basis.SelectedLimits", "Basis.Coverage", "Basis.Basic", "Flow.GraphClosed",
                 "Flow.TableLimits", "Flow.Sample", "Seed.ReachedStep", "Flow.Continuity",
                 "Seed.InitialRows", "Seed.Limits", "Flow.Ready", "Flow.ClosedTable"]
    route_exclusions = {name: geometric for name in DIRECT if name not in compare}
    require(len(route_exclusions) == 133, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    local = PROFILE + "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State."
    for label in ("definitions", "initial", "signals", "whole"):
        require(not any(n.endswith((".Walk", ".Mask", ".Action", ".Apply", ".Tangent", ".Volume",
                                    ".Responds", ".Ratios", ".Projected", ".Build", ".Normalized",
                                    ".Reproducing", ".Solution", ".RealizesTable", ".Spine", ".Commute",
                                    ".WeakSketch", ".Start", ".ContactUnit", ".Adjoint", ".Twin",
                                    ".Plus", ".Times", ".Pairing", ".Abelian", ".Anchor", ".Datum"))
                        for n in families[label]), "Supplied recovery property in raw incidence definition")
    require(not any("Projective." in n or "AreaLaw." in n or n.endswith((".Walk", ".Mask",
                    ".Pairing", ".Build", ".Start", ".Anchor", ".Replays.start", ".Dual"))
                    for n in families["probe"]), "Preliminary proof used reconstruction or calibration")
    for root in ("local_bootstrap", "unmarked_columns", "shear_repeat", "column_recovery",
                 "independent_pair", "Reconstructs.both", "Reconstructs.unique", "missing_condition",
                 "reconstructs_recorded", "replays_iff", "generated_iff", "restart_columns", "value_forced"):
        require(not any(n.endswith((".Walk", ".Build", ".Mask", ".Datum", ".RealizesTable",
                                    ".Reconstitute", ".Reproducing", ".CornerTest", ".SlideTest"))
                        for n in paths[local + root]), root)
    for root in (PROFILE + "supported_shear", local + "shear_closed",
                 local + "shear_table", local + "Start.shear_solution"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 133 and set(independent) == direct and len(pure) == 60, "Arithmetic boundary")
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
    print("PASS  33 definitions, 133 proofs free of Nat, all 144 public theorems replayed")
