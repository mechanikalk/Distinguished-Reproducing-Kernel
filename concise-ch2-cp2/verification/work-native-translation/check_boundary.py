"""Check exact kernel replay families, mathematical frontiers and reconstruction from one projective reading."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
INDEXED = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Gap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.HasMotion",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LoopLabel",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MarkedMove",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionTest",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsMove"
]
SIGNALS = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FarForm",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionGraph",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionQ",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionT",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearForm",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadGram",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadPair",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Redraw",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RedrawInverse",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Regenerates"
]
WHOLE = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ChecksLabels",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FlatValues",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.GeneratedTest",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.HasSection",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LocalTest",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ProbeLabel",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Recognize",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TableTest",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TwoCells",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.UniformRow",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.UnitColumn"
]
PROBE = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.derived_slide",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.round",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.slide",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotSection.origin",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.motion"
]
PRIMITIVES = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreMul",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionBit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionBoth",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionEither",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionMinus",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionPower",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ShiftAdd"
]
DIRECT = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.accessible_radial",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.all_readings",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.all_slides_agree",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.along_adds",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.along_bridge",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.along_first",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.along_fixed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.along_identity",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.along_last",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.along_via",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axis_live",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axis_pull",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bridge_visible",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.by_slides",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cannot_align",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.centre_mul",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.checked_labels",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.collapse_at_unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.collapse_fails",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.collapsed_column",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.collapsed_example",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.collapsed_motion",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.collapsed_origin",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.collapsed_radial",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.collapsed_recognize",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.collapsed_relay",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.collapsed_same",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.collapsed_scale",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.collapsed_split",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.collapsed_sum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.derived_slide",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.derived_spine",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.equal_probe_read",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.far_form",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.first_fixed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.fixes_along",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.fixes_axis",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.fixes_every_row",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.fixes_transverse",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.flat_origin",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.flat_uniform",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.four_assoc",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.four_cancel",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.four_comm",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.four_slide",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.from_transverse",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generated_test",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.has_motion",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.has_section",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.high_deflection",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.image_pair",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.images_radial",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.initial_cancel",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.initial_laws",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.inverse_image",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.inverse_slide",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.label_refl",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.local_generated",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.local_return",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.local_test",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.loop_commute",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.loop_generated",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.loop_radial",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.loop_seed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.loop_unique",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_arithmetic",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_bit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_bit_cases",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_bootstrap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_both",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_channel",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_column",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_either",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_fixed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_inverse",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_local",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_minus",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_power",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_product",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_recovery",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_repeat",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_section",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_state",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_table",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_test",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_values",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.natural_shift",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.near_form",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ordered_cross",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ordered_left",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ordered_right",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pivot_section",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.point_direction",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.preserve_first",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.preserve_second",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.probe_at_identity",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.projected_zero",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pull_intrinsic",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pull_probe",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.read_gram",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.read_pair",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recognize_spine",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_power",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_spine",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recording_sum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.redraw_arithmetic",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.regenerates",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.rotate_silent",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.section_bootstrap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.section_dilation",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.section_probe",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.section_read",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.section_test",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shift_add",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.slide_from_pair",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.slide_relation",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.split_reading",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.start_cells",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sum_inverse",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sum_laws",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sum_skew",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.supply_reading",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_bootstrap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_datum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_motion",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_test",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_unique",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.tilt_corner",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.tilt_source",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.translation_recovery",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.translation_repeat",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.translation_state",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unit_deflection",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.upright_live",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.vertical_image",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.vertical_zero",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AlongPencil.compose",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.GeneratedTest.sectionTest",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.GeneratedTest.spine",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LocalTest.laws",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LocalTest.witness",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MarkedMove.frame",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionCore.bridge_origin",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionCore.gap_axis",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionCore.gap_cross",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionCore.gap_high",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionCore.gap_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionCore.gap_image",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionCore.gap_low",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionCore.gap_quiet",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionCore.gap_unique",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionCore.gap_unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionCore.pin_origin",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionCore.quiet_detects",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionCore.quiet_image",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionCore.quiet_low",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionCore.quiet_unique",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionTest.marked",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.adds",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.axis_rows",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.back",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.gap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.graph",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.observed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.opposite",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.radial",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.round",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.same",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.skew",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.slide",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.spine",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.wings",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotSection.origin",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsMove.loop",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsMove.pivot",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsMove.start",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.active",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.edge_active",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.ground",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.high_image",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.label",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.motion",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.one",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.pin",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.radial_image",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.read",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.recognize",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.spine",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.symmetric",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SumLaws.read",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TableTest.active",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TableTest.sectionTest",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TableTest.spine",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TwoCells.laws",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TwoCells.opposite",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TwoCells.point",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TwoCells.seed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TwoCells.spine",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TwoCells.start",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TwoCells.unique"
]
LINKS = {
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.slide": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.round",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.radial",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.wings",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.skew"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.spine": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.slide"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.adds": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.along_adds",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.spine"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.graph": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.adds"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.derived_slide": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sum_inverse",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.inverse_slide"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.by_slides": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.natural_shift",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.along_adds",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.point_direction"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_spine": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.derived_slide",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recording_sum"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.motion": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.read",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.label"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_datum": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_test",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.tests_datum",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotSection.origin",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SectionTest.motion"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.local_test": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TwoCells.start",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TwoCells.seed",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TwoCells.opposite",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recorded_spine"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.local_return": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.local_generated",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.section_bootstrap"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsMove.start": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.loop_commute",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsMove.loop",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.opposite",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.slide"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_test": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsMove.start",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.loop_unique",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.natural_shift"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_values": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.read_gram",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shift_add",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.centre_mul",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.read_pair",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.near_form",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.far_form",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MarkedMove.frame",
        "OrbitPlane.Polar.metric_value"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.redraw_arithmetic": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_arithmetic",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_channel",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_test",
        "OrbitPlane.Polar.identify",
        "Flow.arithmetic"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_recovery": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.redraw_arithmetic",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_column"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_bootstrap": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_test",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.spine",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.loop_commute",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_arithmetic",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.local_return",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_values",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_bit_cases",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_inverse",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.redraw_arithmetic",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.by_slides",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_motion",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PivotMove.graph"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_table": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_bootstrap",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_test",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_state",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_recovery"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_repeat": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.translation_repeat",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.has_motion"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_fixed": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_bootstrap"
    ],
    "translation_report": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_bootstrap",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_datum",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_table",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_values",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_repeat",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.collapsed_example",
        "cell_report"
    ],
    "supported_translation": [
        "translation_report",
        "runTranslation"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MotionTest.translation_solution": [
        "supported_translation",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_recovery",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_state"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.translation_table": [
        "supported_translation",
        "supported_translation"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.translation_closed": [
        "translation_report",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_table",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_datum"
    ]
}
AXIS_LINKS = {
    "supported_translation": ["internal", "recovered_support", "accepted_output", "support_congr",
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
        "initial": family("initial", INDEXED, 42, "37f2f1f2874b9436ba139858da8e60562181d990ce095699c6e1efcf9575bca8"),
        "signals": family("signals", SIGNALS, 55, "0acc5d26659f55a97286e28375e292ad66a22edf6feda816c4cd541ae92f153e"),
        "whole": family("whole", WHOLE, 63, "1edabdf5fdb4480e59610cbf0bd8765a7a6e83e671d7687387168f8509246f2c"),
        "probe": family("probe", PROBE, 225, "07fbeec1376e755161f35646659b747f31168b4419f8377026bb24f02ba96d73"),
        "definitions": family("definitions", PRIMITIVES, 29, "bbec65222bda89ced30c0a505ac56b4fbeba0505648bfea1d3dfe8cb3e664ba5"),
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
    require(len(names) == len(d["constructive"]) == 211 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 421 and d["theorem_count"] == 292, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 211, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 7932 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 200, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 2235, "Geometry closure")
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
    require(len(route_exclusions) == 200, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    local = PROFILE + "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State."
    for label in ("definitions", "initial", "signals", "whole"):
        require(not any(n.endswith((".Walk", ".Mask", ".Action", ".Apply", ".Tangent", ".Volume",
                                    ".Responds", ".Ratios", ".Projected", ".Build", ".Normalized",
                                    ".Replays", ".FeedsBack", ".Separates", ".Reconstructs",
                                    ".Reproducing", ".Solution", ".RealizesTable", ".Spine", ".Commute",
                                    ".WeakSketch", ".Start", ".ContactUnit", ".Adjoint", ".Twin",
                                    ".Plus", ".Times", ".Pairing", ".Abelian", ".Anchor", ".Datum"))
                        for n in families[label]), "Supplied recovery property in raw incidence definition")
    require(not any("Projective." in n or "AreaLaw." in n or n.endswith((".Walk", ".Mask",
                    ".Pairing", ".Build", ".Start", ".Anchor", ".Replays.start", ".Dual"))
                    for n in families["probe"]), "Preliminary proof used reconstruction or calibration")
    legacy = (".Recorded", ".IntrinsicSum", ".ProbeSum", ".Dilation", ".ProjectiveScale",
              ".GeneratedPair", ".Reversible", ".Four", ".Plus", ".Times", ".Spine", ".Area")
    for family_name in ("initial", "definitions", "signals", "whole"):
        forbidden = (".Slide", ".Reversible", ".Four", ".ColumnRead", ".OneColumn")
        if family_name != "whole":
            forbidden += legacy
        require(not any(n.endswith(forbidden) for n in families[family_name]), family_name)
    for name in DIRECT:
        forbidden = (".Walk", ".Build", ".Mask", ".RealizesTable", ".Reconstitute",
                     ".Reproducing", ".CornerTest", ".SlideTest")
        if PROFILE + name != local + "table_datum":
            forbidden += (".Datum",)
        require(not any(n.endswith(forbidden) for n in paths[PROFILE + name]), name)
    for root in ("PivotMove.slide", "PivotMove.round", "PivotMove.wings", "PivotMove.radial"):
        require(not any(n.endswith(legacy) for n in paths[local + root]), root)
    for root in ("derived_slide", "SectionTest.motion", "PivotSection.origin"):
        require(not any(n.endswith((".Four", ".Reversible", ".Spine", ".Commute", ".Anchor"))
                        for n in paths[local + root]), root)
    for root in ("motion_values", "read_gram", "MarkedMove.frame"):
        require(not any(n.endswith((".Recorded", ".GeneratedPair", ".Commute", ".Abelian", ".Area",
                                    ".LoopLabel", ".ReturnsMove", ".Start", ".MotionTest", ".ColumnRead"))
                        for n in paths[local + root]), root)
    for root in ("ReturnsMove.start", "redraw_arithmetic", "regenerates"):
        require(not any(n.endswith((".Recorded", ".Replays", ".ColumnRead", ".OneColumn",
                                    ".ColumnArithmetic", ".Reconstructs", ".TableTest"))
                        for n in paths[local + root]), root)
    for root in (PROFILE + "supported_translation", local + "translation_closed",
                 local + "translation_table", local + "MotionTest.translation_solution"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 200 and set(independent) == direct and len(pure) == 146, "Arithmetic boundary")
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
    print("PASS  35 definitions, 200 proofs free of Nat, all 211 public theorems replayed")
