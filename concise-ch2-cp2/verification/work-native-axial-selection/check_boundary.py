"""Check exact kernel replay families, mathematical frontiers and selection of axial orientations."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
INDEXED = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PhaseImage",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PhaseTests",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RadialProbe",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TwoPhases"
]
SIGNALS = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CrossLabels",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DoubleMark",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.EquilateralAt",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MarkOrbit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RadialLabels",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayBound",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ShortMark",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TablePhase",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TriangleTest",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TwoMarks"
]
WHOLE = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AxialPhase",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MixedCommute",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PhaseDatum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SamePolynomial",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScalarCentre"
]
PROBE = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.central_roots",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.common_diagonal_labels",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cross_norms",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.equilateral_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_norms",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_centre",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_conjugate",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_image_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.probe_cross",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_mixed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_norms",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_probe_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_reciprocity",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.short_centre",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.skew_commute",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.trace_centre",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unit_norm_commute"
]
PRIMITIVES = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.BoundedReading",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PhaseReading"
]
DIRECT = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.adjoint_motion",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.adjoint_polynomial",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.admit_phase",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axial_action",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axial_branch",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axial_mixed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axial_orbits",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axial_reflection",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bound_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bounded_datum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bounded_measures",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bounded_reading",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cayley_mate",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cayley_sum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.central_roots",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.centre_abelian",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.centre_factor",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.centre_product",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.centre_remainder",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.centre_sum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.common_diagonal_labels",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.conjugate_norm",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.conjugate_polynomial",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.conjugate_translate",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cross_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cross_norms",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cross_order",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.double_abelian",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.double_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.equilateral_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.equilateral_target",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.fixed_centre",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generator_phase",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generator_phase_of_fixed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generator_phase_of_norms",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generator_readout",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_phase_fold",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_adjoint",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_coefficients",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_equal",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_expand",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_orbit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_origin",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_target",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_centre",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_fixed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_norms",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.move_generator",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.move_phase_tests",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_collapse",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_bootstrap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_bounded",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_centre",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_conjugate",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_datum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_datum_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_distinct",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_exists",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_fold",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_forces",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_generator",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_image_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_pair",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_parallel",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_projects",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_radial",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_read_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_reading",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_reverse",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_solution",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_tests_generator",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_tests_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_witness",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phases_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.probe_cross",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_labels",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_labels_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_mixed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_norms",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_probe_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_probe_unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_reciprocity",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_skew_norm",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reading_selection",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.select_axes",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.selection_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.short_centre",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.short_orbit_centre",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.skew_commute",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.skew_fixed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.skew_halve",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.skew_split",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.skew_sum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.skew_total",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.solution_graph",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_generator",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_phase_image",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_triangle",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.trace_centre",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.triangle_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unit_norm_commute",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unit_parallel_bridge",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PhaseSolution.datum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScalarCentre.at_point"
]
LINKS = {
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.trace_centre": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.centre_remainder",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.centre_sum"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.centre_abelian": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.trace_centre",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.centre_remainder",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.centre_factor"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_coefficients",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_origin",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_target"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_origin": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.origin_denominator",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.measure_balance"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_coefficients": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_expand",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_target"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.equilateral_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.equilateral_target",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_origin"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.conjugate_polynomial": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.conjugate_translate",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.conjugate_norm",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.gap_expand"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.short_orbit_centre": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_collapse",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.conjugate_polynomial"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.short_centre": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.central_roots",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.short_orbit_centre",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cross_norms"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.double_abelian": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.short_centre",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.centre_abelian"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.double_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.double_abelian",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_adjoint",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bound_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bound_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.short_centre",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cross_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_image_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_parallel",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_radial",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unit_parallel_bridge"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unit_norm_commute": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_parallel",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_radial",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unit_parallel_bridge",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_origin"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_probe_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.common_diagonal_labels"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_probe_unit": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_probe_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_labels_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_centre": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_conjugate",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_collapse",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_image_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.skew_commute": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cayley_mate",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.commute_factor"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_mixed": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_skew_norm",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.skew_commute",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unit_norm_commute"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_norms": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_centre",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_fixed"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_reciprocity": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_norms",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_norms",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_mixed",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.symmetric_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.probe_cross": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_probe_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_reciprocity",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cross_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generator_readout": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generator_phase_of_norms",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_reading",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_generator",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_norms"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_forces": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_centre",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.skew_total",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.skew_commute",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.centre_abelian",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_probe_unit",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_distinct"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phases_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_forces",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_pair",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generator_phase",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_generator"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_tests_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phases_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.dilation_abelian"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.triangle_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_reading",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_distinct",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_reverse"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bounded_reading": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_reciprocity",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bound_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.dilation_abelian"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_read_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.triangle_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.radial_probe_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.plane_from_graph"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_bounded": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bounded_reading",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_read_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_tests_iff"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bounded_datum": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bounded_reading",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.intrinsic_datum"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bounded_measures": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bounded_reading",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.intrinsic_measures"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axial_orbits": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_adjoint",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.adjoint_motion",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.marks_orbit",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axial_reflection"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axial_action": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axial_branch",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axial_mixed"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_phase_image": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_triangle",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_reading"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_generator": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_triangle",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generator_readout"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.select_axes": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axial_orbits",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axial_action",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axial_reflection",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_read_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_generator",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_tests_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.move_phase_tests"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_witness": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_bounded",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_triangle",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.generator_readout"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_solution": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.solution_graph",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.select_axes",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bounded_reading",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_bounded",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_solution"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_projects": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.intrinsic_projects",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.admit_phase",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PhaseSolution.datum"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_fold": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.intrinsic_fold",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.admit_phase"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_datum": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_projects",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_solution"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_exists": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_datum_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.move_phase_tests",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.tests_reconstruct"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_bootstrap": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_tests_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.projective_bootstrap",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.select_axes",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.admit_phase"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_phase_fold": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_fold"
    ],
    "axial_report": [
        "intrinsicTest_report",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_bootstrap",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_exists",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_datum",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_phase_fold",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bounded_measures",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bounded_datum"
    ],
    "supported_axial": [
        "axial_report",
        "axialBook_read",
        "runAxial"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axial_table": [
        "supported_axial",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axial_table"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axial_closed": [
        "supported_axial",
        "axial_report",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_bootstrap",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_tests_generator"
    ]
}
AXIS_LINKS = {
    "supported_axial": ["internal", "recovered_support", "accepted_output", "support_congr",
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
        "initial": family("initial", INDEXED, 45, "4b2194c2600d3d7e9f6466d8df6c31c20d55b61d6b78cce6bbe2a3178d0b11ce"),
        "signals": family("signals", SIGNALS, 44, "a250909f8e7ea6c6fdd506c3170604a1876a491a8828cae98e7bc82b314e4bb1"),
        "whole": family("whole", WHOLE, 88, "6697a727a0703a7830e3ef8a4955b0922d49a7f0bb15e91533c85b726a45505f"),
        "probe": family("probe", PROBE, 1133, "410ad6e794f7a4e89c78bdbc3bf2193a4c8a95c0891d2b8c5ee39a8af53886e7"),
        "definitions": family("definitions", PRIMITIVES, 62, "4660806eb540a83368c63ba04a13992f1c39cffb0af3acc52ff114bfab34a14a"),
    }
    local = PROFILE + "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State."
    for label in ("initial", "definitions", "signals"):
        blocked = (".Spine", ".Start", ".Anchor", ".GraphSolution", ".ChartSample", ".FactorGeometry",
                   ".Commute", ".Abelian", ".CommonProbe", ".SingleMissing", ".Measures", ".Datum",
                   ".Reconstructs", ".MeasureReturn", ".RowGraph", ".PlaneArithmetic", ".PlaneRecovery",
                   ".AdmitsLift", ".SymmetricLabels", ".NormsCentral", ".Cube", ".GraphKernel",
                   ".Dual", ".LiftTable", ".Volume", ".Exchangeable", ".ReversibleReading",
                   ".FactorTimes", ".FactorPlus", ".Times", ".Plus", ".times", ".plus", ".metric",
                   ".DrawFactor", ".pairing", ".form", ".CarryRead", ".Generator", ".PhaseDatum",
                   ".AxialPhase", ".Adjoint", ".DilationTriple", ".TestTriple", ".DualTests",
                   ".MixedCommute", ".SamePolynomial", ".ScalarCentre", ".IntrinsicReading")
        require(not any(n.endswith(blocked) or n.startswith("Bool") for n in entries[label]), label)
    initial = set(entries["initial"])
    for name in ("initial", "signals"):
        require(not any(n.endswith((".RowFactor", ".RowMeasure", ".PointBalance", ".PointScale",
                       ".PointShift", ".RayRead", ".OriginTests")) for n in entries[name]), name)
    require(not any(n.endswith((".TableCentre", ".TableOne", ".Detected", ".TestPair",
                        ".Transport", ".CentralLabels", ".EquilateralAt", ".RadialLabels"))
                    for n in initial), "Table supplied in incidence test")
    require({local + n for n in ("PlaneTests", "PhaseTests", "RadialProbe", "PhaseImage",
             "TwoPhases", "ContactSlide")} <= initial, "Incidence conditions")
    require({local + n for n in ("TableOne", "TablePhase", "TableCentre", "MarkOrbit", "TwoMarks",
             "DoubleMark", "RayBound", "TriangleTest")} <= set(entries["signals"]), "Observation")
    require({local + n for n in ("BoundedReading", "PhaseReading", "TriangleTest", "RayBound",
             "OriginTests", "Saturated", "RayRead")} <= set(entries["definitions"]), "Reading tests")
    require({local + n for n in ("MixedCommute", "SamePolynomial", "PhaseDatum", "AxialPhase",
             "ScalarCentre")} <= set(entries["whole"]), "Intermediate predicates")
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 115 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 178 and d["theorem_count"] == 131, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 115, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 9189 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 105, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 3699, "Geometry closure")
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
    require(len(route_exclusions) == 105, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    local = PROFILE + "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State."
    require(not any(n.endswith((".Reconstructs", ".MeasureReturn", ".Regrow", ".LiftTable",
                                ".SingleMissing", ".CommonProbe", ".MeasureRead", ".LiveReading",
                                ".GraphSolution", ".CutFrame", ".AdmitsLift", ".Generator",
                                ".Commute", ".Abelian", ".DualTests", ".DilationTriple", ".Datum", ".Start"))
                    for n in families["probe"]), "Earlier proof used the later feedback rule")
    require(local + "Measures" not in families["probe"], "Assumed measurement of a kernel")
    require(set(PROBE) <= set(DIRECT), "Early proofs")
    forbidden_by_step = {
        "marks_iff": ["NormsCentral", "Abelian", "Generator", "AxialPhase"],
        "equilateral_iff": ["NormsCentral", "Abelian", "Generator", "RadialLabels"],
        "phase_image_iff": ["NormsCentral", "Abelian", "Generator", "RadialProbe"],
        "radial_mixed": ["NormsCentral", "Abelian", "AxialPhase", "PhaseImage"],
        "radial_reciprocity": ["Generator", "Abelian", "PhaseImage", "TwoPhases", "AxialPhase"],
        "double_abelian": ["DilationTriple", "Generator", "TwoPhases", "PhaseImage", "phase_forces"],
        "phase_forces": ["DilationTriple", "Generator", "TripleDefinite", "SymmetricLabels",
                         "CrossLabels", "CompleteReading", "DualTests", "TestTriple", "double_abelian"]
    }
    for name, banned in forbidden_by_step.items():
        require(not any(n.split(".")[-1] in banned for n in paths[local + name]), name)
    for root in (PROFILE + "supported_axial", local + "axial_closed",
                 local + "axial_table"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 105 and set(independent) == direct and len(pure) == 39, "Arithmetic boundary")
    return dict(status="passed", families=families, route_exclusions=route_exclusions,
                explicit_theorems=idx["source_theorems"], public_roots=len(names),
                owned=len(d["rows"]), axiom_dependencies=[], geometric_proofs=DIRECT,
                geometric_closure=len(closure), geometric_exclusions=EXCLUDE,
                blocked_global_theorems=BLOCKED, roots_without_Nat=independent,
                roots_without_Bool_Nat_Int_List=pure, transitive_closure=len(types),
                early_exclusions=forbidden_by_step, required_paths=LINKS, required_axis_paths=AXIS_LINKS,
                sizes={n: len(paths[PROFILE+n]) for n in LINKS})


if __name__ == "__main__":
    data = inventory()
    dest = W / "boundary.json"
    if sys.argv[1:] == ["--create"]:
        with dest.open("x") as out:
            json.dump(data, out, ensure_ascii=False, indent=2)
            out.write("\n")
    require(read(dest) == data, "Dependency inventory out of date")
    print("PASS  21 definitions, 105 proofs free of Nat, all 115 public theorems replayed")
