"""Verify the return conditions, direct recovery, degree selection and feedback."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
STATE = "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State."


def state_names(short):
    return [STATE + n for n in short.split()]


INDEXED = state_names("RawPath PathEquation HasPath AxisCover RowStill PairedMotion Coupled RawSwap RawOrient Contrast OrbitSeparated ProbeFrame OrbitSource")
DIRECT = """
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pair_self
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pair_back
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pair_then
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pair_rows
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_back
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.still_move
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.rows_move
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.row_partner_contact
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PathEquation.row_pair
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.radial
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.orbitSeparated
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.raw_axis_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.motion
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.joint
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.rows
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.read
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.productive
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.thin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.apart
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.binary_shift
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_source_iff_gen_separated
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_source_iff_separated
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.tested_joint_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bound_of_norm_le
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.no_huge_iff_separated
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_source_iff_no_huge
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_support_iff_no_huge
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.half
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.half_pair
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.moving
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.fixed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.label
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.marks
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cluster_decision
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.minimal_links_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.diagonal_return_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.successor_factor_ne_unit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.successor_factor_injective
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DiagonalClosed.calibration_subset
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.calibration_return_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.off_diagonal_return
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.measurements
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.operations
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.direct_recovery
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.path_still_forbidden
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PathEquation.isolated
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PathEquation.row
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.StableSwap.table
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.still_forbidden
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.isolated
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.row
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.derive
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_reduction
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.fixed_aligned
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.fixed_omitted
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.fixed_pair
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.fixed_unique
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.fixed_disjoint
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.fixed_self
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.still_flag
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.still_pairing
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.contact_addresses
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.still_transfer
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.contact_address_flag
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.still_axis
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.flat_joint
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.flat_orbit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.flat_counterexample
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ProbeFrame.motions
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ProbeFrame.origin_row
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ProbeFrame.active
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ProbeFrame.axis
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ProbeFrame.trial
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_criteria_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_all
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.geometry
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.arithmetic
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.diagonal_geometry
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.pairedMotion
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.still_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.centre_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.inverse_pairing
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.inverse_product
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.inverse_value
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Coupled.lift
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RawSwap.lift
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RawOrient.lift
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Contrast.populated
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Contrast.addresses
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.contrast
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.coupled_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.rawOrient
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_moves_unit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_only_still
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_motion_origin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_motion_still
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_motion_centre
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cluster_neighbors
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.centre
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.origin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.constant
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.returns
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.orbit_marks
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_equation_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.path_rows
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.HasPath.slides
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PathEquation.motion
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PathEquation.joint
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PathEquation.rows
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PathEquation.read
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PathEquation.productive
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.HasPath.constant_any
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Coupled.bridge
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LinkedPair.probe_row
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Coupled.stable
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Coupled.pairing
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Coupled.entry
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LinkedPair.probe_dilate
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ProbeSymmetry.coupled
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.rawSwap
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.derived
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.table
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.necessary
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.output
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.fixed_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.repeat
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.unique
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.whole_orbit_table
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.action_tag
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.partner_tag
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_two
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_tag
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_no_collapse
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_static
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_breaks_all
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.path_evolve
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.site
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.diagonal
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.self_read
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_source_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.source
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.conclusions
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.whole_orbit_conclusions
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_nonempty_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.aligned_address
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_track_unit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Productive.constant_any
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Productive.origin_any
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.product_reduction
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScaledTest.exact
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScaledTest.trial
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.scaled_all
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.exact_graph
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_same_graph
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.tests_return
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_sources
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.canonical
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.candidates
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_selection
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.single_cell
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitEquation.varies
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_no_common
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.blank_probe
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.still_test
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.still_export
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.still_absurd
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_column_sweep
orbit_support_realized
""".split()
LINKS = {
    STATE + 'pair_self': [STATE + 'LineMotion', STATE + 'Links', STATE + 'Partner'],
    STATE + 'pair_back': [STATE + 'Partner', STATE + 'linked_reverse'],
    STATE + 'pair_then': [STATE + 'Partner', STATE + 'linked_join'],
    STATE + 'pair_rows': [STATE + 'Partner', STATE + 'RowStill', STATE + 'pair_back', STATE + 'pair_then'],
    STATE + 'orbit_back': ['OrbitPlane.Transport'],
    STATE + 'still_move': ['Bridge.edge', STATE + 'RowStill', STATE + 'Transport.links', STATE + 'orbit_back', STATE + 'pair_self', STATE + 'total_orbit_transfer', 'OrbitPlane.Transport'],
    STATE + 'rows_move': [STATE + 'RowStill', STATE + 'orbit_back', STATE + 'still_move', 'OrbitPlane.Transport'],
    STATE + 'row_partner_contact': [STATE + 'Links', STATE + 'RowStill', STATE + 'links_swap'],
    STATE + 'PathEquation.row_pair': [STATE + 'LineMotion', STATE + 'Links', STATE + 'Partner', STATE + 'PathEquation'],
    STATE + 'OrbitEquation.radial': [STATE + 'JointStop', STATE + 'Links', STATE + 'OrbitEquation', STATE + 'OrbitEquation.thin', STATE + 'OrbitSeparated', STATE + 'Partner', STATE + 'Partner.aligned', STATE + 'PathEquation', STATE + 'PathEquation.row_pair', STATE + 'Productive', STATE + 'pair_back', STATE + 'pair_then'],
    STATE + 'ReturnsAt.orbitSeparated': [STATE + 'OrbitSeparated', STATE + 'Partner.live', STATE + 'ReturnsAt'],
    STATE + 'raw_axis_iff': [STATE + 'AxisCover', STATE + 'AxisOrbit', STATE + 'Links', STATE + 'OrbitEquation', STATE + 'OrbitEquation.radial', STATE + 'OrbitSeparated', STATE + 'Partner.live', STATE + 'Productive'],
    STATE + 'OrbitEquation.motion': [STATE + 'OrbitEquation', STATE + 'Variation', STATE + 'saturated_motion', 'OrbitPlane.Transport'],
    STATE + 'OrbitEquation.joint': ['Bridge.edge', STATE + 'Links', STATE + 'OrbitEquation', STATE + 'OrbitEquation.motion', STATE + 'Transport.links', STATE + 'variation_self'],
    STATE + 'OrbitEquation.rows': [STATE + 'Links', STATE + 'OrbitEquation', STATE + 'Variation', 'OrbitPlane.Transport'],
    STATE + 'OrbitEquation.read': [STATE + 'JointRead', STATE + 'OrbitEquation', STATE + 'OrbitEquation.motion', STATE + 'joint_read_rows', STATE + 'saturated_restore'],
    STATE + 'OrbitEquation.productive': [STATE + 'OrbitEquation', STATE + 'OrbitEquation.read', STATE + 'Productive', 'Seed.Populated'],
    STATE + 'OrbitEquation.thin': ['Direction.Thin', STATE + 'Links', STATE + 'OrbitEquation', STATE + 'OrbitEquation.rows', STATE + 'Productive', STATE + 'stop_thin'],
    STATE + 'OrbitEquation.apart': [STATE + 'Links', STATE + 'OrbitEquation', STATE + 'OrbitEquation.joint', STATE + 'OrbitEquation.thin', STATE + 'Partner', STATE + 'Productive', STATE + 'total_on_axis', STATE + 'total_on_line'],
    STATE + 'binary_shift': ['Generation.Slide', STATE + 'Links', STATE + 'links_swap'],
    'orbit_return_report': [STATE + 'OrbitSource.conclusions', STATE + 'ReturnsAt.source', STATE + 'total_support_iff_no_huge', STATE + 'whole_orbit_table', 'OrbitReturnReport', 'orbit_sweep_norm_step', 'orientation_iff', 'same_origin_support', 'samples_return_equiv', 'trial_return'],
    'orbit_return_justified': [STATE + 'SoloArithmetic.criterion', 'OrbitReturnLevels', 'criterion', 'orbit_return_report'],
    'orbit_return_membership': ['WithOrbitReturn', 'orbit_return_justified'],
    'orbit_return_read': ['OrbitReturnReport', 'orbit_return_membership'],
    'orbit_return_realize': [STATE + 'OrbitSource', STATE + 'OrbitTable', 'RayRealization', 'Seed.NormStep', 'orbit_return_read'],
    STATE + 'one_source_iff_gen_separated': ['Continuity.generator_iff', 'Direction.Mobile', STATE + 'OneSource', STATE + 'sight_separated'],
    STATE + 'one_source_iff_separated': ['Continuity.Cover', 'Continuity.cover_generator', 'Direction.Mobile', STATE + 'OneSource', STATE + 'one_source_iff_gen_separated'],
    STATE + 'tested_joint_iff': ['Continuity.Cover', STATE + 'JointSymmetry', STATE + 'Links', STATE + 'PencilMeasure', STATE + 'Returned', STATE + 'ReturnsAt', STATE + 'TwinRepresentative', STATE + 'links_tests', STATE + 'move_tests', STATE + 'orbit_external_symmetry', STATE + 'twin_sight_cover', 'Seed.Equivalent'],
    STATE + 'bound_of_norm_le': ['Generation.Anchor', STATE + 'NormBelow', 'OrbitPlane.Spine'],
    STATE + 'no_huge_iff_separated': ['Direction.Mobile', 'Generation.Anchor', STATE + 'Located', STATE + 'SquareValue', STATE + 'bound_of_norm_le', STATE + 'norm_antisymm', STATE + 'norm_bound_le', STATE + 'norm_pos_step', STATE + 'norm_represented', STATE + 'norm_reverse_inverse', STATE + 'norm_test', 'OrbitPlane.Spine'],
    STATE + 'one_source_iff_no_huge': ['Continuity.Cover', STATE + 'DualTests', STATE + 'OneSource', STATE + 'TwinRepresentative', STATE + 'no_huge_iff_separated', STATE + 'norm_recover', STATE + 'one_source_iff_separated', STATE + 'twin_mobile'],
    STATE + 'total_support_iff_no_huge': ['Continuity.Cover', 'Continuity.Filled', STATE + 'DualTests', STATE + 'PencilMeasure', STATE + 'Returned', STATE + 'TotalSupport', STATE + 'TwinRepresentative', STATE + 'one_source_iff_no_huge', STATE + 'twin_sight_cover', 'Seed.Filled'],
    STATE + 'OrbitSource.half': [STATE + 'Contrast.addresses', STATE + 'Coupled.lift', STATE + 'HalfTurn', STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.self_read', STATE + 'ProbeSymmetry', STATE + 'RawOrient.lift', STATE + 'RawSwap.lift', STATE + 'half_iff', STATE + 'half_turn', STATE + 'negate_pairing', 'OrbitPlane.Polar.Reproduction.probe_equal', 'OrbitPlane.Transport'],
    STATE + 'OrbitSource.half_pair': [STATE + 'HalfTurn', STATE + 'LineMotion', STATE + 'LinkedPair', STATE + 'Links', STATE + 'OrbitSource', STATE + 'half_iff', STATE + 'half_turn', STATE + 'sum_laws', STATE + 'total_aligned'],
    STATE + 'OrbitSource.moving': [STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.half_pair', STATE + 'Partner', STATE + 'half_fixed'],
    STATE + 'OrbitSource.fixed': [STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.half', STATE + 'OrbitSource.half_pair', STATE + 'RowStill', STATE + 'TableCentre', STATE + 'Transport.links', STATE + 'half_fixed'],
    STATE + 'OrbitSource.label': ['Bridge.edge', 'Generation.Frame.axis', STATE + 'OrbitSource', STATE + 'PathEquation.motion', STATE + 'PencilSketch.axis', STATE + 'ProbeFrame.axis', STATE + 'Transport.links', STATE + 'variation_self', 'OrbitPlane.Spine.axis', 'Seed.Incidence.axis'],
    STATE + 'OrbitSource.marks': [STATE + 'OrbitSource', STATE + 'OrbitSource.label'],
    STATE + 'cluster_decision': ['Bridge.edge', STATE + 'Links', STATE + 'Orient', STATE + 'Transport.links', STATE + 'links_swap'],
    STATE + 'minimal_links_iff': [STATE + 'Links', STATE + 'MinimalReturn', STATE + 'ReturnsAt', STATE + 'datum_links', STATE + 'datum_returns_at', STATE + 'observed_recognized_iff'],
    STATE + 'diagonal_return_iff': [STATE + 'DiagonalClosed', STATE + 'HasReturn', STATE + 'Links', STATE + 'ReturnsAt', STATE + 'datum_functional'],
    STATE + 'successor_factor_ne_unit': ['Generation.Anchor', 'OrbitPlane.Polar.Adjoint.radial', STATE + 'SuccessorPoint', 'OrbitPlane.Spine', 'Projective.Mark.radial'],
    STATE + 'successor_factor_injective': ['Generation.Anchor', STATE + 'SuccessorPoint', STATE + 'successor_factor_ne_unit', 'OrbitPlane.Spine'],
    STATE + 'DiagonalClosed.calibration_subset': [STATE + 'DiagonalClosed', STATE + 'Subtable', STATE + 'SuccessorPoint', STATE + 'row_factor', STATE + 'shear_arithmetic', STATE + 'successor_factor_injective'],
    STATE + 'calibration_return_iff': [STATE + 'DiagonalClosed', STATE + 'DiagonalClosed.calibration_subset', STATE + 'Links', STATE + 'ReturnsAt', STATE + 'SuccessorPoint', STATE + 'datum_functional', STATE + 'diagonal_return_iff', STATE + 'renew_datum', STATE + 'renew_exact', STATE + 'renew_returning', 'OrbitPlane.Polar.dual_value', 'Seed.ReciprocalPanel.dual_value'],
    STATE + 'off_diagonal_return': [STATE + 'DiagonalClosed', STATE + 'Links', STATE + 'ReturnsAt', STATE + 'adjacent_distinct', STATE + 'calibration_return_iff', STATE + 'second_point'],
    STATE + 'OrbitSource.measurements': [STATE + 'DirectMeasurements', STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.diagonal', STATE + 'ray_change', STATE + 'ray_domain', STATE + 'ray_flip', STATE + 'ray_perpendicular', STATE + 'ray_single', STATE + 'ray_zero_iff', STATE + 'side_reverse', STATE + 'side_unique', STATE + 'side_zero', STATE + 'vertex_domain', STATE + 'vertex_pythagoras', STATE + 'vertex_single', STATE + 'vertex_spread_law'],
    STATE + 'OrbitSource.operations': [STATE + 'DirectOperations', STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.diagonal', STATE + 'perpendicular_sum', STATE + 'scaled_product', STATE + 'shear_arithmetic', STATE + 'side_add', STATE + 'side_mul', STATE + 'side_present'],
    STATE + 'direct_recovery': ['Direction.Thin', STATE + 'DirectMeasurements', STATE + 'DirectOperations', STATE + 'Links', STATE + 'OrbitSeparated', STATE + 'OrbitSource.inverse_product', STATE + 'OrbitSource.measurements', STATE + 'OrbitSource.operations', STATE + 'PathEquation', STATE + 'ProbeFrame', STATE + 'SymmetryInverse', STATE + 'SymmetryProduct', STATE + 'orbit_source_iff'],
    STATE + 'path_still_forbidden': [STATE + 'AxisCover', STATE + 'HasPath', STATE + 'HasPath.slides', STATE + 'Links', STATE + 'Orient', STATE + 'PathEquation', STATE + 'PathEquation.rows', STATE + 'RowStill', STATE + 'TableSwap', STATE + 'Varies', STATE + 'binary_shift', STATE + 'cluster_decision', STATE + 'cluster_neighbors', STATE + 'contact_addresses', STATE + 'orbit_no_common', STATE + 'still_absurd', STATE + 'still_axis', STATE + 'still_test'],
    STATE + 'PathEquation.isolated': [STATE + 'AxisCover', STATE + 'HasPath', STATE + 'HasPath.slides', STATE + 'LabelOrbit', STATE + 'Links', STATE + 'Orient', STATE + 'PairedMotion', STATE + 'PathEquation', STATE + 'TableSwap', STATE + 'Transport.links', STATE + 'Varies', STATE + 'orbit_motion_origin', STATE + 'path_still_forbidden'],
    STATE + 'PathEquation.row': [STATE + 'AxisCover', STATE + 'HasPath', STATE + 'HasPath.constant_any', STATE + 'Orient', STATE + 'PathEquation', STATE + 'PathEquation.isolated', STATE + 'PathEquation.read', STATE + 'TableSwap', STATE + 'Varies'],
    STATE + 'StableSwap.table': [STATE + 'StableSwap', STATE + 'TableSwap'],
    STATE + 'still_forbidden': [STATE + 'AxisCover', STATE + 'JointStop', STATE + 'Links', STATE + 'OrbitEquation', STATE + 'Orient', STATE + 'Productive', STATE + 'RowStill', STATE + 'StableSwap', STATE + 'StableSwap.table', STATE + 'Varies', STATE + 'path_still_forbidden'],
    STATE + 'OrbitEquation.isolated': [STATE + 'AxisCover', STATE + 'JointStop', STATE + 'Links', STATE + 'OrbitEquation', STATE + 'Orient', STATE + 'PathEquation.isolated', STATE + 'Productive', STATE + 'StableSwap', STATE + 'StableSwap.table', STATE + 'Varies'],
    STATE + 'OrbitEquation.row': [STATE + 'AxisCover', STATE + 'JointStop', STATE + 'OrbitEquation', STATE + 'Orient', STATE + 'PathEquation.row', STATE + 'Productive', STATE + 'StableSwap', STATE + 'StableSwap.table', STATE + 'Varies'],
    STATE + 'OrbitEquation.derive': [STATE + 'AxisOrbit', STATE + 'OrbitEquation', STATE + 'OrbitEquation.isolated', STATE + 'OrbitEquation.row', STATE + 'Orient', STATE + 'PathEquation.isolated', STATE + 'PathEquation.row', STATE + 'ReturnsAt', STATE + 'StableSwap', STATE + 'Varies', 'Seed.Populated'],
    STATE + 'orbit_reduction': [STATE + 'AxisOrbit', STATE + 'OrbitEquation', STATE + 'OrbitEquation.derive', STATE + 'OrbitEquation.varies', STATE + 'Orient', STATE + 'ReturnsAt', STATE + 'StableSwap', 'Seed.Populated'],
    'to_direct_report': ['DirectReport', STATE + 'OrbitSource.measurements', STATE + 'OrbitSource.operations', STATE + 'orbit_same_graph', 'OrbitReturnReport'],
    'direct_justified': ['DirectLevels', STATE + 'SoloArithmetic.criterion', 'criterion', 'orbit_return_report', 'to_direct_report'],
    'direct_membership': ['WithDirect', 'direct_justified', 'orbit_return_justified', 'orbit_return_membership'],
    'direct_read': ['DirectReport', 'direct_membership'],
    STATE + 'fixed_aligned': [STATE + 'Links', STATE + 'Orient', STATE + 'TableCentre', STATE + 'Transport.links'],
    STATE + 'fixed_omitted': [STATE + 'Partner', STATE + 'StableSwap', STATE + 'TableCentre', STATE + 'linked_join', STATE + 'linked_reverse', STATE + 'linked_transfer'],
    STATE + 'fixed_pair': [STATE + 'AxisOrbit', STATE + 'LinkedPair', STATE + 'Links', STATE + 'Partner', STATE + 'linked_join', STATE + 'linked_reverse'],
    STATE + 'OrbitEquation.fixed_unique': [STATE + 'AxisOrbit', STATE + 'OrbitEquation', STATE + 'OrbitEquation.apart', STATE + 'Orient', STATE + 'Productive', STATE + 'StableSwap', STATE + 'TableCentre', STATE + 'fixed_aligned', STATE + 'fixed_omitted'],
    STATE + 'fixed_disjoint': ['Direction.Thin', STATE + 'Links', STATE + 'Orient', STATE + 'TableCentre', STATE + 'fixed_aligned'],
    STATE + 'fixed_self': ['Bridge.edge', 'Direction.Thin', STATE + 'Links', STATE + 'Orient', STATE + 'StableSwap', STATE + 'TableCentre', STATE + 'Transport.links', STATE + 'fixed_disjoint', STATE + 'links_swap'],
    STATE + 'still_flag': [STATE + 'Links', STATE + 'RowStill', STATE + 'SymmetryPairing', STATE + 'links_swap', STATE + 'pair_self'],
    STATE + 'still_pairing': [STATE + 'Links', STATE + 'RowStill', STATE + 'SymmetryPairing', STATE + 'links_swap', STATE + 'still_flag'],
    STATE + 'contact_addresses': [STATE + 'Address', STATE + 'Links', STATE + 'PathEquation', STATE + 'PathEquation.read'],
    STATE + 'still_transfer': [STATE + 'Address', STATE + 'Links', STATE + 'PathEquation', STATE + 'PathEquation.read', STATE + 'RowStill', STATE + 'still_pairing'],
    STATE + 'contact_address_flag': [STATE + 'Address', STATE + 'Links', STATE + 'RowStill', STATE + 'links_swap', STATE + 'still_flag'],
    STATE + 'still_axis': [STATE + 'AxisCover', STATE + 'Links', STATE + 'RowStill'],
    STATE + 'flat_joint': ['Generation.Slide', STATE + 'Address', STATE + 'Finished', STATE + 'JointEntry', STATE + 'JointRead', STATE + 'JointStop', STATE + 'Links', STATE + 'Scan.start', STATE + 'aligned_address', 'OrbitPlane.Transport'],
    STATE + 'flat_orbit': [STATE + 'AxisOrbit', STATE + 'OrbitEquation', STATE + 'Orient', STATE + 'ReturnsAt', STATE + 'StableSwap', STATE + 'chain_at_self', STATE + 'flat_joint', 'OrbitPlane.Transport', 'Seed.Populated'],
    STATE + 'flat_counterexample': [STATE + 'AxisOrbit', STATE + 'OrbitEquation', STATE + 'Orient', STATE + 'ReturnsAt', STATE + 'StableSwap', STATE + 'flat_orbit', 'Seed.Populated'],
    STATE + 'ProbeFrame.motions': [STATE + 'Contrast.addresses', STATE + 'Coupled.lift', STATE + 'Orient', STATE + 'PathEquation', STATE + 'ProbeFrame', STATE + 'RawOrient.lift', STATE + 'RawSwap.lift', STATE + 'StableSwap'],
    STATE + 'ProbeFrame.origin_row': [STATE + 'Contrast.populated', STATE + 'Links', STATE + 'PathEquation', STATE + 'PathEquation.isolated', STATE + 'PathEquation.row', STATE + 'ProbeFrame', STATE + 'ProbeFrame.motions', STATE + 'StableSwap.table'],
    STATE + 'ProbeFrame.active': [STATE + 'Links', STATE + 'PathEquation', STATE + 'PathEquation.row', STATE + 'PathEquation.rows', STATE + 'ProbeFrame', STATE + 'ProbeFrame.origin_row', STATE + 'action_tag'],
    STATE + 'ProbeFrame.axis': ['Direction.Thin', STATE + 'AxisOrbit', STATE + 'Links', STATE + 'OrbitSeparated', STATE + 'Partner.aligned', STATE + 'PathEquation', STATE + 'PathEquation.row_pair', STATE + 'ProbeFrame', STATE + 'pair_back', STATE + 'pair_then'],
    STATE + 'ProbeFrame.trial': ['Direction.Thin', STATE + 'Links', STATE + 'OrbitSeparated', STATE + 'PathEquation', STATE + 'ProbeFrame', STATE + 'ProbeFrame.axis', STATE + 'ProbeFrame.motions', STATE + 'ProbeFrame.origin_row', STATE + 'Trial'],
    STATE + 'orbit_criteria_iff': [STATE + 'Contrast.populated', STATE + 'JointStop', STATE + 'OrbitCriteria', STATE + 'OrbitEquation.thin', STATE + 'ProbeFrame.trial', STATE + 'ReturnsAt', STATE + 'ReturnsAt.contrast', STATE + 'ReturnsAt.orbitSeparated', STATE + 'ReturnsAt.rawOrient', STATE + 'ReturnsAt.rawSwap'],
    STATE + 'orbit_all': [STATE + 'OrbitCriteria', STATE + 'WholeComparison'],
    STATE + 'OrbitSource.geometry': [STATE + 'OrbitSource', STATE + 'OrbitSource.fixed', STATE + 'OrbitSource.inverse_product', STATE + 'OrbitSource.inverse_value', STATE + 'OrbitSource.label', STATE + 'OrbitSource.moving', STATE + 'OrbitSource.site', STATE + 'RecoveredGeometry', STATE + 'axis_pairing', STATE + 'axis_product', STATE + 'ray_arithmetic', STATE + 'ray_geometry'],
    STATE + 'OrbitSource.arithmetic': [STATE + 'DrawIdentities', STATE + 'DrawLaws', STATE + 'DrawTotal', STATE + 'DrawTruth', STATE + 'Links', STATE + 'OrbitSource', STATE + 'PencilMeasure', STATE + 'Returned', STATE + 'draw_identities', STATE + 'draw_laws', STATE + 'draw_total', STATE + 'draw_truth'],
    STATE + 'diagonal_geometry': ['Direction.Thin', STATE + 'Links', STATE + 'OrbitSeparated', STATE + 'OrbitSource.geometry', STATE + 'PathEquation', STATE + 'ProbeFrame', STATE + 'RecoveredGeometry'],
    STATE + 'ReturnsAt.pairedMotion': [STATE + 'HalfTurn', STATE + 'LineMotion', STATE + 'LinkedPair', STATE + 'Links', STATE + 'PairedMotion', STATE + 'ReturnsAt', STATE + 'datum_read', STATE + 'half_iff', STATE + 'half_turn', STATE + 'negate_pairing', STATE + 'sum_laws', STATE + 'total_aligned', STATE + 'total_read_probes', 'OrbitPlane.Polar.Reproduction.probe_equal'],
    STATE + 'ReturnsAt.still_iff': ['Generation.Frame.axis', STATE + 'PencilSketch.axis', STATE + 'ReturnsAt', STATE + 'ReturnsAt.pairedMotion', STATE + 'RowStill', STATE + 'WeakSketch.axis', STATE + 'motion_breaks_all', STATE + 'orbit_moves_unit', STATE + 'orbit_only_still', STATE + 'orbit_static', 'OrbitPlane.Polar.Twin.axis', 'OrbitPlane.Spine.axis', 'Seed.Incidence.axis'],
    STATE + 'ReturnsAt.centre_iff': [STATE + 'OrbitEquation.fixed_unique', STATE + 'PencilSketch.axis', STATE + 'ReturnsAt', STATE + 'TableCentre', STATE + 'Transport.links'],
    STATE + 'OrbitSource.inverse_pairing': [STATE + 'LinkedPair', STATE + 'OrbitSource', STATE + 'SymmetryPairing'],
    STATE + 'OrbitSource.inverse_product': [STATE + 'OrbitSource', STATE + 'OrbitSource.inverse_pairing', STATE + 'OrbitSource.site', STATE + 'SymmetryInverse', STATE + 'SymmetryProduct', STATE + 'axis_pairing'],
    STATE + 'OrbitSource.inverse_value': [STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.inverse_product', STATE + 'OrbitSource.site', STATE + 'SymmetryInverse', STATE + 'axis_product'],
    STATE + 'Coupled.lift': [STATE + 'Address', STATE + 'Coupled', STATE + 'Coupled.entry', STATE + 'PathEquation', STATE + 'PathEquation.read', 'OrbitPlane.Transport'],
    STATE + 'RawSwap.lift': [STATE + 'Address', STATE + 'Coupled.lift', STATE + 'Coupled.stable', STATE + 'PathEquation', STATE + 'RawSwap', STATE + 'StableSwap'],
    STATE + 'RawOrient.lift': [STATE + 'Address', STATE + 'Coupled.lift', STATE + 'Orient', STATE + 'PathEquation', STATE + 'RawOrient'],
    STATE + 'Contrast.populated': [STATE + 'Contrast', 'Seed.Populated'],
    STATE + 'Contrast.addresses': [STATE + 'Address', STATE + 'Contrast', STATE + 'PathEquation', STATE + 'contact_addresses'],
    STATE + 'ReturnsAt.contrast': [STATE + 'Contrast', STATE + 'ReturnsAt', STATE + 'links_tests'],
    STATE + 'ReturnsAt.coupled_iff': [STATE + 'Coupled', STATE + 'Coupled.lift', STATE + 'JointStop', STATE + 'PathEquation', STATE + 'ProbeSymmetry.coupled', STATE + 'ReturnsAt', STATE + 'datum_input', STATE + 'datum_links', 'OrbitPlane.Transport'],
    STATE + 'ReturnsAt.rawOrient': [STATE + 'RawOrient', STATE + 'ReturnsAt', STATE + 'ReturnsAt.coupled_iff'],
    STATE + 'orbit_moves_unit': [STATE + 'AxisCover', STATE + 'Orient', STATE + 'PairedMotion', STATE + 'RowStill', STATE + 'orbit_two', STATE + 'pair_rows', STATE + 'rows_move'],
    STATE + 'orbit_only_still': [STATE + 'AxisCover', STATE + 'Links', STATE + 'RowStill', STATE + 'links_swap', STATE + 'pair_rows', STATE + 'row_partner_contact'],
    STATE + 'orbit_motion_origin': [STATE + 'AxisCover', STATE + 'LabelOrbit', STATE + 'Links', STATE + 'Orient', STATE + 'PairedMotion', STATE + 'RowStill', STATE + 'links_swap', STATE + 'motion_breaks_all', STATE + 'orbit_moves_unit', STATE + 'orbit_only_still', STATE + 'orbit_static', STATE + 'row_partner_contact', STATE + 'still_move'],
    STATE + 'orbit_motion_still': [STATE + 'AxisCover', STATE + 'LabelOrbit', STATE + 'Links', STATE + 'Orient', STATE + 'PairedMotion', STATE + 'RowStill', STATE + 'orbit_motion_origin', STATE + 'orbit_moves_unit', STATE + 'orbit_only_still'],
    STATE + 'orbit_motion_centre': [STATE + 'AxisCover', STATE + 'LabelOrbit', STATE + 'Links', STATE + 'Orient', STATE + 'PairedMotion', STATE + 'TableCentre', STATE + 'orbit_motion_still', STATE + 'rows_move'],
    STATE + 'cluster_neighbors': ['Bridge.edge', STATE + 'Links', STATE + 'PathEquation', STATE + 'PathEquation.joint', STATE + 'TableSwap', STATE + 'Transport.links', STATE + 'links_swap'],
    STATE + 'OrbitEquation.centre': [STATE + 'OrbitEquation', STATE + 'OrbitEquation.fixed_unique', STATE + 'OrbitMarks', STATE + 'Productive', STATE + 'TableCentre'],
    STATE + 'OrbitEquation.origin': ['Bridge.edge', STATE + 'Links', STATE + 'OrbitEquation', STATE + 'OrbitEquation.apart', STATE + 'OrbitEquation.centre', STATE + 'OrbitEquation.thin', STATE + 'OrbitMarks', STATE + 'Productive', STATE + 'Transport.links', STATE + 'fixed_aligned', STATE + 'fixed_omitted', STATE + 'fixed_pair', STATE + 'fixed_self'],
    STATE + 'OrbitEquation.constant': [STATE + 'OrbitEquation', STATE + 'OrbitEquation.origin', STATE + 'OrbitEquation.read', STATE + 'OrbitMarks', STATE + 'Productive', STATE + 'Productive.constant_any'],
    STATE + 'OrbitEquation.returns': [STATE + 'OrbitEquation', STATE + 'OrbitEquation.constant', STATE + 'OrbitEquation.origin', STATE + 'OrbitMarks', STATE + 'ReturnsAt', 'Seed.Populated'],
    STATE + 'ReturnsAt.orbit_marks': [STATE + 'OrbitMarks', STATE + 'ReturnsAt', STATE + 'TableCentre', STATE + 'Transport.links'],
    STATE + 'orbit_equation_iff': [STATE + 'OrbitEquation', STATE + 'OrbitEquation.returns', STATE + 'OrbitMarks', STATE + 'ReturnsAt', STATE + 'ReturnsAt.orbit_marks', 'Seed.Populated'],
    STATE + 'path_rows': [STATE + 'Links', STATE + 'RawPath', STATE + 'address_rows', STATE + 'joint_entry_rows'],
    STATE + 'HasPath.slides': ['Generation.Slide', STATE + 'HasPath', STATE + 'Links'],
    STATE + 'PathEquation.motion': [STATE + 'PathEquation', STATE + 'Variation', STATE + 'saturated_motion', 'OrbitPlane.Transport'],
    STATE + 'PathEquation.joint': ['Bridge.edge', STATE + 'Links', STATE + 'PathEquation', STATE + 'PathEquation.motion', STATE + 'Transport.links', STATE + 'variation_self'],
    STATE + 'PathEquation.rows': [STATE + 'Links', STATE + 'PathEquation', STATE + 'Variation', 'OrbitPlane.Transport'],
    STATE + 'PathEquation.read': [STATE + 'PathEquation', STATE + 'PathEquation.motion', STATE + 'RawPath', STATE + 'path_rows', STATE + 'saturated_restore'],
    STATE + 'PathEquation.productive': [STATE + 'HasPath', STATE + 'PathEquation', STATE + 'PathEquation.read', 'Seed.Populated'],
    STATE + 'HasPath.constant_any': [STATE + 'HasPath', STATE + 'Links', STATE + 'Orient', STATE + 'RawPath', STATE + 'Transport.links', STATE + 'aligned_address', STATE + 'joint_track_unit'],
    STATE + 'Coupled.bridge': ['Bridge', 'Generation.ProbeHit', STATE + 'Coupled', STATE + 'LineMotion', STATE + 'LinkedPair', STATE + 'Links'],
    STATE + 'LinkedPair.probe_row': ['Generation.ProbeHit', STATE + 'LinkedPair', STATE + 'Links', STATE + 'links_swap'],
    STATE + 'Coupled.stable': ['Bridge.edge', STATE + 'Coupled', STATE + 'LinkedPair.probe_row', STATE + 'Links', STATE + 'Partner', STATE + 'links_swap'],
    STATE + 'Coupled.pairing': [STATE + 'Coupled', STATE + 'LinkedPair', STATE + 'LinkedPair.probe_row', STATE + 'Links', STATE + 'SymmetryPairing'],
    STATE + 'Coupled.entry': [STATE + 'Coupled', STATE + 'Coupled.pairing', STATE + 'JointEntry'],
    STATE + 'LinkedPair.probe_dilate': ['Generation.ProbeHit', STATE + 'LinkedPair', STATE + 'Links', STATE + 'SaturateRows', STATE + 'links_swap'],
    STATE + 'ProbeSymmetry.coupled': [STATE + 'Coupled', STATE + 'Links', STATE + 'ProbeSymmetry'],
    STATE + 'ReturnsAt.rawSwap': [STATE + 'ProbeSymmetry.coupled', STATE + 'RawSwap', STATE + 'ReturnsAt', STATE + 'probe_exchange'],
    STATE + 'OrbitSource.derived': [STATE + 'Derives', STATE + 'DiagonalClosed.returns', STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.diagonal', STATE + 'necessary_renew', STATE + 'renew_exact'],
    STATE + 'OrbitSource.table': [STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.derived', STATE + 'OrbitSource.marks', STATE + 'OrbitTable', STATE + 'StableSwap.table'],
    STATE + 'OrbitSource.necessary': [STATE + 'Links', STATE + 'Necessary', STATE + 'OrbitSource', STATE + 'OrbitSource.derived', STATE + 'OrbitSource.table', STATE + 'OrbitTable', STATE + 'StableSwap.table'],
    STATE + 'OrbitSource.output': [STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.table', STATE + 'OrbitTable', STATE + 'ReturnsAt', STATE + 'StableSwap.table', STATE + 'datum_links', STATE + 'datum_returns_at', STATE + 'dual_tests_datum', STATE + 'move_tests', STATE + 'tests_reconstruct', 'Seed.Equivalent'],
    STATE + 'OrbitSource.fixed_iff': [STATE + 'OrbitSource', STATE + 'OrbitSource.table', STATE + 'OrbitTable', STATE + 'ReturnsAt', STATE + 'StableSwap.table'],
    STATE + 'OrbitSource.repeat': [STATE + 'OrbitSource', STATE + 'OrbitSource.fixed_iff', STATE + 'OrbitSource.output', STATE + 'OrbitTable'],
    STATE + 'OrbitSource.unique': [STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.fixed_iff', STATE + 'OrbitSource.table', STATE + 'OrbitTable', STATE + 'StableSwap.table', STATE + 'exact_graph', 'Seed.Equivalent'],
    STATE + 'whole_orbit_table': [STATE + 'OrbitSource', STATE + 'OrbitTable', STATE + 'ReturnsAt.source', STATE + 'WholeComparison', STATE + 'datum_full'],
    STATE + 'action_tag': ['OrbitPlane.Transport'],
    STATE + 'partner_tag': [STATE + 'Partner'],
    STATE + 'orbit_two': [STATE + 'AxisCover', STATE + 'Orient', STATE + 'Partner', 'OrbitPlane.Transport'],
    STATE + 'orbit_tag': [STATE + 'AxisCover', STATE + 'Orient', STATE + 'action_tag', STATE + 'orbit_two', STATE + 'partner_tag'],
    STATE + 'orbit_no_collapse': [STATE + 'AxisCover', STATE + 'Links', STATE + 'Orient', STATE + 'orbit_tag'],
    STATE + 'orbit_static': [STATE + 'AxisCover', STATE + 'Links', STATE + 'Orient', STATE + 'Partner', STATE + 'RowStill', STATE + 'action_tag', STATE + 'orbit_no_collapse', STATE + 'partner_tag'],
    STATE + 'motion_breaks_all': [STATE + 'Links', STATE + 'PairedMotion'],
    STATE + 'path_evolve': [STATE + 'Evolve', STATE + 'JointEntry', STATE + 'JointTrack', STATE + 'Links', STATE + 'RawPath', STATE + 'Trial', STATE + 'joint_address', STATE + 'joint_entry', STATE + 'joint_track', STATE + 'pencil_track', 'OrbitPlane.Spine'],
    STATE + 'OrbitSource.site': [STATE + 'Contrast.addresses', STATE + 'Contrast.populated', STATE + 'HasPath.slides', STATE + 'Links', STATE + 'OrbitSource', STATE + 'PathEquation.joint', STATE + 'ProbeFrame.active', STATE + 'ProbeFrame.trial', STATE + 'Trial', STATE + 'WeakSite', 'OrbitPlane.Spine'],
    STATE + 'OrbitSource.diagonal': ['Bridge.edge', STATE + 'Contrast.populated', STATE + 'DiagonalClosed', STATE + 'Expansion', STATE + 'Expansion.rebuild', STATE + 'Expansion.recognizes', STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.site', STATE + 'PathEquation.motion', STATE + 'PathEquation.read', STATE + 'Transport.links', STATE + 'expand_at', STATE + 'path_evolve', STATE + 'variation_self'],
    STATE + 'OrbitSource.self_read': [STATE + 'OrbitSource', STATE + 'OrbitSource.site', STATE + 'PathEquation', STATE + 'PathEquation.motion', STATE + 'RawPath', STATE + 'path_evolve', STATE + 'path_rows', STATE + 'saturated_restore'],
    STATE + 'orbit_source_iff': ['Direction.Thin', STATE + 'Links', STATE + 'OrbitSeparated', STATE + 'OrbitSource', STATE + 'OrbitSource.self_read', STATE + 'PathEquation', STATE + 'ProbeFrame'],
    STATE + 'ReturnsAt.source': [STATE + 'JointStop', STATE + 'OrbitEquation.thin', STATE + 'OrbitSource', STATE + 'ReturnsAt', STATE + 'ReturnsAt.orbitSeparated'],
    STATE + 'OrbitSource.conclusions': [STATE + 'OrbitConclusions', STATE + 'OrbitSource', STATE + 'OrbitSource.fixed_iff', STATE + 'OrbitSource.geometry', STATE + 'OrbitSource.necessary', STATE + 'OrbitSource.output', STATE + 'OrbitSource.repeat', STATE + 'OrbitSource.unique', STATE + 'ReturnsAt.coupled_iff', STATE + 'datum_full'],
    STATE + 'whole_orbit_conclusions': [STATE + 'OrbitConclusions', STATE + 'OrbitCriteria', STATE + 'OrbitSource.conclusions', STATE + 'OrbitTable', STATE + 'WholeComparison'],
    STATE + 'orbit_nonempty_iff': [STATE + 'OrbitSource', STATE + 'WholeComparison', STATE + 'datum_full'],
    STATE + 'aligned_address': [STATE + 'Address', STATE + 'Links', STATE + 'address_rows'],
    STATE + 'joint_track_unit': [STATE + 'JointTrack', STATE + 'Links'],
    STATE + 'Productive.constant_any': [STATE + 'JointRead', STATE + 'Links', STATE + 'Orient', STATE + 'Productive', STATE + 'Transport.links', STATE + 'aligned_address', STATE + 'joint_track_unit'],
    STATE + 'Productive.origin_any': [STATE + 'AxisOrbit', STATE + 'Links', STATE + 'Productive', STATE + 'StableSwap', STATE + 'Transport.links'],
    STATE + 'product_reduction': [STATE + 'AxisOrbit', STATE + 'JointRead', STATE + 'Links', STATE + 'Orient', STATE + 'Productive', STATE + 'Productive.constant_any', STATE + 'Productive.origin_any', STATE + 'ReturnsAt', STATE + 'SaturatedRead', STATE + 'StableSwap', STATE + 'chain_at_self'],
    'trials_unmarked_sweep': ['Direction.Sweep', STATE + 'AxisOrbit', STATE + 'LabelOrbit', STATE + 'Links', STATE + 'Orient', STATE + 'Partner', STATE + 'Transport.links', STATE + 'bridge_chain', 'Seed.Equivalent', 'Seed.panel_of_three'],
    'joint_signed_sweep': ['Direction.Sweep', 'Direction.sweep_iff', 'Seed.panel_of_three'],
    'same_origin_support': ['Direction.Sweep', STATE + 'JointSymmetry', STATE + 'Links', STATE + 'PhaseImage', STATE + 'ReturnsAt', STATE + 'TotalSupport', STATE + 'datum_links', STATE + 'datum_returns_at', STATE + 'links_tests', STATE + 'move_tests', STATE + 'norm_supported', STATE + 'orbit_external_symmetry', STATE + 'phase', STATE + 'ray_return', STATE + 'tests_pair', STATE + 'tests_reconstruct', 'RayRealization', 'Seed.Equivalent'],
    'orbit_sweep_norm_step': ['Direction.Sweep', 'Direction.sweep_iff', 'Seed.NormStep', 'Seed.panel_of_three'],
    'realizes_links': [STATE + 'Links', 'RealizesKernel', 'Seed.Equivalent'],
    'realized_iff': ['Direction.Sweep', 'DirectionReport.sweep', 'Generation.Planar.sweep', STATE + 'ReturnsAt', STATE + 'Trial.sweep', STATE + 'WeakSite.sweep', STATE + 'Window.sweep', STATE + 'datum_returns_at', STATE + 'links_tests', STATE + 'move_tests', 'OrbitPlane.Spine.sweep', 'RealizesKernel', 'Seed.Equivalent', 'Seed.panel_of_three', 'realizes_links', 'same_origin_support'],
    'orientation_iff': ['Direction.Sweep', STATE + 'Orient', STATE + 'orbit_column_sweep', 'RealizesKernel', 'Seed.panel_of_three', 'realized_iff', 'realizes_links'],
    'trial_return': [STATE + 'ReturnsAt', STATE + 'Trial', 'RealizesKernel', 'orientation_iff', 'realized_iff', 'realizes_links'],
    'samples_return_equiv': ['Direction.sweep_iff', STATE + 'ReturnsAt', 'RealizesKernel', 'Seed.panel_of_three', 'Seed.reach_iff', 'realized_iff'],
    'orbit_support_realized': ['Direction.Sweep', STATE + 'TotalSupport', STATE + 'Trial.sweep', STATE + 'WeakSite.sweep', STATE + 'Window.sweep', STATE + 'links_tests', STATE + 'move_tests', STATE + 'norm_supported', STATE + 'ray_return', 'OrbitPlane.Spine.sweep', 'RayRealization'],
    STATE + 'ScaledTest.exact': [STATE + 'JointRead', STATE + 'ReturnsAt', STATE + 'SaturatedRead', STATE + 'ScaledTest'],
    STATE + 'ScaledTest.trial': [STATE + 'ScaledTest', STATE + 'Trial', STATE + 'datum_functional', STATE + 'datum_trial', STATE + 'links_tests'],
    STATE + 'scaled_all': [STATE + 'MatchesAll', STATE + 'ScaledReply', STATE + 'ScaledTest.exact', STATE + 'ScaledTest.trial', STATE + 'WholeComparison', STATE + 'datum_full', STATE + 'matches_all_of_same', 'Seed.Populated'],
    STATE + 'exact_graph': [STATE + 'Links', STATE + 'ReturnsAt', STATE + 'datum_links', 'Seed.Equivalent'],
    STATE + 'orbit_same_graph': [STATE + 'Links', STATE + 'ReturnsAt', STATE + 'exact_graph', 'Seed.Equivalent'],
    STATE + 'tests_return': [STATE + 'DualTests', STATE + 'Links', STATE + 'ReturnsAt', STATE + 'datum_links', STATE + 'datum_returns_at', STATE + 'tests_pair', STATE + 'tests_reconstruct', 'Seed.Equivalent'],
    STATE + 'orbit_sources': [STATE + 'DualTests', STATE + 'Links', STATE + 'OrbitSource', STATE + 'ReturnsAt.source', STATE + 'move_tests', STATE + 'tests_return', 'Seed.Equivalent'],
    STATE + 'OrbitSource.canonical': [STATE + 'Links', STATE + 'OrbitCriteria', STATE + 'OrbitSource', STATE + 'ReturnsAt', STATE + 'datum_returns_at', STATE + 'exact_graph', STATE + 'move_tests', STATE + 'tests_pair', STATE + 'tests_return', 'Seed.Equivalent'],
    STATE + 'OrbitSource.candidates': [STATE + 'ChosenDegree', STATE + 'Degrees', STATE + 'Links', STATE + 'OrbitSource', STATE + 'PowerUnion'],
    STATE + 'orbit_selection': [STATE + 'HasReturn', STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.diagonal', STATE + 'ReturnsAt', STATE + 'ReturnsAt.source', STATE + 'diagonal_return_iff'],
    STATE + 'OrbitSource.single_cell': [STATE + 'Links', STATE + 'OrbitSource', STATE + 'OrbitSource.diagonal', STATE + 'calibration_return_iff', STATE + 'off_diagonal_return'],
    STATE + 'OrbitEquation.varies': [STATE + 'OrbitEquation', STATE + 'OrbitEquation.thin', STATE + 'Productive', STATE + 'Varies'],
    STATE + 'orbit_no_common': [STATE + 'AxisCover', STATE + 'Links', STATE + 'Orient', STATE + 'Varies', STATE + 'action_tag', STATE + 'orbit_no_collapse', STATE + 'partner_tag', 'OrbitPlane.Transport'],
    STATE + 'blank_probe': [STATE + 'Links'],
    STATE + 'still_test': [STATE + 'Address', STATE + 'AxisCover', STATE + 'Links', STATE + 'RowStill', STATE + 'contact_address_flag', STATE + 'links_swap', STATE + 'still_axis'],
    STATE + 'still_export': [STATE + 'Address', STATE + 'Links', STATE + 'PathEquation', STATE + 'RowStill', STATE + 'still_transfer'],
    STATE + 'still_absurd': [STATE + 'AxisCover', STATE + 'Links', STATE + 'Orient', STATE + 'PathEquation', STATE + 'RowStill', STATE + 'Varies', STATE + 'blank_probe', STATE + 'contact_addresses', STATE + 'orbit_no_collapse', STATE + 'still_export'],
    STATE + 'orbit_column_sweep': ['Direction.Sweep', STATE + 'LabelOrbit', STATE + 'Links', STATE + 'Transport.links', STATE + 'links_swap', STATE + 'saturate_bridge', 'Seed.Equivalent'],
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
    initial = family("initial", INDEXED, 68, "8f13c2b85eed24ca9b7671bf7ee1d3ff92753a21d2399c093f1705551b7547c7")
    expected = set("""And
    And.intro
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ConstantRow
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Thin
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.KernelEdges
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Address
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AlongPencil
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AlongPencil.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AxisCover
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ChainAt
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CoLabel
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Contrast
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Coupled
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.HasPath
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.JointColumn
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.JointEntry
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.JointPanel
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.JointPath
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.JointStable
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.JointTrack
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LabelUse
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LinkedPair
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSeparated
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PairedMotion
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Partner
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PathEquation
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PointShift
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ProbeFrame
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RawOrient
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RawPath
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RawSwap
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RespectsPencils
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RespectsPencils.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Role
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowStill
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SaturatedRead
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SymmetryPairing
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Variation
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Varies
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Populated
    Concise.NativeIncidenceDiagram.LocalBook.SameRow
    Concise.NativeIncidencePlane.Corner
    Concise.NativeIncidencePlane.Grid
    Concise.NativeIncidencePlane.Origin
    Concise.NativeIncidencePlane.Radial
    Concise.NativeIncidencePlane.Same
    Eq
    Eq.refl
    Exists
    Exists.intro
    False
    Iff
    Iff.intro
    Ne
    Not
    Or
    Or.inl
    Or.inr""".split())
    require(set(initial) == expected, "Raw relational vocabulary")
    return dict(initial=initial)


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 186 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 238 and d["theorem_count"] == 186, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 186, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 10909 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 168, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 5559, "Geometry closure")
    for n in closure:
        require(not any(part in n for part in EXCLUDE), n)
        require(not n.startswith(("Nat", "Int", "List", "Float", "Rat")), n)
    require({PROFILE + n for n in LINKS} == names, "Link coverage")
    for root, required in LINKS.items():
        missing = {PROFILE + x for x in required} - paths[PROFILE + root]
        require(not missing, (root, missing))
    families = raw_families()
    for name, members in families.items():
        require(set(members) <= set(types), name)
    geometric = ['Continuity.Cover', 'Continuity.Filled', 'Continuity.Separated', 'Continuity.Settled', 'Basis.SelectedLimits', 'Basis.Coverage', 'Basis.Basic', 'Flow.GraphClosed', 'Flow.TableLimits', 'Flow.Sample', 'Seed.ReachedStep', 'Flow.Continuity', 'Seed.InitialRows', 'Seed.Limits', 'Flow.Ready', 'Flow.ClosedTable', 'OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OneSource']
    touched = {name for name in DIRECT if any(PROFILE + p in paths[PROFILE + name] for p in geometric)}
    require(touched == set("""OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_source_iff_gen_separated OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_source_iff_separated OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.tested_joint_iff OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.no_huge_iff_separated OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_source_iff_no_huge OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_support_iff_no_huge orbit_support_realized""".split()), "Coverage and separation frontier")
    route_exclusions = {name: geometric for name in DIRECT if name not in touched}
    require(len(route_exclusions) == 161, "Geometry without coverage or separation")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    raw_exclusions = """Trial JointStop Scan Finished HalfTurn Turn Datum ReturnsAt WholeComparison
        Nat Int List Bool DualTests OrbitMeasure NormTest SquareValue NormBelow Spine Anchor Adjoint
        UnitCoverage NormComparison Source OneSource DrawAdd DrawMultiply DrawRead Plus Times
        TableMetric metric OrbitEquation Cube Dual TableReturnTo OrbitTable ShearArithmetic""".split()
    forbidden_by_step = {"initial": raw_exclusions}
    require(not any(n.split(".")[-1] in raw_exclusions for n in families["initial"]), "Raw relational tests")
    definitions = {v["root"]: set(v["all_dependencies"]) for v in d["measurement_definitions"]}
    require(set(definitions) == {PROFILE + n for n in INDEXED} and
            len(definitions) == len(d["measurement_definitions"]), "Definition coverage")
    require(set().union(*definitions.values()) == set(families["initial"]), "Definition replay")
    for root, deps in definitions.items():
        require(root in deps, root)
    for root, deps in {"ProbeFrame": "AxisCover Contrast RawOrient RawSwap",
                       "RawOrient": "Coupled LinkedPair",
                       "RawSwap": "Coupled LinkedPair",
                       "PathEquation": "RawPath JointEntry JointTrack Variation",
                       "OrbitSource": "ProbeFrame OrbitSeparated PathEquation"}.items():
        require({PROFILE + STATE + n for n in deps.split()} <= definitions[PROFILE + STATE + root], root)
    early = """PathEquation.isolated PathEquation.row ProbeFrame.origin_row ProbeFrame.active""".split()
    direct_route = """OrbitSource.site OrbitSource.diagonal OrbitSource.self_read OrbitSource.inverse_value
        OrbitSource.moving OrbitSource.fixed OrbitSource.marks OrbitSource.candidates
        OrbitSource.measurements OrbitSource.operations direct_recovery""".split()
    for key in early + direct_route:
        excluded = """Nat List Int Cube Dual DualTests Three Datum ReturnsAt Surveyed
            Scan TableReturnTo Finished JointStop HasReturn OrbitEquation WholeComparison OrbitTable
            RecoveredGeometry RayArithmetic RayGeometry DirectReport""".split()
        if key in early:
            excluded += "Spine Anchor Thin Trial OrbitSeparated HalfTurn Turn Abelian Bool".split()
        forbidden_by_step[key] = excluded
        deps = paths[PROFILE + STATE + key]
        require(not {n.split(".")[-1] for n in deps}.intersection(excluded), key)
    for name, count in {"direct_recovery": 1244, "PathEquation.isolated": 189,
                        "ProbeFrame.origin_row": 221, "OrbitSource.inverse_value": 1008}.items():
        require(len(paths[PROFILE + STATE + name]) == count, name)
    require(PROFILE + "OrbitPlane.Polar.Reproduction.Paired.Scan" in paths[PROFILE + STATE + "OrbitSource.geometry"],
            "Compact comparison dependency changed")
    require(PROFILE + STATE + "Scan" in paths[PROFILE + STATE + "OrbitSource.table"],
            "Selection dependency changed")
    from checkpoint import check_kernel
    runs = read(W / "kernel-replay.json")
    counts = {k: dict(roots=len(v["roots"]), submitted=len(v["submitted"]),
                      extra_recursors=len(v["generated_recursors"])) for k, v in runs.items()}
    check_kernel(d, dict(public_theorems=len(names), empty_kernel_replay=counts), dict(families=families))
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 168 and set(independent) == direct and len(pure) == 109, "Arithmetic boundary")
    return dict(status="passed", definition_dependencies={k: sorted(v) for k,v in definitions.items()}, families=families, route_exclusions=route_exclusions,
                explicit_theorems=idx["source_theorems"], public_roots=len(names),
                owned=len(d["rows"]), axiom_dependencies=[], geometric_proofs=DIRECT,
                geometric_closure=len(closure), geometric_exclusions=EXCLUDE,
                blocked_global_theorems=BLOCKED, roots_without_Nat=independent,
                roots_without_Bool_Nat_Int_List=pure, transitive_closure=len(types),
                early_exclusions=forbidden_by_step, required_paths=LINKS, 
                sizes={n: len(paths[PROFILE+n]) for n in LINKS})


if __name__ == "__main__":
    data = inventory()
    dest = W / "boundary.json"
    if sys.argv[1:] == ["--create"]:
        with dest.open("x") as out:
            json.dump(data, out, ensure_ascii=False, indent=2)
            out.write("\n")
    require(read(dest) == data, "Dependency inventory out of date")
    print("PASS  13 definitions, 168 proofs free of Nat, all 186 public theorems replayed")

