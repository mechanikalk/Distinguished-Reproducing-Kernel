"""Check exact kernel replay families, mathematical frontiers and recovery from role incidence."""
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


INDEXED = state_names("LabelUse CoLabel Role Participation AdmitsRoles LabelMotion ActiveLabel RoleEdges RoleAction IndependentAction")
SIGNALS = state_names("CentredReading PencilSite UnitReversal PairReversal Recognized")
WHOLE = state_names("Observe ReadRoles RoleFixed StepTable Derives Founded")
PROBE = state_names("Role.trans AdmitsRoles.least WeakSite.sections Expansion.origin_loop Expansion.profile Expansion.edges Expansion.order_at pair_reversal_order mixed_intersection derivation_fixed derives_nonempty")
PRIMITIVES = state_names("Subtable HasReturn Alternative Irredundant")
DIRECT = """
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RoleEdges.bridge
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.role_bridge_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.role_probe_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RoleEdges.action
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.role_action_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.independent_edges_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LabelMotion.fixed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_active
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_action
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_independent
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.all_label_motion
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.label_motion_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LabelMotion.active
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.active_label_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.role_transport_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.independent_action_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RoleAction.edges
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RoleAction.combined
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.admits_equivalent
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.alternative_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.renew_alternative
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.irredundant_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.necessary_alternatives
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.projected_laws
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Founded.arithmetic
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.necessary_arithmetic
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.derives_arithmetic
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.swapped
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.moving_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.origin_conflict_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.every_collision_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.profile_conflict_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.conflict_enlarges
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.swapped_loop
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.collision_target
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.collision_separated
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ShearPath.conflict_or_area
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PanelMove.conflict_or_product
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PanelMove.conflict
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.origin_conflict
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.no_order_conflict
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.conflict_or_swap
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.conflict_or_flat
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.conflict_or_first
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.conflict_or_second
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.order_at
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.recognizes
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.recognized_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.tests_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.role_tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_symmetries
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_alternative
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.extra_alternative
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.diagonal_closed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DiagonalClosed.degree_at
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DiagonalClosed.degrees
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DiagonalClosed.member
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DiagonalClosed.classify
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.selected
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.rebuild
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.expansion_diagonal_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DiagonalClosed.tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DiagonalClosed.order
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DiagonalClosed.clock
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DiagonalClosed.read
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DiagonalClosed.subset
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DiagonalClosed.extensional
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.two_powers_union
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.two_degrees
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.adjacent_distinct
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.two_return
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.two_labels
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.probes
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.zero_label
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.edges
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.table
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.unique_return
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.derives_nonempty
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.derives_cell
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.derives_stability
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Founded.order_obstruction
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Founded.unit_unique
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Founded.marks
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.appears
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.base
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.spine
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.not_initial
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.positive
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.path
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.unit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.contact
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DiagonalClosed.forced_zero
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DiagonalClosed.at_origin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.diagonal_union
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.scan_diagonal
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.scan_closed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.derivation_scan
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Founded.order
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Founded.fixed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.founded_role_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.founded_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.founded_irredundant
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Founded.all_rules
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Founded.all_alternatives
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.step_grows
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.derivation_closed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.derivation_fixed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.derives_scan
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.rule_fixed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Founded.expansion
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DiagonalClosed.returns
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Derives.result
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.derivation_idempotent
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.alternatives_exist
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.necessary_solution
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Observed.returning
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Observed.least
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.renew_observed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.renew_returning
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.necessary_renew
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.minimal_observed_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.minimal_role_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.minimal_is_least
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.role_source
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.role_solution_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.extend
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.profile
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.origin_loop
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.unit_profile
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.unit_role
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.unit_constant
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.label_axis
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.bridge
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_shift
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_square_transport
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_unit_motion
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Returning.carries
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Observed.forced
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.obligatory_renew
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Founded.all_witnesses
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.obligatory_arithmetic
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.parity_opposites
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.parity_equal_cubes
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_intersection
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.parity_step
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.parity_square
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.parity_cube
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Role.refl
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Role.same
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Role.symm
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Role.trans
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Role.unique
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_of_weak
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_weak
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.role_observed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RoleFixed.observed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RoleFixed.edges
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RoleFixed.recognized
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RoleFixed.tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RoleFixed.confirm
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RoleFixed.datum
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.role_fixed_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.role_feedback
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DiagonalClosed.return_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.second_point
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.third_point
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.third_renew
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DiagonalClosed.cubic
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.union_return_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.least_degree_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_form
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_spectrum
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_role
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mixed_participation
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.observed_of_datum
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.observed_recognized_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.observed_role_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Observed.confirm
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.expand_at
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.observe_ordinary_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recognized_ordinary_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.independent_ordinary_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WeakSite.axis_image
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WeakSite.sections
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WeakSite.spine
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WeakSite.site
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WeakSite.retained
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WeakSite.collapse
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WeakSite.active
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WeakSite.live
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WeakSite.low
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WeakSite.pin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.IncidenceSite.weak_empty
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.IncidenceSite.centred
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.IncidenceSite.weakSite
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.participate
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.participate_reverse
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Role.participates
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.admits_participation
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AdmitsRoles.least
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.participation_exact
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.observe_renew
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Observed.renew
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Observed.datum
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.incidence_of_tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.observe
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.order_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.recognized_pair
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.recognized_motion
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.global_recognized
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.independent_recognized
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Expansion.one_cell
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pair_regenerate_decode
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.twin_contacts
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.contact_to_twin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.contact_representative
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SharedEdge.contact_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SharedEdge.contact_graph
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pair_reversal_order
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.common_live
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pair_reversal_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pair_reversal_global
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Retained.reversal_tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Retained.reversal_return
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_regenerate_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pair_regenerate_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pair_confirmation
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.probe_adjoint_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unit_probe_action
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.twin_unit_probes
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unit_reversal_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.union_diagonal
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.diagonal_iff_union
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.degree_of_union
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.union_order
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.union_unique
""".split()
LINKS = {STATE + name: state_names(uses) for name, uses in {
    "Founded.arithmetic": "projected_laws Founded.fixed Founded.order Expansion.order_at Expansion.profile Expansion.edges projection_decoder residual_quadrance returned_spread shear_decoder",
    "Founded.all_alternatives": "necessary_alternatives minimal_is_least founded_irredundant",
    "Founded.all_witnesses": "obligatory_renew Observed.forced exhaustion_rigid Returning.carries",
    "Founded.fixed": "derivation_scan scan_diagonal Founded.expansion derivation_fixed Expansion.recognizes",
    "Founded.order": "Expansion.recognized_iff Expansion.recognizes admits_participation",
    "minimal_observed_iff": "Observed.least exhaustion_rigid",
    "mixed_symmetries": "mixed_intersection mixed_square_transport power_separation",
    "extra_alternative": "mixed_symmetries mixed_alternative mixed_spectrum mixed_participation",
    "DiagonalClosed.classify": "clock_index clock_successor",
    "diagonal_iff_union": "DiagonalClosed.classify union_diagonal diagonal_union",
    "Expansion.every_collision_iff": "Expansion.swapped Expansion.origin_conflict",
    "derives_stability": "derives_nonempty derives_cell",
    "founded_iff": "founded_role_iff role_fixed_iff",
    "derivation_idempotent": "Derives.result DiagonalClosed.returns",
    "necessary_arithmetic": "necessary_renew alternatives_exist projected_laws",
    "role_support_exists": "shared_representative_exists role_source",
    "obligatory_arithmetic": "obligatory_renew projected_laws",
    "role_solution_iff": "role_source shared_iff founded_iff"
}.items()}
LINKS.update({"role_report": ["whole_report", "role_of_whole", STATE+"extra_alternative", STATE+"Founded.arithmetic"],
              "role_levels": [STATE+"role_support_levels","supported_role"],
              "role_read": ["wholeBook_read","role_of_whole"], "role_exists": [STATE+"role_support_exists", "supported_role"]})
AXIS_LINKS = {"supported_role": ["all_steps", "internal"]}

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
        "initial": family("initial", INDEXED, 26, "6833964822456163dc17e980f40d7535a570d972e667d473c49e56b4317305b6"),
        "signals": family("signals", SIGNALS, 37, "5b6ff2e40dd2969b80caa1b8cc0e16c0872dd3d73e34bad2e1df2c3b09a36b7b"),
        "whole": family("whole", WHOLE, 84, "62530c72544114bb936a3be6d0c9c4bbc34066f870f3a7791236464b36ceb882"),
        "probe": family("probe", PROBE, 947, "5296d77cf2375b1b9044309512cdfcdc70d82e4d76d707fd850ca3ede8e98940"),
        "definitions": family("definitions", PRIMITIVES, 81, "d907c7704749a8ab46dd995b232eb56a227065093e5eee6b15ece8f91af6f90d"),
    }
    for group in ("initial", "signals", "whole", "definitions"):
        blocked = {"Spine", "FactorGeometry", "Anchor", "NormsCentral", "Abelian", "PhaseTests", "AxialPhase",
                   "Generator", "PhaseDatum", "Dual", "DilationTriple", "Inverse", "Cartesian", "Adjoint",
                   "Three", "TwoPhases", "Cover", "Settled", "RadialProbe", "Bool"}
        blocked.update(["Cube", "OriginTests", "RowMeasure", "RowGraph", "TableQuadrance",
                        "TableSpread", "Plus", "Times", "plus", "times", "star", "form",
                        "pairing", "metric", "EquilateralAt", "TableOne", "Mutual", "TableCentre",
                        "RadialInvariance", "PreservesUnitColumn", "ReproducesColumn", "PhaseImage",
                        "Datum", "DualTests", "PlaneTests", "FrameRead", "FramePath", "FrameTest",
                        "FramePin", "PanelPin", "TransferStop", "ShearSpread", "ShearQuadrance",
                        "AdmissibleEnd", "exponent", "AtIndex", "Power", "SpreadKernel",
                        "Exhausted", "Exhaustion", "Walk", "FullWalk", "Normal", "NormalPair",
                        "ReturnClock", "Echo", "Regenerate", "SendsToRow", "NearTest", "Retained",
                        "PositiveTrack", "PreservesProbes", "Confirm", "Feedback", "CommonReturn", "Renew", "ProbeSymmetry", "quadrance", "spread", "Returned", "Residual"])
        if group == "whole":
            blocked.update(["ProbeSymmetry", "CommonReturn", "ScanCases", "Recompute", "SurveyInput", "NearTest", "NearRun", "JointTest", "MeasuredPlane",
                            "PositiveTrack", "Normalized", "PreservesProbes", "Sweep", "Reproduces"])
        require(not any(n.split(".")[-1] in blocked for n in entries[group]), group)
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 253 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 348 and d["theorem_count"] == 273, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 253, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 10005 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 236, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 4121, "Geometry closure")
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
            "Geometric proof replay")

    compare = set()
    geometric = ["Continuity.Cover", "Continuity.Settled", "Basis.SelectedLimits", "Basis.Coverage", "Basis.Basic", "Flow.GraphClosed",
                 "Flow.TableLimits", "Flow.Sample", "Seed.ReachedStep", "Flow.Continuity",
                 "Seed.InitialRows", "Seed.Limits", "Flow.Ready", "Flow.ClosedTable"]
    route_exclusions = {name: geometric for name in DIRECT if name not in compare}
    require(len(route_exclusions) == 236, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    local = PROFILE + "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State."
    require(set(PROBE) <= set(DIRECT), "Early proofs")
    preset = ["FrameRead", "FramePath", "FrameTest", "FramePin", "PreservesUnitColumn",
              "ReproducesColumn", "reproduces_datum", "RadialInvariance", "NormsCentral", "Datum",
              "Cube", "Echo", "SendsToRow", "TransferStop", "Confirm", "Feedback", "CommonReturn"]
    forbidden_by_step = {
        "derives_nonempty": preset + ["Spine", "IncidenceSite", "Anchor", "Abelian", "Exhaustion"],
        "derivation_fixed": preset + ["Spine", "IncidenceSite", "Anchor", "Abelian", "Exhaustion"],
        "Founded.order": preset + ["Exhaustion"],
        "Founded.fixed": preset + ["Exhaustion"],
        "Founded.arithmetic": ["Confirm", "Feedback", "Echo", "CommonReturn", "Regenerate", "AtIndex", "DiagonalClosed", "Necessary", "Alternative"],
        "mixed_square_transport": preset + ["OrbitReturn", "Exhaustion"],
        "mixed_intersection": preset + ["AtIndex", "Exhaustion"],
        "Expansion.order_at": preset + ["Exhaustion", "DualTests", "PanelPin"],
    }
    for name in ["Expansion.edges", "Expansion.origin_loop", "Expansion.profile",
                 "Expansion.contact", "WeakSite.sections"]:
        forbidden_by_step[name] = preset + ["Abelian"]
    for name, banned in forbidden_by_step.items():
        require(not any(n.split(".")[-1] in banned for n in paths[local + name]), name)
    for root in (PROFILE + "supported_role", local + "shared_representative_levels", local + "role_support_exists"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 236 and set(independent) == direct and len(pure) == 101, "Arithmetic boundary")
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
    print("PASS  25 definitions, 236 proofs free of Nat, all 253 public theorems replayed")

