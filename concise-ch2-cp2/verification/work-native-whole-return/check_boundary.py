"""Check exact kernel replay families, mathematical frontiers and symmetry, projective measurement and arithmetic recovery."""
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


INDEXED = state_names("Reach Reversible Stabilize Still Inspect CompleteRead ReturnTo")
SIGNALS = state_names("QuietAt Remain Scan Surveyed TableReturnTo")
WHOLE = state_names("IncidenceSite Confirm Feedback Reproduces")
PROBE = state_names("pin_at_abelian quiet_perp quiet_pair quiet_motion silent_reversal_live probe_exchange observed_pair free_motion_of_spine exhaustion_rigid return_to_iff table_return_iff Retained.anchor uniform_product feedback_nonempty OneClosure.tests")
PRIMITIVES = state_names("CommonReturn Recompute Update Repeated SharedEdge ColumnClosure OneClosure")
DIRECT = """
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axes_conjugate
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pair_rigid
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.KeepsOutput.anchor
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.evolve_probes
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.evolve_clock
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.surveyed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.observations
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.residual
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.feedback_once
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.feedback_selection
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_closure_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_closure_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.single_contact_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnClosure.one
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OneClosure.spine
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.slide_computed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OneClosure.anchor
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.no_initial_return
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OneClosure.tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnClosure.tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reverse_agree
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.probe_exchange
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.probe_reflexive
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.feedback_nonempty
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.feedback_force
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.feedback_live
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.feedback_cell
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.feedback_stability
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.feedback_observed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.feedback_edge
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.confirm_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.feedback_update
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.feedback_probes
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reproduces.retained
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reproduces.repeated
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reproduces.tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.feedback
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reproduces_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.surveyed_pair
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.survey_pair
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_return_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mirror_probe
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mirror_across
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.mirror_on_ray
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.free_motion_of_spine
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.free_motion
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.readings
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.diagonal_return
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recompute_congr
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.recompute
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.relative_selection
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.quiet_perp
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.quiet_pair
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.quiet_motion
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.quiet_reversal
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.full_reversal
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_zero
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_silent
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_cross
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reflection_total
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reflection_probes
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.silent_reversal_live
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.silent_reversal
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.source_phases
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_unit_realized
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_source_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_realized_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.covered_phases
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pin_at_abelian
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.poly_level_power
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.poly_zero_power
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.power_separation
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.poly_next_separates
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.poly_grow_total
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.poly_unit_level
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.poly_next_level
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.probe_bridge
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.probe_normal
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.normal_probe
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.probe_pencil
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.probe_pin_live
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.probe_pin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unit_projection
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.start_projection
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.normal_projection
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.exhaustion_factors
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.exhaustion_exists
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.exhaustion_rigid
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.feedback_exists
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reproduces.drawing
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reproduces.decode
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reproduces.original
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.feedback_unique
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.feedback_marks
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unmarked_solution
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.feedback_correspondence
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unmarked_alternatives
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.common_at_clock
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.recompute_renew
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Repeated.reapply
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Repeated.datum
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.repeated_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.repeated_once
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.inspect_pair
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.probe_walk
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.return_to_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Scan.start
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Scan.take
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_subset
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Scan.classify
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shift_add_image
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shift_mark
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shift_column
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shift_power
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shift_axis
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shift_action
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shared_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SharedEdge.full
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SharedEdge.decode
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.BareSite.incidence
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_incidence
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.IncidenceSite.loose
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Retained.base
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Retained.spine
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Retained.not_initial
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Retained.positive
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Retained.anchor
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.probe_freedom
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Still.blocks
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversible_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.two_still
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Inspect.cases_of_probe
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.observed_pair
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.scalar
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.symmetries
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.index_symmetries
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.candidate_label_group
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Inspect.start
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Inspect.take
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Inspect.change
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.complete_read_congr
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.uniform_product
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.retained_tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Repeated.retained
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Repeated.tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.retained_at
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Retained.unit_input
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Retained.pin_cell
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_functional
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.decisive_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.functional_iff
""".split()
LINKS = {STATE + name: state_names(uses) for name, uses in {
    "uniform_product": "pin_at_abelian exhaustion_rigid return_to_iff panel_trans",
    "retained_tests": "uniform_product Retained.positive Retained.anchor",
    "table_return_iff": "surveyed_pair survey_pair quiet_motion quiet_perp quiet_pair quiet_reversal exhaustion_factors",
    "reversible_iff": "silent_reversal_live reversal_silent",
    "observed_pair": "probe_freedom two_still reversible_iff",
    "OneClosure.tests": "OneClosure.spine OneClosure.anchor slide_computed uniform_product no_initial_return",
    "SharedEdge.full": "single_contact_iff recompute_renew feedback_unique SurveyInput.symmetries",
    "SharedEdge.decode": "projection_decoder returned_spread residual_quadrance shear_decoder",
    "Reproduces.tests": "feedback_probes confirm_iff table_return_iff retained_tests",
    "reproduces_iff": "Reproduces.repeated SurveyInput.feedback Repeated.datum",
    "feedback_nonempty": "Scan.start",
    "feedback_live": "feedback_force feedback_nonempty reproduces_iff",
    "feedback_stability": "feedback_nonempty reproduces_iff feedback_cell",
    "feedback_selection": "relative_selection degree_selection feedback_once",
    "SurveyInput.symmetries": "shift_action shift_axis shift_power power_separation poly_next_separates poly_next_level",
    "SurveyInput.observations": "SurveyInput.readings SurveyInput.surveyed SurveyInput.symmetries orbit_walk",
    "Reproduces.decode": "projection_decoder Reproduces.tests shear_decoder",
    "decisive_iff": "Retained.pin_cell pin_at_abelian",
    "functional_iff": "decisive_iff Retained.unit_input",
    "return_closed": "covered_phases orbit_closed single_contact_iff",
    "feedback_correspondence": "equivalent_states",
    "unmarked_alternatives": "two_representatives same_incidence"
}.items()}
LINKS.update({"whole_report": ["echo_report", "whole_of_echo", STATE+"feedback_selection", STATE+"Reproduces.decode"],
              "whole_levels": ["return_levels","supported_whole"],
              "whole_read": ["echo_read","whole_of_echo"], "whole_exists": ["return_support_iff", "return_pair", STATE+"covered_phases", "supported_whole"]})
AXIS_LINKS = {"supported_whole": ["all_steps", "internal"]}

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
        "initial": family("initial", INDEXED, 39, "3cee19a9470f9dea74b72c2ca657b3bc16c9aa5aae040a764f34664d226b10c6"),
        "signals": family("signals", SIGNALS, 42, "0ccbfbc6789ad598dfce39a153a3d12fb492dec212579f40547996cf9dd07ed4"),
        "whole": family("whole", WHOLE, 76, "c4d29a6dcb944a16cab861061549b62228d71ef6992af829a8ffbbeea364f4b7"),
        "probe": family("probe", PROBE, 1127, "1802e14fa8c38e1d968c64340b7d1808c681de2a3b63503da9b8cb2234e888f4"),
        "definitions": family("definitions", PRIMITIVES, 78, "638a5f96e872d8d0f05bdcb7cd3f52123c88d2aed62212b495eccd451ea24df1"),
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
                        "PositiveTrack", "PreservesProbes"])
        if group == "whole":
            blocked.update(["ProbeSymmetry", "CommonReturn", "ScanCases", "Recompute", "SurveyInput", "NearTest", "NearRun", "JointTest", "MeasuredPlane",
                            "PositiveTrack", "Normalized", "PreservesProbes", "Sweep", "Thin"])
        require(not any(n.split(".")[-1] in blocked for n in entries[group]), group)
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 169 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 244 and d["theorem_count"] == 180, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 169, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 10008 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 151, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 4905, "Geometry closure")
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

    compare = {STATE + "covered_phases"}
    require(PROFILE + "Continuity.Cover" in paths[PROFILE + STATE + "covered_phases"], "Coverage")
    require(PROFILE + "Continuity.Settled" not in closure, "Settling")
    geometric = ["Continuity.Cover", "Continuity.Settled", "Basis.SelectedLimits", "Basis.Coverage", "Basis.Basic", "Flow.GraphClosed",
                 "Flow.TableLimits", "Flow.Sample", "Seed.ReachedStep", "Flow.Continuity",
                 "Seed.InitialRows", "Seed.Limits", "Flow.Ready", "Flow.ClosedTable"]
    route_exclusions = {name: geometric for name in DIRECT if name not in compare}
    require(len(route_exclusions) == 150, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    local = PROFILE + "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State."
    require(set(PROBE) <= set(DIRECT), "Early proofs")
    preset = ["FrameRead", "FramePath", "FrameTest", "FramePin", "PreservesUnitColumn",
              "ReproducesColumn", "reproduces_datum", "RadialInvariance", "NormsCentral", "Datum",
              "Cube", "Echo", "SendsToRow", "TransferStop"]
    forbidden_by_step = {
        "feedback_nonempty": preset + ["Spine", "IncidenceSite", "Anchor", "Abelian", "Exhaustion"],
        "feedback_probes": preset + ["Abelian", "Exhaustion"],
        "uniform_product": preset + ["PanelPin"],
        "Reproduces.tests": preset + ["PanelPin"],
        "OneClosure.tests": preset + ["PanelPin"],
        "SurveyInput.symmetries": preset + ["OrbitReturn", "Exhaustion", "first_motions"],
        "index_symmetries": preset + ["OrbitReturn", "Exhaustion", "first_motions"],
        "functional_iff": ["CommonReturn", "Feedback", "Update", "Repeated", "Echo"],
    }
    for name in ["table_return_iff", "return_to_iff", "exhaustion_rigid", "quiet_perp", "quiet_pair",
                 "silent_reversal_live", "Retained.anchor"]:
        forbidden_by_step[name] = preset + ["Abelian"]
    for name, banned in forbidden_by_step.items():
        require(not any(n.split(".")[-1] in banned for n in paths[local + name]), name)
    for root in (PROFILE + "supported_whole", local + "return_closed", local + "return_flags"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 151 and set(independent) == direct and len(pure) == 69, "Arithmetic boundary")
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
    print("PASS  23 definitions, 151 proofs free of Nat, all 169 public theorems replayed")

