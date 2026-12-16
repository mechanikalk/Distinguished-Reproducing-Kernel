"""Check exact kernel replay families, mathematical frontiers and projection and fixed-point reconstruction."""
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


INDEXED = state_names("Walk Exhausted FullWalk MovesInto LabelOrbit BareSite")
SIGNALS = state_names("RowProjection BackProjection Returned Residual ProjectionTable Exhaustion OrbitReturn")
WHOLE = state_names("ShiftEntry Evolve Regenerate Echo EchoFixed Renew Reapply")
PROBE = state_names("normal_span_of_live full_walk_iff motion_thin SurveyInput.symmetric OpenTest.not_initial NearRun.positive NearTest.edges NearTest.contact echo_nonempty KeepsOutput.positive KeepsOutput.contact EchoFixed.unit")
PRIMITIVES = state_names("PositiveTrack NearRun NearTest SurveyInput CompleteTest AtClock")
DIRECT = """
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.change_reading
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.survey_change
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.survey_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.clocks_distinct
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.returned_spread
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.residual_quadrance
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.projection_table
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.KeepsOutput.contact
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.KeepsOutput.tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.degree_diagonal
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.degree_unique
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.unique_index
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.degree_selection
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.UnrestrictedTest.diagonal_comm
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PanelTrack.unit_factor
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PanelTrack.same_factors
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.UnrestrictedRun.origin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.UnrestrictedRun.diagonal
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.UnrestrictedRun.same_end
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pairing_moves
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.form_moves_sign
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.form_moves
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.renew_agrees
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.renew_partners
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.EchoFixed.keeps
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.EchoFixed.sends
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.EchoFixed.tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.EchoFixed.unit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.echo_restrict
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.regenerate_renew
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearTest.unit_row
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearTest.zero_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearTest.edges
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.shift_entry
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.entry_total
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.entry_unique
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearTest.contact
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearTest.anchor
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearTest.abelian
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearTest.tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearRun.origin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearRun.diagonal
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearRun.same_end
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.near_observed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearTest.active
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearTest.spine
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearRun.not_initial
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearRun.positive
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.at_factor
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.at_probes
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.at_unit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.at_origin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.at_diagonal
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.at_zero
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.at_constant
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.clock_edges
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.echo_nonempty
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.EchoFixed.renew
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.EchoFixed.datum
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.echo
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.echo_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.echo_not_refutable
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.echo_witness
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.echo_once
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.turn_second
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.second_action
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pair_action
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PositiveTrack.diagonal
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PositiveTrack.loops
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PositiveTrack.zero
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.UnrestrictedTest.loose
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.UnrestrictedRun.emit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.UnrestrictedTest.active
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.UnrestrictedTest.tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearTest.bridge
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.orbit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.pairs
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_walk
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.return_clock
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.successor_clock
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.clock_successor
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.clock_index
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.at_index
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.survey_index
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.symmetric
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.near
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.exact_open
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_input
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.survey_unique
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OpenTest.loose
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OpenTest.not_initial
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OpenTest.positive
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OpenTest.restrict
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.open_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.KeepsOutput.base
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.KeepsOutput.spine
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.KeepsOutput.positive
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearTest.on_orbit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearRun.orbit_value
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearRun.exhausts
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearRun.step_count
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearRun.admissible
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearTest.labels
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearTest.datum
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_thin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.motion_sweep
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_moves
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.label_chain
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.label_image
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.label_orbit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.normal_live
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.silent_ray
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.normal_span_of_live
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.normal_extend_live
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.normal_span
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.normal_extend
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.projection_eq
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.projection_value
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.back_value
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.projection_scale
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.back_projection
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.at_transport
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.at_moves
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.at_survey
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearRun.classify
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.survey_class
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.renew_clock
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.renew_fixed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.renew_output
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.renew_datum
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reapply_iff
orbit_plane
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_seed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearTest.uniform
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearTest.return_of_datum
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.return_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.complete_test_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.exact_recovery
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.complete_marks
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bare_loose
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_site
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.projection_decoder
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.echo_unique
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.echo_exists
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.echo_same
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.echo_selection
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.echo_decode
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Walk.visited
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.open_direction
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.full_walk_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.renew_exact
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.renew_unique
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reapply_renew
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reapply_once
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reapply_same
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.survey_exists
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.every_index_reapplies
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.chosen_pair
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.exhaustion_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.exhaustion_unique
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.exhaustion_width
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.normal_axes
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.normal_form
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.normal_spread
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.normal_start
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.normal_step
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Walk.start
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Walk.take
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Walk.restrict
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FullWalk.restrict
""".split()
LINKS = {STATE + name: state_names(uses) for name, uses in {
    "full_walk_iff": "Walk.visited open_direction normal_span_of_live",
    "chosen_pair": "back_projection normal_start normal_step",
    "NearTest.edges": "NearTest.zero_iff NearRun.positive",
    "SurveyInput.near": "SurveyInput.symmetric motion_thin motion_sweep",
    "SurveyInput.pairs": "SurveyInput.orbit second_action",
    "degree_selection": "return_clock exhaustion_iff chosen_pair full_walk_iff degree_diagonal end_exists",
    "echo_selection": "degree_selection echo_once at_index",
    "survey_index": "clock_successor successor_clock form_moves at_survey",
    "EchoFixed.tests": "KeepsOutput.contact KeepsOutput.positive panel_abelian",
    "EchoFixed.datum": "EchoFixed.tests regenerate_renew renew_output",
    "projection_decoder": "returned_spread residual_quadrance shear_decoder",
    "echo_decode": "projection_decoder EchoFixed.tests",
    "echo_iff": "EchoFixed.datum datum_site",
    "echo_not_refutable": "echo_nonempty echo_iff",
    "echo_same": "echo_unique",
    "orbit_recovery": "renew_output renew_partners"
}.items()}
LINKS.update({"orbit_report": ["spread_report", STATE+"survey_index", STATE+"degree_selection"],
              "orbit_levels": ["orbit_support","supported_orbit"], "echo_report": ["orbit_report",STATE+"echo_iff",STATE+"echo_selection",STATE+"echo_decode"],
              "echo_read": ["echo_report","orbitBook_read"], "echo_levels": ["orbit_levels",STATE+"echo_exists"]})
AXIS_LINKS = {"supported_orbit": ["all_steps", "internal"]}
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
        "initial": family("initial", INDEXED, 37, "5a115c7e59f4972e528de5a8a6b3f29ccb5c901ff1be3d74a0e91cb5f75ee72d"),
        "signals": family("signals", SIGNALS, 48, "b8820c54e75be0a17ddd1b2252c66e21caa236ea3a80af409799616ac2cdd1f7"),
        "whole": family("whole", WHOLE, 76, "997ed293cae416de866aa0e3453b13a1887782b3f6d05f0cd30e4f8f5abaa5e2"),
        "probe": family("probe", PROBE, 837, "5fcbb12f80d1b076a0ef62c0e65112ccf27e9a7a8b2a422343126b4345dda93f"),
        "definitions": family("definitions", PRIMITIVES, 78, "ba0589f78e9a04f2438f0964858067b284e39de13b93482ff7e1c430c7845e84"),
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
                        "AdmissibleEnd", "exponent", "AtIndex", "Power", "SpreadKernel"])
        if group == "whole":
            blocked.update(["SurveyInput", "NearTest", "NearRun", "JointTest", "MeasuredPlane",
                            "PositiveTrack", "Normalized", "PreservesProbes", "Sweep", "Thin"])
        require(not any(n.split(".")[-1] in blocked for n in entries[group]), group)
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 186 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 264 and d["theorem_count"] == 200, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 186, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 9824 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 170, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 3735, "Geometry closure")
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
    require(len(route_exclusions) == 170, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    local = PROFILE + "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State."
    require(set(PROBE) <= set(DIRECT), "Early proofs")
    preset = ["FrameRead", "FramePath", "FrameTest", "FramePin", "PreservesUnitColumn",
              "ReproducesColumn", "reproduces_datum", "RadialInvariance", "NormsCentral", "Datum"]
    forbidden_by_step = {
        "motion_thin": preset + ["Spine", "Anchor", "Abelian", "Cube"],
        "SurveyInput.near": preset + ["Spine", "Anchor", "Abelian", "Cube", "TransferStop"],
        "NearTest.edges": preset + ["Abelian", "Cube", "TransferStop", "AdmissibleEnd"],
        "full_walk_iff": preset + ["Anchor", "Abelian", "Cube", "TransferStop", "BackProjection"],
        "echo_nonempty": preset + ["BareSite", "Spine", "Abelian", "Anchor", "TransferStop", "Cube"],
        "KeepsOutput.contact": preset + ["Abelian", "TransferStop", "Cube", "BackProjection", "Exhaustion"],
        "SurveyInput.pairs": preset + ["Cube", "TransferStop", "Exhaustion", "AtIndex"],
        "EchoFixed.tests": preset + ["Cube", "TransferStop", "ShearSpread", "AtIndex"],
        "degree_selection": preset + ["Cube", "PhaseImage"],
    }
    for name, banned in forbidden_by_step.items():
        require(not any(n.split(".")[-1] in banned for n in paths[local + name]), name)
    for root in (PROFILE + "supported_orbit", local + "orbit_closed", local + "orbit_recovery"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 170 and set(independent) == direct and len(pure) == 79, "Arithmetic boundary")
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
    print("PASS  26 definitions, 170 proofs free of Nat, all 186 public theorems replayed")

