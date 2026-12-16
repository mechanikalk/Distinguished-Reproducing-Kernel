"""Check exact kernel replay families, mathematical frontiers and arithmetic from point motions."""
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


INDEXED = state_names("Partner AxisOrbit Orient StableSwap Trial Address JointRead ReturnsAt Productive FullReply WholeComparison ChainAt SaturatedRead")
SIGNALS = state_names("LineMotion LinkedPair SymmetryProduct SymmetryPairing SymmetryInverse")
WHOLE = state_names("JointColumn JointStable JointPath JointPanel JointTrack JointEntry JointProjection RoundTrip JointStop")
PROBE = state_names("LinkedPair.parallel LinkedPair.dilate AxisOrbit.column Trial.move Trial.exchange Trial.sweep saturated_motion ReturnsAt.motion ReturnsAt.read ReturnsAt.address ReturnsAt.active ReturnsAt.joint ReturnsAt.admits ReturnsAt.thin ReturnsAt.site ReturnsAt.spine")
PRIMITIVES = state_names("OrbitProduct OrbitInverse OrbitSpread OrbitQuadrance OrbitMeasure OrbitOutput")
DIRECT = """
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.aligned_change
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LinkedPair.fixes
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_action
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_orbit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_aligned
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_multiply
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_reciprocal
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison.arithmetic
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_table_unique
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.recovered
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Partner.aligned
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Partner.live
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AxisOrbit.pin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AxisOrbit.regular
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_constant_dilation
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AxisOrbit.column
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axis_unit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axis_pairing
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.axis_product
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.address_rows
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_read_rows
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Trial.populated
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.full_seed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison.live
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison.trial
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison.returns
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.motion
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.read
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.address
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.direct_sound
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.direct_rows
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.direct_observe
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.direct_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_probe_fix
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_exchange
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_start
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_evolve
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_direct
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.expand
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.observed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.datum
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison.reflects
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_other_leg
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_inverse
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_inverse_product
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_inverse_value
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_inverse_domain
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Trial.move
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Trial.exchange
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Trial.sweep
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.chain_at_self
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.chain_at_prepend
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.saturated_motion
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.variation_rows
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.saturated_restore
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LinkedPair.swap
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LinkedPair.link
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LinkedPair.zero
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_on_line
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LinkedPair.parallel
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion.aligned
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LinkedPair.dilate
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_product
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_product_value
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_pairing
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_pairing_value
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_address
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_entry
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_form
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_projection
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_round
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_stop
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_conjugate_action
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_action_reach
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_returns_at
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.returns_at_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_full
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.comparison_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.comparison_one
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.single_forces_all
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison.congr
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison.fold
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison.propositions
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_probe_rows
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_shift_probes
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_read_probes
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_read_rows
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.rows
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.active
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.joint
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.admits
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.stop_thin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.thin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Trial.site
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.site
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.spine
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_simultaneous
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_external
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_external_symmetry
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_support_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_axis_orbit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_trial
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Productive.slides
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_joint
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_productive
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Trial.marks
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Trial.reframe
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Trial.datum
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_column
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_stable
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_path
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_panel
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_track
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_aligned_flip
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_on_axis
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.linked_reverse
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.linked_join
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.linked_transfer
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_orbit_transfer
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_pair_rows
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_entry_rows
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_product_at
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_inverse_at
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_spread_at
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_quadrance_at
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.orbit_measure_at
""".split()
LINKS = {STATE + name: state_names(uses) for name, uses in {
    "LinkedPair.parallel": "LinkedPair.link total_on_line",
    "LinkedPair.dilate": "LinkedPair.parallel LineMotion.aligned",
    "total_action": "total_aligned LinkedPair.parallel LinkedPair.fixes",
    "total_orbit": "total_action total_action_reach total_conjugate_action aligned_change",
    "AxisOrbit.column": "AxisOrbit.regular LinkedPair.dilate LinkedPair.fixes",
    "Trial.move": "total_on_axis total_orbit_transfer linked_join linked_reverse linked_transfer",
    "Trial.exchange": "Trial.move",
    "ReturnsAt.read": "saturated_motion saturated_restore joint_read_rows joint_pair_rows",
    "ReturnsAt.address": "ReturnsAt.read",
    "ReturnsAt.active": "ReturnsAt.rows",
    "ReturnsAt.thin": "stop_thin ReturnsAt.rows",
    "ReturnsAt.site": "Trial.site ReturnsAt.thin ReturnsAt.active ReturnsAt.joint ReturnsAt.address Trial.exchange Trial.sweep axis_unit AxisOrbit.column",
    "ReturnsAt.spine": "ReturnsAt.site",
    "ReturnsAt.expand": "ReturnsAt.spine joint_evolve joint_track joint_column axis_pairing",
    "ReturnsAt.datum": "ReturnsAt.observed ReturnsAt.expand ReturnsAt.admits joint_direct direct_observe joint_stop joint_projection axis_product",
    "datum_returns_at": "datum_joint datum_trial datum_axis_orbit total_exchange total_probe_fix direct_iff",
    "returns_at_iff": "datum_returns_at ReturnsAt.datum",
    "comparison_one": "WholeComparison.trial WholeComparison.returns ReturnsAt.datum datum_full",
    "single_forces_all": "Trial.reframe Trial.marks Trial.datum Productive.slides datum_full ReturnsAt.datum",
    "comparison_iff": "WholeComparison.reflects datum_full",
    "WholeComparison.fold": "WholeComparison.congr MatchesAll.member MatchesAll.same",
    "WholeComparison.propositions": "MatchesAll.propositions",
    "total_other_leg": "total_action total_pairing",
    "total_inverse_domain": "total_inverse_value total_other_leg",
    "orbit_multiply": "axis_product matches_drawings orbit_measure_at orbit_product_at",
    "orbit_reciprocal": "total_inverse_product total_inverse orbit_multiply orbit_inverse_at",
    "WholeComparison.arithmetic": "orbit_spread_at orbit_quadrance_at orbit_multiply orbit_reciprocal WholeComparison.congr draw_total draw_laws draw_truth reconstruct_table",
    "ReturnsAt.recovered": "WholeComparison.fold WholeComparison.arithmetic",
    "orbit_table_unique": "WholeComparison.arithmetic",
    "total_support_iff": "orbit_simultaneous sight_simultaneous orbit_external orbit_external_symmetry datum_returns_at"
}.items()}
LINKS[STATE+'total_action'].append('OrbitPlane.Polar.Reproduction.Paired.reverse_action')
LINKS.update({"total_report": ["sight_report", "total_of_sight", STATE+"single_forces_all", STATE+"orbit_table_unique",STATE+"ReturnsAt.recovered",STATE+"total_inverse_value",STATE+"total_orbit",STATE+"comparison_one"],
              "total_levels": ["sight_levels",STATE+"total_support_levels","supported_total"],
              "total_read": ["sightBook_read","total_of_sight"], "total_exists": ["sight_exists", "supported_total",STATE+"total_support_exists"]})
AXIS_LINKS = {"supported_total": ["all_steps", "internal"]}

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
        "initial": family("initial", INDEXED, 78, "dc9bbfdceb101ff084cf5f41a8284900aefb4fbc0653bce30a461b51df76331e"),
        "signals": family("signals", SIGNALS, 24, "fdafc0fac9a3d94481d6dfd2c3bbb906a6bf89e3c5f5bc7b8095b2e7da03ee87"),
        "whole": family("whole", WHOLE, 57, "51928aed145310eeb3c63f7a3bbdba56051d5be88bbc5d676e90449b9ccb9f4e"),
        "probe": family("probe", PROBE, 400, "ab7344af3393349c4af84a9515a41e7711dcb4649ad4350aff6d853073ae4843"),
        "definitions": family("definitions", PRIMITIVES, 140, "7361e2f197f8bdb19203783f24cddebddd7812a689fd16c64d04f848753b7cfe"),
    }
    for group in ("initial", "signals", "whole", "definitions"):
        blocked = {"Spine", "FactorGeometry", "Anchor", "NormsCentral", "Abelian", "PhaseTests", "AxialPhase",
                   "Generator", "PhaseDatum", "Dual", "DilationTriple", "Inverse", "Cartesian", "Adjoint",
                   "Three", "TwoPhases", "Cover", "Settled", "RadialProbe", "Bool"}
        blocked.update(["Cube", "OriginTests", "RowMeasure", "RowGraph", "TableQuadrance",
                        "TableSpread", "Plus", "Times", "plus", "times", "star", "form",
                        "pairing", "metric", "EquilateralAt", "Mutual",
                        "RadialInvariance", "PreservesUnitColumn", "ReproducesColumn", "PhaseImage",
                        "Datum", "DualTests", "PlaneTests", "FrameRead", "FramePath", "FrameTest",
                        "FramePin", "PanelPin", "TransferStop", "ShearSpread", "ShearQuadrance",
                        "AdmissibleEnd", "exponent", "AtIndex", "Power", "SpreadKernel",
                        "Exhausted", "Exhaustion", "Walk", "FullWalk", "Normal", "NormalPair",
                        "ReturnClock", "Echo", "Regenerate", "SendsToRow", "NearTest", "Retained",
                        "PositiveTrack", "PreservesProbes", "Confirm", "Feedback", "CommonReturn", "Renew", "PencilFixed", "PencilRule", "quadrance", "spread", "Residual", "IntrinsicSum", "ProbeSum", "ProjectiveScale", "ProjectivePlus", "ProjectiveTimes",
                        "ShiftAdd", "CentreMul", "ShearTest", "AlongColumn", "RowGraph", "ShearMeasure",
                        "StepTable", "Derives", "Alternative", "Founded", "ProjectionTable", "TableMetric",
                        "GraphKernel", "ReadAntipode", "DualTests", "PanelTrack", "exponent", "Bit", "bit",
                        "minus", "both", "either", "Inverse", "StripSum", "StripProduct", "StripPower"])
        blocked.update(["ProbeSymmetry", "SwapAccess", "Swing", "Window", "Reflects", "ColumnAccess",
                        "Action", "PairAction", "Pointed", "DirectRead", "SightRead", "SightRule"])
        if group in ("initial", "signals", "whole"):
            blocked.update(["WeakSite", "ExchangeAxes", "Thin", "CentredReading", "Participation", "Reconstruction",
                            "TableDrawings", "Abelian", "PencilSite", "PencilColumn", "PencilTrack",
                            "RowProjection", "RowFactor", "RowChart", "ShiftEntry", "BackProjection", "PointScale",
                            "Dilation", "SameProbes", "ProbeHit", "TableOne", "TableCentre", "Detected",
                            "DrawRead", "Returned", "PencilResidual", "DrawMultiply", "DrawAdd"])
        if group == "signals":
            blocked.update(["Transport", "Slide", "Parallel", "PointShift", "Grid", "Scan", "Trial", "Origin"])
        if group == "whole":
            blocked.update(["ProbeSymmetry", "CommonReturn", "ScanCases", "Recompute", "SurveyInput",
                            "PositiveTrack", "Normalized", "PreservesProbes", "Sweep", "Reproduces"])
        require(not any(n.split(".")[-1] in blocked for n in entries[group]), group)
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 141 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 209 and d["theorem_count"] == 154, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 141, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 10382 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 126, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 4504, "Geometry closure")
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

    compare = set(state_names("total_support_iff"))
    geometric = ["Continuity.Cover", "Continuity.Settled", "Basis.SelectedLimits", "Basis.Coverage", "Basis.Basic", "Flow.GraphClosed",
                 "Flow.TableLimits", "Flow.Sample", "Seed.ReachedStep", "Flow.Continuity",
                 "Seed.InitialRows", "Seed.Limits", "Flow.Ready", "Flow.ClosedTable"]
    require({name for name in DIRECT if any(PROFILE + p in paths[PROFILE + name] for p in geometric)}
            == compare, "Coverage and settling frontier")
    route_exclusions = {name: geometric for name in DIRECT if name not in compare}
    require(len(route_exclusions) == 125, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    local = PROFILE + "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State."
    require(set(PROBE) <= set(DIRECT), "Early proofs")
    preset = ["FrameRead", "FramePath", "FrameTest", "FramePin", "PreservesUnitColumn",
              "ReproducesColumn", "reproduces_datum", "RadialInvariance", "NormsCentral", "Datum",
              "Cube", "Echo", "SendsToRow", "TransferStop", "Confirm", "Feedback", "CommonReturn",
              "Abelian", "DualTests", "Reflects", "SwapAccess", "Window", "Bool", "Times", "Plus",
              "IntrinsicSum", "ProbeSymmetry", "PhaseImage", "ProjectiveScale", "Anchor"]
    forbidden_by_step = {
        "LinkedPair.parallel": preset + ["Spine", "Thin", "Dilation", "Action", "PointScale"],
        "Trial.move": preset + ["Spine", "Thin", "Dilation", "Action", "PointScale", "Parallel"],
        "Trial.exchange": preset + ["Spine", "Thin", "Dilation", "Action", "PointScale"],
        "AxisOrbit.column": preset + ["Spine", "Thin", "Action"],
        "WholeComparison.live": preset + ["Spine", "Thin", "Dilation", "PointScale", "ColumnAccess"],
        "WholeComparison.trial": preset + ["Spine", "Thin", "Dilation", "PointScale", "ColumnAccess"],
        "ReturnsAt.motion": preset + ["Spine", "Thin", "Dilation", "ColumnAccess"],
        "ReturnsAt.address": preset + ["Spine", "Thin", "Dilation", "PointScale", "ColumnAccess"],
        "ReturnsAt.active": preset + ["Spine", "Thin", "Dilation", "ColumnAccess"],
        "ReturnsAt.joint": preset + ["Spine", "Thin", "Dilation", "ColumnAccess"],
        "ReturnsAt.thin": preset + ["Spine", "WeakSite", "Dilation", "ColumnAccess"],
        "ReturnsAt.site": preset + ["Spine", "SameProbes"],
        "ReturnsAt.spine": preset + ["SameProbes"],
        "ReturnsAt.expand": ["Abelian", "Anchor", "Bool", "Datum", "DualTests", "Reflects", "Window"],
        "ReturnsAt.datum": ["Window", "Reflects", "SwapAccess", "WholeComparison", "ReturnsAt.recovered"],
        "orbit_simultaneous": ["Settled", "Cover"],
    }
    for name, banned in forbidden_by_step.items():
        require(not any(n.split(".")[-1] in banned for n in paths[local + name]), name)
    for root in (PROFILE + "supported_total", PROFILE + "total_levels", PROFILE + "total_exists"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 126 and set(independent) == direct and len(pure) == 76, "Arithmetic boundary")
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
    print("PASS  33 definitions, 126 proofs free of Nat, all 141 public theorems replayed")

