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


INDEXED = state_names("Hits MatchesAll Links Swing Window Variation Rereading Reply Reflects")
SIGNALS = state_names("ColumnAccess SwapAccess")
WHOLE = state_names("Finished RunTo SightRule SightRead")
PROBE = state_names("MatchesAll.live MatchesAll.member MatchesAll.same MatchesAll.propositions Reflects.live Reflects.window Reflects.motion Reflects.joint Reflects.incidence Reflects.thin Reflects.site Reflects.spine")
PRIMITIVES = state_names("WholeSpread WholeQuadrance WholeMeasure UnmarkedOutput")
DIRECT = """
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_links
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.links_tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.links_swing
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_window
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Window.marks
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Window.upright
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Window.reframe
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Window.tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.congr
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.fold
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.cells
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reflects_propositions
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_access
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnAccess.unit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnAccess.collapse
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnAccess.active
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnAccess.read
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnAccess.low
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnAccess.pin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnAccess.identify
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_centred_local
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.column_centred
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.dilation_reach
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.swap_access
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.probe_hit_row
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.access_exchange
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.expands
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.edges
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.order
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.observed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.tests
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.datum
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.marks
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.draw
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.all
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Variation.symm
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.variation_self
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.motion
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.roles
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.joint
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.admits
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.incidence
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.rows
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.thin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_offset
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_separated
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_fixed_source
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_settled
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.twin_mobile
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_limit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.graphs
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.measure
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.arithmetic
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.whole_unique
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.recovered
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.links_swap
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Transport.links
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Window.live
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reply_seed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.live
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.window
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.read
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.repeat
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.propositions
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Window.datum
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_read
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_variation
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_substitute
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_reply
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_reflects
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reflects_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.window_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.run_to_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_rule
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_read
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_run
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_entry
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.run_persists
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ColumnAccess.anchor
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Window.active
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Window.sweep
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Window.site
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.site
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.spine
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reflects.derivation
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_candidate
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_geometry_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MatchesAll.same
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MatchesAll.member
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MatchesAll.live
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MatchesAll.propositions
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.matches_all_of_same
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_symmetry_twin
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.twin_sight_motion
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_symmetry_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_simultaneous
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.twin_sight_phase
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.twin_sight_cover
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_row_graph
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_moved_axis
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.sight_transport_twin
""".split()
LINKS = {STATE + name: state_names(uses) for name, uses in {
    "Reflects.window": "Reflects.live MatchesAll.live MatchesAll.member",
    "Reflects.motion": "Reflects.repeat Reflects.read MatchesAll.same",
    "Reflects.joint": "Transport.links Reflects.motion",
    "Reflects.incidence": "Reflects.roles Reflects.admits",
    "Reflects.thin": "run_persists sight_run Reflects.rows",
    "Reflects.site": "Reflects.thin Reflects.joint Window.site access_exchange column_centred_local ColumnAccess.anchor",
    "Reflects.spine": "Reflects.site Window.active sight_entry",
    "Reflects.order": "Reflects.expands Reflects.spine Reflects.derivation rule_fixed",
    "Reflects.datum": "Reflects.order Reflects.observed derivation_scan",
    "Reflects.draw": "pencil_output Reflects.datum Reflects.tests",
    "reflects_iff": "datum_reflects Window.datum Reflects.datum datum_reply datum_substitute datum_variation Window.reframe",
    "Reflects.fold": "Reflects.congr MatchesAll.member MatchesAll.same",
    "reflects_propositions": "Reflects.propositions MatchesAll.propositions",
    "Reflects.graphs": "Reflects.marks pencil_values",
    "Reflects.arithmetic": "Reflects.measure Reflects.graphs Reflects.draw Reflects.congr matches_drawings draw_unique draw_total draw_laws draw_identities draw_truth reconstruct_table",
    "Reflects.recovered": "Reflects.fold Reflects.arithmetic",
    "whole_unique": "Reflects.arithmetic",
    "sight_candidate": "Reflects.datum datum_reflects renew_datum",
    "sight_geometry_iff": "sight_candidate twin_sight_cover sight_limit pencil_candidate_exists",
    "sight_limit": "sight_settled sight_offset sight_separated twin_mobile",
    "sight_simultaneous": "sight_symmetry_twin twin_sight_motion"
}.items()}
LINKS.update({"sight_report": ["pencil_report", "sight_of_pencil", STATE+"whole_unique", STATE+"Reflects.recovered", STATE+"reflects_propositions", STATE+"reflects_iff"],
              "sight_levels": ["pencil_levels",STATE+"sight_support_levels","supported_sight"],
              "sight_read": ["pencilBook_read","sight_of_pencil"], "sight_exists": ["pencil_exists", "supported_sight",STATE+"sight_support_exists"]})
AXIS_LINKS = {"supported_sight": ["all_steps", "internal"]}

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
        "initial": family("initial", INDEXED, 76, "0b3a55c5454d76a40e0f0da54cb7a69d957d8c4962eb261fca60ccf168b0a843"),
        "signals": family("signals", SIGNALS, 27, "b33f4dc720b3b3cec644e1f48e966089f62a5cdb50e8b0211219764f22467bc1"),
        "whole": family("whole", WHOLE, 59, "334cd64e5a3b17fee7f2e9d3c84e8429c72b7259164d203b233780b8a4c2edb2"),
        "probe": family("probe", PROBE, 403, "cb7a77e0362432dd3541bb65179bdbaaae222d390efd352c7fd9e1430dc546bd"),
        "definitions": family("definitions", PRIMITIVES, 123, "d1ccc090b5f99bba4bc4f755a184cb0804eb1c51fda12988d3e77439d2b89a87"),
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
        if group in ("initial", "signals", "definitions"):
            require(PROFILE + STATE + "ProbeSymmetry" in entries[group], "Probe exchange is explicit")
        if group in ("initial", "signals", "whole"):
            blocked.update(["WeakSite", "ExchangeAxes", "Thin", "CentredReading", "Participation", "Reconstruction", "TableDrawings", "Abelian", "PencilSite"])
        if group == "initial":
            blocked.update(["TableOne", "TableCentre", "Detected", "DrawRead", "Returned", "PencilResidual"])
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
    require(len(names) == len(d["constructive"]) == 116 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 170 and d["theorem_count"] == 126, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 116, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 10195 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 101, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 4427, "Geometry closure")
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

    compare = set(state_names("sight_fixed_source sight_settled sight_limit sight_geometry_iff twin_sight_cover"))
    geometric = ["Continuity.Cover", "Continuity.Settled", "Basis.SelectedLimits", "Basis.Coverage", "Basis.Basic", "Flow.GraphClosed",
                 "Flow.TableLimits", "Flow.Sample", "Seed.ReachedStep", "Flow.Continuity",
                 "Seed.InitialRows", "Seed.Limits", "Flow.Ready", "Flow.ClosedTable"]
    require({name for name in DIRECT if any(PROFILE + p in paths[PROFILE + name] for p in geometric)}
            == compare, "Coverage and settling frontier")
    route_exclusions = {name: geometric for name in DIRECT if name not in compare}
    require(len(route_exclusions) == 96, "Geometric proof set")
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

        "Reflects.live": preset + ["Spine", "DualTests", "Thin", "Three", "Bool", "Abelian"],
        "Reflects.window": preset + ["Spine", "DualTests", "Thin", "Three", "Bool", "Abelian"],
        "Reflects.motion": preset + ["Spine", "DualTests", "Thin", "Abelian"],
        "Reflects.joint": preset + ["Spine", "DualTests", "Thin", "Abelian"],
        "Reflects.incidence": preset + ["Spine", "DualTests", "Thin", "Abelian"],
        "Reflects.thin": preset + ["Spine", "DualTests", "WeakSite", "Abelian"],
        "Reflects.site": preset + ["Spine", "DualTests", "Abelian"],
        "Reflects.spine": preset + ["DualTests", "Abelian"],
        "column_centred_local": preset + ["Spine", "DualTests", "Thin", "Abelian", "ExchangeAxes"],
        "access_exchange": preset + ["Spine", "DualTests", "Thin", "Abelian"],
        "sight_offset": ["Settled", "Cover"],
        "sight_simultaneous": ["Settled", "Cover", "PhaseImage"],
    }
    for name, banned in forbidden_by_step.items():
        require(not any(n.split(".")[-1] in banned for n in paths[local + name]), name)
    for root in (PROFILE + "supported_sight", PROFILE + "sight_levels", PROFILE + "sight_exists"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 101 and set(independent) == direct and len(pure) == 56, "Arithmetic boundary")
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
    print("PASS  19 definitions, 101 proofs free of Nat, all 116 public theorems replayed")

