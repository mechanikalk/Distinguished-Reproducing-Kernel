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


INDEXED = state_names("PencilColumn PencilStable PencilPath PencilPanel PencilTrack PencilRule Consequence PencilFixed PencilCandidate PencilCore")
SIGNALS = state_names("Returned PencilResidual PencilMeasure Reconstruction")
WHOLE = state_names("DrawAdd DrawSubtract DrawMultiply DrawIterate DrawBit DrawBoth DrawEither DrawRead DrawReciprocal DrawValues DrawTest DrawMark")
PROBE = state_names("pencil_column pencil_track pencil_rule consequence_slide PencilFixed.spine pencil_candidate_iff drawn_multiply drawn_iterate draw_truth_at draw_identities")
PRIMITIVES = state_names("DrawLaws DrawUnique DrawTotal DrawTruth DrawIdentities TableDrawings PencilOutput")
DIRECT = """
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.drawn_add
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.drawn_subtract
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.drawn_multiply
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.drawn_iterate
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.drawn_bit
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.drawn_both
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.drawn_either
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_candidate_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_candidate_exists
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_core_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.draw_axis
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.draw_mark
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.matches_drawings
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.draw_laws
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_residual
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_measure
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_detect
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_reading
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_values
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_column
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_stable
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_path
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_panel
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_track
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_rule
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.consequence_iff
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.draw_read
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.draw_reciprocal
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.draw_test
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_core_fixed
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.core_from_incidence
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reconstruct_table
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PencilFixed.reconstruct
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.common_measure
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_output
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PencilFixed.arithmetic
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PencilFixed.core
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_core_output
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_only
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.consequence_slide
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PencilFixed.spine
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PencilFixed.founded
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Founded.pencil
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_founded
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_datum
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.pencil_least
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PencilFixed.necessary
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.draw_unique
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.draw_total
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.draw_at_marks
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.drawn_truth_pair
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.draw_truth_at
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.draw_truth
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.draw_identities
OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.table_drawings
""".split()
LINKS = {STATE + name: state_names(uses) for name, uses in {
    "PencilFixed.founded": "PencilFixed.spine consequence_slide consequence_iff pencil_rule pencil_track pencil_column",
    "pencil_candidate_iff": "pencil_track pencil_path pencil_column WeakSite.active",
    "pencil_datum": "pencil_founded founded_iff",
    "pencil_core_fixed": "pencil_core_iff pencil_candidate_exists necessary_renew",
    "pencil_values": "pencil_residual point_shift projected_laws drawn_add",
    "drawn_iterate": "drawn_add drawn_multiply point_shift centre_mul",
    "draw_truth": "draw_truth_at drawn_truth_pair draw_at_marks pencil_reading",
    "draw_total": "draw_unique matches_drawings draw_mark draw_axis",
    "draw_laws": "matches_drawings",
    "draw_identities": "draw_test draw_at_marks",
    "matches_drawings": "draw_read pencil_reading projection_decoder drawn_iterate drawn_both drawn_either drawn_subtract",
    "reconstruct_table": "core_from_incidence feedback_unique pencil_core_fixed pencil_detect",
    "common_measure": "PencilFixed.reconstruct reconstruct_table",
    "PencilFixed.arithmetic": "pencil_output table_drawings draw_laws draw_total draw_truth draw_identities pencil_values reconstruct_table PencilFixed.founded",
    "pencil_core_output": "pencil_output pencil_core_fixed pencil_candidate_exists",
    "pencil_only": "pencil_values matches_drawings",
    "PencilFixed.core": "pencil_core_iff PencilFixed.necessary"
}.items()}
LINKS.update({"pencil_report": ["role_report", "pencil_of_role", STATE+"common_measure", STATE+"PencilFixed.arithmetic"],
              "pencil_levels": ["role_levels",STATE+"pencil_candidate_iff","supported_pencil"],
              "pencil_read": ["roleBook_read","pencil_of_role"], "pencil_exists": ["role_exists", "supported_pencil"]})
AXIS_LINKS = {"supported_pencil": ["all_steps", "internal"]}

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
        "initial": family("initial", INDEXED, 79, "0b86b4e4f6bac1506c795a87bdcd729f90d2fc5ddfda632cd27f1ea2e1405082"),
        "signals": family("signals", SIGNALS, 85, "d8f111b9c26a0f49fb327454a8f35ae2bee88ae5fbfff079fb7abe1045d56907"),
        "whole": family("whole", WHOLE, 45, "97c9f8171940426661408b4cd0fc53bd834cb5830bf32b33476c7840ba49d80e"),
        "probe": family("probe", PROBE, 2281, "f84813c2ef35da9c842a442e0a8e383dd807f97f642a57465a28001a52a53571"),
        "definitions": family("definitions", PRIMITIVES, 105, "12df4422dea3d5c6759c14ff6f1c9a3fa0330b70276123c2409a77e1bd941cfc"),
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
                        "PositiveTrack", "PreservesProbes", "Confirm", "Feedback", "CommonReturn", "Renew", "ProbeSymmetry", "quadrance", "spread", "Residual", "IntrinsicSum", "ProbeSum", "ProjectiveScale", "ProjectivePlus", "ProjectiveTimes",
                        "ShiftAdd", "CentreMul", "ShearTest", "AlongColumn", "RowGraph", "ShearMeasure",
                        "StepTable", "Derives", "Alternative", "Founded", "ProjectionTable", "TableMetric",
                        "GraphKernel", "ReadAntipode", "DualTests", "PanelTrack", "exponent", "Bit", "bit",
                        "minus", "both", "either", "Inverse", "StripSum", "StripProduct", "StripPower"])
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
    require(len(names) == len(d["constructive"]) == 68 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 133 and d["theorem_count"] == 84, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 68, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 10036 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 55, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 4021, "Geometry closure")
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
    require(len(route_exclusions) == 55, "Geometric proof set")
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

        "consequence_slide": preset + ["IntrinsicSum", "ProbeSum", "Abelian", "Spine", "IncidenceSite"],
        "PencilFixed.spine": preset + ["Abelian", "DualTests", "Founded", "Exhaustion", "PanelTrack"],
        "pencil_column": preset + ["Abelian", "Exhaustion", "DualTests"],
        "pencil_rule": preset + ["Abelian", "Exhaustion", "DualTests"],
        "drawn_iterate": preset + ["Abelian", "Exhaustion", "DualTests"],
        "draw_truth_at": preset + ["Abelian", "Exhaustion", "DualTests", "Bool"],
        "PencilFixed.founded": preset + ["Abelian", "Exhaustion", "DualTests"],
    }
    for name, banned in forbidden_by_step.items():
        require(not any(n.split(".")[-1] in banned for n in paths[local + name]), name)
    for root in (PROFILE + "supported_pencil", PROFILE + "pencil_levels", PROFILE + "pencil_exists"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 55 and set(independent) == direct and len(pure) == 25, "Arithmetic boundary")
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
    print("PASS  33 definitions, 55 proofs free of Nat, all 68 public theorems replayed")

