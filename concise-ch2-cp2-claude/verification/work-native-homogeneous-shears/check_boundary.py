"""Check exact kernel replay families, mathematical frontiers and reconstruction by shears."""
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


INDEXED = state_names("ShearPath PanelMove Strip FramePath FrameRead FramePin PanelPin LoosePlane")
SIGNALS = state_names("ShearMeasure ShearOpposite ShearQuadrance ShearSpread ShearGraph TransferStop PanelTrack AdmissibleEnd AllEnds")
WHOLE = state_names("MeasuredPlane MeasuredTable SpreadKernel SpreadPartner JointRun JointTest")
PROBE = state_names("panel_balance panel_flat strip_total commutator_path frame_abelian raw_pin panel_abelian allLoops allZero geometric_pin JointTest.active JointTest.tests panel_clock_injective end_width")
PRIMITIVES = state_names("StripProduct StripSum StripDifference StripInverse StripPower StripBit StripBoth StripEither")
DIRECT = state_names("""
strip_product_area
strip_sum_area
strip_difference_area
strip_power_area
shear_arithmetic
balance_along
balance_turn
panel_balance
spread_bootstrap
measured_solution
joint_spread_recovery
measured_symmetry
frame_pin_iff
moved_frame
displaced_iff
origin_const
origin_displaced
tests_raw
raw_iff
shear_decoder
panel_left
panel_right
panel_unfold
panel_open
LoosePlane.emit
geometric_active
geometric_pin
geometric_tests
allLoops
allZero
MeasuredPlane.arithmetic
measured_width
SpreadWidth.unique
joint_marks
track_value
JointTest.column
JointTest.origin
JointTest.labels
joint_datum
joint_measured
spread_kernel
spread_reconstruct
spread_pair
spread_unique
spread_repeat
commutator_path
frame_abelian
frame_cube
frame_exists
LoosePlane.spine
LoosePlane.collapse
loose_of_plane
shear_metric
shear_balance
shear_other_factor
shear_measure
shear_opposite
shear_quadrance
shear_spread
shear_graph
shear_twin
panel_trans
panel_flip
panel_class
shear_class
panel_abelian
panel_pin_iff
ShearPath.area
panel_sound
panel_zero_column
shear_collapsed
panel_flat
frame_zero
displaced_step
raw_pin
raw_tests
LoosePlane.receives
LoosePlane.self
raw_active
ReadsFrame.feedback
observed_origin
observed_at
HomogeneousTest.tests
HomogeneousTest.unit
HomogeneousTest.calibrate
HomogeneousTest.datum
homogeneous_iff
homogeneous_exists
homogeneous_returns
shifted_increment
geometric_frame
measured_iff
MeasuredTable.incidence
measured_frame
measured_datum
measured_exists
measured_coordinates
JointTest.loose
JointRun.emit
JointTest.active
JointTest.tests
panel_product
transferStop_iff
transferStop_exists
strip_diagonal
strip_horizontal
strip_pivot
strip_total
shear_reflect
strip_iff
panel_clock_injective
PanelTrack.width
panel_track_cube
panel_track_iff
PanelTrack.start
PanelTrack.step
PanelTrack.last
PanelTrack.mark
PanelTrack.unique
PanelTrack.powers
panel_track_at
frame_front
frame_rotate
frame_outer
frame_conservation
frame_sound
end_iff
end_width
end_exists
ends_cube
""")
LINKS = {STATE + name: state_names(uses) for name, uses in {
    "panel_abelian": "panel_trans panel_balance panel_left panel_unfold",
    "geometric_pin": "geometric_active allLoops allZero",
    "frame_abelian": "commutator_path",
    "geometric_tests": "geometric_pin panel_abelian",
    "raw_tests": "raw_pin frame_abelian",
    "end_width": "panel_clock_injective transferStop_iff",
    "JointTest.tests": "JointTest.active allLoops allZero panel_abelian",
    "JointTest.labels": "JointTest.tests track_value panel_track_iff panel_abelian transferStop_iff JointTest.origin",
    "joint_datum": "JointTest.labels end_exists",
    "shear_decoder": "antipode_decoder shear_arithmetic shear_graph",
    "spread_bootstrap": "shear_decoder measured_width spread_pair spread_repeat",
    "measured_width": "end_width panel_track_at",
    "joint_spread_recovery": "spread_bootstrap joint_measured",
    "spread_recovery": "spread_bootstrap"
}.items()}
LINKS.update({"spread_report": ["triangle_report", "spread_support", STATE + "joint_spread_recovery"],
              "spread_levels": ["spread_support", "supported_spread"]})
AXIS_LINKS = {"supported_spread": ["all_steps", "internal"]}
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
        "initial": family("initial", INDEXED, 53, "f626ad395f78dccff76a0610c5e065a7380d19a8623e5341621458ce95f35320"),
        "signals": family("signals", SIGNALS, 55, "5e62834a9559bd2cac1639a5a8e33ed0d6dd468677c7e83a03b9d15f1c62ffb2"),
        "whole": family("whole", WHOLE, 81, "b2196594e27c5b7036f2bb624642bda29664a90cf16b89dedbf2726e365525f2"),
        "probe": family("probe", PROBE, 1060, "32fe49c0b8b8e561f565df1e9ccce1674509e6b902baef089bca2d2bc7fdf34a"),
        "definitions": family("definitions", PRIMITIVES, 38, "737ef0af9815b926229776fd7e2c6abfc63f235472b9dfc60de7148231328ea2"),
    }
    for group in ("initial", "signals", "whole", "definitions"):
        blocked = {"Spine", "FactorGeometry", "Anchor", "NormsCentral", "Abelian", "PhaseTests", "AxialPhase",
                   "Generator", "PhaseDatum", "Dual", "DilationTriple", "Inverse", "Cartesian", "Adjoint",
                   "Three", "TwoPhases", "Cover", "Settled", "RadialProbe", "Bool"}
        blocked.update(["Cube", "OriginTests", "RowMeasure", "RowGraph", "TableQuadrance",
                        "TableSpread", "Plus", "Times", "plus", "times", "star", "form",
                        "pairing", "metric", "Transported", "Transport", "KeepsLabels", "EquilateralAt",
                        "TableOne", "Mutual", "TableCentre", "RadialInvariance", "PreservesUnitColumn",
                        "ReproducesColumn", "PhaseImage", "Datum", "DualTests", "PlaneTests"])
        if group != "initial":
            blocked.update(["FrameRead", "FramePath", "FrameTest", "FramePin", "PanelPin"])
        require(not any(n.split(".")[-1] in blocked for n in entries[group]), group)
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 142 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 287 and d["theorem_count"] == 191, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 142, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 9604 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 130, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 3536, "Geometry closure")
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
            "Shear proof replay")

    compare = set()
    geometric = ["Continuity.Cover", "Continuity.Settled", "Basis.SelectedLimits", "Basis.Coverage", "Basis.Basic", "Flow.GraphClosed",
                 "Flow.TableLimits", "Flow.Sample", "Seed.ReachedStep", "Flow.Continuity",
                 "Seed.InitialRows", "Seed.Limits", "Flow.Ready", "Flow.ClosedTable"]
    route_exclusions = {name: geometric for name in DIRECT if name not in compare}
    require(len(route_exclusions) == 130, "Geometric proof set")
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
        "panel_balance": preset + ["Abelian", "Anchor", "Cube"],
        "panel_abelian": preset + ["Anchor", "Cube", "DilationTriple"],
        "frame_abelian": ["Cube", "DilationTriple", "Anchor", "NormsCentral"],
        "geometric_pin": preset + ["Abelian", "Cube", "DilationTriple"],
        "JointTest.active": preset + ["Abelian", "Cube", "DilationTriple", "Anchor"],
        "JointTest.tests": preset + ["Cube", "PhaseImage"],
        "JointTest.labels": preset + ["PhaseImage"],
        "panel_clock_injective": preset + ["Abelian", "Cube"],
        "end_width": preset + ["Cube"],
    }
    for name, banned in forbidden_by_step.items():
        require(not any(n.split(".")[-1] in banned for n in paths[local + name]), name)
    for root in (PROFILE + "supported_spread", local + "spread_closed", local + "spread_recovery"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 130 and set(independent) == direct and len(pure) == 76, "Arithmetic boundary")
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
    print("PASS  31 definitions, 130 proofs free of Nat, all 142 public theorems replayed")

