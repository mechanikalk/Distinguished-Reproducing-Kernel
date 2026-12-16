"""Check exact kernel replay families, mathematical frontiers and coordinate reconstruction."""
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


INDEXED = state_names("ProbeSymmetry RadialInvariance UnitAgreement RayRigidity RigidFrame")
SIGNALS = state_names("UnitReciprocity SeparateOpposites TriangleFrame ResolvesRay ThreeMarks Solo FixedAt")
WHOLE = state_names("PreservesUnitColumn PreservesKernel CalibratedColumn ReproducesColumn CoordinateReading")
PROBE = state_names("unit_normal_iff unit_reciprocity ordered_formula second_formula third_reading phase_skew triangle_abelian cubes_central cube_motion right_pairing left_bridge rigid_abelian invariant_agreement agreement_abelian invariance_iff column_invariance signed_invariance signed_transport_iff")
PRIMITIVES = state_names("ReadPlus ReadTimes FromLabel ScaledOffset TableCoordinates")
DIRECT = state_names("""
Cartesian.radial Cartesian.single blind_flip blind_skew blind_anticommute
blind_zero phase_skew coordinate_bootstrap coordinate_iff coordinate_pair
agreement_skew agreement_abelian invariance_iff agreement_iff rigid_frame_iff
invariant_datum invariant_phase Cartesian.conjugate Cartesian.trace Cartesian.rotate
Cartesian.components Cartesian.unique cubes_successive cubes_central cube_motion_axis
cube_motion read_offsets decode_cartesian table_coordinates HalfTrace.remainder
skew_coordinate cartesian_exists cartesian_point coordinate_reading coordinate_solution
coordinate_datum solution_plane coordinate_agreement coordinate_fold solo_arithmetic
solo_iff solo_mirror solo_stabilizer formula_clear formula_complement
ordered_formula first_formula abelian_invariance invariant_agreement agreement_units
column_of_kernel column_central column_invariance invariant_kernel column_iff
kernel_invariance_iff signed_invariance Cartesian.product_central Cartesian.product_norms Cartesian.product
Cartesian.plus_iff Cartesian.times_iff Cartesian.phase_square Cartesian.fixed_remainder Cartesian.middle
Cartesian.last Cartesian.mul_central Cartesian.mul CartesianSum.single CartesianProduct.single
Cartesian.add Cartesian.sum left_bridge left_transport radial_transport
left_isometry probe_symmetry_iff probe_form_iff probe_graph Cartesian.inverse
Cartesian.norm_origin Cartesian.inverse_iff Cartesian.norm_laws CartesianInverse.single Cartesian.neg_component
Cartesian.inverse_central CartesianNorm.single Cartesian.norm_value Cartesian.norm_zero Cartesian.norm_central
Cartesian.norm flip_label_cancel flip_label_exists opposite_label compact_label
signed_transport_iff opposite_compact coordinate_plane plane_frame_iff origin_transfer
second_formula cartesian_formula range_squares label_square label_fixed
range_equations origin_range spread_range quadrance_range read_plus
read_times from_label offset_unique column_value column_exact
transfer_column reproduces_datum returns_kernel symmetry_existence RightScale.axis
right_pairing right_transport right_isometry rigid_rotation rigid_units
rigid_abelian rigid_frame triangle_abelian frame_iff frame_resolves
frame_phase frames_iff trace_match shifted_marks three_distinguish
resolves_opposites fixed_axis fixed_coefficient fixed_labels triangle_rigid
third_product third_metric third_label third_reading bisect_scalar
bisect_unique trace_exists HalfTrace.unique HalfTrace.fixed normal_mixed
unit_reciprocity unit_normal_iff
""")
LINKS = {
    STATE + k: state_names(v) for k, v in {
        "agreement_abelian": "agreement_units agreement_skew mixed_centre left_bridge right_pairing",
        "invariance_iff": "invariant_agreement agreement_abelian abelian_invariance",
        "signed_invariance": "column_invariance column_central cube_motion_axis cubes_central signed_transport_iff invariance_iff",
        "reproduces_datum": "column_exact transfer_column column_invariance invariant_datum",
        "rigid_abelian": "rigid_rotation rigid_units left_bridge right_pairing",
        "triangle_abelian": "phase_skew blind_zero unit_reciprocity normal_mixed",
        "cartesian_formula": "ordered_formula second_formula Cartesian.components",
        "table_coordinates": "cartesian_formula read_offsets from_label offset_unique cartesian_exists",
        "coordinate_plane": "table_coordinates fixed_axis solo_arithmetic label_square Cartesian.norm_laws Cartesian.times_iff Cartesian.plus_iff",
        "coordinate_bootstrap": "coordinate_plane invariant_phase invariant_kernel reproduces_datum",
        "coordinate_fold": "coordinate_agreement coordinate_plane returns_kernel",
        "triangle_recovery": "coordinate_bootstrap invariant_kernel",
    }.items()
}
LINKS.update({
    "coordinate_support": [STATE + "coordinate_bootstrap", "continuity_report", "Continuity.generator_basis"],
    "triangle_support": ["coordinate_support", "supported_triangle"],
    "triangle_report": ["axial_report", "coordinate_support", STATE+"coordinate_fold"],
})
AXIS_LINKS = {"supported_triangle": ["all_steps", "internal"]}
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
        "initial": family("initial", INDEXED, 33, "d363e5cbdc5010fd8e82de6e850b283acc4268a00393f7d644339b1510465ab5"),
        "signals": family("signals", SIGNALS, 32, "b8fcb262b15f0c8e316a4d79947994d87029e451d9685ee48b5f223e7e84265d"),
        "whole": family("whole", WHOLE, 80, "b26dd49e1fcb5df15c6cfc6984222ef1eca6251138b4285da3d95228519004ca"),
        "probe": family("probe", PROBE, 1200, "70ef731a2834406d101bd4b68d33346d77836d938b7380c0a6576bbe9b92d975"),
        "definitions": family("definitions", PRIMITIVES, 41, "82971711e7dff5bd085f802151e04d64011f96c303e7866331aebbf1fb3986f6"),
    }
    for group in ("initial", "signals", "whole", "definitions"):
        blocked = {"Spine", "FactorGeometry", "Anchor", "NormsCentral", "Abelian", "PhaseTests", "AxialPhase",
                   "Generator", "PhaseDatum", "Dual", "DilationTriple", "Inverse", "Cartesian", "Adjoint",
                   "Three", "TwoPhases", "Cover", "Settled", "RadialProbe", "Bool"}
        if group != "whole":
            blocked.update(["Cube", "OriginTests", "RowMeasure", "RowGraph", "TableQuadrance", "TableSpread"])
        if group in ("initial", "signals"):
            blocked.update(["Plus", "Times", "plus", "times", "star", "form", "pairing", "metric", "Transported"])
        if group == "initial":
            blocked.update(["Transport", "KeepsLabels", "EquilateralAt", "TableOne", "Mutual", "TableCentre"])
        require(not any(n.split(".")[-1] in blocked for n in entries[group]), group)
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 165 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 283 and d["theorem_count"] == 212, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 165, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 9404 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 152, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 3896, "Geometry closure")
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
    require(len(route_exclusions) == 152, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    local = PROFILE + "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State."
    require(set(PROBE) <= set(DIRECT), "Early proofs")
    forbidden_by_step = {
        "unit_reciprocity": ["Abelian", "AxialPhase", "PhaseImage", "RadialLabels"],
        "phase_skew": ["Abelian", "NormsCentral", "SymmetricLabels", "UnitReciprocity"],
        "ordered_formula": ["Abelian", "NormsCentral", "AxialPhase"],
        "second_formula": ["Abelian", "NormsCentral", "AxialPhase"],
        "triangle_abelian": ["Generator", "DilationTriple", "RadialProbe", "TwoPhases", "PhaseTests"],
        "rigid_abelian": ["Generator", "DilationTriple", "RadialProbe", "TwoPhases", "NormsCentral", "RowGraph"],
        "invariance_iff": ["UnitReciprocity", "PhaseImage", "TwoPhases", "RadialProbe", "DilationTriple", "AxialPhase", "Datum"],
        "column_invariance": ["Abelian", "NormsCentral", "AxialPhase", "Datum", "PhaseTests", "DilationTriple", "TwoPhases"],
        "signed_invariance": ["Datum", "DilationTriple", "PhaseTests", "TwoPhases", "Generator", "CubeInjective"],
        "cartesian_formula": ["PhaseTests", "Generator", "TableCoordinates", "TablePhase", "TwoPhases"],
        "table_coordinates": ["PhaseTests", "Generator", "TablePhase", "TwoPhases", "RadialProbe"],
    }
    for name, banned in forbidden_by_step.items():
        require(not any(n.split(".")[-1] in banned for n in paths[local + name]), name)
    for root in (PROFILE + "supported_triangle", local + "triangle_closed", local + "triangle_recovery"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 152 and set(independent) == direct and len(pure) == 59, "Arithmetic boundary")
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
    print("PASS  22 definitions, 152 proofs free of Nat, all 165 public theorems replayed")

