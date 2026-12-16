"""Verify the incidence tests, norm comparison, signed inequalities and membership dependencies."""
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


INDEXED = state_names("UnitInterior Beyond ContactUnit UnitExterior UnitCoverage SameRegion")
DIRECT = state_names("""
norm_test
compact_ratio
unit_placement
project_rows
project_turn
project_contact
project_beyond
project_inside
project_regions
regions_agree
regions_transport
unit_laws
graph_regions
WholeComparison.regions
WholeComparison.reply_regions
unit_output_witness
exterior_unit_flip
exterior_gap
exterior_live
exterior_contact
beyond_iff
hyperbolic_remainder
hyperbolic_identity
hyperbolic_terms
hyperbolic_estimate
hyperbolic_gap
hyperbolic_equal
projection_shift
projection_distinct
projection_pythagoras
diagonal_live
unit_interior_iff
square_remove
hyperbolic_order
hyperbolic_equal_unit
interior_factor
hyperbolic_detect
hyperbolic_reading
hyperbolic_from
norm_refl
norm_equal
norm_strict
norm_antisymm
norm_trans
norm_add_iff
norm_mul
norm_mul_iff
unit_central
unit_square
unit_boundary
unit_less
unit_ge
unit_greater
unit_no_contact
unit_separate
unit_origin
unit_coverage_iff
""")
LINKS = {STATE + name: state_names(uses) for name, uses in {
    "norm_test": "diagonal_square perpendicular_square",
    "compact_ratio": "square_sum square_inverse",
    "unit_placement": "compact_ratio norm_test unit_less unit_ge unit_boundary unit_greater norm_mul_iff",
    "project_rows": "",
    "project_turn": "Across across_parallel project_rows",
    "project_contact": "project_turn",
    "project_beyond": "project_contact project_turn",
    "project_inside": "project_contact project_rows",
    "project_regions": "project_beyond project_inside project_contact",
    "regions_agree": "project_regions",
    "regions_transport": "project_regions Transport.links",
    "unit_laws": "unit_coverage_iff unit_origin unit_placement hyperbolic_from hyperbolic_reading pole_incidence",
    "graph_regions": "unit_laws pencil_detect move_tests",
    "WholeComparison.regions": "WholeComparison.paired unit_laws graph_regions regions_agree",
    "WholeComparison.reply_regions": "WholeComparison.fold WholeComparison.regions",
    "unit_output_witness": "WholeComparison.regions",
    "exterior_unit_flip": "",
    "exterior_gap": "gap_project pole_cross exterior_unit_flip",
    "exterior_live": "",
    "exterior_contact": "exterior_unit_flip square_product perpendicular_square exterior_live",
    "beyond_iff": "exterior_gap exterior_contact",
    "hyperbolic_remainder": "add_chain",
    "hyperbolic_identity": "add_chain",
    "hyperbolic_terms": "hyperbolic_identity hyperbolic_remainder",
    "hyperbolic_estimate": "hyperbolic_terms unit_interior_iff square_product diagonal_null",
    "hyperbolic_gap": "hyperbolic_estimate",
    "hyperbolic_equal": "hyperbolic_estimate",
    "projection_shift": "by_slides square_zero_flip",
    "projection_distinct": "sum_laws",
    "projection_pythagoras": "add_first add_second",
    "diagonal_live": "diagonal_null",
    "unit_interior_iff": "projection_shift projection_distinct projection_pythagoras diagonal_live diagonal_square perpendicular_square",
    "square_remove": "square_inverse square_product",
    "hyperbolic_order": "norm_mul_iff",
    "hyperbolic_equal_unit": "norm_equal",
    "interior_factor": "unit_interior_iff",
    "hyperbolic_detect": "square_remove hyperbolic_order interior_factor",
    "hyperbolic_reading": "hyperbolic_detect hyperbolic_estimate hyperbolic_equal_unit norm_add_iff read_gram",
    "hyperbolic_from": "hyperbolic_reading signed_domains",
    "norm_refl": "",
    "norm_equal": "",
    "norm_strict": "norm_equal",
    "norm_antisymm": "norm_equal",
    "norm_trans": "square_sum",
    "norm_add_iff": "add_chain",
    "norm_mul": "square_product",
    "norm_mul_iff": "norm_mul square_inverse",
    "unit_central": "NormsCentral",
    "unit_square": "",
    "unit_boundary": "pole_pair",
    "unit_less": "unit_interior_iff norm_strict",
    "unit_ge": "exterior_gap exterior_contact",
    "unit_greater": "unit_ge unit_boundary",
    "unit_no_contact": "unit_interior_iff pole_zero",
    "unit_separate": "unit_less norm_antisymm exterior_gap",
    "unit_origin": "unit_less unit_square",
    "unit_coverage_iff": "unit_less unit_greater norm_mul_iff perpendicular_square square_inverse square_product",
}.items()}
LINKS[STATE + "compact_ratio"].append("OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.base_spread")
LINKS[STATE + "project_rows"].append("Bridge.edge")
LINKS[STATE + "exterior_unit_flip"].append("OrbitPlane.Polar.pair_hermitian")
LINKS[STATE + "exterior_unit_flip"].append("OrbitPlane.Polar.adjoint_unit")
LINKS[STATE + "exterior_live"].append("OrbitPlane.Polar.anisotropic")
LINKS[STATE + "hyperbolic_estimate"].append("OrbitPlane.Polar.anisotropic")
LINKS[STATE + "projection_shift"].append("OrbitPlane.Polar.Reproduction.silent_pair")
LINKS[STATE + "diagonal_live"].append("OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.origin_pair")
LINKS[STATE + "norm_refl"].append("OrbitPlane.Polar.adjoint_zero")
LINKS[STATE + "norm_equal"].append("OrbitPlane.Spine")
LINKS[STATE + "norm_antisymm"].append("OrbitPlane.Polar.anisotropic")
LINKS[STATE + "unit_square"].append("OrbitPlane.Polar.adjoint_unit")
LINKS["unit_realization"] = ["paired_witness", STATE + "unit_laws", STATE + "WholeComparison.regions", STATE + "unit_output_witness"]
LINKS["unit_report"] = ["paired_report", "unit_realization", STATE + "regions_transport"]
LINKS["unit_justified"] = ["unit_report"]
LINKS["unit_membership"] = ["unit_justified", "paired_membership"]
LINKS["unit_read"] = ["unit_membership"]
LINKS["unit_recovered"] = ["unit_read"]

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
    initial = family("initial", INDEXED, 28, "54058130b8cbf04d52bdde7f6c20fd88661e7f660ff8d01e1f04f84dba5dfb2c")
    expected = set("""And Eq Exists False Iff Not Or And.intro Eq.refl Exists.intro Iff.intro Or.inl Or.inr
    Concise.NativeIncidencePlane.Origin Concise.NativeIncidencePlane.Radial Concise.NativeIncidencePlane.Same""".split())
    expected.add(BOOK + "SameRow")
    expected.update(PROFILE + n for n in ("Generation.Parallel", "Generation.Parallel.mk"))
    expected.update(PROFILE + STATE + n for n in ("Turn", "HalfTurn", "OppositeContact"))
    expected.update(PROFILE + n for n in INDEXED)
    require(set(initial) == expected, "Region definition dependencies")
    return dict(initial=initial)


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 63 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 80 and d["theorem_count"] == 63, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 63, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 10475 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 57, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 4551, "Geometry closure")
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
    geometric = ["Continuity.Cover", "Continuity.Settled", "Basis.SelectedLimits", "Basis.Coverage", "Basis.Basic", "Flow.GraphClosed",
                 "Flow.TableLimits", "Flow.Sample", "Seed.ReachedStep", "Flow.Continuity",
                 "Seed.InitialRows", "Seed.Limits", "Flow.Ready", "Flow.ClosedTable"]
    require({name for name in DIRECT if any(PROFILE + p in paths[PROFILE + name] for p in geometric)}
            == set(), "Coverage and settling frontier")
    route_exclusions = {name: geometric for name in DIRECT}
    require(len(route_exclusions) == 57, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    raw_exclusions = """Trial Scan Datum WholeComparison Bool Nat IntrinsicSum PointScale ProjectiveScale Plus
        Times metric Returned OrbitMeasure Dilation NormTest SquareValue NormBelow Spine Anchor""".split()
    forbidden_by_step = {"initial": raw_exclusions, "project_regions": raw_exclusions,
                         "regions_transport": raw_exclusions}
    for key, count in (("initial", 28), ("project_regions", 74), ("regions_transport", 91)):
        members = families[key] if key == "initial" else paths[PROFILE + STATE + key]
        require(len(members) == count and not any(
            n.split(".")[-1] in raw_exclusions for n in members), key)
    for key in ("unit_interior_iff", "beyond_iff", "unit_placement", "hyperbolic_estimate",
                "hyperbolic_reading", "hyperbolic_from", "norm_antisymm"):
        blocked = ["UnitCoverage", "NormComparison", "Datum", "WholeComparison", "Trial"]
        forbidden_by_step[key] = blocked
        require(not any(n.split(".")[-1] in blocked for n in paths[PROFILE + STATE + key]), key)
    from checkpoint import check_kernel
    runs = read(W / "kernel-replay.json")
    counts = {k: dict(roots=len(v["roots"]), submitted=len(v["submitted"]),
                      extra_recursors=len(v["generated_recursors"])) for k, v in runs.items()}
    check_kernel(d, dict(public_theorems=len(names), empty_kernel_replay=counts), dict(families=families))
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 57 and set(independent) == direct and len(pure) == 36, "Arithmetic boundary")
    return dict(status="passed", families=families, route_exclusions=route_exclusions,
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
    print("PASS  6 definitions, 57 proofs free of Nat, all 63 public theorems replayed")

