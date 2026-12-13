"""Check directional spread, side laws, signed constructions and the return to membership."""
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


INDEXED = state_names("RayReading RaySpread SideQuadrance VertexReading PerpendicularSum ScaledProduct SideGap SideAdd SideMul RayRatio")
DIRECT = state_names("""
ray_balance
ray_live
ray_flip
ray_single
ray_quotient
ray_interval
ray_compact_iff
ray_change
perpendicular_sum
ray_scaled
scaled_product
ray_difference_add
ray_difference_mul
ray_finite
ray_norm_iff
ray_side_iff
ray_real_iff
ray_below_iff
ray_from_norm
ray_from_compact
ray_ratio
ray_arithmetic
ray_first
ray_remainder
ray_spread_law
vertex_spread_law
ray_geometry
WholeComparison.rays
WholeComparison.reply_rays
ray_return
side_reverse
vertex_pythagoras
ray_shear
ray_triangle
ray_reverse_turn
ray_reverse
ray_reverse_radial
ray_same
ray_zero_iff
side_read
side_unique
side_zero
side_norm
side_gap
side_fixed
side_present
side_build_sum
side_build_product
side_add
side_mul
ray_equivalent
table_read_unit
table_ray
table_side
table_vertex
ray_total
ray_domain
ray_range
ray_perpendicular
vertex_domain
vertex_read
vertex_single
vertex_origin
ray_zero_scale
ray_aligned
ray_radial_iff
ray_radial_on_axis
ray_radial_stable
""")
LINKS = {STATE + name: state_names(uses) for name, uses in {
    "ray_balance": "",
    "ray_live": "diagonal_live live_factors",
    "ray_flip": "RayReading",
    "ray_single": "ray_balance",
    "ray_quotient": "norm_square_fixed square_remove unit_central",
    "ray_interval": "norm_equal norm_square_fixed perpendicular_square ray_balance ray_from_norm ray_quotient ray_range square_zero_flip unit_square",
    "ray_compact_iff": "compact_ratio norm_compact perpendicular_square ray_from_compact ray_interval ray_quotient unit_central",
    "ray_change": "diagonal_live live_factors mul_chain ray_balance ray_live scale_pairing_left square_combine unit_central",
    "perpendicular_sum": "diagonal_square perpendicular_square projection_pythagoras sum_full",
    "ray_scaled": "mul_chain scale_pairing_left square_scale",
    "scaled_product": "diagonal_square perpendicular_square ray_scaled scale_full square_scale",
    "ray_difference_add": "",
    "ray_difference_mul": "add_chain",
    "ray_finite": "norm_equal",
    "ray_norm_iff": "compact_ratio dilation_order matches_drawings norm_draw perpendicular_square ray_finite ray_from_compact ray_range signed_domains square_remove table_ray unit_central",
    "ray_side_iff": "norm_draw perpendicular_square ray_norm_iff side_norm sum_laws table_side",
    "ray_real_iff": "ray_norm_iff",
    "ray_below_iff": "ray_norm_iff",
    "ray_from_norm": "add_first add_second live_factors perpendicular_square projection_pythagoras ray_balance square_zero_flip sum_full",
    "ray_from_compact": "compact_ratio diagonal_square norm_compact ray_from_norm unit_central",
    "ray_ratio": "compact_ratio perpendicular_square ray_from_compact scaled_product signed_domains unit_central",
    "ray_arithmetic": "dilation_order matches_drawings norm_arithmetic norm_draw norm_draw_real ray_below_iff ray_norm_iff ray_ratio ray_real_iff ray_side_iff side_add side_mul side_present table_ray table_side table_vertex",
    "ray_first": "RayReading",
    "ray_remainder": "ray_balance",
    "ray_spread_law": "diagonal_live ray_first ray_live ray_remainder ray_shear",
    "vertex_spread_law": "ray_change ray_live ray_reverse ray_spread_law ray_triangle side_read",
    "ray_geometry": "dilation_order ray_change ray_compact_iff ray_domain ray_flip ray_perpendicular ray_single ray_zero_iff side_reverse side_unique side_zero vertex_domain vertex_pythagoras vertex_single vertex_spread_law",
    "WholeComparison.rays": "WholeComparison WholeComparison.ratios links_tests orbit_measure_at ray_arithmetic ray_geometry",
    "WholeComparison.reply_rays": "WholeComparison WholeComparison.rays",
    "ray_return": "WholeComparison.rays datum_full links_tests move_tests ray_arithmetic ray_geometry",
    "side_reverse": "gap_displace half_iff negate_pairing ray_reverse_turn side_read",
    "vertex_pythagoras": "norm_equal projection_pythagoras ray_perpendicular ray_reverse_turn ray_triangle side_read side_reverse turn_pair",
    "ray_shear": "add_chain add_first add_second",
    "ray_triangle": "sum_laws",
    "ray_reverse_turn": "half_iff ray_triangle sum_laws",
    "ray_reverse": "half_iff half_turn ray_reverse_turn sum_laws total_aligned",
    "ray_reverse_radial": "half_fixed ray_reverse ray_reverse_turn",
    "ray_same": "diagonal_live ray_balance",
    "ray_zero_iff": "ray_aligned ray_change ray_live ray_same ray_single",
    "side_read": "SumLaws.cancel norm_equal norm_strict sum_laws",
    "side_unique": "gap_displace side_read",
    "side_zero": "diagonal_live diagonal_null projection_distinct sum_laws",
    "side_norm": "diagonal_square",
    "side_gap": "diagonal_square perpendicular_square",
    "side_fixed": "norm_fixed_gap norm_square_fixed side_gap",
    "side_present": "norm_difference side_fixed side_gap",
    "side_build_sum": "norm_square_fixed perpendicular_sum square_sum",
    "side_build_product": "norm_square_fixed scaled_product square_product unit_central",
    "side_add": "perpendicular_sum ray_difference_add side_build_sum side_fixed side_gap side_present",
    "side_mul": "perpendicular_sum ray_difference_mul scaled_product side_build_product side_build_sum side_fixed side_gap side_present",
    "ray_equivalent": "",
    "table_read_unit": "pencil_detect",
    "table_ray": "pencil_detect ray_equivalent table_read_unit",
    "table_side": "pencil_detect table_read_unit",
    "table_vertex": "pencil_detect ray_equivalent table_read_unit",
    "ray_total": "diagonal_live ray_balance",
    "ray_domain": "ray_live ray_total",
    "ray_range": "diagonal_square gap_determinant norm_mul_iff square_product square_remove unit_central",
    "ray_perpendicular": "norm_equal ray_live",
    "vertex_domain": "gap_displace projection_distinct ray_live ray_total",
    "vertex_read": "projection_distinct ray_change ray_flip ray_live sum_laws",
    "vertex_single": "ray_single vertex_read",
    "vertex_origin": "sum_laws vertex_read",
    "ray_zero_scale": "add_first add_second diagonal_zero fixed_scale gap_displace live_factors norm_equal ray_live scale_full scale_pairing_left square_zero_flip sum_laws",
    "ray_aligned": "ray_zero_scale",
    "ray_radial_iff": "ray_aligned ray_live",
    "ray_radial_on_axis": "ray_radial_iff",
    "ray_radial_stable": "ray_aligned",
}.items()}
LINKS[STATE + "ray_balance"].append("OrbitPlane.Polar.pair_unique")
LINKS[STATE + "ray_balance"].append("Seed.Incidence.projective_plus")
LINKS[STATE + "ray_balance"].append("Seed.Incidence.projective_times")
LINKS[STATE + "ray_flip"].append("Seed.Incidence.projective_times")
LINKS["ray_report"] = [STATE + "WholeComparison.rays", STATE + "WholeComparison.reply_rays", STATE + "ray_return", "ratio_report"]
LINKS["ray_justified"] = ["criterion", "ray_report"]
LINKS["ray_membership"] = ["ratio_justified", "ray_justified"]
LINKS["ray_read"] = ["ray_membership"]
LINKS["ray_recovered"] = ["ray_read"]
LINKS[STATE + "ray_compact_iff"].append("Seed.Equivalent.sum")
LINKS[STATE + "ray_difference_add"].append("OrbitPlane.Spine.plus_medial")
LINKS[STATE + "ray_first"].append("Projective.plus")
LINKS[STATE + "ray_equivalent"].append("Seed.Equivalent.pairing")
LINKS[STATE + "ray_equivalent"].append("Seed.Equivalent.plus")
LINKS[STATE + "ray_equivalent"].append("Seed.Equivalent.times")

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
    initial = family("initial", INDEXED, 39, "cdcb949b09fdf65cd23a8b6ec43f17c15288b0fc0a6b9508c324b545aad9ee9d")
    expected = set("""And
    And.intro
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PerpendicularSum
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayRatio
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayReading
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RaySpread
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScaledProduct
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SideAdd
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SideGap
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SideMul
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SideQuadrance
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.VertexReading
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.plus
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.times
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectivePairing
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectivePlus
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveTimes
    Concise.NativeIncidenceDiagram.LocalBook.SameRow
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
    Not
    Or
    Or.inl
    Or.inr""".split())
    require(set(initial) == expected, "Measurement vocabulary")
    return dict(initial=initial)


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 73 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 102 and d["theorem_count"] == 73, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 73, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 10680 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 68, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 4981, "Geometry closure")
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
    require(touched == set(state_names("")), "Coverage and separation frontier")
    route_exclusions = {name: geometric for name in DIRECT if name not in touched}
    require(len(route_exclusions) == 68, "Geometry without coverage or separation")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    raw_exclusions = """Trial Scan Datum WholeComparison Nat Bool DualTests OrbitMeasure NormTest
        SquareValue NormBelow Spine Anchor Adjoint UnitCoverage NormComparison Source OneSource
        DrawAdd DrawMultiply DrawRead Plus Times TableMetric metric""".split()
    forbidden_by_step = {"initial": raw_exclusions}
    require(not any(n.split(".")[-1] in raw_exclusions for n in families["initial"]), "Measurement primitives")
    definitions = {r["root"]: set(r["all_dependencies"]) for r in d["measurement_definitions"]}
    require(set(definitions) == {PROFILE + n for n in INDEXED} and
            len(definitions) == len(d["measurement_definitions"]), "Definition coverage")
    require(set().union(*definitions.values()) == set(families["initial"]), "Definition replay")
    for root, deps in definitions.items():
        require(root in deps, root)
        if root.split(".")[-1] in {"SideQuadrance", "PerpendicularSum", "ScaledProduct",
                                   "SideGap", "SideAdd", "SideMul"}:
            names_forbidden = ["ProjectiveTimes", "ProjectivePlus", "times", "plus", "RayReading"]
            forbidden_by_step[root] = names_forbidden
            require(not {n.split(".")[-1] for n in deps}.intersection(names_forbidden), root)
    for root, required in {"SideAdd": ["PerpendicularSum", "SideGap"],
                           "SideMul": ["ScaledProduct", "PerpendicularSum", "SideGap"],
                           "RayRatio": ["RayReading", "ScaledProduct"]}.items():
        require({PROFILE + STATE + n for n in required} <= definitions[PROFILE + STATE + root], root)
    elementary = ("ray_spread_law", "vertex_spread_law", "vertex_pythagoras", "ray_change")
    constructed = ("side_add", "side_mul", "side_present", "scaled_product", "perpendicular_sum")
    for key in elementary + constructed + ("ray_arithmetic", "ray_geometry"):
        blocked = [PROFILE + n for n in state_names("UnitCoverage NormComparison WholeComparison OneSource")]
        blocked += [PROFILE + n for n in ("Continuity.Source", "Basis.Visits", "Basis.Turning")]
        if key in elementary + constructed:
            blocked += [PROFILE + n for n in state_names("DualTests DrawRead DrawReal TableOne")]
            blocked.append(PROFILE + "Projective.metric")
        if key in constructed:
            blocked += [PROFILE + n for n in state_names("RayReading RayRatio")]
        if key in elementary:
            blocked += [PROFILE + "Generation.Anchor", PROFILE + STATE + "SquareValue"]
        if key in ("vertex_pythagoras", "side_add"):
            blocked += [PROFILE + "OrbitPlane.Polar.Abelian"]
        forbidden_by_step[key] = blocked
        require(not paths[PROFILE + STATE + key].intersection(blocked), key)
    from checkpoint import check_kernel
    runs = read(W / "kernel-replay.json")
    counts = {k: dict(roots=len(v["roots"]), submitted=len(v["submitted"]),
                      extra_recursors=len(v["generated_recursors"])) for k, v in runs.items()}
    check_kernel(d, dict(public_theorems=len(names), empty_kernel_replay=counts), dict(families=families))
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 68 and set(independent) == direct and len(pure) == 52, "Arithmetic boundary")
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
    print("PASS  10 definitions, 68 proofs free of Nat, all 73 public theorems replayed")

