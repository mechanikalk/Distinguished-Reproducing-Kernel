"""Verify measured arithmetic, scalar coordinates and the boundary between finite comparison and separation."""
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


INDEXED = state_names("DrawNorm DrawBelow DrawReal DrawParts DrawPairSum DrawPairProduct")
DIRECT = state_names("""
norm_real_truth
norm_real_unique
norm_closed
norm_compact
norm_compact_finite
norm_draw_sum
norm_draw_product
norm_formulas
norm_all_frames
norm_double_bound
norm_ratio_cut
norm_dichotomy
norm_difference
norm_draw
norm_draw_below
norm_gap
norm_reciprocal_edge
norm_reverse_inverse
norm_move_double
norm_global
norm_pos_step
norm_strict_left
norm_strict_right
norm_square_bound
norm_between
norm_located
norm_metric_located
norm_lower
norm_offset
norm_compare_gap
norm_signed_compare
norm_probes
norm_compact_probes
norm_probe_unique
norm_draw_real
norm_draw_parts
norm_cartesian
norm_phase
norm_triangle
norm_coordinates
norm_build
norm_represented
norm_bound
norm_ratio_trace
norm_recover
norm_joint
norm_realization
norm_supported
norm_to_region
norm_ratio_region
norm_region_probe
norm_region_apart
norm_region_dense
norm_contact_exact
norm_arithmetic
WholeComparison.ratios
WholeComparison.reply_ratios
norm_stable_tables
norm_order
norm_tight_order
norm_visit_finite
norm_visit_sample
norm_sample
norm_bound_le
norm_scale
norm_square_fixed
norm_fixed_gap
norm_zero
norm_multiplier
norm_bounded_sign
norm_tight
norm_sum_live
norm_trace
norm_visit_cut
norm_opposite_finite
norm_gap_finite
norm_mate
norm_finite_cut
""")
LINKS = {STATE + name: state_names(uses) for name, uses in {
    "norm_real_truth": "draw_test draw_truth norm_draw_real",
    "norm_real_unique": "DrawUnique RealUnique",
    "norm_closed": "dilation_order matches_drawings norm_draw_real norm_real_truth norm_real_unique pencil_detect sight_row_graph solo_arithmetic table_drawings",
    "norm_compact": "centre_mul commute_abelian commute_presents diagonal_square factor_geometry norm_mul_iff read_gram represented_gap shift_add square_product square_remove square_sum unit_central unit_square",
    "norm_compact_finite": "norm_mul norm_square_fixed norm_trans unit_central",
    "norm_draw_sum": "matches_drawings",
    "norm_draw_product": "matches_drawings",
    "norm_formulas": "Cartesian.plus_iff Cartesian.times_iff dilation_order matches_drawings norm_build norm_cartesian norm_coordinates norm_draw_product norm_draw_sum norm_phase norm_triangle phase",
    "norm_all_frames": "norm_formulas sight_row_graph source_phases table_phase_image",
    "norm_double_bound": "",
    "norm_ratio_cut": "",
    "norm_dichotomy": "norm_double_bound norm_ratio_cut norm_visit_sample",
    "norm_difference": "add_chain exterior_live norm_fixed_gap unit_square",
    "norm_draw": "compact_ratio dilation_abelian matches_drawings norm_compact pencil_detect perpendicular_square signed_domains square_remove unit_central",
    "norm_draw_below": "matches_drawings norm_draw norm_test",
    "norm_gap": "add_chain norm_sum_live norm_trans square_sum",
    "norm_reciprocal_edge": "",
    "norm_reverse_inverse": "norm_mul unit_central",
    "norm_move_double": "",
    "norm_global": "norm_bound_le norm_move_double norm_reciprocal_edge norm_represented norm_reverse_inverse norm_scale",
    "norm_pos_step": "norm_represented norm_strict norm_test",
    "norm_strict_left": "norm_antisymm norm_test norm_trans",
    "norm_strict_right": "norm_antisymm norm_test norm_trans",
    "norm_square_bound": "norm_mul norm_represented norm_square_fixed norm_trans unit_central",
    "norm_between": "norm_equal norm_fixed_gap norm_offset norm_pos_step norm_strict norm_strict_right norm_test",
    "norm_located": "norm_between norm_global norm_pos_step norm_probes norm_refl norm_represented norm_square_bound norm_square_fixed norm_strict_left",
    "norm_metric_located": "norm_compact norm_located",
    "norm_lower": "norm_add_iff norm_mul_iff norm_represented unit_central",
    "norm_offset": "norm_bound norm_fixed_gap norm_represented norm_trace square_remove unit_central",
    "norm_compare_gap": "add_chain norm_equal norm_test",
    "norm_signed_compare": "norm_compare_gap norm_represented norm_zero",
    "norm_probes": "norm_compare_gap norm_finite_cut norm_fixed_gap norm_gap_finite",
    "norm_compact_probes": "norm_compact norm_compact_finite norm_probes norm_square_fixed",
    "norm_probe_unique": "norm_equal norm_refl norm_test",
    "norm_draw_real": "matches_drawings norm_difference norm_draw norm_fixed_gap norm_square_fixed",
    "norm_draw_parts": "matches_drawings norm_draw_real",
    "norm_cartesian": "norm_draw_parts",
    "norm_phase": "phase_image_iff sight_row_graph table_phase_image",
    "norm_triangle": "dilation_order norm_cartesian norm_phase phase sight_row_graph table_coordinates",
    "norm_coordinates": "Cartesian.unique cartesian_exists dilation_order draw_axis norm_cartesian norm_phase phase",
    "norm_build": "cartesian_point draw_axis norm_cartesian norm_draw_real norm_phase phase",
    "norm_represented": "",
    "norm_bound": "norm_represented",
    "norm_ratio_trace": "",
    "norm_recover": "norm_all_frames norm_arithmetic norm_draw norm_order norm_stable_tables norm_tight_order sight_separated twin_mobile unit_laws",
    "norm_joint": "WholeComparison.ratios datum_full links_tests move_tests norm_recover orbit_external_symmetry sight_symmetry_twin",
    "norm_realization": "datum_full norm_joint orbit_external",
    "norm_supported": "norm_realization",
    "norm_to_region": "contact_split unit_placement",
    "norm_ratio_region": "norm_signed_compare norm_to_region",
    "norm_region_probe": "norm_compact_probes norm_to_region",
    "norm_region_apart": "norm_region_probe unit_placement",
    "norm_region_dense": "norm_compact norm_compact_probes norm_probe_unique norm_square_fixed norm_to_region signed_domains",
    "norm_contact_exact": "contact_split norm_region_dense unit_no_contact",
    "norm_arithmetic": "norm_closed norm_formulas table_drawings",
    "WholeComparison.ratios": "links_tests norm_all_frames norm_arithmetic norm_draw norm_draw_below norm_draw_real orbit_measure_at",
    "WholeComparison.reply_ratios": "WholeComparison.ratios",
    "norm_stable_tables": "norm_cartesian norm_draw norm_draw_below norm_draw_real",
    "norm_order": "norm_compact_probes norm_located norm_metric_located norm_ratio_region norm_region_apart norm_region_probe norm_signed_compare",
    "norm_tight_order": "norm_contact_exact norm_equal norm_fixed_gap norm_region_dense norm_strict norm_tight",
    "norm_visit_finite": "",
    "norm_visit_sample": "",
    "norm_sample": "norm_visit_sample",
    "norm_bound_le": "norm_represented",
    "norm_scale": "add_chain norm_bound_le norm_double_bound norm_lower norm_ratio_cut norm_represented norm_trans norm_visit_sample",
    "norm_square_fixed": "",
    "norm_fixed_gap": "",
    "norm_zero": "",
    "norm_multiplier": "norm_represented square_remove unit_central",
    "norm_bounded_sign": "norm_bound norm_multiplier norm_ratio_trace norm_represented norm_sample norm_trace",
    "norm_tight": "live_factors norm_compare_gap norm_fixed_gap norm_mate norm_visit_cut norm_zero square_inverse unit_central",
    "norm_sum_live": "",
    "norm_trace": "add_chain norm_sum_live square_sum",
    "norm_visit_cut": "norm_bound norm_dichotomy norm_gap norm_multiplier norm_ratio_trace norm_represented",
    "norm_opposite_finite": "",
    "norm_gap_finite": "norm_opposite_finite",
    "norm_mate": "norm_equal norm_fixed_gap",
    "norm_finite_cut": "norm_bounded_sign norm_mate norm_opposite_finite norm_visit_cut norm_zero",
}.items()}
LINKS["ratio_report"] = [STATE + "WholeComparison.ratios", STATE + "WholeComparison.reply_ratios", STATE + "norm_supported"]
LINKS["ratio_justified"] = ["ratio_report"]
LINKS["ratio_membership"] = ["ratio_justified"]
LINKS["ratio_read"] = ["ratio_membership"]
LINKS["ratio_recovered"] = ["ratio_read"]
LINKS[STATE + "norm_real_truth"].append("OrbitPlane.Polar.adjoint_zero")
LINKS[STATE + "norm_double_bound"].append("Continuity.pos_rep")
LINKS[STATE + "norm_ratio_cut"].append("Continuity.pos_rep")
LINKS[STATE + "norm_ratio_cut"].append("Continuity.sr_pos_gap")
LINKS[STATE + "norm_dichotomy"].append("Continuity.bound_sum")
LINKS[STATE + "norm_dichotomy"].append("Continuity.pos_half")
LINKS[STATE + "norm_difference"].append("OrbitPlane.Polar.adjoint_unique")
LINKS[STATE + "norm_gap"].append("OrbitPlane.Polar.adjoint_unique")
LINKS[STATE + "norm_reciprocal_edge"].append("Basis.norm_product")
LINKS[STATE + "norm_reciprocal_edge"].append("Continuity.opposite_norm")
LINKS[STATE + "norm_reciprocal_edge"].append("OrbitPlane.Polar.conjugate_iff")
LINKS[STATE + "norm_move_double"].append("OrbitPlane.Spine.left_dist")
LINKS[STATE + "norm_move_double"].append("OrbitPlane.Spine.right_dist")
LINKS[STATE + "norm_global"].append("Continuity.pos_div")
LINKS[STATE + "norm_global"].append("Continuity.pos_rep")
LINKS[STATE + "norm_pos_step"].append("Continuity.pos_rep")
LINKS[STATE + "norm_square_bound"].append("Continuity.pos_rep")
LINKS[STATE + "norm_between"].append("Continuity.ball_to")
LINKS[STATE + "norm_located"].append("Continuity.pos_rep")
LINKS[STATE + "norm_lower"].append("Continuity.bound_opp")
LINKS[STATE + "norm_lower"].append("Continuity.bound_sum")
LINKS[STATE + "norm_lower"].append("Continuity.pos_rep")
LINKS[STATE + "norm_offset"].append("Continuity.bound_mul")
LINKS[STATE + "norm_offset"].append("Continuity.pos_div")
LINKS[STATE + "norm_offset"].append("Continuity.pos_half")
LINKS[STATE + "norm_offset"].append("Continuity.pos_rep")
LINKS[STATE + "norm_offset"].append("OrbitPlane.Polar.conjugate_iff")
LINKS[STATE + "norm_signed_compare"].append("Continuity.pos_rep")
LINKS[STATE + "norm_signed_compare"].append("Continuity.sr_add")
LINKS[STATE + "norm_probe_unique"].append("Continuity.ball_to")
LINKS[STATE + "norm_represented"].append("OrbitPlane.Polar.conjugate_iff")
LINKS[STATE + "norm_bound"].append("OrbitPlane.Polar.conjugate_iff")
LINKS[STATE + "norm_ratio_trace"].append("Continuity.sr_add")
LINKS[STATE + "norm_ratio_trace"].append("Continuity.sr_fixed")
LINKS[STATE + "norm_visit_finite"].append("Continuity.param_finite")
LINKS[STATE + "norm_visit_sample"].append("Continuity.ball_iff")
LINKS[STATE + "norm_visit_sample"].append("Continuity.site_finite")
LINKS[STATE + "norm_visit_sample"].append("Continuity.site_ratio_pair")
LINKS[STATE + "norm_sample"].append("Continuity.bound_mul")
LINKS[STATE + "norm_sample"].append("Continuity.pos_div")
LINKS[STATE + "norm_sample"].append("Continuity.pos_half")
LINKS[STATE + "norm_scale"].append("Continuity.bound_sum")
LINKS[STATE + "norm_scale"].append("Continuity.pos_half")
LINKS[STATE + "norm_scale"].append("Continuity.pos_rep")
LINKS[STATE + "norm_square_fixed"].append("OrbitPlane.Polar.Adjoint.product")
LINKS[STATE + "norm_square_fixed"].append("OrbitPlane.Polar.Adjoint.reverse")
LINKS[STATE + "norm_fixed_gap"].append("OrbitPlane.Polar.adjoint_unique")
LINKS[STATE + "norm_zero"].append("OrbitPlane.Polar.adjoint_zero")
LINKS[STATE + "norm_multiplier"].append("Continuity.pos_rep")
LINKS[STATE + "norm_multiplier"].append("Direction.opposite_product")
LINKS[STATE + "norm_bounded_sign"].append("Continuity.pos_rep")
LINKS[STATE + "norm_tight"].append("Direction.opposite_product")
LINKS[STATE + "norm_sum_live"].append("OrbitPlane.Polar.anisotropic")
LINKS[STATE + "norm_trace"].append("OrbitPlane.Polar.adjoint_unique")
LINKS[STATE + "norm_visit_cut"].append("Continuity.pos_rep")
LINKS[STATE + "norm_visit_cut"].append("OrbitPlane.Polar.conjugate_iff")
LINKS[STATE + "norm_opposite_finite"].append("Continuity.bound_opp")
LINKS[STATE + "norm_gap_finite"].append("Continuity.finite_add")
LINKS[STATE + "norm_mate"].append("OrbitPlane.Polar.adjoint_zero")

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
    initial = family("initial", INDEXED, 87, "23499fb4dff8f5e7b1993f8064bc770b934962df789692fbf5ec4e0ebcc9cae4")
    expected = set("""And
    And.intro
    Bool
    Bool.casesOn
    Bool.decEq
    Bool.decEq.match_1
    Bool.false
    Bool.noConfusion
    Bool.noConfusionType
    Bool.rec
    Bool.true
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum
    Concise.NativeIncidenceDiagram.LocalBook.Profile.KeepsLabels
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AlongPencil
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AlongPencil.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cut
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CutUnit
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Detected
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DrawAdd
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DrawBelow
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DrawMultiply
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DrawNorm
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DrawPairProduct
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DrawPairSum
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DrawParts
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DrawRead
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DrawReal
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PointScale
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PointShift
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RespectsPencils
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RespectsPencils.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TableCentre
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TableMetric
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TableOne
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TableOpposite
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TestPair
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum.mk
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.denom
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.inverse
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.minus
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.opposite
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.plus
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.star
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.times
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectivePairing
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectivePlus
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveTimes
    Concise.NativeIncidenceDiagram.LocalBook.SameRow
    Concise.NativeIncidencePlane.Origin
    Concise.NativeIncidencePlane.Radial
    Concise.NativeIncidencePlane.Same
    Decidable
    Decidable.casesOn
    Decidable.isFalse
    Decidable.isTrue
    Decidable.rec
    DecidableEq
    Eq
    Eq.ndrec
    Eq.rec
    Eq.refl
    Exists
    Exists.intro
    False
    Iff
    Iff.intro
    Not
    Or
    Or.inl
    Or.inr
    PUnit
    PUnit.unit
    Unit
    Unit.unit
    instDecidableEqBool
    ite
    rfl""".split())
    require(set(initial) == expected, "Drawing vocabulary")
    return dict(initial=initial)


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 83 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 111 and d["theorem_count"] == 83, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 83, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 10590 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 78, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 5188, "Geometry closure")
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
    require(touched == set(state_names("norm_global norm_located norm_metric_located norm_probes norm_compact_probes norm_probe_unique norm_recover norm_joint norm_realization norm_supported norm_region_probe norm_region_apart norm_region_dense norm_contact_exact norm_order norm_tight_order norm_tight norm_finite_cut")), "Coverage and separation frontier")
    route_exclusions = {name: geometric for name in DIRECT if name not in touched}
    require(len(route_exclusions) == 60, "Geometry without coverage or separation")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    raw_exclusions = """Trial Scan Datum WholeComparison Nat DualTests OrbitMeasure NormTest
        SquareValue NormBelow Spine Anchor Adjoint UnitCoverage NormComparison Source OneSource""".split()
    forbidden_by_step = {"initial": raw_exclusions}
    require(not any(n.split(".")[-1] in raw_exclusions for n in families["initial"]), "Drawing primitives")
    early = ("norm_arithmetic", "norm_closed", "norm_draw", "norm_difference", "norm_formulas", "norm_draw_real")
    finite = ("norm_order", "norm_probes", "norm_located", "norm_region_apart", "norm_global")
    tight = ("norm_tight", "norm_contact_exact", "norm_tight_order")
    for key in early + finite + tight:
        blocked = [PROFILE + n for n in state_names("UnitCoverage NormComparison WholeComparison OneSource")]
        blocked += [PROFILE + "Continuity." + n for n in ("Settled", "Filled")]
        if key not in tight:
            blocked += [PROFILE + "Continuity.Separated"]
        if key in early:
            blocked += [PROFILE + n for n in ("Continuity.Source", "Basis.Visits", "Basis.Turning")]
        forbidden_by_step[key] = blocked
        require(not paths[PROFILE + STATE + key].intersection(blocked), key)
    for key in ("norm_realization", "norm_recover", "norm_joint"):
        blocked = [PROFILE + "Continuity." + n for n in ("Settled", "Filled")]
        forbidden_by_step[key] = blocked
        require(not paths[PROFILE + STATE + key].intersection(blocked), key)
    from checkpoint import check_kernel
    runs = read(W / "kernel-replay.json")
    counts = {k: dict(roots=len(v["roots"]), submitted=len(v["submitted"]),
                      extra_recursors=len(v["generated_recursors"])) for k, v in runs.items()}
    check_kernel(d, dict(public_theorems=len(names), empty_kernel_replay=counts), dict(families=families))
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 78 and set(independent) == direct and len(pure) == 19, "Arithmetic boundary")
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
    print("PASS  6 drawings, 78 proofs free of Nat, all 83 public theorems replayed")

