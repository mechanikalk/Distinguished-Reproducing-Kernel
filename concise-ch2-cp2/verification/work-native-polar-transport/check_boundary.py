"""Check exact kernel replay families, mathematical frontiers and polar reconstruction from projective motions."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
INDEXED = [
    "OrbitPlane.Polar.Adjoint",
    "OrbitPlane.Polar.FlagPlane",
    "OrbitPlane.Polar.Pull",
    "OrbitPlane.Polar.Twin"
]
SIGNALS = [
    "OrbitPlane.Polar.Response",
    "OrbitPlane.Polar.Tangent",
    "OrbitPlane.Polar.Tests",
    "OrbitPlane.Polar.UniformArea"
]
WHOLE = [
    "OrbitPlane.Polar.Datum",
    "OrbitPlane.Polar.Partners",
    "OrbitPlane.Polar.Site"
]
PROBE = [
    "OrbitPlane.Polar.adjoint_value",
    "OrbitPlane.Polar.anisotropic",
    "OrbitPlane.Polar.direct_gram",
    "OrbitPlane.Polar.metric_value",
    "OrbitPlane.Polar.normalized",
    "OrbitPlane.Polar.pair_value",
    "OrbitPlane.Polar.scalars",
    "OrbitPlane.Polar.Adjoint.add",
    "OrbitPlane.Polar.Adjoint.product"
]
PRIMITIVES = [
    "OrbitPlane.Polar.Abelian",
    "OrbitPlane.Polar.Central",
    "OrbitPlane.Polar.Consistent"
]
DIRECT = [
    "OrbitPlane.Polar.abelian_of_planar",
    "OrbitPlane.Polar.adjoint_column",
    "OrbitPlane.Polar.adjoint_conjugate",
    "OrbitPlane.Polar.adjoint_evaluate",
    "OrbitPlane.Polar.adjoint_exists",
    "OrbitPlane.Polar.adjoint_iff",
    "OrbitPlane.Polar.adjoint_unique",
    "OrbitPlane.Polar.adjoint_unit",
    "OrbitPlane.Polar.adjoint_value",
    "OrbitPlane.Polar.adjoint_zero",
    "OrbitPlane.Polar.agrees_uniform",
    "OrbitPlane.Polar.along_direct",
    "OrbitPlane.Polar.anisotropic",
    "OrbitPlane.Polar.area_bit_iff",
    "OrbitPlane.Polar.area_both_iff",
    "OrbitPlane.Polar.area_by_columns",
    "OrbitPlane.Polar.area_complement",
    "OrbitPlane.Polar.area_difference_iff",
    "OrbitPlane.Polar.area_either_iff",
    "OrbitPlane.Polar.area_minus",
    "OrbitPlane.Polar.area_plus",
    "OrbitPlane.Polar.area_power_iff",
    "OrbitPlane.Polar.area_product_iff",
    "OrbitPlane.Polar.area_sum_columns",
    "OrbitPlane.Polar.area_sum_iff",
    "OrbitPlane.Polar.area_times",
    "OrbitPlane.Polar.axial_contact",
    "OrbitPlane.Polar.axis_split",
    "OrbitPlane.Polar.bootstrap",
    "OrbitPlane.Polar.central_iff",
    "OrbitPlane.Polar.change_transport",
    "OrbitPlane.Polar.clean",
    "OrbitPlane.Polar.closure_iff",
    "OrbitPlane.Polar.compact_domain",
    "OrbitPlane.Polar.compact_live",
    "OrbitPlane.Polar.conjugate_iff",
    "OrbitPlane.Polar.conjugate_total",
    "OrbitPlane.Polar.conjugate_unique",
    "OrbitPlane.Polar.consistent_comm",
    "OrbitPlane.Polar.consistent_iff",
    "OrbitPlane.Polar.consistent_of_planar",
    "OrbitPlane.Polar.datum_iff",
    "OrbitPlane.Polar.datum_local",
    "OrbitPlane.Polar.decode",
    "OrbitPlane.Polar.denom_value",
    "OrbitPlane.Polar.direct_area_arithmetic",
    "OrbitPlane.Polar.direct_area_operations",
    "OrbitPlane.Polar.direct_area_power_value",
    "OrbitPlane.Polar.direct_gram",
    "OrbitPlane.Polar.direct_rec_equations",
    "OrbitPlane.Polar.direct_rec_value",
    "OrbitPlane.Polar.dual_edges",
    "OrbitPlane.Polar.dual_on_flags",
    "OrbitPlane.Polar.dual_value",
    "OrbitPlane.Polar.evaluate_column",
    "OrbitPlane.Polar.evaluate_form",
    "OrbitPlane.Polar.evaluate_vertical",
    "OrbitPlane.Polar.finite_marks",
    "OrbitPlane.Polar.first_zero",
    "OrbitPlane.Polar.flag_abelian",
    "OrbitPlane.Polar.flag_adjoint",
    "OrbitPlane.Polar.flag_contact",
    "OrbitPlane.Polar.flag_drawing",
    "OrbitPlane.Polar.flag_lift",
    "OrbitPlane.Polar.flag_plane_iff",
    "OrbitPlane.Polar.flag_spine",
    "OrbitPlane.Polar.flag_step",
    "OrbitPlane.Polar.fold_injective",
    "OrbitPlane.Polar.fold_missing",
    "OrbitPlane.Polar.form_axial",
    "OrbitPlane.Polar.form_combine",
    "OrbitPlane.Polar.form_hermitian",
    "OrbitPlane.Polar.form_hit",
    "OrbitPlane.Polar.form_same",
    "OrbitPlane.Polar.form_transfer",
    "OrbitPlane.Polar.form_value",
    "OrbitPlane.Polar.form_zero",
    "OrbitPlane.Polar.from_one_iff",
    "OrbitPlane.Polar.generate_iff",
    "OrbitPlane.Polar.gram_channels",
    "OrbitPlane.Polar.gram_values",
    "OrbitPlane.Polar.identify",
    "OrbitPlane.Polar.incidence_form",
    "OrbitPlane.Polar.live_nonzero",
    "OrbitPlane.Polar.mark_add",
    "OrbitPlane.Polar.mark_central",
    "OrbitPlane.Polar.mark_fixed",
    "OrbitPlane.Polar.mark_mul",
    "OrbitPlane.Polar.mark_square_sign",
    "OrbitPlane.Polar.measure_direct",
    "OrbitPlane.Polar.measure_under",
    "OrbitPlane.Polar.metric_on_domain",
    "OrbitPlane.Polar.metric_value",
    "OrbitPlane.Polar.no_return",
    "OrbitPlane.Polar.normalized",
    "OrbitPlane.Polar.old_iff",
    "OrbitPlane.Polar.on_flags",
    "OrbitPlane.Polar.pair_grid",
    "OrbitPlane.Polar.pair_hermitian",
    "OrbitPlane.Polar.pair_hit",
    "OrbitPlane.Polar.pair_unique",
    "OrbitPlane.Polar.pair_value",
    "OrbitPlane.Polar.parallel_under",
    "OrbitPlane.Polar.partners_iff",
    "OrbitPlane.Polar.project_to_axis",
    "OrbitPlane.Polar.project_unique",
    "OrbitPlane.Polar.projective_pair_iff",
    "OrbitPlane.Polar.projective_star_iff",
    "OrbitPlane.Polar.read_both",
    "OrbitPlane.Polar.read_sign",
    "OrbitPlane.Polar.read_unit",
    "OrbitPlane.Polar.realization",
    "OrbitPlane.Polar.regenerate",
    "OrbitPlane.Polar.scalars",
    "OrbitPlane.Polar.shear_first",
    "OrbitPlane.Polar.shear_step",
    "OrbitPlane.Polar.signed_equations",
    "OrbitPlane.Polar.signs",
    "OrbitPlane.Polar.spine_under",
    "OrbitPlane.Polar.square_gap",
    "OrbitPlane.Polar.survey_iff_direct",
    "OrbitPlane.Polar.symmetry_limit",
    "OrbitPlane.Polar.table_edges",
    "OrbitPlane.Polar.tangent_collapse",
    "OrbitPlane.Polar.tangent_iff",
    "OrbitPlane.Polar.tangent_origin",
    "OrbitPlane.Polar.tests_agree",
    "OrbitPlane.Polar.tests_iff",
    "OrbitPlane.Polar.tests_uniform",
    "OrbitPlane.Polar.turn_twice",
    "OrbitPlane.Polar.twin_total",
    "OrbitPlane.Polar.unique_tests",
    "OrbitPlane.Polar.unit_area",
    "OrbitPlane.Polar.unit_response",
    "OrbitPlane.Polar.Adjoint.add",
    "OrbitPlane.Polar.Adjoint.at_unit",
    "OrbitPlane.Polar.Adjoint.inverse",
    "OrbitPlane.Polar.Adjoint.live",
    "OrbitPlane.Polar.Adjoint.negative",
    "OrbitPlane.Polar.Adjoint.product",
    "OrbitPlane.Polar.Adjoint.radial",
    "OrbitPlane.Polar.Adjoint.reverse",
    "OrbitPlane.Polar.Datum.anchor",
    "OrbitPlane.Polar.Datum.partner",
    "OrbitPlane.Polar.Datum.spine",
    "OrbitPlane.Polar.FromOne.determines",
    "OrbitPlane.Polar.Lift.action_iff",
    "OrbitPlane.Polar.Lift.add_point",
    "OrbitPlane.Polar.Lift.adjoint",
    "OrbitPlane.Polar.Lift.along",
    "OrbitPlane.Polar.Lift.anchor",
    "OrbitPlane.Polar.Lift.area",
    "OrbitPlane.Polar.Lift.area_difference",
    "OrbitPlane.Polar.Lift.area_product",
    "OrbitPlane.Polar.Lift.area_sum",
    "OrbitPlane.Polar.Lift.axis_iff",
    "OrbitPlane.Polar.Lift.bridge",
    "OrbitPlane.Polar.Lift.chart_at",
    "OrbitPlane.Polar.Lift.conjugate",
    "OrbitPlane.Polar.Lift.constant",
    "OrbitPlane.Polar.Lift.contact",
    "OrbitPlane.Polar.Lift.corner",
    "OrbitPlane.Polar.Lift.cube",
    "OrbitPlane.Polar.Lift.decode",
    "OrbitPlane.Polar.Lift.denom",
    "OrbitPlane.Polar.Lift.diagonal",
    "OrbitPlane.Polar.Lift.domain",
    "OrbitPlane.Polar.Lift.dual",
    "OrbitPlane.Polar.Lift.dual_agree",
    "OrbitPlane.Polar.Lift.equivalence",
    "OrbitPlane.Polar.Lift.every",
    "OrbitPlane.Polar.Lift.finite_ratio",
    "OrbitPlane.Polar.Lift.form",
    "OrbitPlane.Polar.Lift.gram",
    "OrbitPlane.Polar.Lift.grid",
    "OrbitPlane.Polar.Lift.grid_on",
    "OrbitPlane.Polar.Lift.inverse",
    "OrbitPlane.Polar.Lift.kernel_bridge",
    "OrbitPlane.Polar.Lift.kernel_edges",
    "OrbitPlane.Polar.Lift.kernel_rows",
    "OrbitPlane.Polar.Lift.lift_ray",
    "OrbitPlane.Polar.Lift.measured",
    "OrbitPlane.Polar.Lift.metric",
    "OrbitPlane.Polar.Lift.missing",
    "OrbitPlane.Polar.Lift.negative_edges",
    "OrbitPlane.Polar.Lift.opposite",
    "OrbitPlane.Polar.Lift.origin",
    "OrbitPlane.Polar.Lift.pairing",
    "OrbitPlane.Polar.Lift.pairing_on",
    "OrbitPlane.Polar.Lift.parallel",
    "OrbitPlane.Polar.Lift.plus",
    "OrbitPlane.Polar.Lift.pole",
    "OrbitPlane.Polar.Lift.projective_pair",
    "OrbitPlane.Polar.Lift.projective_plus",
    "OrbitPlane.Polar.Lift.projective_star",
    "OrbitPlane.Polar.Lift.projective_times",
    "OrbitPlane.Polar.Lift.pull_transport",
    "OrbitPlane.Polar.Lift.push_transport",
    "OrbitPlane.Polar.Lift.quadrance",
    "OrbitPlane.Polar.Lift.radial",
    "OrbitPlane.Polar.Lift.radial_guard",
    "OrbitPlane.Polar.Lift.radial_iff",
    "OrbitPlane.Polar.Lift.ratio",
    "OrbitPlane.Polar.Lift.reciprocal",
    "OrbitPlane.Polar.Lift.reflects",
    "OrbitPlane.Polar.Lift.same",
    "OrbitPlane.Polar.Lift.sample",
    "OrbitPlane.Polar.Lift.sample_fields",
    "OrbitPlane.Polar.Lift.samples",
    "OrbitPlane.Polar.Lift.scale",
    "OrbitPlane.Polar.Lift.secant",
    "OrbitPlane.Polar.Lift.shift",
    "OrbitPlane.Polar.Lift.signed_ratio",
    "OrbitPlane.Polar.Lift.signed_volume",
    "OrbitPlane.Polar.Lift.slide",
    "OrbitPlane.Polar.Lift.spine",
    "OrbitPlane.Polar.Lift.spread",
    "OrbitPlane.Polar.Lift.step",
    "OrbitPlane.Polar.Lift.step_on",
    "OrbitPlane.Polar.Lift.stretch",
    "OrbitPlane.Polar.Lift.stretch_on",
    "OrbitPlane.Polar.Lift.survey",
    "OrbitPlane.Polar.Lift.table_edges",
    "OrbitPlane.Polar.Lift.times",
    "OrbitPlane.Polar.Lift.transport",
    "OrbitPlane.Polar.Lift.transport_iff",
    "OrbitPlane.Polar.Lift.unit_mark",
    "OrbitPlane.Polar.Lift.volume",
    "OrbitPlane.Polar.Lift.witness",
    "OrbitPlane.Polar.Partners.actions",
    "OrbitPlane.Polar.Partners.closure",
    "OrbitPlane.Polar.Partners.determined",
    "OrbitPlane.Polar.Partners.flags",
    "OrbitPlane.Polar.Partners.read",
    "OrbitPlane.Polar.Partners.separate",
    "OrbitPlane.Polar.Partners.single",
    "OrbitPlane.Polar.Partners.transports",
    "OrbitPlane.Polar.Partners.unique",
    "OrbitPlane.Polar.Tests.anchor",
    "OrbitPlane.Polar.Tests.consistent",
    "OrbitPlane.Polar.Tests.form_edge",
    "OrbitPlane.Polar.Tests.origin_row",
    "OrbitPlane.Polar.Twin.axis",
    "OrbitPlane.Polar.Twin.respects",
    "OrbitPlane.Polar.Twin.reverse",
    "OrbitPlane.Polar.Twin.same",
    "OrbitPlane.Polar.UniformArea.tests"
]
LINKS = {
    "OrbitPlane.Polar.scalars": [
        "OrbitPlane.Polar.adjoint_value",
        "OrbitPlane.Polar.Adjoint.add",
        "OrbitPlane.Polar.Adjoint.product",
        "OrbitPlane.Polar.anisotropic",
        "OrbitPlane.Polar.pair_value",
        "OrbitPlane.Polar.area_both_iff"
    ],
    "OrbitPlane.Polar.normalized": [
        "OrbitPlane.Polar.scalars",
        "OrbitPlane.Polar.direct_area_operations",
        "OrbitPlane.Polar.area_either_iff",
        "OrbitPlane.Polar.direct_area_power_value",
        "OrbitPlane.Polar.no_return",
        "OrbitPlane.Polar.direct_rec_value",
        "OrbitPlane.Polar.direct_gram",
        "OrbitPlane.Polar.metric_value",
        "OrbitPlane.Polar.measure_direct"
    ],
    "OrbitPlane.Polar.Tests.anchor": [
        "OrbitPlane.Polar.tangent_origin",
        "OrbitPlane.Polar.tangent_collapse",
        "OrbitPlane.Polar.Tests.form_edge"
    ],
    "OrbitPlane.Polar.consistent_comm": [
        "OrbitPlane.Polar.shear_step",
        "OrbitPlane.Polar.shear_first"
    ],
    "OrbitPlane.Polar.tests_iff": [
        "OrbitPlane.Polar.agrees_uniform",
        "OrbitPlane.Polar.tests_agree",
        "OrbitPlane.Polar.consistent_comm",
        "OrbitPlane.Polar.unit_response",
        "OrbitPlane.Polar.signed_equations"
    ],
    "OrbitPlane.Polar.datum_iff": [
        "OrbitPlane.Polar.Datum.spine",
        "OrbitPlane.Polar.Tests.anchor",
        "OrbitPlane.Polar.tests_iff",
        "OrbitPlane.Polar.along_direct"
    ],
    "OrbitPlane.Polar.Partners.single": [
        "OrbitPlane.Polar.direct_area_arithmetic",
        "OrbitPlane.Polar.identify",
        "OrbitPlane.Polar.decode",
        "OrbitPlane.Polar.regenerate"
    ],
    "OrbitPlane.Polar.Partners.transports": [
        "OrbitPlane.Polar.change_transport",
        "OrbitPlane.Polar.flag_drawing",
        "OrbitPlane.Polar.Lift.transport_iff"
    ],
    "OrbitPlane.Polar.Partners.closure": [
        "OrbitPlane.Polar.normalized",
        "OrbitPlane.Polar.Partners.actions",
        "OrbitPlane.Polar.Partners.transports",
        "OrbitPlane.Polar.Partners.read",
        "OrbitPlane.Polar.read_sign",
        "OrbitPlane.Polar.table_edges",
        "OrbitPlane.Polar.survey_iff_direct"
    ],
    "OrbitPlane.Polar.Partners.determined": [
        "OrbitPlane.Polar.FromOne.determines",
        "OrbitPlane.Polar.Partners.single"
    ],
    "OrbitPlane.Polar.bootstrap": [
        "OrbitPlane.Polar.closure_iff",
        "OrbitPlane.Polar.Datum.partner",
        "OrbitPlane.Polar.Partners.closure",
        "OrbitPlane.Polar.Partners.single"
    ],
    "OrbitPlane.Polar.symmetry_limit": [
        "OrbitPlane.Polar.Partners.transports",
        "OrbitPlane.Polar.Partners.actions",
        "OrbitPlane.Polar.Partners.separate",
        "OrbitPlane.Polar.read_both"
    ],
    "OrbitPlane.Polar.Partners.solution": [
        "OrbitPlane.Polar.flag_drawing"
    ],
    "OrbitPlane.Polar.closed_solution": [
        "OrbitPlane.Polar.Partners.closure",
        "OrbitPlane.Polar.normalized"
    ],
    "OrbitPlane.Polar.realization": [
        "OrbitPlane.Polar.flag_drawing",
        "OrbitPlane.Polar.generate_iff"
    ],
    "supported_polarTransport": [
        "polarTransport_report",
        "polarTransportBook_read",
        "runPolarTransport",
        "OrbitPlane.Polar.bootstrap",
        "OrbitPlane.Polar.normalized",
        "OrbitPlane.Polar.Partners.closure"
    ],
    "OrbitPlane.Polar.exact_table": [
        "OrbitPlane.exact_table",
        "supported_pencilOrbit",
        "supported_polarTransport"
    ]
}
AXIS_LINKS = {
    "supported_polarTransport": ["internal", "recovered_support", "accepted_output", "support_congr",
                        "verification", "recover_inputs", "all_steps", "fold_by_location"],
}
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
        "initial": family("initial", INDEXED, 24, "f5b1f897b35d21a6002f9730c8ead66910e8ac85566d10355c1318c5cfc3840f"),
        "signals": family("signals", SIGNALS, 63, "b310042cc58c0a611ee7d6c01a829459d456d3219df43d0559391d0e45dcf8e1"),
        "whole": family("whole", WHOLE, 92, "874e3144b73b00ef12d457eeb2db0bb313e2265ca1fd4daa57015d14196b0f5b"),
        "probe": family("probe", PROBE, 594, "02c5fdb48a651fbdef831b3bf8b45f8b259768b7a27afa21bf81f9b56281db98"),
        "definitions": family("definitions", PRIMITIVES, 34, "f46de138694ab41f42f8c0878cf5b29b1e6c8df742ecd12f9cb4690543be7d5e"),
    }
    for label in ["initial", "definitions"]:
        require(not any(n.startswith("Bool") for n in entries[label]), "External truth values")
    for label in ["signals", "definitions", "initial", "whole"]:
        banned = ["Seed.Cube", "Seed.Dual", "Seed.Recompute", "Direction.Mobile", "Direction.MirrorAt",
                  "Generation.Anchor", "Generation.Transpose", "Generation.Planar", "Generation.Calibration",
                  "Seed.ReciprocalPanel", "Projective.metric", "Projective.quadrance", "Projective.spread",
                  "Projective.exponent", "AreaLaw.SignedRatio", "AreaLaw.AreaArithmetic", "AreaLaw.GramAreas",
                  "Continuity.Settled", "OrbitPlane.Contact", "OrbitPlane.Drawing", "OrbitPlane.Spine"]
        require(not {PROFILE + n for n in banned}.intersection(entries[label]), label)
    for label in ["signals", "whole"]:
        require(not any("Polar.Abelian" in n or "Polar.Consistent" in n for n in entries[label]), label)
    require(not any("Mirror" in n or "Reflection" in n or "KernelEdges" in n or "Polar.Abelian" in n or
                    "Polar.Tests" in n or "Polar.Flag" in n or "Generation.Planar" in n or
                    "ReciprocalPanel" in n or "TableAction" in n for n in entries["probe"]), "Scalar proof")
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 258 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 400 and d["theorem_count"] == 318, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 258, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 5913 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 247, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 1915, "Geometry closure")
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
            "Scalar proof replay")

    compare = set()
    geometric = ["Continuity.Cover", "Continuity.Settled", "Basis.SelectedLimits", "Basis.Coverage", "Basis.Basic", "Flow.GraphClosed",
                 "Flow.TableLimits", "Flow.Sample", "Seed.ReachedStep", "Flow.Continuity",
                 "Seed.InitialRows", "Seed.Limits", "Flow.Ready", "Flow.ClosedTable"]
    route_exclusions = {name: geometric for name in DIRECT if name not in compare}
    require(len(route_exclusions) == 247, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    late = {PROFILE + n for n in ("Direction.Mobile", "Generation.Planar", "Seed.ReciprocalPanel",
                                  "AreaLaw.survey_iff", "Seed.Dual")}
    require(late <= set(types), ("Unknown guard", late - set(types)))
    for root in ("OrbitPlane.Polar.Tests.anchor", "OrbitPlane.Polar.consistent_comm"):
        require(not late.intersection(paths[PROFILE + root]), root)
    for root in ("supported_polarTransport", "OrbitPlane.Polar.closed_solution", "OrbitPlane.Polar.exact_table"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[PROFILE + root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 247 and set(independent) == direct and len(pure) == 161, "Arithmetic boundary")
    return dict(status="passed", families=families, route_exclusions=route_exclusions,
                explicit_theorems=idx["source_theorems"], public_roots=len(names),
                owned=len(d["rows"]), axiom_dependencies=[], geometric_proofs=DIRECT,
                geometric_closure=len(closure), geometric_exclusions=EXCLUDE,
                blocked_global_theorems=BLOCKED, roots_without_Nat=independent,
                roots_without_Bool_Nat_Int_List=pure, transitive_closure=len(types),
                required_paths=LINKS, required_axis_paths=AXIS_LINKS,
                sizes={n: len(paths[PROFILE+n]) for n in LINKS})


if __name__ == "__main__":
    data = inventory()
    dest = W / "boundary.json"
    if sys.argv[1:] == ["--create"]:
        with dest.open("x") as out:
            json.dump(data, out, ensure_ascii=False, indent=2)
            out.write("\n")
    require(read(dest) == data, "Dependency inventory out of date")
    print("PASS  14 definitions, 247 proofs free of Nat, all 258 public theorems replayed")
