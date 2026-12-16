"""Check exact kernel replay families, mathematical frontiers and arithmetic from projective motions."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
INDEXED = [
    "OrbitPlane.Aligned",
    "OrbitPlane.CenterSlides",
    "OrbitPlane.ExchangeAxes",
    "OrbitPlane.PencilOrbit",
    "OrbitPlane.TracksPencil",
    "OrbitPlane.Via"
]
SIGNALS = [
    "OrbitPlane.AlongTable",
    "OrbitPlane.CompactData",
    "OrbitPlane.Paired",
    "OrbitPlane.Transport"
]
WHOLE = [
    "OrbitPlane.ClosedDrawing",
    "OrbitPlane.OneSide",
    "OrbitPlane.Readings",
    "OrbitPlane.Recovered"
]
PROBE = [
    "OrbitPlane.Spine.inverse_undo",
    "OrbitPlane.Spine.inverse_undo_right",
    "OrbitPlane.Spine.own_probe",
    "OrbitPlane.Spine.projection",
    "OrbitPlane.Spine.ring"
]
PRIMITIVES = [
    "OrbitPlane.Contact",
    "OrbitPlane.Drawing",
    "OrbitPlane.Marks",
    "OrbitPlane.Step"
]
DIRECT = [
    "OrbitPlane.along_of_mobile",
    "OrbitPlane.bridge_pencil",
    "OrbitPlane.center_of_panel",
    "OrbitPlane.closed_iff",
    "OrbitPlane.compact_iff",
    "OrbitPlane.compact_state",
    "OrbitPlane.contact_of_planar",
    "OrbitPlane.draw_pair",
    "OrbitPlane.drawing_iff",
    "OrbitPlane.exchange_of_panel",
    "OrbitPlane.four_aligned",
    "OrbitPlane.local_iff",
    "OrbitPlane.local_plane",
    "OrbitPlane.one_side_iff",
    "OrbitPlane.paired_iff",
    "OrbitPlane.parallel_join",
    "OrbitPlane.parallel_reverse",
    "OrbitPlane.pencil_iff",
    "OrbitPlane.product_axes",
    "OrbitPlane.raw_spine",
    "OrbitPlane.spine_of_panel",
    "OrbitPlane.spine_of_planar",
    "OrbitPlane.spine_of_raw",
    "OrbitPlane.switch_data",
    "OrbitPlane.table_orbits",
    "OrbitPlane.table_orbits_iff",
    "OrbitPlane.table_orbits_of_dual",
    "OrbitPlane.table_spine_iff",
    "OrbitPlane.table_transport",
    "OrbitPlane.via_bridge",
    "OrbitPlane.via_motion",
    "OrbitPlane.via_parallel",
    "OrbitPlane.via_slide",
    "OrbitPlane.ClosedDrawing.read",
    "OrbitPlane.CompactData.drawing",
    "OrbitPlane.CompactData.partner",
    "OrbitPlane.CompactData.recover",
    "OrbitPlane.CompactData.spine",
    "OrbitPlane.Drawing.decode",
    "OrbitPlane.Drawing.plane",
    "OrbitPlane.Drawing.ratios",
    "OrbitPlane.Drawing.readings",
    "OrbitPlane.Drawing.recover",
    "OrbitPlane.Drawing.spine",
    "OrbitPlane.LocalSpine.center",
    "OrbitPlane.LocalSpine.image",
    "OrbitPlane.LocalSpine.live",
    "OrbitPlane.LocalSpine.read",
    "OrbitPlane.LocalSpine.scale",
    "OrbitPlane.LocalSpine.spine",
    "OrbitPlane.LocalSpine.to_image",
    "OrbitPlane.LocalSpine.unique",
    "OrbitPlane.LocalSpine.upright",
    "OrbitPlane.Marks.spine",
    "OrbitPlane.Paired.replay",
    "OrbitPlane.Paired.separate",
    "OrbitPlane.Paired.symmetries",
    "OrbitPlane.Spine.aligned_axis",
    "OrbitPlane.Spine.aligned_probe",
    "OrbitPlane.Spine.all_probes",
    "OrbitPlane.Spine.anchor_from_column",
    "OrbitPlane.Spine.arithmetic",
    "OrbitPlane.Spine.associate",
    "OrbitPlane.Spine.axis",
    "OrbitPlane.Spine.axis_slide",
    "OrbitPlane.Spine.axis_unique",
    "OrbitPlane.Spine.bridge_pin",
    "OrbitPlane.Spine.cancel_right",
    "OrbitPlane.Spine.change",
    "OrbitPlane.Spine.common_silent",
    "OrbitPlane.Spine.compact_anchor",
    "OrbitPlane.Spine.compact_plane",
    "OrbitPlane.Spine.compact_row",
    "OrbitPlane.Spine.compact_step",
    "OrbitPlane.Spine.compact_zero",
    "OrbitPlane.Spine.contact_mirror",
    "OrbitPlane.Spine.contact_plane",
    "OrbitPlane.Spine.corner",
    "OrbitPlane.Spine.cover",
    "OrbitPlane.Spine.crossing",
    "OrbitPlane.Spine.detect",
    "OrbitPlane.Spine.diag_point",
    "OrbitPlane.Spine.diagonal",
    "OrbitPlane.Spine.divide_left",
    "OrbitPlane.Spine.divide_right",
    "OrbitPlane.Spine.double_zero",
    "OrbitPlane.Spine.exchange_grid",
    "OrbitPlane.Spine.exchange_ray",
    "OrbitPlane.Spine.first_slide",
    "OrbitPlane.Spine.four",
    "OrbitPlane.Spine.frame",
    "OrbitPlane.Spine.height",
    "OrbitPlane.Spine.high",
    "OrbitPlane.Spine.horizontal_section",
    "OrbitPlane.Spine.incidence",
    "OrbitPlane.Spine.inverse_undo",
    "OrbitPlane.Spine.inverse_undo_right",
    "OrbitPlane.Spine.labels",
    "OrbitPlane.Spine.left_dist",
    "OrbitPlane.Spine.live",
    "OrbitPlane.Spine.live_grid",
    "OrbitPlane.Spine.local_spine",
    "OrbitPlane.Spine.marks",
    "OrbitPlane.Spine.move",
    "OrbitPlane.Spine.moves",
    "OrbitPlane.Spine.mul_assoc",
    "OrbitPlane.Spine.no_double_zero",
    "OrbitPlane.Spine.normalize",
    "OrbitPlane.Spine.not_two",
    "OrbitPlane.Spine.on_ray",
    "OrbitPlane.Spine.origin_form",
    "OrbitPlane.Spine.origin_slide",
    "OrbitPlane.Spine.orthogonal",
    "OrbitPlane.Spine.own_probe",
    "OrbitPlane.Spine.parallel_at",
    "OrbitPlane.Spine.parallel_axis",
    "OrbitPlane.Spine.parallel_product",
    "OrbitPlane.Spine.parallel_pull",
    "OrbitPlane.Spine.pencil_orbit",
    "OrbitPlane.Spine.perp",
    "OrbitPlane.Spine.perpendicular_crossing",
    "OrbitPlane.Spine.planar",
    "OrbitPlane.Spine.plus_assoc",
    "OrbitPlane.Spine.plus_medial",
    "OrbitPlane.Spine.predecessor",
    "OrbitPlane.Spine.product",
    "OrbitPlane.Spine.product_nonzero",
    "OrbitPlane.Spine.projection",
    "OrbitPlane.Spine.radial_image",
    "OrbitPlane.Spine.read",
    "OrbitPlane.Spine.reciprocal_probe",
    "OrbitPlane.Spine.right_dist",
    "OrbitPlane.Spine.ring",
    "OrbitPlane.Spine.row_zero",
    "OrbitPlane.Spine.separate",
    "OrbitPlane.Spine.separates",
    "OrbitPlane.Spine.shift",
    "OrbitPlane.Spine.silent",
    "OrbitPlane.Spine.slice",
    "OrbitPlane.Spine.slice_unique",
    "OrbitPlane.Spine.slide_check",
    "OrbitPlane.Spine.slides",
    "OrbitPlane.Spine.split",
    "OrbitPlane.Spine.step_iff",
    "OrbitPlane.Spine.sweep",
    "OrbitPlane.Spine.symmetric",
    "OrbitPlane.Spine.thin",
    "OrbitPlane.Spine.times_zero_left",
    "OrbitPlane.Spine.times_zero_right",
    "OrbitPlane.Spine.two_sided_inverse",
    "OrbitPlane.Spine.unit_form",
    "OrbitPlane.Spine.unit_left",
    "OrbitPlane.Spine.unit_pair",
    "OrbitPlane.Spine.unit_right",
    "OrbitPlane.Spine.upright",
    "OrbitPlane.Spine.vertical",
    "OrbitPlane.TableOrbits.exchange",
    "OrbitPlane.TableOrbits.homogeneous",
    "OrbitPlane.TableSpine.spine",
    "OrbitPlane.Transport.bridge"
]
LINKS = {
    "OrbitPlane.Spine.ring": [
        "OrbitPlane.Spine.arithmetic",
        "OrbitPlane.Spine.right_dist",
        "OrbitPlane.Spine.plus_assoc",
        "OrbitPlane.Spine.not_two",
        "OrbitPlane.Spine.two_sided_inverse",
        "OrbitPlane.Spine.divide_left",
        "OrbitPlane.Spine.divide_right",
        "OrbitPlane.Spine.mul_assoc",
        "OrbitPlane.Spine.left_dist",
        "OrbitPlane.Spine.projection",
        "OrbitPlane.Spine.slides"
    ],
    "OrbitPlane.Spine.contact_mirror": [
        "OrbitPlane.Spine.cancel_right",
        "OrbitPlane.Spine.parallel_product"
    ],
    "OrbitPlane.CompactData.drawing": [
        "OrbitPlane.Transport.bridge",
        "OrbitPlane.LocalSpine.spine",
        "OrbitPlane.Spine.compact_step",
        "OrbitPlane.Spine.predecessor",
        "OrbitPlane.Spine.double_zero",
        "OrbitPlane.Spine.not_two",
        "OrbitPlane.Spine.compact_row"
    ],
    "OrbitPlane.Drawing.recover": [
        "OrbitPlane.Spine.ring",
        "OrbitPlane.Drawing.spine",
        "OrbitPlane.Spine.contact_mirror",
        "OrbitPlane.Drawing.decode",
        "OrbitPlane.Drawing.ratios",
        "AreaLaw.bootstrap_areas",
        "AreaLaw.area_arithmetic",
        "AreaLaw.gram_iff"
    ],
    "OrbitPlane.Paired.replay": [
        "OrbitPlane.Drawing.recover",
        "OrbitPlane.CompactData.drawing",
        "OrbitPlane.paired_iff",
        "AreaLaw.area_replay",
        "AreaLaw.survey_iff"
    ],
    "OrbitPlane.one_side_iff": [
        "OrbitPlane.Paired.replay",
        "OrbitPlane.draw_pair"
    ],
    "OrbitPlane.ClosedDrawing.solution": [
        "OrbitPlane.ClosedDrawing.read",
        "OrbitPlane.Drawing.recover",
        "OrbitPlane.one_side_iff",
        "supported_pencilOrbit",
        "AreaLaw.symmetry_limit"
    ],
    "OrbitPlane.Paired.solution": [
        "OrbitPlane.closed_generation"
    ],
    "OrbitPlane.exact_table": [
        "OrbitPlane.closed_iff",
        "AreaLaw.exact_table",
        "supported_pencilOrbit",
        "supported_area"
    ],
    "supported_pencilOrbit": [
        "pencilOrbit_report",
        "pencilOrbitBook_read",
        "runPencilOrbit",
        "OrbitPlane.Drawing.recover",
        "OrbitPlane.one_side_iff"
    ]
}
AXIS_LINKS = {
    "supported_pencilOrbit": ["internal", "recovered_support", "accepted_output", "support_congr",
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
        "initial": family("initial", INDEXED, 30, "029bbe9c9cd6bda84ab97c27cd23f78f29f5b8cda44285f3b1d822350b2e3623"),
        "signals": family("signals", SIGNALS, 92, "71f4b2af90b8dc4159cdb404e67d85d3ed514dcbaf9cc6618bd8dd382e89b488"),
        "whole": family("whole", WHOLE, 233, "d49af523071d24edc6a00b1ca585cd9c7ca71bb74add27939e00d86a5f86a289"),
        "probe": family("probe", PROBE, 408, "ceaca553845419d6f415d37491d9fa5b6600d0927fae4ad9b1d4c71502fb08c6"),
        "definitions": family("definitions", PRIMITIVES, 34, "a7c259d38eb519693d99d4bf485b6971cf6147869e05053767b2273c8ba3b9d1"),
    }
    for label in ["initial", "definitions", "probe"]:
        require(not any(n.startswith("Bool") for n in entries[label]), "External truth values")
    for label in ["initial", "definitions"]:
        terms = {n.split(".")[-1] for n in entries[label] if n.startswith("Concise.NativeIncidencePlane.")}
        require(terms == {"Corner", "Origin", "Radial", "Same"}, (label, terms))
        require(not any(n.startswith(PROFILE + x) for n in entries[label] for x in
                ("Seed.", "Projective", "IntrinsicSum", "AreaLaw.", "Continuity.", "KernelEdges",
                 "Generation.Planar", "Generation.Anchor", "Generation.Transpose")), label)
    for label in ["signals", "definitions", "initial", "probe"]:
        banned = ["Seed.Cube", "Seed.Dual", "Seed.Recompute", "Direction.Mobile", "Direction.MirrorAt",
                  "Generation.Anchor", "Generation.Transpose", "Generation.Planar", "Generation.Calibration",
                  "Projective.metric", "Projective.quadrance", "Projective.spread", "Projective.exponent",
                  "AreaLaw.SignedRatio", "AreaLaw.AreaArithmetic", "AreaLaw.GramAreas", "Continuity.Settled"]
        require(not {PROFILE + n for n in banned}.intersection(entries[label]), label)
    require(not any("AreaLaw." in n or "Mirror" in n or "Reflection" in n or "KernelEdges" in n or
                    "ReciprocalPanel" in n or "TableAction" in n for n in entries["probe"]), "Ring proof")
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 172 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 279 and d["theorem_count"] == 219, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 172, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 5625 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 160, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 1685, "Geometry closure")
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
            "Ring proof replay")

    compare = {"OrbitPlane.closed_iff", "OrbitPlane.ClosedDrawing.read"}
    geometric = ["Continuity.Cover", "Continuity.Settled", "Basis.SelectedLimits", "Basis.Coverage", "Basis.Basic", "Flow.GraphClosed",
                 "Flow.TableLimits", "Flow.Sample", "Seed.ReachedStep", "Flow.Continuity",
                 "Seed.InitialRows", "Seed.Limits", "Flow.Ready", "Flow.ClosedTable"]
    route_exclusions = {name: geometric for name in DIRECT if name not in compare}
    require(len(route_exclusions) == 158, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    late = {PROFILE + n for n in ("Direction.Mobile", "Generation.Planar", "Seed.ReciprocalPanel",
                                  "AreaLaw.survey_iff", "Seed.Dual")}
    require(late <= set(types), ("Unknown guard", late - set(types)))
    for root in ("OrbitPlane.Spine.contact_mirror", "OrbitPlane.CompactData.drawing"):
        require(not late.intersection(paths[PROFILE + root]), root)
    for root in ("supported_pencilOrbit", "OrbitPlane.ClosedDrawing.solution", "OrbitPlane.exact_table"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[PROFILE + root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 160 and set(independent) == direct and len(pure) == 119, "Arithmetic boundary")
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
    print("PASS  18 definitions, 160 proofs free of Nat, all 172 public theorems replayed")
