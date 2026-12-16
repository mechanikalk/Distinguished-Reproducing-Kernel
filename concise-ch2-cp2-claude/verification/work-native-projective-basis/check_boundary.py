"""Check exact kernel replay families, mathematical frontiers and the column test."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
DIRECT = [
    "Basis.Turning.no_box",
    "Basis.Turning.ground",
    "Basis.Turning.drawing_comm",
    "Basis.Turning.symmetric",
    "Basis.Turning.opposite_single",
    "Basis.Turning.times_zero",
    "Basis.Turning.square",
    "Basis.Turning.imag_unit",
    "Basis.Turning.imag_term",
    "Basis.Turning.real_plus_skew",
    "Basis.Turning.imag_norm",
    "Basis.cyclic_ratio",
    "Basis.cyclic_gap",
    "Basis.cyclic_squares",
    "Basis.motion_pole",
    "Basis.turn_of_motion",
    "Basis.Control.parameter",
    "Basis.select_limits",
    "Basis.SelectedLimits.all_limits",
    "Basis.steady",
    "Basis.still_live",
    "Basis.Turning.norm",
    "Basis.Turning.square_sum",
    "Basis.Turning.cyclic_ball",
    "Basis.Turning.fresh",
    "Basis.Turning.still_printed",
    "Basis.Turning.still_fast",
    "Basis.Turning.separated",
    "Basis.Turning.basic",
    "Basis.Full.intrinsic",
    "Basis.Intrinsic.full",
    "Basis.Intrinsic.turning",
    "Basis.Intrinsic.basic",
    "Basis.origin_spread",
    "Basis.spread_radius",
    "Basis.reading_radius",
    "Basis.same_radius",
    "Basis.turn_of_equal",
    "Basis.equal_of_motion",
    "Basis.radius_iff",
    "Basis.Measured.turning",
    "Basis.Measured.basic",
    "Basis.grid_pair",
    "Basis.norm_axis",
    "Basis.norm_product",
    "Basis.norm_ratio",
    "Basis.sum_norms",
    "Basis.radial_pair",
    "Basis.step_of_column",
    "Basis.represented_diagonal",
    "Basis.clean_of_reading",
    "Basis.clean_of_column",
    "Basis.quad",
    "Basis.spr",
    "Basis.two_zero",
    "Basis.triple",
    "Basis.no_loops",
    "Basis.all_matches",
    "Basis.column_exact",
    "Basis.centered_iff",
    "Basis.both_readings",
    "Basis.derive",
    "Basis.bootstrap",
    "Basis.from_column",
    "Basis.direct",
    "Basis.Sparse.lift",
    "Basis.ProjectiveTable.bootstrap",
    "Basis.combine",
    "Basis.Table.output",
    "Basis.CenteredTable.output",
    "Basis.CenteredTable.projective"
]
PRIMITIVES = [
    "Basis.Read",
    "Basis.Reciprocal",
    "Basis.Kernel",
    "Basis.Matches",
    "Basis.Column",
    "Basis.Centered",
    "Basis.Everywhere",
    "Basis.RecognizedReading",
    "Basis.Checks",
    "Basis.Table",
    "Basis.FullTable",
    "Basis.CenteredTable",
    "Basis.ProjectiveTable"
]
INDEXED = [
    "Basis.Still",
    "Basis.Separated",
    "Basis.Orbit",
    "Basis.Visits",
    "Basis.Coverage",
    "Basis.Emits",
    "Basis.Control",
    "Basis.Live",
    "Basis.Run"
]
LINKS = {
    "Basis.Turning.basic": [
        "Basis.Turning.fresh",
        "Basis.Turning.separated",
        "Basis.Turning.cyclic_ball",
        "Basis.cyclic_squares",
        "Basis.cyclic_gap",
        "Basis.Turning.imag_norm",
        "Basis.still_live"
    ],
    "Basis.Intrinsic.basic": [
        "Basis.turn_of_motion",
        "Basis.motion_pole",
        "Basis.Turning.basic"
    ],
    "Basis.Measured.basic": [
        "Basis.reading_radius",
        "Basis.turn_of_equal",
        "Basis.Turning.basic"
    ],
    "Basis.intrinsic_iff": [
        "Basis.Intrinsic.inputs",
        "Basis.point_finish",
        "Basis.keep_slices",
        "Basis.selected_of_three",
        "Basis.rapid_to_run",
        "Basis.run_to_rapid",
        "Basis.print_iff",
        "Basis.compile_iff",
        "Basis.fast_iff",
        "Basis.end_iff",
        "Basis.motion_of_three"
    ],
    "Basis.rows_iff": [
        "Basis.intrinsic_iff",
        "Seed.initial_rows"
    ],
    "Basis.Table.output": [
        "Basis.Intrinsic.basic",
        "Seed.Closed.replay"
    ],
    "Basis.full_iff": [
        "Basis.rows_iff",
        "Basis.Full.intrinsic"
    ],
    "Basis.clean_of_column": [
        "Basis.sum_norms",
        "Basis.represented_diagonal",
        "Basis.step_of_column",
        "Basis.reading_radius",
        "Basis.clean_of_reading"
    ],
    "Basis.centered_iff": [
        "Basis.clean_of_column",
        "Basis.column_exact",
        "Basis.two_zero",
        "Basis.triple",
        "Basis.no_loops",
        "Basis.all_matches"
    ],
    "Basis.bootstrap": [
        "Basis.centered_iff",
        "Basis.derive",
        "Seed.ReciprocalPanel.recover_metric",
        "Seed.ReciprocalPanel.ring",
        "Seed.ReciprocalPanel.no_return",
        "Seed.ReciprocalPanel.return_iff_values"
    ],
    "Basis.from_column": [
        "Basis.bootstrap",
        "Basis.column_exact"
    ],
    "Basis.ProjectiveTable.bootstrap": [
        "Basis.bootstrap",
        "Seed.Recognized.again"
    ],
    "Basis.Measured.reached": [
        "Basis.Measured.inputs",
        "Basis.column_iff",
        "Basis.reading_radius",
        "Basis.Measured.basic",
        "Basis.point_finish"
    ],
    "Basis.Sparse.extend": [
        "Basis.Sparse.lift",
        "Basis.Sparse.decode",
        "Flow.channel_recovery"
    ],
    "Basis.Sparse.unique_channel": [
        "Basis.Sparse.entry",
        "Basis.Sparse.tag",
        "Basis.Sparse.unique"
    ],
    "Basis.single_channel": [
        "Basis.CenteredTable.output",
        "Basis.Measured.reached",
        "Basis.signed_of_reading",
        "Flow.arithmetic",
        "Flow.channel_recovery",
        "Basis.recognition"
    ],
    "supported_basis": [
        "basis_report",
        "basisBook_justified",
        "runBasis",
        "basisBook_read",
        "flow_report",
        "Basis.Intrinsic.inputs",
        "Basis.signed_of_reading",
        "Basis.bootstrap"
    ],
    "return_basis": [
        "selected_basis",
        "supported_basis",
        "Projective.rebuild"
    ],
    "Basis.CenteredTable.solution": [
        "Basis.Table.output",
        "Basis.Measured.solution",
        "Basis.bootstrap",
        "Basis.direct",
        "Basis.Measured.feedback",
        "Flow.motions",
        "supported_basis"
    ],
    "Basis.exact_table": [
        "Basis.CenteredTable.solution",
        "Basis.signed_of_reading"
    ]
}
AXIS_LINKS = {
    "supported_basis": ["internal", "recovered_support", "accepted_output", "support_congr",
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


def raw_graphs():
    return family("definitions", PRIMITIVES, 155, "78001c8683b3d1a5463d3bdc00573a831bb4420d91807e446e0ad3f051f29040")


def initial_graph():
    roots = family("initial", INDEXED, 59, "2d5544df10a5331bc17613c61800cbf0119298f907666ee0b68d62964fc73a60")
    require(not any(n.startswith("Bool") for n in roots), "Index uses external truth values")
    return roots


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 252 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 444 and d["theorem_count"] == 329, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 252, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 4485 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 71, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 939, "Geometry closure")
    for n in closure:
        require(not any(part in n for part in EXCLUDE), n)
        require(not n.startswith(("Nat", "Int", "List", "Float", "Rat")), n)
    for root, required in LINKS.items():
        missing = {PROFILE + x for x in required} - paths[PROFILE + root]
        require(not missing, (root, missing))
    for root, required in AXIS_LINKS.items():
        missing = {BOOK + "Axis." + x for x in required} - paths[PROFILE + root]
        require(not missing, (root, missing))
    raw = raw_graphs()
    earlier = initial_graph()
    require(set(raw) | set(earlier) <= set(types), "Unreplayed definition")

    # The analytic comparison is a separate theorem. In particular, no
    # completed stream, integer or point-limit premise enters the column proof.
    geometric = ["Basis.SelectedLimits", "Basis.Coverage", "Basis.Basic", "Basis.Turning",
                 "Flow.GraphClosed", "Flow.TableLimits", "Flow.Sample", "Seed.ReachedStep",
                 "Flow.Continuity", "Seed.InitialRows"]
    analytic = ["Flow.Sample", "Flow.TableLimits", "Flow.GraphClosed", "Flow.Continuity",
                "Flow.Ready", "Flow.ClosedTable"]
    route_exclusions = {
        **{name: geometric for name in ("Basis.clean_of_column", "Basis.centered_iff",
           "Basis.bootstrap", "Basis.from_column", "Basis.ProjectiveTable.bootstrap")},
        **{name: analytic for name in ("Basis.intrinsic_iff", "Basis.Measured.reached",
           "Basis.measured_iff", "Basis.recognition", "Basis.single_channel",
           "Basis.Sparse.extend", "Basis.Sparse.unique_channel", "Basis.Table.output")}
    }
    for root, excluded in route_exclusions.items():
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "Seed.Directions",
                     "SeedReport", "FlowReport", "BasisReport"] + excluded
        bad = paths[PROFILE + root].intersection(PROFILE + x for x in forbidden)
        require(not bad, (root, bad))
    for root in ("Basis.rapid_to_run", "Basis.run_to_rapid", "Basis.keep_slices",
                 "Basis.point_finish", "Basis.compile_iff", "Basis.print_iff"):
        deps = paths[PROFILE + root]
        require(not deps.intersection(BOOK + x for x in ("Three", "Pressure", "PointTests")), root)
        require(not deps.intersection(PROFILE + x for x in analytic), root)
    for root in ("supported_basis", "return_basis", "Basis.CenteredTable.solution"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[PROFILE + root], root)
    for root, count in [("Basis.bootstrap",719), ("Basis.from_column",722),
                        ("Basis.ProjectiveTable.bootstrap",730), ("Basis.Table.output",634),
                        ("Basis.Measured.reached",1592), ("Basis.intrinsic_iff",1567),
                        ("Basis.single_channel",2249), ("Basis.CenteredTable.solution",4439)]:
        require(len(paths[PROFILE + root]) == count, root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 98 and len(pure) == 72, "Arithmetic boundary")
    return dict(status="passed", raw_definitions=PRIMITIVES, raw_closure=raw,
                initial_closure=earlier, route_exclusions=route_exclusions,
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
    print("PASS  22 raw definitions, 71 intrinsic proofs, 252 public proof dependencies cover 268 explicit theorems")

