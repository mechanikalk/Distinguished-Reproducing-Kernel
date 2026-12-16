"""Check exact kernel replay families, mathematical frontiers and the single-channel readout."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
DIRECT = [
    "Flow.TableLimits.graph",
    "Flow.shift_transfer",
    "Flow.expr_transfer",
    "Flow.printed_transfer",
    "Flow.later_transfer",
    "Flow.positive_transfer",
    "Flow.norm_transfer",
    "Flow.ball_transfer",
    "Flow.near_transfer",
    "Flow.fast_transfer",
    "Flow.end_transfer",
    "Flow.at_transfer",
    "Flow.graph_transfer",
    "Flow.comparison",
    "Flow.calibrate",
    "Flow.rebuild",
    "Flow.available",
    "Flow.edge_value",
    "Flow.read_quadrance",
    "Flow.read_spread",
    "Flow.decode",
    "Flow.Fragment.panel",
    "Flow.Fragment.clean",
    "Flow.Fragment.witness",
    "Flow.Fragment.labels",
    "Flow.Fragment.unit",
    "Flow.Fragment.pair",
    "Flow.Fragment.filled",
    "Flow.Fragment.extends_entries",
    "Flow.Fragment.return_edges",
    "Flow.Fragment.powers",
    "Flow.Fragment.fixed",
    "Flow.from_channel",
    "Flow.Fragment.single",
    "Flow.Fragment.unique",
    "Flow.Decodes.fragment",
    "Flow.identify",
    "Flow.arithmetic",
    "Flow.bootstrap"
]
PRIMITIVES = [
    "Flow.Missing",
    "Flow.Contact",
    "Flow.Diagonal",
    "Flow.UnitMark",
    "Flow.IsQuadrance",
    "Flow.Rebuild",
    "Flow.Evaluate",
    "Flow.Invert",
    "Flow.Signed",
    "Flow.Channel",
    "Flow.Repeatable",
    "Flow.Describes",
    "Flow.Admitted"
]
INDEXED = [
    "Flow.Later",
    "Flow.Printed",
    "Flow.Positive",
    "Flow.SquareNorm",
    "Flow.Ball",
    "Flow.Near",
    "Flow.FastGraph",
    "Flow.End",
    "Flow.At",
    "Flow.GraphThrough",
    "Flow.Parameter"
]
LINKS = {
    "Flow.bootstrap": [
        "Flow.from_channel",
        "Flow.Fragment.clean",
        "Flow.Fragment.unit",
        "Flow.Fragment.powers",
        "Seed.ReciprocalPanel.ring",
        "Seed.ReciprocalPanel.measurements",
        "Seed.ReciprocalPanel.return_iff_values",
        "Seed.ReciprocalPanel.recover"
    ],
    "Flow.Fragment.unique": [
        "Flow.Fragment.single",
        "Flow.Fragment.unit"
    ],
    "Flow.TableLimits.graph": [
        "Seed.ReciprocalPanel.slice",
        "Flow.TableLimits",
        "Flow.GraphClosed"
    ],
    "Flow.graph_iff": [
        "Flow.toExpr_iff",
        "Flow.toCode_iff",
        "Flow.Indexed.fast_iff",
        "Flow.Indexed.end_iff",
        "Flow.trace_of_stream",
        "Flow.stream_of_trace"
    ],
    "Flow.Continuity.reached": [
        "Flow.square_step",
        "Flow.norm_speed",
        "Flow.graph_square",
        "Flow.step_arrives",
        "Flow.Moving.exact_product"
    ],
    "Flow.sample_reached": [
        "Flow.Sample.interleave",
        "Flow.Sample.square",
        "Flow.Sample.step",
        "Flow.norm_speed",
        "Flow.Moving.exact_product"
    ],
    "Flow.Ready.reached": [
        "Flow.TableLimits.graph",
        "Flow.Continuity.reached",
        "Flow.graph_iff",
        "Seed.InitialRows.constraints"
    ],
    "Flow.channel_recovery": [
        "Flow.axis_gap",
        "Flow.axis_row",
        "Flow.ratio_row",
        "Flow.gap_ratio",
        "Flow.decode",
        "Flow.comparison",
        "Seed.align_rows",
        "Seed.reached_no_loop"
    ],
    "Flow.read_back": [
        "Flow.channel_recovery",
        "Flow.graph_transfer",
        "Flow.arithmetic",
        "Flow.Fragment.fixed"
    ],
    "Flow.one_table": [
        "Flow.read_back",
        "Flow.Ready.reached",
        "Flow.motions",
        "Seed.reached_definite",
        "Seed.exact_orbits",
        "Seed.reach_iff"
    ],
    "Flow.single_channel": [
        "Flow.one_table",
        "Flow.recognition",
        "Flow.close_of_dual",
        "Flow.ClosedTable.output"
    ],
    "supported_flows": [
        "flowBook_justified",
        "flowBook_read",
        "flow_report",
        "runFlows",
        "seed_report",
        "frame_report",
        "Seed.InitialRows.inputs",
        "Flow.sample_reached",
        "Flow.Continuity.reached"
    ],
    "return_flows": [
        "selected_flows",
        "supported_flows",
        "Projective.rebuild"
    ],
    "Flow.ClosedTable.solution": [
        "Flow.one_table",
        "Flow.read_back",
        "Flow.motions",
        "Flow.ClosedTable.output",
        "supported_flows",
        "flow_report",
        "Seed.InitialRows.constraints"
    ]
}
AXIS_LINKS = {
    "supported_flows": ["internal", "recovered_support", "accepted_output", "support_congr",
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
    return family("definitions", PRIMITIVES, 102, "fcb5670af1083fd151c99d3640a890fdbba34ee4aa2f0097ab175e24ef90de1f")


def initial_graph():
    roots = family("initial", INDEXED, 50, "82afdc70d1c8cc546a2f57d02a69f7b006af84e7e7841d661eb251ba305752df")
    require(not any(n.startswith("Bool") for n in roots), "Index uses external truth values")
    return roots


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 190 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 410 and d["theorem_count"] == 263, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 190, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 4134 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 39, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 783, "Geometry closure")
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

    # Audit narrower implications separately from the report, which
    # deliberately includes older implications with stronger premises.
    route_exclusions = {
        "Flow.bootstrap": ["Flow.Repeatable", "Flow.Continuity", "Seed.ReachedStep",
                           "Flow.GraphClosed", "Flow.TableLimits", "Flow.Sample"],
        "Flow.sample_reached": ["Flow.Continuity", "Flow.GraphClosed", "Flow.TableLimits"],
        "Flow.Continuity.reached": ["Flow.Sample", "Flow.TableLimits"],
        "Flow.Ready.reached": ["Flow.Sample", "Seed.MatchingSamples", "Seed.AxisDiagonals"],
        "Flow.graph_iff": ["Flow.Sample", "Flow.TableLimits"],
        "Flow.channel_recovery": ["Flow.Sample", "Flow.Continuity", "Flow.TableLimits"],
        "Flow.read_back": ["Flow.Sample", "Flow.Continuity"],
        "Flow.one_table": ["Flow.Sample", "Flow.ClosedTable"],
        "Flow.single_channel": ["Flow.Sample"]
    }
    for root, excluded in route_exclusions.items():
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "Seed.Directions",
                     "SeedReport", "FlowReport"] + excluded
        bad = paths[PROFILE + root].intersection(PROFILE + x for x in forbidden)
        require(not bad, (root, bad))
    for root in ("supported_flows", "return_flows", "Flow.ClosedTable.solution"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[PROFILE + root], root)
    for root, count in [("Flow.bootstrap",710), ("Flow.graph_iff",1319), ("Flow.sample_reached",1145),
                        ("Flow.Ready.reached",1925), ("Flow.one_table",2546),
                        ("Flow.single_channel",2553), ("Flow.ClosedTable.solution",4105)]:
        require(len(paths[PROFILE + root]) == count, root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 42 and len(pure) == 16, "Arithmetic boundary")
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
    print("PASS  24 raw definitions, 39 intrinsic proofs, 190 public proof dependencies cover 212 explicit theorems")
