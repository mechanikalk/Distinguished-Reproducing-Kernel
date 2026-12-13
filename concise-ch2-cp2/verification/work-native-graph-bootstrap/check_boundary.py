"""Check exact kernel replay families, mathematical frontiers and reconstruction from one projective reading."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
INDEXED = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DirectedReading",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversibleReading"
]
SIGNALS = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.GraphKernel"
]
WHOLE = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CompleteReading",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PresentedReading"
]
PROBE = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.directed_reading",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_kernel",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_product",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reading_complete",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reading_partners",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_product",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_scalar",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_start"
]
PRIMITIVES = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.GraphProduct"
]
DIRECT = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.complete_reading_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_bootstrap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_of_reading",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_projects",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.directed_reading",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_fold",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_kernel",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_product",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_solution",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.measured_complete",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reading_complete",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reading_measures",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reading_partners",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_iff_measured",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_product",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_scalar",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_start"
]
LINKS = {
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.directed_reading": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.raw_read",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.detected_exact",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.drawn_form"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_kernel": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.raw_read",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.detected_exact"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_product": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.antipode_decoder",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FactorGeometry.arithmetic"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_start": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.directed_reading",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.geometry_flip"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_scalar": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_start"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_product": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_scalar",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_product"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reading_partners": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_scalar",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_kernel",
        "OrbitPlane.Polar.regenerate"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reading_complete": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.start_equiv",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_start",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.factor_geometry",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.detected_exact"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reading_measures": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.direct_dual",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_start",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_kernel",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reconstructs.measures"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.measured_complete": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MeasureReturn.decode",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reading_complete",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reading_measures",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.measure_unique"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.complete_reading_iff": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.measured_complete",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reading_measures"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_iff_measured": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reading_measures",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.measured_complete"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_solution": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reading_measures",
        "OrbitPlane.Polar.regenerate",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_kernel",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.projection_return",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.antipode_decoder",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_product"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_projects": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_solution",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.factors_datum",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reading_complete",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.geometry_test"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_bootstrap": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_projects",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.antipode_decoder",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.projection_return"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_of_reading": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_bootstrap",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_solution"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_fold": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_solution",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reading_complete",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.direct_dual",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Reconstructs.measures"
    ],
    "bootstrap_report": [
        "antipode_report",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_product",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.reversal_iff_measured",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.complete_reading_iff",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_of_reading",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_bootstrap",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.graph_fold"
    ],
    "supported_bootstrap": [
        "bootstrap_report",
        "runBootstrap",
        "bootstrapBook_read"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bootstrap_table": [
        "supported_bootstrap",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.antipode_table"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.bootstrap_closed": [
        "supported_bootstrap",
        "bootstrap_report",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.datum_bootstrap"
    ]
}
AXIS_LINKS = {
    "supported_bootstrap": ["internal", "recovered_support", "accepted_output", "support_congr",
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
        "initial": family("initial", INDEXED, 67, "2c37eee49927d73a21e5f5c159ef9ab60d7635b84a5eb113080b2a7f0642895e"),
        "signals": family("signals", SIGNALS, 69, "56bbd38965ade3f22a7037e188ce451174bf16bd63387240ae8d7f8cccf9f790"),
        "whole": family("whole", WHOLE, 100, "99bc7dbb44aae92e5189db580611f17dcb5956b7f7a0453afaff528383c7499b"),
        "probe": family("probe", PROBE, 2093, "6ec59386a4ae81552d7e9fd6c7eaeb60f58955d40d70975e076744b489f4c398"),
        "definitions": family("definitions", PRIMITIVES, 31, "ecdaba8aa065d606aa1cd1b8e92f25cf8a31d9f479563ba92df3651e8773ea11"),
    }
    local = PROFILE + "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State."
    for label in ("initial", "definitions", "signals", "whole"):
        blocked = (".CutFrame", ".Spine", ".Start", ".Anchor", ".GraphSolution", ".ChartSample",
                   ".Commute", ".Abelian", ".CommonProbe", ".SingleMissing", ".Measures", ".Datum",
                   ".Reconstructs", ".MeasureReturn", ".CutArithmetic", ".MeasureRead", ".LiveReading",
                   ".HalfTurn", ".ChartTest", ".AdmitsLift", ".Regrow", ".SymmetricLabels", ".NormsCentral")
        require(not any(n.endswith(blocked) for n in entries[label]), label)
        require({local + n for n in ("Detected", "TableOne", "TestPair", "TableOpposite", "TableCentre")}
                <= set(entries[label]), "Missing table operation")
    for label in ("initial", "definitions", "whole"):
        require(not any(n.endswith((".Cube", ".Dual", ".LiftTable", ".Volume", ".GraphKernel"))
                        for n in entries[label]), "Kernel supplied to input")
    for label in ("definitions", "signals", "initial"):
        require(not any(n.endswith((".FactorGeometry", ".RowGraph", ".RowMeasure", ".PresentedReading",
                        ".FactorTimes", ".Times", ".CutRead")) for n in entries[label]), label)
    for label in ("initial", "whole"):
        require({local + "Exchangeable", PROFILE + "Projective.form"} <= set(entries[label]), label)
        require(not any(n.endswith((".GraphProduct", ".Times", ".times", ".ProjectiveTimes"))
                        for n in entries[label]), "Product supplied in reversal test")
    require({local + "FactorGeometry", local + "RowGraph"} <= set(entries["whole"]), "Geometry")
    require(not any(n.startswith("Bool") for n in entries["definitions"]), "Unexpected sign")
    require(PROFILE + "Projective.times" in entries["definitions"], "Product calculation")
    require(PROFILE + "Seed.Dual" in entries["signals"], "Kernel calculation")
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 27 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 68 and d["theorem_count"] == 41, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 27, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 8889 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 17, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 3376, "Geometry closure")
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
    require(len(route_exclusions) == 17, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    local = PROFILE + "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State."
    require(not any(n.endswith((".Reconstructs", ".MeasureReturn", ".Regrow", ".LiftTable",
                                ".SingleMissing", ".CommonProbe", ".MeasureRead", ".LiveReading",
                                ".GraphSolution", ".CutFrame", ".AdmitsLift"))
                    for n in families["probe"]), "Earlier proof used the later feedback rule")
    require(local + "Measures" not in families["probe"], "Assumed measurement of a kernel")
    require(set(PROBE) <= set(DIRECT), "Early proofs")
    for root in (PROFILE + "supported_bootstrap", local + "bootstrap_closed",
                 local + "bootstrap_table"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 17 and set(independent) == direct and len(pure) == 0, "Arithmetic boundary")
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
    print("PASS  6 definitions, 17 proofs free of Nat, all 27 public theorems replayed")
