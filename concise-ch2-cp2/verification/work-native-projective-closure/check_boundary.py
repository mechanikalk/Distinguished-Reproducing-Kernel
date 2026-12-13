"""Check exact kernel replay families, mathematical frontiers and the original rows."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
DIRECT = [
    "Seed.moves",
    "Seed.Incidence.intrinsic_sum",
    "Seed.Incidence.projective_plus",
    "Seed.Incidence.projective_times",
    "Seed.Incidence.projective_scale",
    "Seed.Panel.commute",
    "Seed.Directed.panel",
    "Seed.Directed.stable",
    "Seed.geometric_iff",
    "Seed.ReciprocalPanel.ring",
    "Seed.ReciprocalPanel.pairing_iff",
    "Seed.ReciprocalPanel.measurements",
    "Seed.ReciprocalPanel.alignment",
    "Seed.ReciprocalPanel.exponent_three",
    "Seed.ReciprocalPanel.return_iff_grids",
    "Seed.ReciprocalPanel.loop_iff_return",
    "Seed.ReciprocalPanel.return_iff_recursion",
    "Seed.ReciprocalPanel.return_iff_values",
    "Seed.ReciprocalPanel.negative_edges",
    "Seed.ReciprocalPanel.recompute",
    "Seed.ReciprocalPanel.table_edges",
    "Seed.ReciprocalPanel.recover",
    "Seed.ReciprocalPanel.clear_iff",
    "Seed.generated_iff",
    "Seed.bootstrap",
    "Seed.fixed_iff",
    "Seed.closed_values",
    "Seed.null_closed",
    "Seed.from_measures",
    "Seed.ReciprocalPanel.measure_iff",
    "Seed.ReciprocalPanel.recover_metric",
    "Seed.PartialReadings.no_loop",
    "Seed.PartialReadings.unique",
    "Seed.PartialReadings.unchanged",
    "Seed.PartialReadings.powers",
    "Seed.PartialReadings.both_tests"
]
PRIMITIVES = [
    "IntrinsicSum",
    "ProjectivePlus",
    "ProjectiveTimes",
    "ProjectiveScale",
    "ProjectivePairing",
    "Projective.minus",
    "Projective.opposite",
    "Projective.star",
    "Projective.inverse",
    "Projective.bit",
    "Projective.both",
    "Projective.either",
    "Projective.Mark",
    "Projective.RecGraph",
    "Projective.exponent",
    "Projective.form",
    "Projective.denom",
    "Projective.domain",
    "Projective.metric",
    "Projective.quadrance",
    "Projective.spread",
    "Seed.NoReturn",
    "Seed.Clear",
    "Seed.Cube",
    "Seed.Dual",
    "Seed.NegativeEdges",
    "Seed.TableEdges",
    "Seed.SignAt",
    "Seed.Recompute",
    "Seed.Shift",
    "Seed.Interpreter",
    "MeasuredEdges",
    "Seed.ByQuadrance",
    "Seed.ReadingUnit",
    "Seed.Fill"
]
LINKS = {
    "Seed.Directed.panel": [
        "Seed.Directed.no_box",
        "Seed.Directed.symmetric",
        "Seed.moves"
    ],
    "Seed.ReciprocalPanel.ring": [
        "Seed.Panel.commute",
        "Seed.Incidence.projective_times",
        "Seed.Incidence.projective_plus",
        "Seed.ReciprocalPanel.inverse_laws"
    ],
    "Seed.ReciprocalPanel.measurements": [
        "Seed.ReciprocalPanel.pairing_iff",
        "Seed.Incidence.projective_scale",
        "Seed.ReciprocalPanel.metric_iff",
        "Seed.ReciprocalPanel.spread_iff",
        "Seed.ReciprocalPanel.quadrance_iff"
    ],
    "Seed.ReciprocalPanel.return_iff_grids": [
        "Seed.ReciprocalPanel.no_return_of_gap",
        "Seed.ReciprocalPanel.mark_loop_return"
    ],
    "Seed.ReciprocalPanel.recompute": [
        "Seed.ReciprocalPanel.table_edges",
        "Seed.ReciprocalPanel.calibrated",
        "Seed.ReciprocalPanel.negative_edges"
    ],
    "Seed.closed_values": [
        "Seed.bootstrap",
        "Seed.fixed_iff",
        "Seed.Closed.replay",
        "Seed.ReciprocalPanel.recover",
        "Seed.ReciprocalPanel.clear_iff",
        "Seed.ReciprocalPanel.return_iff_values"
    ],
    "Seed.InitialTable.completed": [
        "Seed.InitialRows.inputs",
        "Seed.InitialRows.constraints",
        "Seed.geometric_limits",
        "Seed.joint_iff"
    ],
    "Seed.InitialTable.solution": [
        "Seed.InitialTable.completed",
        "Seed.InitialRows.inputs",
        "Seed.ReciprocalPanel.clean_unit",
        "Seed.Closed.replay",
        "Seed.complete_of_dual",
        "supported_seeds",
        "seed_report"
    ],
    "Seed.interpreter_orbits": [
        "Seed.uniform_iff_interpreter",
        "Seed.uniform_mark_norms",
        "Seed.exact_orbits",
        "Seed.slopes",
        "Seed.ReciprocalPanel.alignment"
    ],
    "Seed.samples_all": [
        "Seed.align_rows",
        "Seed.column_step",
        "Seed.samples_iff",
        "Seed.orbit_samples"
    ],
    "Seed.Directed.readings": [
        "Seed.Directions.loops",
        "Seed.uniform_scalar_no_loop",
        "Projective.complete_iff",
        "Projective.returns"
    ],
    "Seed.Written.read": [
        "Seed.Writing.inputs",
        "Seed.ReciprocalPanel.readable_powers",
        "Seed.Writing.restored",
        "supported_seeds"
    ],
    "supported_seeds": [
        "seedBook_justified",
        "seedBook_read",
        "seed_report",
        "runSeeds",
        "frame_report"
    ],
    "supported_dual": [
        "Seed.complete_output",
        "Seed.complete_of_dual",
        "supported_seeds"
    ],
    "return_seeds": [
        "selected_seeds",
        "supported_seeds",
        "Projective.rebuild"
    ],
    "Seed.from_measures": [
        "Seed.PartialReadings.both_tests",
        "Seed.PartialReadings.label",
        "Seed.PartialReadings.no_loop",
        "Seed.PartialReadings.powers",
        "Seed.PartialReadings.unchanged",
        "Seed.PartialReadings.unique",
        "Seed.ReciprocalPanel.recover",
        "Seed.ReciprocalPanel.no_return_of_grids"
    ],
    "Seed.ReciprocalPanel.measure_iff": [
        "Seed.ReciprocalPanel.metric_edges",
        "Seed.ReciprocalPanel.defined",
        "Seed.ReciprocalPanel.measured_incidence"
    ],
    "Seed.table_to_measures": [
        "Seed.InitialTable.completed",
        "Seed.ReciprocalPanel.recover_metric",
        "Seed.column_complete",
        "Seed.samples_iff"
    ]
}
AXIS_LINKS = {
    "supported_seeds": ["internal", "recovered_support", "accepted_output", "support_congr",
                        "verification", "recover_inputs", "all_steps", "fold_by_location"],
    "Seed.InitialRows.constraints": ["Initial", "RowEquation", "RowEquation.back",
                                     "ThreeBack.pressure", "Back.input"],
    "Seed.Writing.inputs": ["no_late_alias", "supported_iff"]
}
BLOCKED = ["Three.irreflexive", "Three.row_laws", "Three.metric_iff_stable", "Three.rigidity",
           "solution_isomorphism", "solution_exists", "marked_unique"]
EXCLUDE = ["LocalBook.Axis.", "LocalBook.PointCheck.", "LocalBook.Pressure",
           "LocalBook.Profile.Uniform", "LocalBook.Profile.WeakLifts", "LocalBook.Three",
           "LocalBook.Restore", "LocalCheck.", "NativeClosureProof.", "GaussianCode",
           "PointTests", "ArithmeticLaws", "Projective.power", "Profile.Seed.Limits"]
LATE = ["LocalCheck.", "PointCheck.", "Certificate", "LocalBook.Axis.Readable",
        "LocalBook.Axis.Statement", "LocalBook.Axis.Support", "LocalBook.Axis.no_late_alias",
        "LocalBook.Profile.SeedReport", "LocalBook.Profile.Report", "SupportedSeeds",
        "LocalBook.Profile.Seed.Completed", "LocalBook.Profile.Seed.Closed", "LocalBook.levels"]


def raw_graphs():
    row = read(W / "kernel-replay.json")["definitions"]
    names = set(row["submitted"])
    require(set(row["roots"]) == {PROFILE + n for n in PRIMITIVES}, "Graph roots")
    expected = {PROFILE + n for n in PRIMITIVES + ["Dilation", "Dilation.mk", "ProbeSum",
                "ProbeSum.mk", "ConstantRow", "Projective.pairing", "Projective.plus", "Projective.times",
                "KernelEdges", "Seed.Expr", "Seed.Expr.imag", "Seed.Expr.unit", "Seed.Expr.zero",
                "Seed.Expr.shift", "Seed.Mate", "Seed.Pole"]}
    expected.update({"Concise.NativeIncidencePlane." + n for n in ("Origin", "Radial", "Same")})
    expected.add(BOOK + "SameRow")
    require({n for n in names if n.startswith("Concise.")} == expected, "Project primitives")
    logical = {"And", "Bool", "Decidable", "DecidableEq", "Eq", "Exists", "False",
               "Iff", "Not", "Or", "PUnit", "Unit", "instDecidableEqBool", "ite", "rfl"}
    require({n.split(".")[0] for n in names - expected} == logical, "Logical primitives")
    require(len(names) == 92 and len(row["submitted"]) == 92, "Graph closure")
    return sorted(names)


def initial_graph():
    row = read(W / "kernel-replay.json")["initial"]
    names = set(row["submitted"])
    require(set(row["roots"]) == {PROFILE + "Seed.InitialTable"}, "Initial definition")
    require(len(names) == len(row["submitted"]) == 314, "Initial closure")
    require({BOOK + x for x in ["Axis.Initial", "Axis.RowEquation", "readings", "meaning",
                                  "Profile.Seed.Recompute"]} <= names, "Earlier requirements")
    require("Nat" in names and any(n.endswith(".PointTests") for n in names), "Initial tests")
    require(BOOK+"Pressure" not in names and BOOK+"Three" not in names, "Bundled solution input")
    require(not any(part in n for part in LATE for n in names), "Later certificate in input")
    return sorted(names)


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 488 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 942 and d["theorem_count"] == 631, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 488, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 3874 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 36, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 750, "Geometry closure")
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
    proof = paths[PROFILE + "Seed.InitialRows.constraints"]
    require(len(proof) == 368 and BOOK + "Three" not in proof, "Initial constraint proof")
    require(not any(part in n for part in LATE for n in proof), "Later dependencies")
    require(not any(x in n for x in ["Certificate", "PointCheck.", "SeedReport", "Profile.Report"]
                    for n in paths[PROFILE + "Seed.InitialTable.completed"]), "Premature report")
    require(BOOK+"Certificate.original" in paths[PROFILE+"Seed.Writing.inputs"], "Earlier alias check")
    for root in ("supported_seeds", "return_seeds"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic","idempotent_iff","inverse",
                 "mixed_metric")} <= paths[PROFILE + root], root)
    for root, count in [("Seed.ReciprocalPanel.ring", 362), ("Seed.ReciprocalPanel.measurements", 446),
                        ("Seed.closed_values", 668), ("Seed.from_measures", 675), ("Seed.InitialTable.solution", 3702),
                        ("Seed.ReciprocalPanel.return_iff_grids", 410), ("Seed.InitialTable.completed", 1185)]:
        require(len(paths[PROFILE + root]) == count, root)
    require("Bool" not in paths[PROFILE+"Seed.ReciprocalPanel.ring"], "Predefined Boolean carrier")
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 312 and len(pure) == 226, "Arithmetic boundary")
    return dict(status="passed", raw_definitions=PRIMITIVES, raw_closure=raw,
                initial_closure=earlier, initial_exclusions=LATE, pressure_path=sorted(proof),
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
    print("PASS  Initial table and pressure separation, 35 raw definitions, 36 geometric proofs, "
          "488 public paths cover 505 explicit theorems")
