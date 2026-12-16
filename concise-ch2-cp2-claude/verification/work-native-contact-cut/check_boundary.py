"""Check exact kernel replay families, mathematical frontiers and reconstruction from one projective reading."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
INDEXED = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cut",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CutUnit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CutZero",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SingleMissing"
]
SIGNALS = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CutInverse",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CutOpposite"
]
WHOLE = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.InvertOne",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OppositeOne",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReadOne"
]
PROBE = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.contact_cut",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.contact_missing",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_arithmetic",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_exists",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_frame",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_labels",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_marks",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_opposite",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_overlap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_pinned",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_read",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.endpoint_contact",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.endpoint_diagonal",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.endpoint_quadrance",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.endpoint_spread",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.measurement_values",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.missing_exact",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.missing_unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_arithmetic",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_decoder",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_unique"
]
PRIMITIVES = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CutFrame",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CutRead"
]
DIRECT = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.contact_cut",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.contact_missing",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_arithmetic",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_exists",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_frame",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_labels",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_marks",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_opposite",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_overlap",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_pinned",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_read",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.endpoint_contact",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.endpoint_diagonal",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.endpoint_quadrance",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.endpoint_spread",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.live_missing",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.measurement_values",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.missing_exact",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.missing_unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_arithmetic",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_datum",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_decoder",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_live",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_solution",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_state",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_unique",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.supplied_missing"
]
LINKS = {
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.contact_cut": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.measurement_values",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.endpoint_contact",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.endpoint_quadrance",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.endpoint_spread"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_marks": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_labels",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.contact_cut"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_pinned": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.contact_cut",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_marks"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_arithmetic": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_read",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_marks",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_opposite",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FactorGeometry.arithmetic",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.factor_inverse",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.endpoint_quadrance",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.endpoint_spread"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_overlap": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_marks",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_frame"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.contact_missing": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.endpoint_contact",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.endpoint_spread",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.endpoint_quadrance"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.missing_exact": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.contact_missing",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.contact_cut"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.missing_unit": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.contact_missing",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.missing_exact",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_marks"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_arithmetic": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_arithmetic",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.missing_unit",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.missing_exact"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_decoder": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_arithmetic",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_arithmetic"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_unique": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_overlap",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.contact_missing",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.missing_exact"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.supplied_missing": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.missing_exact",
        "OrbitPlane.Polar.identify"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.live_missing": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.MeasureReturn.decode",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.supplied_missing"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_state": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.live_missing",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_unique",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_decoder"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_live": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_state",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.factors_live"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_solution": [
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_decoder",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.live_missing",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_datum"
    ],
    "one_report": [
        "factors_report",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_live",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_decoder",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.cut_arithmetic"
    ],
    "supported_one": [
        "one_report",
        "runOne",
        "oneBook_read"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_table": [
        "supported_one",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.factors_table"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AdmitsLift.one_solution": [
        "supported_one",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AdmitsLift.completed",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_decoder",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.supplied_missing",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_datum"
    ],
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_closed": [
        "supported_one",
        "one_report",
        "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.one_datum"
    ]
}
AXIS_LINKS = {
    "supported_one": ["internal", "recovered_support", "accepted_output", "support_congr",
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
        "initial": family("initial", INDEXED, 17, "40bacb5cbd90464ee7634215ef7d64a8b556913de53bde5a8a5a203cd78d5950"),
        "signals": family("signals", SIGNALS, 54, "b785f6d42415cdb669b535e7acbd65338522f485f30eee5f9eeac73e8ece5a4b"),
        "whole": family("whole", WHOLE, 60, "3b7c8441c39d34d8232ed2594a345527151ae50b93e7b64dd9da1cbb8a613b8a"),
        "probe": family("probe", PROBE, 1108, "7cf953bb9c007522f32340534a96ec7952935298a18e7c4f4e69e907e68e0458"),
        "definitions": family("definitions", PRIMITIVES, 43, "71b63b39ce21aa86e34224550a195f0c4f939b4bb4974799da21a3ab7a10c1e2"),
    }
    for label in ["initial", "definitions", "signals", "whole"]:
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
    for label in ("initial", "definitions", "signals", "whole"):
        require(not any("Projective." in n or "AreaLaw." in n or "Polar.Tangent" in n or
                        "NativeIncidencePlane.Plus" in n or "NativeIncidencePlane.Times" in n
                        for n in entries[label]), "Supplied scalar or geometric measurement")
    for label in ("initial", "definitions", "signals", "whole"):
        require(not any(n.endswith((".Area", ".Volume", ".Dual", ".Anchor",
                                    ".Spine", ".MotionData", ".Path", ".Return", ".Datum", ".AtUnit", ".Abelian",
                                    ".Occupied", ".Input", ".Rebuilds", ".Reconstitute", ".Scan", ".Cube",
                                    ".Frame", ".Reach", ".Stable", ".Fixed", ".Calculates", ".Reading"))
                        for n in entries[label]), "Unexpected coordinate operation")
    return entries


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 38 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 120 and d["theorem_count"] == 74, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 38, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 8723 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 27, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 3331, "Geometry closure")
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
    require(len(route_exclusions) == 27, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    local = PROFILE + "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State."
    for label in ("definitions", "initial", "signals", "whole"):
        require(not any(n.endswith((".Walk", ".Mask", ".Action", ".Apply", ".Tangent", ".Volume",
                                    ".Responds", ".Ratios", ".Projected", ".Build", ".Normalized",
                                    ".Replays", ".FeedsBack", ".Separates", ".Reconstructs",
                                    ".Reproducing", ".Solution", ".RealizesTable", ".Spine", ".Commute",
                                    ".WeakSketch", ".Start", ".ContactUnit", ".Adjoint", ".Twin",
                                    ".Plus", ".Times", ".Pairing", ".Abelian", ".Anchor", ".Datum"))
                        for n in families[label]), "Supplied recovery property in raw incidence definition")
    banned = (".Exchangeable", ".CommonProbe", ".Crosses", ".Commute", ".Abelian", ".Start",
              ".Reconstructs", ".MeasureFrame", ".MeasureReturn", ".Regrow", ".LiftTable", ".AdmitsLift",
              ".ChartTest", ".Datum", ".Volume", ".Cube", ".Dual", ".RowBound", ".Measures",
              ".RowReturn", ".FlagPlane", ".MotionTest", ".MotionData", ".Replays")
    for label in ("initial", "definitions", "signals", "whole", "probe"):
        require(not any(n.endswith(banned) for n in families[label]), label)
    for label in ("initial", "definitions", "signals", "whole"):
        require(not any(n.endswith((".Slide", ".IntrinsicSum", ".ProbeSum", ".Dilation",
                          ".ProjectiveScale", ".Recorded", ".MotionCore", ".Resolve",
                          ".CellMotions", ".Rotation", ".ExchangeAxes", ".Distinguished",
                          ".ChartVector", ".ChartVolume", ".RowGraph", ".CutArithmetic"))
                        for n in families[label]), label)
    require(not any(n.endswith((".FactorGeometry", ".ReadPair", ".DrawFactor", ".RowMeasure",
                      ".FactorTimes", ".PointScale", ".PointShift", ".Radial", ".Spine"))
                    for n in families["initial"]), "Endpoint rules used supplied geometry")
    for root in ("contact_cut", "cut_marks", "cut_arithmetic", "cut_overlap"):
        require(not any(n.endswith((".SingleMissing", ".Missing", ".UnitMark")) for n in paths[local + root]), root)
    require(not any(n.endswith((".Measures", ".MeasureReturn", ".SingleMissing", ".Datum",
                                ".Abelian", ".Commute", ".Reconstructs"))
                    for n in families["whole"]), "Reader presupposes feedback or unique missing label")
    require(set(PROBE) == set(DIRECT) - {n.removeprefix(PROFILE) for n in direct
        if n.removeprefix(local) in ("supplied_missing", "live_missing", "one_state",
                                     "one_datum", "one_live", "one_solution")}, "Early proofs")
    for root in (PROFILE + "supported_one", local + "one_closed",
                 local + "one_table", local + "AdmitsLift.one_solution"):
        require({BOOK + "Three." + x for x in ("drawing_arithmetic", "idempotent_iff", "inverse",
                 "mixed_metric")} <= paths[root], root)
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 27 and set(independent) == direct and len(pure) == 0, "Arithmetic boundary")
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
    print("PASS  11 definitions, 27 proofs free of Nat, all 38 public theorems replayed")
