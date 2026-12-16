"""Track definitions, explicit hypotheses and proof dependencies separately."""
import hashlib
import json
import re
import sys

from check_entrypoint import W, read, require, sources
from check_theorems import inventory as statements

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
STATE = "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State."
P = PROFILE + STATE
DEFINITIONS = "Narrow RowStages RowReading HeightTable WithinHeight FillsHeight HeightPartner".split()
TARGET = P + "joint_height_recovery"
OTHER_ROUTES = ["Continuity.Cover","Continuity.Filled","Continuity.Separated","Continuity.Settled","Basis.SelectedLimits","Basis.Coverage","Basis.Basic","Flow.GraphClosed","Flow.TableLimits","Flow.Sample","Seed.ReachedStep","Flow.Continuity","Seed.InitialRows","Seed.Limits","Flow.Ready","Flow.ClosedTable",STATE + "OneSource"]
REQUIRED = {
    "WholeComparison.unit_and_axes": "WholeComparison.exact_geometry OrbitSource.two_coordinates ReturnsAt.scale_only OrbitSource.incidence_plane",
    "geometry_from_incidence": "incidence_reading_iff start_reading OrbitSource.height_iff OrbitSource.bounds_iff",
    "geometry_without_unit": "geometry_normalization two_fixed",
    "unmarked_geometry_iff": "state_geometry_iff solution_iff",
    "joint_height_recovery": "ProbeFrame.source_of_no_box OrbitSource.intrinsic_chart OrbitSource.height_sufficient OrbitSource.height_unique OrbitSource.incidence_repeat OrbitSource.incidence_same OrbitSource.paired_reading OrbitSource.verified height_from_corner",
    "ProbeFrame.source_of_no_box": "ProbeFrame.thin_of_no_box ProbeFrame.separated_of_distinct",
    "OrbitSource.height_sufficient": "OrbitSource.unit_suffices WithinHeight FillsHeight",
    "OrbitSource.incidence_repeat": "incidence_table_along OrbitSource.height_links OrbitSource.height_marks",
    "OrbitSource.height_dual": "OrbitSource.product_at_height OrbitSource.height_at",
    "OrbitSource.bounds_iff": "OrbitSource.joint_height OrbitSource.height_iff",
    "OrbitSource.output_readback": "OrbitSource.height_output joint_height_iff OrbitSource.verified",
    "OrbitSource.independent_bounds": "OrbitSource.same_pairs OrbitSource.same_symmetries high_source low_source OrbitSource.bounds_iff",
    "joint_partners_iff": "OrbitSource.height_opposite OrbitSource.bounds_iff",
}


def fingerprint(names):
    return hashlib.sha256(("\n".join(sorted(names)) + "\n").encode()).hexdigest()


def inventory():
    d = read(W / "core-owners.json")
    r = read(W / "kernel-replay.json")
    index = statements()
    require(index == read(W / "theorems.json"), "Theorem statements")
    require(d["status"] == "passed" and all(not x["axioms"] for x in d["rows"]), "Axiom dependency")
    require(not any(m.startswith(("Mathlib", "Drk")) for m in d["actual_imports"]), "Foreign import")
    roots = {x["name"] for x in index["theorems"]}
    paths = {j["root"]: set(j["all_dependencies"]) for j in d["dependency_checks"]}
    require(set(paths) == set(d["constructive"]) == roots and len(roots) == 120, "Proof coverage")
    require(roots == {x["name"] for x in d["rows"] if x["is_theorem"]}, "Theorem mismatch")
    require(d["intrinsic_proofs"] == [TARGET], "Main proof")
    source_defs = []
    for src in sources():
        text = src.read_text()
        require(not re.search(r"^\s*(?:axiom|opaque|abbrev|inductive|class|structure|noncomputable|unsafe|partial)\b", text, re.M), src)
        source_defs.extend(re.findall(r"^def (\S+)", text, re.M))
    require(sorted(source_defs) == sorted(DEFINITIONS), "Definition mismatch")
    raw = {P + name for name in DEFINITIONS}
    auxiliary = {x["name"] for x in d["rows"] if not x["is_theorem"]} - raw
    require(len(auxiliary) == 9 and all(re.search(r"\.match_\d+_\d+$", k) for k in auxiliary),
            "Unexpected generated declarations")
    measurements = {x["root"]: set(x["all_dependencies"]) for x in d["measurement_definitions"]}
    require(set(measurements) == raw, "Reader definitions")
    initial = set.union(*measurements.values())
    require(fingerprint(initial) == "24d14e8c00183b48373bb49125928afb71329a7cfba68b9f70bb8ee4b2115c37",
            "Changed reader dependencies")
    families = {"initial": initial, "intrinsic": paths[TARGET], "all": set.union(*paths.values())}
    for k, expected in (("initial", raw), ("intrinsic", {TARGET}), ("all", roots)):
        run = r[k]
        require(set(run["roots"]) == expected and set(run["submitted"]) == families[k], (k, "Closure"))
        require(all(run[v] == 0 for v in ["initial_size", "import_count", "trust_level"]), k)
    for name, required in REQUIRED.items():
        missing = {P + n for n in required.split()} - paths[P + name]
        require(not missing, (name, missing))
    for k in ["initial", "intrinsic"]:
        blocked = set("Bool Nat Int List Cube Dual DualTests Scan JointStop OrbitTable ReturnsAt WholeComparison".split())
        require(not any(n.split(".")[-1] in blocked for n in families[k]), (k, "Unexpected shortcut"))
    require(not initial.intersection(roots | {P + n for n in ("OrbitSource", "ProbeFrame", "PathEquation")}),
            "Reader depends on the source proof")
    require(not any(n.startswith(("Nat", "Int", "List", "Float", "Rat")) for n in families["all"]),
            "Unexpected numerical dependency")
    pure = sorted(k for k, deps in paths.items() if not deps.intersection({"Bool", "Nat", "Int", "List"}))
    routes = sorted(k for k, deps in paths.items() if not any(PROFILE + s in deps for s in OTHER_ROUTES))
    require(len(pure) == 60 and TARGET in pure and len(routes) == len(roots), "Route coverage")
    return dict(public_roots=len(roots), explicit_definitions=sorted(raw), generated_helpers=sorted(auxiliary),
                roots_without_Nat=sorted(roots), roots_without_Bool_Nat_Int_List=pure,
                route_exclusions=routes, excluded_names=OTHER_ROUTES, required=REQUIRED,
                families={k: sorted(v) for k, v in families.items()},
                closure_sha256={k: fingerprint(v) for k, v in paths.items()})


if __name__ == "__main__":
    result = inventory()
    path = W / "boundary.json"
    if sys.argv[1:] == ["--create"]:
        with path.open("x") as out:
            json.dump(result, out, ensure_ascii=False, indent=2, sort_keys=True)
            out.write("\n")
    require(result == read(path), "Boundary index is out of date")
    print("PASS  7 explicit definitions, 120 proofs, three replay families and dependency checks")
