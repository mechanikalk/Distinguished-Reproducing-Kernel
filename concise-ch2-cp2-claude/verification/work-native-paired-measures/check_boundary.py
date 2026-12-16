"""Verify the paired measurements, direct input vocabulary and proof dependencies."""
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


INDEXED = state_names("PositiveEntry NegativeEntry PairedBalance PositiveValues NegativeValues ValueGraph")
DIRECT = state_names("""
positive_entry
negative_entry
paired_balance
positive_values
negative_values
unique_reading
WholeComparison.positive
WholeComparison.negative
WholeComparison.negative_domain
WholeComparison.missing
WholeComparison.agree_values
WholeComparison.positive_graph
WholeComparison.decode_pair
WholeComparison.paired
WholeComparison.paired_reply
WholeComparison.paired_unique
""")
LINKS = {STATE + name: state_names(uses) for name, uses in {
    "positive_entry": "axis_pairing drawn_add",
    "negative_entry": "axis_pairing drawn_add",
    "paired_balance": "axis_product drawn_add read_gram",
    "positive_values": "positive_entry paired_balance",
    "negative_values": "negative_entry paired_balance",
    "WholeComparison.positive": "positive_values signed_domains unique_reading",
    "WholeComparison.negative": "negative_values signed_domains unique_reading",
    "WholeComparison.negative_domain": "negative_values signed_domains projection_domains",
    "WholeComparison.missing": "negative_values absent_diagonal",
    "WholeComparison.agree_values": "positive_values orbit_quadrance_at orbit_spread_at pencil_values",
    "WholeComparison.positive_graph": "WholeComparison.agree_values",
    "WholeComparison.decode_pair": "WholeComparison.positive_graph positive_values negative_values pencil_detect",
    "WholeComparison.paired": "WholeComparison.arithmetic WholeComparison.decode_pair WholeComparison.missing WholeComparison.positive WholeComparison.negative WholeComparison.negative_domain",
    "WholeComparison.paired_reply": "WholeComparison.fold WholeComparison.paired",
    "WholeComparison.paired_unique": "orbit_table_unique WholeComparison.positive_graph"
}.items()}
for side in ("positive_values", "negative_values"):
    LINKS[STATE + side].append("OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.identified")
LINKS.update({
    "paired_report": ["total_report", STATE + "WholeComparison.paired_reply", STATE + "WholeComparison.paired_unique"],
    "paired_justified": ["paired_report"],
    "paired_membership": ["paired_justified", "totalBook_iff"],
    "paired_read": ["paired_membership"],
    "paired_witness": ["total_levels", STATE + "WholeComparison.paired"]
})
AXIS_LINKS = {}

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
    initial = family("initial", INDEXED, 38, "69acbfa0d35434e03a7da9c550a59da6001202125cf02ec016fbd843cb45efc0")
    expected = set("""And Eq Exists False Iff Not Or And.intro Eq.refl Exists.intro Iff.intro Or.inl Or.inr
    Concise.NativeIncidencePlane.Origin Concise.NativeIncidencePlane.Radial Concise.NativeIncidencePlane.Same""".split())
    expected.add(BOOK + "SameRow")
    expected.update(PROFILE + n for n in ("ConstantRow", "KernelEdges", "OrbitPlane.Aligned", "Seed.Agree"))
    expected.update(PROFILE + STATE + n for n in """AlongPencil DrawAdd LineMotion LinkedPair Links PointShift
        RespectsPencils SymmetryPairing SymmetryProduct AlongPencil.mk RespectsPencils.mk""".split())
    expected.update(PROFILE + n for n in INDEXED)
    require(set(initial) == expected, "Value graph dependencies")
    return dict(initial=initial)


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 21 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 33 and d["theorem_count"] == 21, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 21, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 10396 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 16, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 4478, "Geometry closure")
    for n in closure:
        require(not any(part in n for part in EXCLUDE), n)
        require(not n.startswith(("Nat", "Int", "List", "Float", "Rat")), n)
    require({PROFILE + n for n in LINKS} | {PROFILE + STATE + "unique_reading"} == names, "Link coverage")
    for root, required in LINKS.items():
        missing = {PROFILE + x for x in required} - paths[PROFILE + root]
        require(not missing, (root, missing))
    families = raw_families()
    for name, members in families.items():
        require(set(members) <= set(types), name)
    geometric = ["Continuity.Cover", "Continuity.Settled", "Basis.SelectedLimits", "Basis.Coverage", "Basis.Basic", "Flow.GraphClosed",
                 "Flow.TableLimits", "Flow.Sample", "Seed.ReachedStep", "Flow.Continuity",
                 "Seed.InitialRows", "Seed.Limits", "Flow.Ready", "Flow.ClosedTable"]
    require({name for name in DIRECT if any(PROFILE + p in paths[PROFILE + name] for p in geometric)}
            == set(), "Coverage and settling frontier")
    route_exclusions = {name: geometric for name in DIRECT}
    require(len(route_exclusions) == 16, "Geometric proof set")
    for name in route_exclusions:
        forbidden = ["Uniform", "Seed.Interpreter", "WeakLifts", "SeedReport", "FlowReport",
                     "BasisReport", "DirectionReport", "GenerationReport", "ContinuityReport"] + geometric
        bad = paths[PROFILE + name].intersection(PROFILE + x for x in forbidden)
        require(not bad, (name, bad))
    forbidden_by_step = {"initial": ["Trial", "Scan", "Datum", "WholeComparison", "Bool", "Nat",
        "IntrinsicSum", "PointScale", "ProjectiveScale", "Plus", "Times", "metric", "Returned", "OrbitMeasure"]}
    require(not any(n.split(".")[-1] in forbidden_by_step["initial"] for n in families["initial"]),
            "Premature arithmetic or return test")
    from checkpoint import check_kernel
    runs = read(W / "kernel-replay.json")
    counts = {k: dict(roots=len(v["roots"]), submitted=len(v["submitted"]),
                      extra_recursors=len(v["generated_recursors"])) for k, v in runs.items()}
    check_kernel(d, dict(public_theorems=len(names), empty_kernel_replay=counts), dict(families=families))
    independent = sorted(n for n,v in paths.items() if "Nat" not in v)
    pure = sorted(n for n,v in paths.items() if not {"Bool","Nat","Int","List"}.intersection(v))
    require(len(independent) == 16 and set(independent) == direct and len(pure) == 0, "Arithmetic boundary")
    return dict(status="passed", families=families, route_exclusions=route_exclusions,
                explicit_theorems=idx["source_theorems"], public_roots=len(names),
                owned=len(d["rows"]), axiom_dependencies=[], geometric_proofs=DIRECT,
                geometric_closure=len(closure), geometric_exclusions=EXCLUDE,
                blocked_global_theorems=BLOCKED, roots_without_Nat=independent,
                roots_without_Bool_Nat_Int_List=pure, transitive_closure=len(types),
                early_exclusions=forbidden_by_step, required_paths=LINKS, required_axis_paths=AXIS_LINKS,
                sizes={n: len(paths[PROFILE+n]) for n in LINKS})


if __name__ == "__main__":
    data = inventory()
    dest = W / "boundary.json"
    if sys.argv[1:] == ["--create"]:
        with dest.open("x") as out:
            json.dump(data, out, ensure_ascii=False, indent=2)
            out.write("\n")
    require(read(dest) == data, "Dependency inventory out of date")
    print("PASS  6 definitions, 16 proofs free of Nat, all 21 public theorems replayed")

