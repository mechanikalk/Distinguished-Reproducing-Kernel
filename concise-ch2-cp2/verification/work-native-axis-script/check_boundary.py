"""Validate the theorem coverage and the exact boundary of the point-only proofs."""
import json
import sys
from collections import Counter

from check_entrypoint import W, read, require


BASE = "Concise.NativeIncidenceDiagram."
AXIS = BASE + "LocalBook.Axis."
NUMERICAL = set("Int.add Int.mul Int.neg Int.sub Int.le Int.lt "
                "Nat.mul Nat.add Nat.sub Nat.pow Nat.lt Nat.le".split())
BRIDGES = {"no_return", "from_pressure", "redirect_origin", "return_reading"}
CHECKERS = ("NativeIncidenceDiagram.LocalCheck.", "NativeIncidenceDiagram.LocalBook.Three",
            "LocalBook.PointCheck.", "LocalBook.Axis.Serial", "NativeClosureProof.")
NUMBERED = CHECKERS + ("NativeIncidencePlane.Numeral", "LocalBook.Pressure")
MODEL = ("Concise.NativeCompleted", "Concise.NativeCauchy", "Concise.NativeGaussianRational",
         "Concise.NativeSelection.", "Concise.NativeRelationSelection.", BASE + "MarkedChart",
         BASE + "AxisData", BASE + "Journal.", BASE + "TransferBook.meaning",
         "Concise.NativeIncidencePlane.ChartMap")
REQUIRED = {
    "Machine.uniqueness_iff": "Machine.rival_disagrees Machine.rival_system Machine.unique",
    "boundary": "blank_iff no_return_iff_recursion Machine.termination_iff",
    "intrinsic": "gather reached_closed sound",
    "return_verification": "internal initial_rooted initial_direct proper_direct support_repair "
                           "accepted_output initial_support_iff RecGraph.value word_fixed blank_iff",
    "replay_iff": "includes_test locate_iff",
    "prior_frame": "no_alias no_return no_late_alias return_reading",
    "fold": "accepted_output from_inputs local_repair no_alias internal replay_iff prefix_missing",
    "feedback": "from_pressure Solution.frame no_alias support_iff internal statement_lift",
}


def distinct(items, label, count=None):
    result = set(items)
    require(len(result) == len(items), ("Duplicate", label))
    if count is not None:
        require(len(result) == count, (label, len(result), count))
    return result


def index(items, label, count, key="name"):
    distinct([item[key] for item in items], label, count)
    return {item[key]: item for item in items}


def public_theorems(report, rows):
    source = read(W / "theorems.json")
    explicit = index(source["theorems"], "Source proofs", 297)
    require(source["source_theorems"] == len(explicit) and
            source["axiom_distribution"] == {"none": 297}, "Source theorem totals")
    public = set()
    for name, item in explicit.items():
        row = rows[name]
        require(row["is_theorem"] and row["type"] == item["statement"]
                and row["module"] + ".lean" == item["file"] and item["axioms"] == [], name)
        require(name.startswith("_private.") == item["private"], ("Visibility", name))
        if not item["private"]:
            public.add(name)
    require(len(public) == 256 and len(explicit) - len(public) == source["private"] == 41,
            "Public and private theorem counts")
    for field in ("constructive", "geometric_roots"):
        require(distinct(report[field], field, 256) == public, field)
    return public


def proof_closures(report, rows, public):
    checks = index(report["dependency_checks"], "Proof paths", 256, "root")
    statements = index(report["statement_checks"], "Statements", 256)
    require(public == checks.keys() == statements.keys(), "Public proof and type coverage")
    paths = {}
    for root, check in checks.items():
        path = distinct(check["all_dependencies"], root)
        # A private declaration has a module prefix before its project namespace.
        project = {n for n in path if "Concise." in n}
        require(distinct(check["project_dependencies"], root) == project,
                ("Project dependency filter", root))
        types = distinct(statements[root]["type_constants"], root)
        require(root in project and types <= path, ("Incomplete closure", root))
        paths[root] = path
    for root, path in paths.items():
        for child in public & path:
            require(paths[child] <= path, ("Broken transitive closure", root, child))
    for name, needed in REQUIRED.items():
        missing = {AXIS + item for item in needed.split()} - paths[AXIS + name]
        require(not missing, ("Missing dependency", name, sorted(missing)))

    all_names = set().union(*paths.values())
    transitive = index(report["transitive_inventory"], "Transitive inventory", 1746)
    require(transitive.keys() == all_names, "Inventory differs from union of proof dependencies")
    imports = set(report["actual_imports"])
    require(not any(n.startswith(("Mathlib", "Drk")) for n in imports), "External imports")
    for name, item in transitive.items():
        require(item["module"] in imports and item["type"] and item["kind"] in
                {"theorem", "definition", "constructor", "inductive", "recursor"}, name)
        if name in rows:
            row = rows[name]
            require(item["module"] == row["module"] and item["type"] == row["type"] and
                    (item["kind"] == "theorem") == row["is_theorem"], ("Owner disagreement", name))
    blocked = (distinct(report["excluded_theorems"], "Earlier results", 23) |
               distinct(report["geometric_exclusions"], "Geometric exclusions", 8))
    require(len(blocked) == 31 and not all_names & blocked, "Blocked theorem dependencies")
    require(not any(prefix in name for name in all_names for prefix in MODEL),
            "Previous model dependency")
    return paths, transitive


def inventory():
    report = read(W / "core-owners.json")
    rows = index(report["rows"], "Owned declarations", 519)
    require(report["status"] == "passed" and report["owned_count"] == len(rows), "Ownership audit")
    require(sum(row["is_theorem"] for row in rows.values()) == report["theorem_count"] == 348,
            "Owned theorem count")
    require(distinct(report["owned_modules"], "Modules", 37) ==
            {row["module"] for row in rows.values()}, "Module coverage")
    for name, row in rows.items():
        require(row["axioms"] == [] and row["type"], name)
    public = public_theorems(report, rows)
    paths, transitive = proof_closures(report, rows, public)
    numerical = distinct(report["arithmetic_exclusions"], "Arithmetic exclusions", 12)
    require(numerical == NUMERICAL, "Arithmetic exclusion names")
    checked = distinct(report["point_criteria"], "Arithmetic checks", 176)
    intrinsic = distinct(report["intrinsic_proofs"], "Intrinsic proofs", 172)
    require(intrinsic <= checked <= public and checked - intrinsic == {AXIS + n for n in BRIDGES},
            "Arithmetic and intrinsic coverage")
    for root in checked:
        require(not paths[root] & numerical, ("Arithmetic dependency", root))
    for root in ("no_return", "from_pressure"):
        require(not any(n.startswith("List") or any(tag in n for tag in CHECKERS)
                        for n in paths[AXIS + root]), ("Checker dependency", root))

    pure = set().union(*(paths[n] for n in intrinsic))
    project = {n for n in pure if "Concise." in n}
    ambient = distinct(report["ambient_logic"], "Ambient logic", 50)
    require(len(pure) == 495 and len(project) == 445 and pure - project == ambient,
            "Intrinsic closure and ambient logic")
    require(not any(tag in n for n in pure for tag in NUMBERED), "Numbered dependency")
    for n in ambient:
        require(transitive[n]["module"].startswith("Init.") and
                not n.startswith(("Nat", "Int", "Bool", "List", "Array", "Prod", "String",
                                  "UInt", "Option", "Classical", "Quot", "Decidable")), n)
    language = index(report["language_checks"], "Language", 41)
    for name, item in language.items():
        deps = distinct(item["dependencies"], name)
        require(name in deps and deps <= project and not rows[name]["is_theorem"],
                ("Language outside point calculus", name))

    return dict(status="passed", public_statements=len(public), public_proofs_without_axioms=len(paths),
                declarations=len(rows), language_checks=len(language), exceptions={},
                constructive_roots=len(report["constructive"]), geometric_roots=len(report["geometric_roots"]),
                blocked_theorems=31, transitive_dependencies=len(transitive),
                project_dependencies=sum("Concise." in n for n in transitive),
                arithmetic_exclusions=report["arithmetic_exclusions"], checked_for_arithmetic=report["point_criteria"],
                required_proof_dependencies=REQUIRED, intrinsic_proofs=len(intrinsic),
                intrinsic_dependencies=len(pure), intrinsic_project_dependencies=len(project),
                intrinsic_private_project_dependencies=sum(n.startswith("_private.") for n in project),
                ambient_logic=[transitive[n] for n in sorted(ambient)],
                ambient_modules=dict(sorted(Counter(transitive[n]["module"] for n in ambient).items())),
                note="The intrinsic proofs retain Lean logic and their quantified hypotheses. "
                     "Numbered comparison and semantic interpretation are outside this subset. "
                     "These inventories describe constants reachable through the checked proof terms.")


if __name__ == "__main__":
    data = inventory()
    dest = W / "boundary.json"
    if sys.argv[1:] == ["--create"]:
        with dest.open("x") as out:
            json.dump(data, out, ensure_ascii=False, indent=2)
            out.write("\n")
    require(read(dest) == data, "Boundary index out of date")
    print("PASS  256 public proofs, 172 intrinsic proofs, 495 intrinsic dependencies and 50 Init declarations")
