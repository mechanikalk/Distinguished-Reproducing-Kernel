"""Check exact kernel replay families, mathematical frontiers and the unit used in reconstruction."""
from check_entrypoint import W, read, require
from check_theorems import inventory as statements
import hashlib
import json
import sys

BOOK = "Concise.NativeIncidenceDiagram.LocalBook."
PROFILE = BOOK + "Profile."
INDEXED = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.Invariant",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.Still"
]
PRIMITIVES = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.Fixes",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.Reindexes",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.UnitRow"
]
DIRECT = [
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.fixes_compatible",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.invariant_unique",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.moves_unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.no_invariant_unit",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.residue_fixes",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.row_fixed",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.still_iff",
    "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.visible_unit"
]
REL = "OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational."
SEL = REL + "Selection."
LINKS = {
    SEL + "invariant_unique": [SEL + "still_iff"],
    SEL + "no_invariant_unit": [SEL + "moves_unit"],
    SEL + "residue_fixes": [SEL + "row_fixed", REL + "residue_formula", REL + "contains_row"],
    SEL + "visible_unit": [SEL + "fixes_compatible", SEL + "residue_fixes", SEL + "moves_unit"],
    SEL + "row_bootstrap": [REL + "subtable_decode", REL + "Presents.bootstrap", REL + "contains_row"],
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
    return {
        "initial": family("initial", INDEXED, 10, "8921878b3932af4cc4eebc91123b5fd4ee7641f1e63cffe42f64d7318fe27b0f"),
        "definitions": family("definitions", PRIMITIVES, 10, "d938f10e829c737613d4f9aea1a94b9befdb593087a0f14c481304c45532bc58"),
    }


def inventory():
    d = read(W / "core-owners.json")
    idx = statements()
    require(idx == read(W / "theorems.json"), "Theorem statement drift")
    names = {r["name"] for r in idx["theorems"] if not r["private"]}
    require(len(names) == len(d["constructive"]) == 9 and names == set(d["constructive"]), names)
    require(len(d["rows"]) == d["owned_count"] == 15 and d["theorem_count"] == 9, "Ownership")
    require(all(r["type"] and not r["axioms"] for r in d["rows"]), "Owned declarations")
    paths = {r["root"]: set(r["all_dependencies"]) for r in d["dependency_checks"]}
    require(set(paths) == names and len(d["dependency_checks"]) == 9, "Proof coverage")
    for r in d["dependency_checks"]:
        p = paths[r["root"]]
        require(len(p) == len(r["all_dependencies"]) and r["root"] in p, r["root"])
        require({n for n in p if "Concise." in n} == set(r["project_dependencies"]), r["root"])
    types = {r["name"]: r for r in d["transitive_inventory"]}
    require(len(types) == len(d["transitive_inventory"]) == 2311 and
            set(types) == set().union(*paths.values()), "Transitive coverage")
    require(all(r["kind"] not in ("axiom", "quotient", "opaque") and r["type"]
                for r in types.values()), "Unsupported primitive")
    require(not {BOOK + n for n in BLOCKED}.intersection(types), "Global proof dependency")
    require(all(r["name"] in types for r in idx["theorems"]), "Unreplayed private theorem")
    direct = {PROFILE + n for n in DIRECT}
    require(set(d["intrinsic_proofs"]) == direct and len(d["intrinsic_proofs"]) == 8, "Geometry roots")
    closure = set().union(*(paths[n] for n in direct))
    require(len(closure) == 2020, "Geometry closure")
    for n in closure:
        require(not any(part in n for part in EXCLUDE), n)
        require(not n.startswith(("Nat", "Int", "List", "Float", "Rat")), n)
    for root, required in LINKS.items():
        missing = {PROFILE + x for x in required} - paths[PROFILE + root]
        require(not missing, (root, missing))
    families = raw_families()
    for members in families.values():
        require(set(members) <= set(types), "Definition outside inventory")
        require("Bool" not in members, "Boolean input")
    for path in paths.values():
        require(not {"Nat", "Int", "List"}.intersection(path), "Arithmetic input")
        require(not any(part in n for n in path for part in EXCLUDE), "Coverage or global input")
    pure = sorted(n for n,v in paths.items() if "Bool" not in v)
    require(set(pure) == {PROFILE + SEL + x for x in ("still_iff", "invariant_unique", "row_fixed")}, pure)
    require(not any(n.endswith((".Pointed", ".Walk", ".Datum", ".Mask", ".Generates"))
                    for n in paths[PROFILE + SEL + "still_iff"]), "Incidence argument")
    return dict(status="passed", families=families, explicit_theorems=idx["source_theorems"],
                public_roots=len(names), owned=len(d["rows"]), axiom_dependencies=[],
                structural_proofs=DIRECT, structural_closure=len(closure), exclusions=EXCLUDE,
                roots_without_Nat=sorted(paths), roots_without_Bool_Nat_Int_List=pure,
                transitive_closure=len(types), required_paths=LINKS)


if __name__ == "__main__":
    data = inventory()
    dest = W / "boundary.json"
    if sys.argv[1:] == ["--create"]:
        with dest.open("x") as out:
            json.dump(data, out, ensure_ascii=False, indent=2)
            out.write("\n")
    require(read(dest) == data, "Dependency inventory out of date")
    print("PASS  5 definitions, 9 proofs free of Nat, all 9 public theorems replayed")
