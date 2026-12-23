"""Recheck the five general results and their witnesses with the shared project guard. Run python3 -B check.py."""
from hashlib import file_digest, sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
from collections import deque
import json
import re
import gzip
import os
import sys

HERE = Path(__file__).resolve().parent
SHARED = HERE.parent / "abc-internal"
# Reuse the pinned foundation and auditor infrastructure. No abc module is imported.
SUPPORT = {
    "support/terms.gz": "23ae8d7c7a5b62598b1e46f086d20dd0411b34dc7053f69391c230048549a6fe",
    "audit/Load.lean": "0935f15f18debb10195f3bf3af7a4a6e89f66f64a95e89cea29aa28fc55ceecf",
    "audit/runner.py": "63a05b7654aa71b88ae9d4d03532ce8d0a3552138a6e53afe89c2868d245c088",
    "audit/lean_guard.py": "9b7661e4fad78452da7b9a65bb547816d22d71e2be8339209415e982c3ade4b0",
}
PROOFS = {
    "ArrowGeometry": "Basis",
    "ArrowMeasurements": "ArrowGeometry",
    "ArrowHistory": "ArrowMeasurements",
    "ArrowPaired": "ArrowHistory",
    "ThermalFeedbackComparison": "ArrowPaired",
    "ThermalReconstruction": "ArrowPaired",
    "SightViews": "ArrowGeometry",
    "SightCollision": "ArrowGeometry",
    "SightFacts": "ArrowGeometry",
    "SightLoss": "SightCollision SightFacts",
    "SightReturn": "SightViews SightLoss",
    "ThermalException": "ThermalReconstruction",
    "ThermalSight": "ThermalFeedbackComparison SightReturn",
    "ThermalSymmetry": "ThermalFeedbackComparison",
    "ThermalObservability": "ThermalSight ThermalSymmetry ThermalException",
    "ThermalThree": "ThermalObservability",
}


NS = ("Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction."
      "Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.")
# Pair the five general results with their closed witnesses.
# STATEMENTS hashes their complete printed types in this package.
WITNESSES = {
    "thermal_feedback_witness": "thermal_feedback_from_datum",
    "thermal_rebuild_witness": "thermal_rebuild_from_datum",
    "sight_model": "sight_return",
    "thermal_sight_witness": "thermal_sight_from_datum",
    "thermal_three_witness": "thermal_three_from_datum",
}
STATEMENTS = {
    "thermal_feedback_from_datum": "72905fc06d17256cc32832da12a7d023c615a91e2cb7cdb055e386a41e48ca91",
    "thermal_feedback_witness": "d2a5d077aa698e789893ec67d1c5c0b13adb62ba6b8ac40da09571c2ca58afb3",
    "thermal_rebuild_from_datum": "95bf218df6dcf7d50c2776c003ad0bf6a6037054d8a72e58ef2d41de169027ac",
    "thermal_rebuild_witness": "631faf54017fb10b5ab496f9650f66f1eefb6fd9e7430e93348f15819ccc7daa",
    "sight_return": "8367f7c63b25db1bb0733d3299c3167080425216c25b38a3ed5be14a13e090aa",
    "sight_model": "8e86160060ec84bb340f16557fab46a246f3464bfe3068dd03890b3da3f09805",
    "thermal_sight_from_datum": "337d59d184ca71454cc8ccd87efc04c08d27eb7605a2067030d91ff94ae1ca1b",
    "thermal_sight_witness": "82cf70dd220af3191f7f10a3180c9f707886a0290a796689d6c73c9b9a6990f3",
    "thermal_three_from_datum": "63b7ab094f195fdbcbb1dc6f07ceb5fe0ae3cc92c3b0767e43dfc8f3a171417c",
    "thermal_three_witness": "f2795491ec9c72cc8f829e277a8eeaef5f4d9853ff35ca23b4a1de20ea4ec92f",
}
# Digest of the sorted selection ledger at 4fe8bb34e, shared with abc-internal/check.py.
SELECTION = "adb9fe4c2e12308887e485dead9cd3ae0c82e789a7ed72f0761b39c35de41219"
MANIFEST = "78de905bf874c0a115f133084a0cf40b00c3fe4f2d2cfadb84356a9abf6f1d43"
BASE_LEDGER = "e62848a4eb20e855fcd2f147e3690056e641ffd6b40e601649a0026c1aeb0250"
LOCAL_LEDGER = "6d9c53f31774aad3eae2046c03dd35936d0cbd9b4e2caaa2f8dc8979cdbd7e7c"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def files(root):
    paths = {p.relative_to(root).as_posix() for p in root.rglob("*.lean")}
    expected = {m + ".lean" for m in PROOFS} | {"audit/Replay.lean"}
    require(paths == expected, f"Unexpected Lean file list {paths ^ expected}")
    for name, dependency in PROOFS.items():
        text = (root / (name + ".lean")).read_text()
        imports = re.findall(r"^\s*import[ \t]+([^\n]+)$", text, re.M)
        require(imports == dependency.split(), "Changed imports in " + name)
    return {p: sha256((root / p).read_bytes()).hexdigest() for p in sorted(paths)}


def reachable(data, root):
    """Find a short path to each supplier, including references in types."""
    previous, todo = {root: None}, deque([root])
    while todo:
        n = todo.popleft()
        require(n in data, "Missing dependency " + n)
        for dep in data[n][3]:
            if dep not in previous:
                previous[dep] = n
                todo.append(dep)
    return previous


def printed_input(statement):
    """Compare the entire printed prefix offline. Replay compares the three Lean domains."""
    given, mark, _ = statement.partition(" →\n    (∃ e, Q e e)")
    require(mark, "Missing end of the printed datum")
    return given


def validate(data, local, excluded=()):
    require(all("⋯" not in data[n][2] and "⋯" not in data[n][4] for n in local if n in data),
            "Elided local term")
    original = set(reachable(data, NS + "polar_select"))
    locked = json.dumps(sorted(data[n] for n in original), ensure_ascii=False, separators=(",", ":"))
    require(len(original) == 3266 and original.isdisjoint(local) and
            sha256(locked.encode()).hexdigest() == SELECTION, "Selection changed")
    given = printed_input(data[NS + "polar_select"][2])
    general, used = set(), set()
    for short, expected in STATEMENTS.items():
        name = NS + short
        require(name in local and name in data and data[name][1] == "theorem", "Expected theorem " + short)
        require(sha256(data[name][2].encode()).hexdigest() == expected,
                "Changed full statement of " + short)
        deps = set(reachable(data, name))
        used.update(deps)
        if short in WITNESSES:
            main = NS + WITNESSES[short]
            require(data[name][2].startswith("∃ ") and
                    {main, NS + "polar_closed", NS + "polar_recover"} <= set(data[name][3]),
                    "Missing witness supplier for " + short)
        else:
            require(printed_input(data[name][2]) == given, "Changed input in " + short)
            require(original <= deps, "Missing selection dependency in " + short)
            general.update(deps)
        if short == "thermal_sight_from_datum":
            bridge = {"sight_loss", "sight_readback", "thermal_sight_stage",
                      "thermal_exception_reach", "thermal_rebuild_detect",
                      "thermal_stage_symmetry", "thermal_stage_order", "thermal_stage_mate",
                      "thermal_stage_threshold", "thermal_sight_peak"}
            require({NS + item for item in bridge} <= deps, "Missing link to the exceptional case")
        if short == "thermal_three_from_datum":
            bridge = {"thermal_first_disk", "thermal_blank_product", "thermal_blank_lower",
                      "thermal_blank_diameter", "thermal_blank_impossible", "thermal_second_no_blank",
                      "thermal_pair_blank", "thermal_sight_stage", "thermal_exception_reach",
                      "thermal_paired_cut"}
            # The union theorem also uses thermal_pair_blank. Its indirect presence
            # alone does not certify that this proof uses the third-stage production.
            direct = {"thermal_second_no_blank", "thermal_pair_blank",
                      "thermal_sight_stage", "thermal_exception_reach"}
            require({NS + item for item in bridge} <= deps and
                    {NS + item for item in direct} <= set(data[name][3]),
                    "Missing first-occurrence proof")
    require(local <= used, "Unused local declarations")
    require(used.isdisjoint(excluded) and not any(n.startswith(NS + "InternalAbc.") for n in used),
            "Unrelated shared theorem in proof")
    allowed = {"theorem", "definition", "inductive", "constructor", "recursor"}
    for n in used:
        require(data[n][1] in allowed and n != "sorryAx" and not n.startswith(("Mathlib", "Drk")),
                "Unsupported declaration " + n)
    require(all(n.startswith(("Concise.", "Contact.")) and data[n][1] in ("theorem", "definition")
                for n in general - original), "Additional host dependency")
    require(not any(n.startswith("Concise.FieldModel.") or n.split(".")[0] in
                    {"Nat", "OfNat", "HAdd", "HMul", "Add", "Mul"} for n in general) and
            NS + "polar_closed" not in general, "Model in a general proof")
    require((len(general), len(used)) == (3578, 6817), "Unexpected proof closure")
    return {n: data[n] for n in used}


def check_support(root):
    for name, expected in SUPPORT.items():
        with (root / name).open("rb") as handle:
            require(file_digest(handle, "sha256").hexdigest() == expected, "Unexpected shared dependency " + name)


def manifest():
    raw = (HERE / "audit/files.json").read_bytes()
    require(sha256(raw).hexdigest() == MANIFEST, "Source manifest changed")
    return json.loads(raw)


def saved():
    require(files(HERE) == manifest(), "Source hash mismatch")
    check_support(SHARED)
    base = (SHARED / "support/ledger.json.gz").read_bytes()
    require(sha256(base).hexdigest() == BASE_LEDGER, "Shared ledger changed")
    rows, _, _, bodies, excluded = json.loads(gzip.decompress(base))
    local = gzip.decompress((HERE / "audit/local.json.gz").read_bytes())
    require(sha256(local).hexdigest() == LOCAL_LEDGER, "Local ledger changed")
    added = json.loads(local)
    data = {r[0]: r for r in rows + added}
    require(len(data) == len(rows) + len(added), "Duplicate declarations")
    body = dict(bodies)
    body.update({r[0]: r[4] for r in added if r[4]})
    used = validate(data, {r[0] for r in added}, excluded)
    return used, body


def review(data):
    """Summarize the actual recorded closures without starting Lean."""
    baseline = set(reachable(data, NS + "polar_select"))
    print("Recorded dependencies only. Use --replay for a fresh kernel check.")
    print(f"polar_select   {len(baseline):,} declarations in the locked input proof")
    print("Each printed input matches polar_select. Counts include transitive dependencies.")
    general = set()
    for witness, theorem in WITNESSES.items():
        proof = set(reachable(data, NS + theorem))
        example = set(reachable(data, NS + witness))
        general.update(proof)
        print(f"  {theorem:30} {len(proof):5,}   with {witness}  {len(example):,}")
    print(f"Union of general proofs   {len(general):,} declarations")
    print(f"With closed witnesses     {len(data):,} declarations")
    print("The general proofs exclude native Nat arithmetic and the field model.")
    print("No axiom, quotient or InternalAbc declaration is in the recorded dependencies.")


def resolve(data, query):
    names = sorted(n for n in data if n == query or n.endswith("." + query))
    require(len(names) == 1, f"Expected one declaration for {query}, found {names}")
    return names[0]


def show(data, bodies, queries):
    for query in queries:
        name = resolve(data, query)
        text = data[name][2]
        if name in bodies:
            text += " :=\n" + bodies[name]
        if "⋯" in text:
            print("The inherited display abbreviates subterms with ⋯.")
        short = re.sub(r"\bConcise\.(?:\w+\.)+", "", text)
        short = re.sub(r"(\b\w+)\n +(?=[QKLR] )", r"\1 ", short)
        print(name + "\n" + re.sub(r"(?m)^ {25,}", " " * 24, short) + "\n")


def why(data, source, target):
    n = resolve(data, target)
    previous = reachable(data, resolve(data, source))
    require(n in previous, f"{target} is outside the closure of {source}")
    path = []
    while n is not None:
        path.append(n)
        n = previous[n]
    print("One dependency path through types and proof terms")
    for n in reversed(path):
        print("  " + n.removeprefix(NS).removeprefix(NS.removesuffix("RH.")))


def prepare(stage):
    for name, expected in SUPPORT.items():
        data = (SHARED / name).read_bytes()
        if sha256(data).hexdigest() != expected:
            raise ValueError("Unexpected shared dependency " + name)
        if name.endswith(".gz"):
            (stage / "terms").write_bytes(gzip.decompress(data))
        else:
            target = "Basis.lean" if name == "audit/Load.lean" else Path(name).name
            (stage / target).write_bytes(data)
    # Verify the actual bytes staged for compilation, even after the saved check.
    for name, expected in manifest().items():
        data = (HERE / name).read_bytes()
        require(sha256(data).hexdigest() == expected, "Source changed before replay " + name)
        (stage / Path(name).name).write_bytes(data)


def replay():
    previous = Path.cwd()
    with TemporaryDirectory(prefix="arrow-of-time-") as tmp:
        stage = Path(tmp).resolve()
        prepare(stage)
        sys.path.insert(0, str(stage))
        os.environ["LEAN_PATH"] = str(stage)
        os.chdir(stage)
        try:
            import runner
            import lean_guard
            lean_guard.LEAN_MB = lean_guard.RSS_MB = 7500
            print("Checked shared files. Lean 4.29.1, one worker, 7500 MiB guard.", flush=True)
            runner.compile_all(["Basis", *PROOFS, "Replay"])
            require(sha256((stage / "local.json").read_bytes()).hexdigest() == LOCAL_LEDGER,
                    "Replayed signatures, definitions or dependencies differ from the saved record")
            print("Replayed ledger matches the saved record.")
        finally:
            os.chdir(previous)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--show", nargs="+", metavar="NAME", help="inspect declarations without Lean")
    mode.add_argument("--why", nargs=2, metavar=("FROM", "TO"), help="trace one dependency path")
    mode.add_argument("--review", action="store_true", help="compare saved inputs and proof sizes")
    mode.add_argument("--saved", action="store_true", help="check recorded evidence only")
    mode.add_argument("--replay", action="store_true", help="also run guarded Lean (default)")
    args = parser.parse_args()
    data, bodies = saved()
    if args.review:
        review(data)
    elif args.show:
        show(data, bodies, args.show)
    elif args.why:
        why(data, *args.why)
    else:
        print(f"Saved checks passed for {len(STATEMENTS)} full statements and {len(data):,} declarations.",
              flush=True)
        if not args.saved:
            replay()


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as exc:
        sys.exit(str(exc))
