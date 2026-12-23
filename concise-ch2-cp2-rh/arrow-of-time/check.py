"""Recheck both results with the shared project guard. Run python3 -B check.py."""
from hashlib import sha256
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
}


NS = ("Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction."
      "Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.")
# Printed full types from the independently checked results at 44fe2df4b.
STATEMENTS = {
    "thermal_feedback_from_datum": "72905fc06d17256cc32832da12a7d023c615a91e2cb7cdb055e386a41e48ca91",
    "thermal_feedback_witness": "d2a5d077aa698e789893ec67d1c5c0b13adb62ba6b8ac40da09571c2ca58afb3",
    "thermal_rebuild_from_datum": "95bf218df6dcf7d50c2776c003ad0bf6a6037054d8a72e58ef2d41de169027ac",
    "thermal_rebuild_witness": "631faf54017fb10b5ab496f9650f66f1eefb6fd9e7430e93348f15819ccc7daa",
}
BASE_LEDGER = "e62848a4eb20e855fcd2f147e3690056e641ffd6b40e601649a0026c1aeb0250"
LOCAL_LEDGER = "3c432e3dc288251c32c6e4d887385aee0b48e573f4d6f6649d68d10ba9742057"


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
        require(imports == [dependency], "Changed imports in " + name)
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


def validate(data, local):
    require(all("⋯" not in data[n][2] and "⋯" not in data[n][4] for n in local if n in data),
            "Elided local term")
    original = set(reachable(data, NS + "polar_select"))
    require(len(original) == 3266 and original.isdisjoint(local), "Selection changed")
    general, used = set(), set()
    for short, expected in STATEMENTS.items():
        name = NS + short
        require(name in local and sha256(data[name][2].encode()).hexdigest() == expected,
                "Changed full statement of " + short)
        deps = set(reachable(data, name))
        used.update(deps)
        if short.endswith("_witness"):
            main = NS + short.removesuffix("_witness") + "_from_datum"
            require({main, NS + "polar_closed", NS + "polar_recover"} <= deps,
                    "Missing witness supplier for " + short)
        else:
            require(original <= deps, "Missing selection dependency in " + short)
            general.update(deps)
    require(local <= used, "Unused local declarations")
    require(all(n.startswith(("Concise.", "Contact.")) and data[n][1] in ("theorem", "definition")
                for n in general - original), "Additional host dependency")
    require(not any(n.startswith("Concise.FieldModel.") for n in general) and
            NS + "polar_closed" not in general, "Model in a general proof")
    require((len(general), len(used)) == (3510, 6746), "Unexpected proof closure")
    return {n: data[n] for n in used}


def saved():
    require(files(HERE) == json.loads((HERE / "audit/files.json").read_text()), "Source hash mismatch")
    base = (SHARED / "support/ledger.json.gz").read_bytes()
    require(sha256(base).hexdigest() == BASE_LEDGER, "Shared ledger changed")
    rows, _, _, bodies, _ = json.loads(gzip.decompress(base))
    local = gzip.decompress((HERE / "audit/local.json.gz").read_bytes())
    require(sha256(local).hexdigest() == LOCAL_LEDGER, "Local ledger changed")
    added = json.loads(local)
    data = {r[0]: r for r in rows + added}
    require(len(data) == len(rows) + len(added), "Duplicate declarations")
    body = dict(bodies)
    body.update({r[0]: r[4] for r in added if r[4]})
    return validate(data, {r[0] for r in added}), body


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
    for name in [*PROOFS, "audit/Replay"]:
        path = HERE / (name + ".lean")
        (stage / path.name).write_bytes(path.read_bytes())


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
    mode.add_argument("--saved", action="store_true", help="check recorded evidence only")
    mode.add_argument("--replay", action="store_true", help="also run guarded Lean (default)")
    args = parser.parse_args()
    data, bodies = saved()
    if args.show:
        show(data, bodies, args.show)
    elif args.why:
        why(data, *args.why)
    else:
        print("Saved checks passed for four full statements and 6,746 declarations.", flush=True)
        if not args.saved:
            replay()


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as exc:
        sys.exit(str(exc))
