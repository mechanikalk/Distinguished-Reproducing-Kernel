"""Inspect the recorded proofs or rebuild the DRK supplement and check its kernel terms."""
from collections import deque
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import gzip
import json
import os
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
NS = ("Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction."
      "Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.")
PAIRS = [
    ("thermal_feedback_from_datum", "thermal_feedback_witness"),
    ("thermal_rebuild_from_datum", "thermal_rebuild_witness"),
    ("sight_return", "sight_model"),
    ("thermal_sight_from_datum", "thermal_sight_witness"),
    ("thermal_three_from_datum", "thermal_three_witness"),
    ("thermal_trace_one_from_datum", "thermal_trace_one_witness"),
    ("thermal_trace_blank_from_datum", "thermal_trace_blank_witness"),
    ("trace_stages_from_datum", "trace_stages_witness"),
    ("record_return_from_datum", "record_return_witness"),
]
MODULES = """Selection ArrowGeometry ArrowMeasurements ArrowHistory ArrowPaired
ThermalFeedbackComparison ThermalReconstruction SightViews SightCollision SightFacts
SightLoss SightReturn ThermalException ThermalSight ThermalSymmetry ThermalObservability
ThermalThree TraceAdjoints TraceBlank TraceCross TraceLabel TraceOne TraceStages
MatchTest FullRecord LabelFibre MatchOrbit RecordLaw
LabelRoots LabelAvoid LabelAxis LabelShift LabelStabilizer
LabelCentre LabelAgreement LabelOperations LabelDecoder MatchDeletion
RecordReturn""".split()
SELECTION = "adb9fe4c2e12308887e485dead9cd3ae0c82e789a7ed72f0761b39c35de41219"
FLAGS = ["-DElab.async=false", "-DwarningAsError=true", "-DmaxErrors=60",
         "-DmaxHeartbeats=10000000", "-DmaxRecDepth=8192"]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_files():
    manifest = {}
    for line in (HERE / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        require(name not in manifest and ".." not in Path(name).parts and
                not Path(name).is_absolute(), "Invalid manifest entry")
        manifest[name] = digest
    expected = {"proof/" + name + ".lean" for name in MODULES}
    expected.update({"audit/Basis.lean", "audit/Replay.lean"})
    sources = {p.relative_to(HERE).as_posix() for p in HERE.rglob("*.lean")}
    require(sources == expected, "Unexpected or missing Lean sources: " + str(sources ^ expected))
    require(set(manifest) == expected | {
        "audit/lean_guard.py", "support/terms.gz", "support/entries.json.gz",
        "support/suppliers.json.gz", "lean-toolchain", "check.py", "README.md",
        "DEFINITIONS.md", "PAPER.sha256"}, "Incomplete manifest")
    for name, expected_hash in manifest.items():
        path = HERE / name
        require(not path.is_symlink() and sha256(path.read_bytes()).hexdigest() == expected_hash,
                "Changed file " + name)
    prior = {"Basis"}
    for module in MODULES:
        text = (HERE / "proof" / (module + ".lean")).read_text(encoding="utf-8")
        header, marker, _ = text.partition("set_option autoImplicit false")
        header = re.sub(r"/-.*?-/", "", header, flags=re.S)
        imports = re.findall(r"^import (\w+)$", text, re.M)
        require(marker and re.fullmatch(r"(?:import \w+\s+)+", header)
                and imports and set(imports) <= prior, "Unexpected import in " + module)
        prior.add(module)
    return manifest


def walk(data, roots):
    path = dict.fromkeys(roots)
    todo = deque(roots)
    while todo:
        name = todo.popleft()
        require(name in data, "Missing dependency " + name)
        for dep in data[name][3]:
            if dep not in path:
                path[dep] = name
                todo.append(dep)
    return path


def load_inventory():
    rows, displays = json.loads(gzip.decompress((HERE / "support/suppliers.json.gz").read_bytes()))
    local = json.loads(gzip.decompress((HERE / "support/entries.json.gz").read_bytes()))
    data = {r[0]: r for r in rows + local}
    require((len(rows), len(local), len(data)) == (6530, 386, 6916), "Unexpected inventory")
    bodies = dict(displays)
    bodies.update({r[0]: r[4] for r in local if r[4]})
    require(set(bodies) <= set(data), "Unrelated definition in the inventory")
    return data, bodies


def validate(data):
    goal = NS + "polar_select"
    original = set(walk(data, [goal]))
    locked = json.dumps(sorted(data[n] for n in original), ensure_ascii=False, separators=(",", ":"))
    require(len(original) == 3266 and sha256(locked.encode()).hexdigest() == SELECTION,
            "Selection inventory mismatch")
    prefix, sep, _ = data[goal][2].partition(" →\n    (∃ e, Q e e)")
    require(sep, "Incomplete parameter list")
    general, full, sizes = set(), set(), []
    for i, (name, example) in enumerate(PAIRS, start=1):
        entry, witness = NS + name, NS + example
        require(data[entry][1] == data[witness][1] == "theorem", "Expected theorems")
        require(data[entry][2].startswith(prefix + sep), "Different input on " + name)
        proof = set(walk(data, [entry]))
        closed = set(walk(data, [witness]))
        require(original <= proof and proof <= closed, "Missing route to selection")
        require(data[witness][2].startswith("∃ ") and
                {entry, NS + "polar_closed", NS + "polar_recover"} <= set(data[witness][3]),
                "Wrong witness for " + name)
        general.update(proof)
        full.update(closed)
        sizes.append((name, len(proof), len(closed)))
        if i == 5:
            require((len(general), len(full)) == (3578, 6817), "First five pairs changed")
        if i == 8:
            require((len(general), len(full)) == (3624, 6865), "First eight pairs changed")
    require((len(general), len(full)) == (3674, 6916) and set(data) == full,
            "Unrelated or missing declaration")
    for n in full:
        require(data[n][1] in {"theorem", "definition", "inductive", "constructor", "recursor"}
                and n != "sorryAx" and not n.startswith("Mathlib"), "Forbidden declaration " + n)
    for n in general:
        require(not n.startswith(("Concise.FieldModel.", "Concise.ClaudeModel.")) and n.split(".")[0] not in
                {"Nat", "OfNat", "HAdd", "HMul", "Add", "Mul"}, "Model in main result")
        if n not in original:
            require(n.startswith(("Concise.", "Contact.")) and data[n][1] in {"definition", "theorem"},
                    "New foundational dependency " + n)
    return sizes


def resolve(data, name):
    if name in data:
        return name
    keys = sorted(k for k in data if k.endswith("." + name))
    require(len(keys) == 1, "Expected a unique suffix for " + name + ", found " + str(keys))
    return keys[0]


def display(data, bodies, names):
    for name in names:
        n = resolve(data, name)
        text = data[n][2] + ((" :=\n" + bodies[n]) if n in bodies else "")
        print(n)
        if "⋯" in text:
            print("The saved display abbreviates subterms. The replay reads the full kernel term.")
        print(text.replace(NS, "") + "\n")


def explain(data, start, end):
    a, b = resolve(data, start), resolve(data, end)
    path = walk(data, [a])
    require(b in path, "No dependency path")
    steps = []
    while b is not None:
        steps.append(b.removeprefix(NS))
        b = path[b]
    print("One path through statement and proof dependencies")
    print("\n".join("  " + n for n in reversed(steps)))


def find_lean():
    home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    default = home / "toolchains/leanprover--lean4---v4.29.1/bin/lean"
    path = Path(os.environ.get("DRK_LEAN", default)).expanduser().resolve()
    require(path.is_file() and path.name == "lean" and os.access(path, os.X_OK),
            "Install Lean 4.29.1 or set DRK_LEAN to that release's bin/lean executable.")
    return str(path)


def check_displays(data, bodies):
    text = (HERE / "DEFINITIONS.md").read_text(encoding="utf-8")
    keys = re.findall(r"^### (\S+)$", text, re.M)
    require(len(keys) == len(set(keys)) == 23, "Unexpected reader index")
    names = {NS + n for n in ("polar_select", "polar_closed", "polar_recover")}
    for key in keys:
        n = resolve(data, key)
        expr = data[n][2] + ((" :=\n" + bodies[n]) if n in bodies else "")
        short = re.sub(r"\bConcise\.(?:\w+\.)+", "", expr)
        require(key + " : " + short + "\n" in text, "Changed display for " + key)
        names.add(n)
    return names


def replay(data, bodies, manifest, names):
    if os.name != "posix":
        raise ValueError("The replay monitor needs a POSIX system with flock and ps.")
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(HERE / "audit"))
    import lean_guard as guard
    guard.LEAN_MB = guard.RSS_MB = 7500
    compiler = find_lean()
    with TemporaryDirectory(prefix="drk-check-") as directory:
        stage = Path(directory).resolve()
        (stage / "display-names").write_text("\n".join(sorted(names)) + "\n", encoding="utf-8")
        for name, digest in manifest.items():
            if not (name.endswith(".lean") or name == "support/terms.gz"):
                continue
            raw = (HERE / name).read_bytes()
            require(sha256(raw).hexdigest() == digest, "Changed before staging " + name)
            if name.endswith(".gz"):
                (stage / "terms").write_bytes(gzip.decompress(raw))
            else:
                (stage / Path(name).name).write_bytes(raw)

        os.environ["LEAN_PATH"] = str(stage)
        os.environ.pop("LEAN_SRC_PATH", None)
        os.environ.pop("LEAN_SYSROOT", None)
        previous = Path.cwd()
        print("One worker, 7500 MiB ceiling. Waiting for the shared guard.", flush=True)
        try:
            while True:
                try:
                    fd = guard.exclusive(guard.LOCK)
                    break
                except guard.Stopped as exc:
                    if "Another guarded process" not in str(exc):
                        raise
                    time.sleep(1)
            try:
                os.chdir(stage)
                for module in ["Basis", *MODULES, "Replay"]:
                    print("Checking " + module, flush=True)
                    cmd = guard.command(compiler, FLAGS + ["-R", ".", "-o", module + ".olean",
                                                            module + ".lean"])
                    require(guard.supervise(cmd, fd) == 0, "Lean failed in " + module)
            finally:
                os.chdir(previous)
                os.close(fd)
        except guard.Stopped as exc:
            raise ValueError(str(exc)) from exc

        stored = gzip.decompress((HERE / "support/entries.json.gz").read_bytes())
        require((stage / "local.json").read_bytes() == stored, "Changed statement or dependency")
        fresh = json.loads((stage / "displays.json").read_bytes())
        require({r[0] for r in fresh} == names - {r[0] for r in json.loads(stored)},
                "Missing inherited display")
        for n, typ, body in fresh:
            require(typ == data[n][2] and body == bodies.get(n, ""), "Changed display for " + n)
        edges = json.loads((stage / "edges.json").read_bytes())
        require(len(edges) == len(data) and {e[0] for e in edges} == set(data), "Replay names differ")
        for n, kind, deps in edges:
            require(kind == data[n][1] and set(deps) == set(data[n][3]), "Changed edges for " + n)
    print("Fresh replay and complete dependency comparison passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--review", action="store_true", help="inspect stored inventories (default)")
    options.add_argument("--show", nargs="+", metavar="NAME", help="show saved types and definitions")
    options.add_argument("--why", nargs=2, metavar=("FROM", "TO"), help="show one recorded dependency path")
    options.add_argument("--replay", action="store_true", help="compile and replay in empty environments")
    args = parser.parse_args()
    manifest = check_files()
    data, bodies = load_inventory()
    sizes = validate(data)
    names = check_displays(data, bodies)
    if args.show:
        display(data, bodies, args.show)
    elif args.why:
        explain(data, *args.why)
    elif args.replay:
        replay(data, bodies, manifest, names)
    else:
        print("Recorded evidence only. Run with --replay to check proofs with Lean.")
        print("File hashes match. Selection uses 3,266 declarations.")
        print("Entry point                       General   With its witness")
        for name, size, total in sizes:
            print(f"{name:33s}{size:7,d}       {total:7,d}")
        print("Five pairs together                 3,578         6,817")
        print("First eight pairs                   3,624         6,865")
        print("All nine pairs together             3,674         6,916")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as exc:
        sys.exit("Verification failed: " + str(exc))
