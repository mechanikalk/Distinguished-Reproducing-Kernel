"""Check only the internal return proofs. Use --replay for a fresh guarded build."""
import argparse
import fcntl
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from tools import lean_guard as guard

ROOT = Path(__file__).resolve().parent
LEDGER = ROOT / "verification"
NS = "Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH."
ANCHOR = NS + "polar_select"
END = NS + "particle_together_return"
TOPICS = """
alternating area center closure composition coupling covariance cyclic factor joint
mean metric mixing probe rephase rotation shared together trace tripod turns
""".split()
ENTRIES = [NS + "particle_" + n + "_return" for n in TOPICS]
MODULES = """
InternalFoundation InternalDirectionsAndRows InternalReturnMotion InternalIncidence
InternalTransport InternalProjection InternalSelection InternalMeasurements
InternalCompactSections InternalPairs InternalCriticalMotions InternalProducts
InternalQuadraticMetric InternalArea InternalExactCycles InternalComponents
InternalSimultaneous
""".split()
# Commit 4fe8bb34e, then the 21 public statements and their suppliers at 1380eccd9.
SELECTION = "7936e3dd56adc46443123741034838c4f654ddb79a9faa97ef04bbb49bc60d76"
SUPPORT = "39de3a2377e0a358d98e04d9b627c2c7b27a3bd3db13cb59ade9f98679264ed2"
PUBLIC = "dc476594477f63a4c02ffcb9b2b22787b5632accd5c196ccce8e1397eeea387a"
SCOPE = "96a631de9d735a806127b7cd9c833b4d47da97c9462d0dd0291b78d68ccbaa25"
COMPILER = "b48bc5ab229bd8b320a224b87e20fc428dba6fa8a1c054bd4fa6def846e19997"
PROOFS = "1563ca1d530b15acf0d1658456fc4939c5579bc3a96d00cfdbabcdcb8602668e"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def digest(data, records, names):
    # Includes printed types, complete direct dependency lists, and the binders.
    items = [[data[k], records.get(k)] for k in sorted(names)]
    return sha(json.dumps(items, ensure_ascii=False, separators=(",", ":")).encode())


def closure(data, root):
    seen, todo = set(), [root]
    while todo:
        n = todo.pop()
        if n not in seen:
            require(n in data, "Missing dependency " + n)
            seen.add(n)
            todo.extend(data[n][3])
    return seen


def local_header(source, approved):
    """Check the simple import header used by new mathematical modules."""
    header, marker, _ = source.partition("set_option autoImplicit false")
    require(marker and re.fullmatch(r"(?:import [A-Za-z][A-Za-z0-9_]*\n)*\s*", header),
            "Review the mathematical import header")
    for name in re.findall(r"^import (\w+)$", header, re.M):
        require(name not in {"Mathlib", "Lean", "Std", "Init"} and name in approved,
                "Unapproved mathematical import " + name)


def no_new_foundation(data, roots):
    """Compare the general proof closure with the validated selection closure."""
    original = closure(data, ANCHOR)
    reached = set().union(*(closure(data, root) for root in roots))
    added = sorted(n for n in reached - original if not n.startswith(("Concise.", "Contact.")))
    require(not added, "Additional host declarations " + ", ".join(added[:10]))


def generated(k):
    return re.search(r"\.match_\d+$", k) is not None


def expanded(data, records):
    """Compare named declarations across different compiler sharing of pattern matches."""
    def direct(k, visiting):
        require(k not in visiting, "Cyclic match expression")
        found = set()
        for n in data[k][3]:
            if generated(n):
                require(data[n][1] == "definition", "Unexpected match expression")
                found.update(direct(n, visiting | {k}))
            else:
                found.add(n)
        return sorted(found)

    result = {}
    for n, row in data.items():
        if not generated(n):
            result[n] = [*row[:3], direct(n, set()), row[4]]
    return digest(result, records, result)


# Compiler matchers are shared within each Lean module. Keep the raw graphs
# pinned independently and compare the named declarations after expanding
# only generated matches. No change to a theorem or its inputs is permitted.
COMPACT_SELECTION = "7a99663bc9ec5cf35fba2df9960dd74db7e98d3487cbb002e0c1a5480f81c855"
COMPACT_SCOPE = "9c34ee51923fb6208d82508f9b397400ee997e9b8506078581905b1a343f8672"
NAMED_SELECTION = "bdf959e7d39bf1f11e0b833538c6f80b1799dd651f5d7eb843a761305318267a"
NAMED_SCOPE = "09cf8ec0631e835380154d198e66da68924e2013ad8918c2a174dc3684e0910c"
EXTENSION = "dffd747277946d8031a9e031f18cf97e2d327859ce3dfffd54fff0689a0f31cb"
MAIN = "ce7b695e7a093bcfefbcbac71d74f82e2c0486a7"
START = "4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69"
PARTICLES = "1380eccd9cc2d5cfe8d2d6f534be83105104941a"


def from_git(revision, file):
    path = revision + ":concise-ch2-cp2-rh/verification/" + file
    blob = subprocess.check_output(["git", "show", path], cwd=ROOT)
    rows, records, *_ = json.loads(gzip.decompress(blob))
    return {r[0]: r for r in rows}, {r[0]: r for r in records}


def compare_history(raw):
    """Optional audit against the original immutable Git objects. No checkout."""
    source, previous = from_git(PARTICLES, "particle-together/kernel.json.gz")
    original, records = from_git(START, "exact-line/direct-kernel.json.gz")
    base = closure(original, ANCHOR)
    selected = set().union(*(closure(source, n) for n in ENTRIES))
    require(len(base) == 3266 and digest(original, records, base) == SELECTION, "Changed reference")
    require(closure(source, ANCHOR) == base and all(source[n] == original[n] for n in base),
            "The historical selection lock failed")
    require(len(selected) == 4415 and digest(source, previous, selected) == SCOPE, "Changed history")
    rows, proofs, *_ = json.loads(raw)
    current = {r[0]: r for r in rows}
    require({n for n in selected if not generated(n)} == {n for n in current if not generated(n)},
            "Changed named declarations")
    require(all(current[n] == source[n] for n in selected - base), "Changed extension")
    require(all(previous[r[0]] == r for r in proofs), "Changed theorem binder")
    require(expanded({n: original[n] for n in base}, records) == NAMED_SELECTION and
            expanded({n: source[n] for n in selected}, previous) == NAMED_SCOPE, "Changed graph")
    print("Matched the original selection, the 1,149 extension rows and all theorem binders.")
    for package in ("reciprocal-return", "adjoint-return"):
        other, binders = from_git(MAIN, package + "/kernel.json.gz")
        require(digest(other, binders, closure(other, ANCHOR)) == SELECTION,
                "Different selection on main in " + package)
        shared = {n for n in current.keys() & other.keys() if not generated(n)}
        require(all(current[n][:3] == other[n][:3] and previous.get(n) == binders.get(n)
                    for n in shared), "Changed shared statement in " + package)
        print("Matched", sum(1 for n in shared if n in binders), "shared theorems in", package)


def proof_sources():
    approved = "DatumSupport"
    declarations, sources = set(), []
    for module in MODULES:
        path = ROOT / "proof" / (module + ".lean")
        source = path.read_text()
        local_header(source, {approved})
        require(re.findall(r"(?m)^import (\S+)", source) == [approved], "Changed import at " + module)
        # This simple spelling check supplements actual kernel replay and pinned hashes.
        clean = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
        require(not re.search(r"\b(axiom|sorry|admit|unsafe|opaque|partial|noncomputable|"
                              r"run_cmd|elab|macro|instance|Classical|Mathlib|propext|sorryAx|"
                              r"Nat|FieldModel|Quot|extern)\b", clean), "Outside proof in " + module)
        for name in re.findall(r"^(?:def|theorem) (\w+)", clean, re.M):
            require(name not in declarations, "Duplicate name " + name)
            declarations.add(name)
        approved = module
        sources.append(path)
    require(set(ROOT.rglob("*.lean")) == set(sources), "Unregistered Lean source")
    return sources, declarations


def validate(data, records, suppliers, declarations):
    require(all(row[1] in {"theorem", "definition", "constructor", "recursor", "inductive"}
                for row in data.values()), "Axiom or unchecked declaration")
    require(all(not k.startswith(("Mathlib.", "Classical.", "Nat.", "OfNat.", "Concise.FieldModel."))
                and k not in {"Nat", "sorryAx", "propext", "Quot.sound"} for k in data),
            "External dependency")
    require({n for n in data if data[n][1] == "theorem"} == records.keys(), "Missing theorem record")
    inputs = records[ANCHOR][1]
    require(len(inputs) == 3, "Changed datum")
    base = closure(data, ANCHOR)
    reached = set()
    for n in ENTRIES:
        require(n in records and records[n][1] == inputs, "Changed input of " + n)
        scope = closure(data, n)
        require(ANCHOR in scope, "No path to selection in " + n)
        reached.update(scope)
    require(reached == data.keys(), "Unused declaration in the inventory")
    no_new_foundation(data, ENTRIES)
    require(len(suppliers) == 1129 and suppliers <= reached and
            all(set(data[n][3]) <= suppliers for n in suppliers), "Unclosed support")
    require(digest(data, records, suppliers) == SUPPORT, "Changed support")
    used = {n.rsplit(".", 1)[-1] for n in reached - suppliers
            if n not in {"Or.imp_left", "instTransIff"} and not re.search(r"\.match_\d+$", n)}
    require(used == declarations, "Unused or missing source declaration")
    require(len(base) == 3133 and digest(data, records, base) == COMPACT_SELECTION,
            "Changed selection")
    require(expanded({k: data[k] for k in base}, records) == NAMED_SELECTION,
            "Changed reference selection")
    require(digest(data, records, ENTRIES) == PUBLIC, "Changed public theorem")
    require(digest(data, records, reached - base) == EXTENSION, "Changed extension")
    require(expanded(data, records) == NAMED_SCOPE, "Changed named dependencies")
    require(digest(data, records, reached) == COMPACT_SCOPE, "Changed internal dependency graph")
    require(len(closure(data, END)) == 4136, "Changed two-frame dependencies")


def inspect(raw):
    rows, statements, groups, generated, count = json.loads(raw)
    data = {r[0]: r for r in rows}
    records = {r[0]: r for r in statements}
    require(len(data) == len(rows) and len(records) == len(statements) == count, "Duplicate row")
    sources, declarations = proof_sources()
    tools = [ROOT / "tools" / k for k in ("lean_guard.py", "Audit.lean.in", "DatumSupport.lean.in")]
    support = LEDGER / "support.txt"
    archive = LEDGER / "support.gz"
    require(sha(archive.read_bytes()) == PROOFS, "Changed proof archive")
    names = support.read_text().splitlines()
    require(names == sorted(set(names)), "Duplicate or unordered support")
    validate(data, records, set(names), declarations)
    return {"sha256": sha(raw), "declarations": len(data), "theorems": count,
            "recursors": generated, "subsets": groups,
            "sources": {str(p.relative_to(ROOT)): sha(p.read_bytes())
                        for p in sources + tools + [support, archive]}}


def guarded(exe, args, stage):
    while True:
        try:
            old, leanpath = Path.cwd(), os.environ.get("LEAN_PATH")
            try:
                os.chdir(stage)
                os.environ["LEAN_PATH"] = str(stage)
                status = guard.main(str(exe), args)
            finally:
                os.chdir(old)
                if leanpath is None:
                    os.environ.pop("LEAN_PATH", None)
                else:
                    os.environ["LEAN_PATH"] = leanpath
            require(status == 0, "Failed " + args[-1])
            return
        except guard.Stopped as exc:
            if "Another guarded process is active" not in str(exc):
                raise
            with open(guard.LOCK, "rb") as handle:
                fcntl.flock(handle.fileno(), fcntl.LOCK_SH)


def replay():
    exe = Path(os.environ.get("MODULAR_LEAN", Path.home() /
                               ".elan/manual-toolchains/lean-4.29.1-direct/bin/lean")).resolve()
    require(sha(exe.read_bytes()) == COMPILER, "Use the pinned Lean 4.29.1 compiler")
    guard.RSS_MB = guard.LEAN_MB = 9536
    flags = ["-DElab.async=false", "-DmaxErrors=40", "-DmaxHeartbeats=10000000",
             "-DmaxRecDepth=8192", "-s262144"]
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        (stage / "proof").mkdir()
        for p in proof_sources()[0]:
            shutil.copyfile(p, stage / "proof" / p.name)
        for n in ("Audit", "DatumSupport"):
            shutil.copyfile(ROOT / "tools" / (n + ".lean.in"), stage / (n + ".lean"))
        (stage / "reduced").write_bytes(gzip.decompress((LEDGER / "support.gz").read_bytes()))
        shutil.copyfile(LEDGER / "support.txt", stage / "wanted")
        (stage / "roots").write_text("\n".join([ANCHOR, *ENTRIES]) + "\n")
        (stage / "groups").write_text("datum " + ANCHOR + "\njoint " + END + "\n")
        for m in ["DatumSupport", *MODULES, "Audit"]:
            print("Checking", m, flush=True)
            path = ("proof/" if m in MODULES else "") + m + ".lean"
            args = [] if m == "Audit" else ["-o", m + ".olean"]
            guarded(exe, [*flags, *args, path], stage)
        return (stage / "audit.json").read_bytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="Rebuild and check in an empty kernel")
    parser.add_argument("--compare", action="store_true", help="Compare with the original revisions and the two sibling packages on main")
    args = parser.parse_args()
    raw = gzip.decompress((LEDGER / "kernel.json.gz").read_bytes())
    found = inspect(raw)
    require(found == json.loads((LEDGER / "summary.json").read_text()), "Changed files or summary")
    if args.compare:
        compare_history(raw)
    if args.replay:
        require(replay() == raw, "Fresh inventory differs from the saved evidence")
        require(inspect(raw) == found, "Inputs changed during replay")
    print("Verified", len(ENTRIES), "entries,", found["declarations"], "declarations and",
          found["theorems"], "theorems from the locked input.")


if __name__ == "__main__":
    main()
