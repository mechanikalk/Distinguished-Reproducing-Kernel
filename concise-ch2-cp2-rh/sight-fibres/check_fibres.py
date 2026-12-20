"""Audit the cubic fibres against the locked return datum.

--build [FibreModule.lean] is incremental. --replay builds from source and
compares the ledger, saving it on the first run. --record replaces the ledger
after a successful replay. --inventory checks the saved evidence without Lean.
"""
import argparse
import gzip
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "observability"))
import check_sight as sight
from check_sight import (FIELD, FORBIDDEN, NS, WRITE, extra_recursors,
                         fingerprints, imports, lock, prior, require, sha)

CACHE = ROOT / ".build/sight-fibres"
SAVED = ROOT / "verification/sight-fibres"
SIGHT_LEDGER = "a2afa81bfa2b586042e169eb637254b007bf7ffa6ad4205b3cebe23ad29681ab"
ENTRY, MODEL = NS + "fibre_return", NS + "fibre_model"
PUBLIC = [ENTRY]
LAWS = NS + "FibreLaws"


def predecessor():
    raw = (sight.SAVED / "summary.json").read_bytes()
    require(sha(raw) == SIGHT_LEDGER, "Changed observability reference")
    return json.loads(raw)


def files(target=None):
    sources = sight.files()
    require(fingerprints(sources) == predecessor()["sources"], "Changed observability sources")
    modules = {p.stem: p for p in sorted(HERE.glob("Fibre*.lean"))}
    require(modules and set(modules.values()) == set(HERE.glob("*.lean")), "Check Fibre*.lean coverage")
    previous = {p.stem for p in sources}
    require(not modules.keys() & previous, "Duplicate module")
    ordered, active = {}, set()

    def visit(name):
        if name in ordered or name not in modules:
            return
        require(name not in active, "Import cycle at " + name)
        active.add(name)
        for dep in imports(modules[name]):
            visit(dep)
        active.remove(name)
        ordered[name] = modules[name]

    if target:
        name = Path(target).stem
        require(name in modules, "Unknown fibre module " + name)
        visit(name)
    else:
        for name in modules:
            visit(name)
    sources.extend(ordered.values())
    cached = {name for name in sight.external(sources) if name.startswith("RH")}
    approved = previous | cached | modules.keys()
    for path in ordered.values():
        lock.local_header(path.read_text(), approved)
        require(set(imports(path)) <= approved, "Unapproved import in " + path.name)
    return sources


def declarations(sources):
    kinds = {}
    for path in sources:
        if path.parent != HERE:
            continue
        src = re.sub(r"/-.*?-/|--[^\n]*", "", path.read_text(), flags=re.S)
        require(re.findall(r"^namespace (.+)$", src, re.M) == [NS[:-1]], "Namespace in " + path.name)
        require(not re.search(r"\b(sorry|admit|axiom|opaque|unsafe|partial|Classical|classical|sorryAx)\b", src),
                "Unexpected foundation in " + path.name)
        require(not re.search(r"^\s*(inductive|structure|class|instance|private|noncomputable)\b", src, re.M),
                "Unaudited declaration in " + path.name)
        decls = re.findall(r"^(theorem|def|abbrev) (\w+)", src, re.M)
        require(decls and [n for _, n in decls] == re.findall(r"^#print axioms (\w+)$", src, re.M),
                "Check axiom reports in " + path.name)
        for kind, short in decls:
            name = NS + short
            require(name not in kinds, "Duplicate declaration " + name)
            kinds[name] = "theorem" if kind == "theorem" else "definition"
            if name in (ENTRY, MODEL):
                require(path.stem == ("FibreReturn" if name == ENTRY else "FibreModel"),
                        "Unexpected module for " + short)
    require(kinds.get(ENTRY) == kinds.get(MODEL) == "theorem" and kinds.get(LAWS) == "definition",
            "Missing fibre_return, fibre_model or FibreLaws")
    return kinds


def driver(stage, sources, kinds):
    modules = "\n".join("import " + p.stem for p in sources if p.parent == HERE)
    script = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", modules)
    script = script.replace(".hs_response_exists]?", ".RH.fibre_return]?").replace(
        "Corrupted existence proof", "Corrupted fibre_return proof").replace(
        "Missing constructed solution", "Missing fibre_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Check audit hooks")
    # Supply only general declarations to the predecessor's stand-alone replay.
    general = [n for n in kinds if n != MODEL]
    target = stage / "CheckFibres.lean"
    probe = sight.general_replay(general) + marker + lock.kernel_probe(PUBLIC)
    target.write_text(script.replace(marker, probe))
    (stage / "roots").write_text("\n".join([*general, WRITE, MODEL]))
    (stage / "groups").write_text("\n".join(n[len(NS):] + " " + n for n in kinds))
    return target


def run(sources, audit):
    base, signatures = sight.setup(sources)
    before = fingerprints(sources)
    kinds = declarations(sources) if audit else None
    CACHE.mkdir(exist_ok=True)
    print("One guarded worker,", base.BUDGET, "MiB maximum,", len(sources), "sources", flush=True)
    with TemporaryDirectory(dir=CACHE) as tmp, sight.guarded(base, Path(tmp)) as fd:
        stage = Path(tmp)
        for p in sources:
            shutil.copyfile(p, stage / p.name)
        subprocess.run(["patch", "-s", "-p1", "-i", str(prior.PATCH)], check=True, cwd=stage)

        def compile_one(p):
            print("Checking", p.name, flush=True)
            args = [*base.FLAGS, "-R", ".", "-o", p.stem + ".olean", p.name]
            cmd = base.guard.command(str(base.LEAN), args)
            # The guard can report an unavailable RSS as a child exits. It
            # reaps the old child before returning. Never accept its output.
            for attempt in range(3):
                try:
                    code = base.guard.supervise(cmd, fd)
                except base.guard.Stopped as err:
                    if (str(err) != "Resident memory is unavailable or above the guard threshold."
                            or attempt == 2):
                        raise
                    print(err, "Repeating", p.name, "under the same guard", flush=True)
                    p.with_suffix(".olean").unlink(missing_ok=True)
                    continue
                require(code == 0, "Failed " + p.name)
                return

        for p in sources:
            local = stage / p.name
            key = [base.COMPILER, base.FLAGS, base.digest(prior.PATCH),
                   base.digest(local), [signatures[d] for d in imports(local)]]
            sig = sha(json.dumps(key).encode())
            out = local.with_suffix(".olean")
            # Borrow checked predecessor artefacts for development only.
            # A replay re-elaborates every module and writes only our own cache.
            for cache in (() if audit else (CACHE, sight.CACHE)):
                cached = cache / out.name
                tag = cached.with_suffix(".json")
                if tag.exists() and cached.exists() and (
                        json.loads(tag.read_text()) == [sig, base.digest(cached)]):
                    shutil.copyfile(cached, out)
                    break
            else:
                compile_one(local)
                cached = CACHE / out.name
                shutil.copyfile(out, cached)
                cached.with_suffix(".json").write_text(json.dumps([sig, base.digest(out)]))
            signatures[p.stem] = sig
        if audit:
            compile_one(driver(stage, sources, kinds))
        require(before == fingerprints(sources), "Sources changed while checking")
        return (stage / "audit.json").read_bytes() if audit else None


def check_predecessor(data, records):
    """Compare every inherited declaration and retained telescope in common."""
    raw = gzip.decompress((sight.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == predecessor()["kernel_sha256"], "Changed observability kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for r in previous:
            if r[0] in table:
                require(table[r[0]] == r, "Changed inherited declaration " + r[0])


def inventory(raw):
    sources = files()
    kinds = declarations(sources)
    rows, records, groups, generated, count = json.loads(raw)
    data = {r[0]: r for r in rows}
    args = {r[0]: r[1] for r in records}
    require(len(rows) == len(data) and len(records) == len(args) == count, "Duplicate or missing entry")
    require(args.keys() == {r[0] for r in rows if r[1] == "theorem"}, "Missing theorem recording")
    require(all(r[1] in {"theorem", "definition", *sight.PRIMITIVES} and
                r[0].split(".")[0] not in {"Mathlib", "Classical"} for r in rows),
            "Unexpected dependency")
    lock.validate(data, args, PUBLIC)
    require(all(set(r[4]) <= set(r[3]) for r in rows), "Untraced dependency in a declaration type")
    require(args[MODEL] == [], "Model must be closed")
    require([n[len(NS):] for n in kinds] == [g[0] for g in groups], "Different declaration list")
    scopes = {n: lock.closure(data, n) for n in [*kinds, WRITE]}
    roots = [n for n in scopes if n != MODEL]
    inherited = sight.foundation(data, roots, scopes)
    entry, model = scopes[ENTRY], scopes[MODEL]
    general = set.union(*(scopes[n] for n in roots))
    require(general | model == data.keys(), "Wrong closure")
    require({ENTRY, FIELD, NS + "polar_recover"} <= model, "Model must instantiate the general proof")
    require(not general & {FIELD, MODEL, sight.MODEL}, "Model used in the general derivation")
    outside, todo = set(), [MODEL]
    while todo:
        n = todo.pop()
        if n != FIELD and n not in outside:
            outside.add(n)
            todo.extend(data[n][3])
    require(all(n.split(".")[0] not in FORBIDDEN and not n.startswith("Concise.FieldModel.")
                and not n.endswith(".DistinctAxis") for n in general | outside),
            "External arithmetic or distinct-axis premise outside polar_closed")
    require(set(kinds) - {MODEL} <= entry, "Fibre helper unused by the general theorem")
    require(all(LAWS in data[n][4] for n in (ENTRY, MODEL)), "Missing public conclusion")
    require(NS + "SightBalance" in entry, "Missing measurement definition")
    check_predecessor(data, {r[0]: r for r in records})
    for label, size, proofs, recursors in groups:
        n = NS + label
        scope = scopes[n]
        require(data[n][1] == kinds[n] and len(scope) == size and len(scope & args.keys()) == proofs,
                "Wrong group " + label)
        require(len(extra_recursors(data, scope)) == recursors, "Wrong recursor count for " + label)
    require(len(extra_recursors(data, data.keys())) == generated, "Wrong kernel recursor count")
    return {"kernel_sha256": sha(raw), "declarations": len(rows), "generated_recursors": generated,
            "foundation": inherited, "observability": SIGHT_LEDGER,
            "recorded_theorems": count, "groups": groups, "sources": fingerprints(sources),
            "general_declarations": len(general), "general_theorems": len(general & args.keys()),
            "entry_declarations": len(entry), "entry_theorems": len(entry & args.keys()),
            "model_nat_declarations": sum(n.split(".")[0] == "Nat" for n in model)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", nargs="?", const="", metavar="FibreModule.lean")
    mode.add_argument("--inventory", action="store_true")
    mode.add_argument("--replay", action="store_true")
    mode.add_argument("--record", action="store_true")
    args = parser.parse_args()
    if args.build is not None:
        run(files(args.build), False)
        print("Guarded build complete. Kernel replay is separate.")
        return
    ledger, summary = SAVED / "kernel.json.gz", SAVED / "summary.json"
    if args.replay or args.record:
        raw = run(files(), True)
        result = inventory(raw)
        if args.record or not (ledger.exists() or summary.exists()):
            SAVED.mkdir(parents=True, exist_ok=True)
            ledger.write_bytes(gzip.compress(raw, mtime=0))
            summary.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        require(gzip.decompress(ledger.read_bytes()) == raw, "Fresh replay differs from ledger")
    else:
        require(ledger.is_file() and summary.is_file(), "No saved inventory. Run --replay first.")
        result = inventory(gzip.decompress(ledger.read_bytes()))
    require(result == json.loads(summary.read_text()), "Changed inventory or source")
    print("Checked", result["recorded_theorems"], "theorem statements,",
          result["general_theorems"], "in the general proof without Nat.")
    inherited = result["foundation"]
    print("Inherited from polar_select:", inherited["host_declarations"], "host declarations,",
          inherited["project_primitives"], "project primitives and",
          len(inherited["generated_recursors"]), "extra recursors. Elimination remains open.")


if __name__ == "__main__":
    main()
