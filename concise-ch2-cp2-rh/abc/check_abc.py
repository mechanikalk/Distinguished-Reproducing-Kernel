"""Check the abc comparisons against the original polar_select input.

--build [AbcModule.lean] incrementally elaborates the named module and its
dependencies (or the whole package). --replay performs a fresh kernel audit,
comparing it to an existing saved ledger. --record explicitly
replaces a ledger after a successful audit. --inventory checks it without Lean.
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
sys.path.insert(0, str(ROOT / "audit"))
sys.path.insert(0, str(ROOT / "number-theory"))
import check_counts as counts
from check_counts import (NS, JOINT, require, lock, prior, imports, fingerprints,
                          setup, extra_recursors, foundation, guarded, sha)

SAVED = ROOT / "verification/abc"
CACHE = ROOT / ".build/abc"
ENTRY, MODEL = NS + "abc_return", NS + "abc_model"
WRITE = JOINT + "hs_member_write"
FIELD = NS + "polar_closed"
FORBIDDEN = {"Nat", "OfNat", "Add", "HAdd", "Mul", "HMul"}


def files(target=None):
    """Use only the audited selection and count sources, excluding their closed example."""
    order = counts.files("CountReturn")
    saved = json.loads((counts.SAVED / "summary.json").read_text())
    require(all(saved["sources"].get(p) == h for p, h in fingerprints(order).items()),
            "Recheck count arithmetic before this extension")
    package = {p.stem: p for p in sorted(HERE.glob("Abc*.lean"))}
    require(package and set(package.values()) == set(HERE.glob("*.lean")), "Check Abc*.lean coverage")
    allowed = set(package) | {"CountReturn"}
    visiting, done = set(), {"CountReturn"}

    def visit(name):
        if name in done:
            return
        require(name in package and name not in visiting, "Invalid import or cycle at " + name)
        visiting.add(name)
        p = package[name]
        lock.local_header(p.read_text(), allowed)
        for dep in imports(p):
            visit(dep)
        order.append(p)
        visiting.remove(name)
        done.add(name)

    if target:
        require(Path(target).stem in package, "Unknown target " + target)
        visit(Path(target).stem)
    else:
        for name in package:
            visit(name)
    return order


def declarations(sources):
    """Require every new theorem and definition to be audited, including auxiliaries."""
    kinds = {}
    for p in sources:
        if p.parent != HERE:
            continue
        src = p.read_text()
        require(re.findall(r"^namespace (.+)$", src, re.M) == [NS[:-1]], "Namespace in " + p.name)
        require(not re.search(r"\b(sorry|admit|axiom|opaque|unsafe|partial|Classical|classical|sorryAx)\b", src),
                "Unexpected foundation in " + p.name)
        decls = re.findall(r"^(theorem|def|abbrev|inductive|structure) (\w+)", src, re.M)
        require(decls and [n for _, n in decls] == re.findall(r"^#print axioms (\w+)$", src, re.M),
                "Check axiom reports in " + p.name)
        for kind, short in decls:
            name = NS + short
            require(name not in kinds, "Duplicate declaration " + name)
            kinds[name] = {"abbrev": "definition", "def": "definition",
                           "structure": "inductive"}.get(kind, kind)
            if name == ENTRY or name == MODEL:
                require(p.stem == ("AbcReturn" if name == ENTRY else "AbcModel"),
                        "Unexpected module for " + name)
    require(kinds.get(ENTRY) == kinds.get(MODEL) == "theorem", "Missing abc_return or abc_model")
    return kinds


def general_roots(kinds):
    return [n for n in kinds if n != MODEL] + [WRITE]


def general_replay(kinds):
    names = ", ".join("`" + n for n in general_roots(kinds))
    return f"""
  let general ← collect src [{names}]
  let (standalone, _) ← replay general
  let reference ← collect src [`{lock.ANCHOR}]
  let (baseline, _) ← replay reference
  for (n, c) in standalone.constants.toList do
    if (baseline.checked.get.find? n).isNone then
      unless [`Concise, `Contact].any (fun p => p.isPrefixOf n) &&
          ["theorem", "definition"].contains (kindOf c) do
        throwError s!"New host declaration or primitive: {{n}}"
    if [`Nat, `OfNat, `HAdd, `HMul, `Add, `Mul, `Concise.FieldModel].any (fun p => p.isPrefixOf n) ||
       n == `{MODEL} || n == `{FIELD} then
      throwError s!"External arithmetic or model in datum proof: {{n}}"
  let recorded ← record general standalone
  IO.println s!"Independent kernel without Nat or the field model: {{general.size}} declarations, {{recorded}} theorems"
"""


def driver(stage, sources, kinds):
    modules = "\n".join("import " + p.stem for p in sources if p.parent == HERE)
    script = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", modules)
    script = script.replace(".hs_response_exists]?", ".RH.abc_return]?").replace(
        "Corrupted existence proof", "Corrupted abc_return proof").replace(
        "Missing constructed solution", "Missing abc_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Check audit hooks")
    target = stage / "CheckAbc.lean"
    target.write_text(script.replace(marker, general_replay(kinds) + marker + lock.kernel_probe([ENTRY])))
    (stage / "roots").write_text("\n".join([*general_roots(kinds), MODEL]))
    (stage / "groups").write_text("\n".join(n[len(NS):] + " " + n for n in kinds))
    return target


def guarded_file(guard, cmd, fd, name):
    """Restart a stopped compiler at most twice, under the same guard and lock.

    The guard terminates and reaps the child before raising. Its RSS check
    uses one error for unavailable and over-limit samples. Never accept the
    output of a stopped process, increase limits or retry a Lean failure.
    """
    for attempt in range(3):
        try:
            code = guard.supervise(cmd, fd)
        except guard.Stopped as err:
            if str(err) != "Resident memory is unavailable or above the guard threshold." or attempt == 2:
                raise
            print(f"{name}: {err} Retrying under the same guard ({attempt + 1}/2).", flush=True)
            continue
        require(code == 0, "Failed " + name)
        return


def run(sources, audit):
    base, signatures = setup(sources)
    before = fingerprints(sources)
    kinds = declarations(sources) if audit else None
    CACHE.mkdir(exist_ok=True)
    print("One guarded worker,", base.BUDGET, "MiB maximum,", len(sources), "sources", flush=True)
    with TemporaryDirectory(dir=CACHE) as tmp, guarded(base, Path(tmp)) as fd:
        stage = Path(tmp)
        for p in sources:
            shutil.copyfile(p, stage / p.name)
        if (stage / prior.SHEAR[0]).exists():
            subprocess.run(["patch", "-s", "-p1", "-i", str(prior.PATCH)], check=True, cwd=stage)

        def compile_one(p):
            print("Checking", p.name, flush=True)
            args = [*base.FLAGS, "-R", ".", "-o", p.stem + ".olean", p.name]
            cmd = base.guard.command(str(base.LEAN), args)
            guarded_file(base.guard, cmd, fd, p.name)

        for p in sources:
            local = stage / p.name
            key = [base.COMPILER, base.FLAGS, base.digest(prior.PATCH),
                   base.digest(local), [signatures[d] for d in imports(local)]]
            sig = sha(json.dumps(key).encode())
            out = local.with_suffix(".olean")
            cached = (CACHE if p.parent == HERE else counts.CACHE) / out.name
            tag = cached.with_suffix(".json")
            if not audit and tag.exists() and cached.exists() and (
                    json.loads(tag.read_text()) == [sig, base.digest(cached)]):
                shutil.copyfile(cached, out)
            else:
                compile_one(local)
                if p.parent != HERE:
                    signatures[p.stem] = sig
                    continue
                shutil.copyfile(out, cached)
                tag.write_text(json.dumps([sig, base.digest(out)]))
            signatures[p.stem] = sig
        if audit:
            compile_one(driver(stage, sources, kinds))
        require(before == fingerprints(sources), "Sources changed while checking")
        return (stage / "audit.json").read_bytes() if audit else None


def inventory(raw):
    sources = files()
    kinds = declarations(sources)
    rows, records, groups, generated, count = json.loads(raw)
    data = {r[0]: r for r in rows}
    args = {r[0]: r[1] for r in records}
    require(len(rows) == len(data) and len(records) == len(args) == count, "Duplicate or missing entry")
    require(args.keys() == {r[0] for r in rows if r[1] == "theorem"}, "Missing theorem recording")
    require(all(r[1] in {"theorem", "definition", "inductive", "constructor", "recursor"}
                and r[0].split(".")[0] not in {"Mathlib", "Classical"} for r in rows),
            "Unexpected dependency")
    lock.validate(data, args, [ENTRY])
    require(all(set(r[4]) <= set(r[3]) for r in rows), "Untraced dependency in a declaration type")
    require(args[MODEL] == [], "Model must be closed")
    require([n[len(NS):] for n in kinds] == [g[0] for g in groups], "Different declaration list")
    scopes = {n: lock.closure(data, n) for n in [*kinds, WRITE]}
    roots = general_roots(kinds)
    inherited = foundation(data, roots, scopes)
    for label, size, proofs, recursors in groups:
        n = NS + label
        scope = scopes[n]
        require(data[n][1] == kinds[n] and len(scope) == size and len(scope & args.keys()) == proofs,
                "Wrong group " + label)
        require(len(extra_recursors(data, scope)) == recursors, "Wrong recursor count for " + label)
    require(len(extra_recursors(data, data.keys())) == generated, "Wrong kernel recursor count")
    general = set.union(*(scopes[n] for n in roots))
    model = scopes[MODEL]
    require(general | model == data.keys(), "Wrong closure")
    require({ENTRY, FIELD, NS + "polar_recover"} <= model, "Model must instantiate the general proof")
    require(not general & {FIELD, MODEL}, "Model used in the general derivation")
    # No arithmetic path may enter through the closed example except via polar_closed.
    todo, outside = [MODEL], set()
    while todo:
        n = todo.pop()
        if n != FIELD and n not in outside:
            outside.add(n)
            todo.extend(data[n][3])
    require(all(n.split(".")[0] not in FORBIDDEN and not n.startswith("Concise.FieldModel.")
                and not n.endswith(".DistinctAxis") for n in general | outside),
            "External arithmetic or distinct-axis premise outside polar_closed")
    entry = scopes[ENTRY]
    require(set(kinds) - {MODEL} <= entry, 'An abc declaration lies outside the public theorem')
    return {"kernel_sha256": sha(raw), "declarations": len(rows), "generated_recursors": generated,
            "foundation": inherited,
            "recorded_theorems": count, "groups": groups, "sources": fingerprints(sources),
            "general_declarations": len(general), "general_theorems": len(general & args.keys()),
            "entry_declarations": len(entry), "entry_theorems": len(entry & args.keys()),
            "other_helpers": sorted(n[len(NS):] for n in kinds if n != MODEL and n not in entry),
            "model_nat_declarations": sum(n.split(".")[0] == "Nat" for n in model)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", nargs="?", const="", metavar="AbcModule.lean")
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
        if args.record:
            SAVED.mkdir(parents=True, exist_ok=True)
            ledger.write_bytes(gzip.compress(raw, mtime=0))
            summary.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        require(gzip.decompress(ledger.read_bytes()) == raw, "Fresh replay differs from the ledger")
    else:
        require(ledger.is_file() and summary.is_file(), "No saved inventory. Run --record first.")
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
