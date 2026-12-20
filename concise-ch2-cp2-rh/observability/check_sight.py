"""Check the observability proof against the original polar_select input.

--build [SightModule.lean] incrementally elaborates the named module and its
dependencies (or the whole package). --replay performs a fresh kernel audit,
saving the first ledger and comparing subsequent runs. --record explicitly
replaces a ledger after a successful audit. --inventory checks it without Lean.
"""
import argparse
from contextlib import contextmanager
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "audit"))
import check_exact_line as prior
import datum_lock as lock
from check_exact_line import JOINT, NS, require, sha

SAVED = ROOT / "verification/observability"
CACHE = ROOT / ".build/observability"
ENTRY, MODEL = NS + "sight_return", NS + "sight_model"
PUBLIC = [ENTRY, NS + "sight_views"]
WRITE = JOINT + "hs_member_write"
FIELD = NS + "polar_closed"
FORBIDDEN = {"Nat", "OfNat", "Add", "HAdd", "Mul", "HMul"}
PRIMITIVES = {"inductive", "constructor", "recursor"}


def imports(path):
    lines = [line for line in path.read_text().splitlines() if re.match(r"^\s*import\b", line)]
    require(all(re.fullmatch(r"import \w+", line) for line in lines), "Check imports in " + path.name)
    return [line.split()[1] for line in lines]


def files(target=None):
    """Topologically order local sources, rebuilding the direct-cycle selection chain."""
    selection = prior.inputs()[:-1]
    package = sorted(HERE.glob("Sight*.lean"))
    require(package and set(package) == set(HERE.glob("*.lean")), "Check Sight*.lean coverage")
    modules = {p.stem: p for p in [*selection, *package]}
    pair = [Path(f).stem for f in prior.SHEAR]
    order, visiting, done = [], set(), set()

    def visit(name):
        if name in done or name not in modules:
            return
        require(name not in visiting, "Import cycle at " + name)
        visiting.add(name)
        path = modules[name]
        # Selection imports the cycles through cached intermediate modules.
        # Shadow both before elaborating even a single selection dependency.
        if path in selection and name not in pair:
            for cycle in pair:
                visit(cycle)
        for dep in imports(path):
            visit(dep)
        visiting.remove(name)
        order.append(path)
        done.add(name)

    if target:
        name = Path(target).stem
        require(name in modules and modules[name] in package, "Unknown observability module " + target)
        visit(name)
        if any(cycle in done for cycle in pair):
            for cycle in pair:
                visit(cycle)
    else:
        for name in modules:
            visit(name)
    # The direct-cycle inputs are pinned by datum_lock. Additional local
    # mathematical modules must also resolve to checked, matching suppliers.
    approved = modules.keys() | {m for m in external(order) if m.startswith("RH")}
    for p in order:
        if p.parent == HERE:
            lock.local_header(p.read_text(), approved)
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
                require(p.stem == ("SightReturn" if name == ENTRY else "SightModel"),
                        "Unexpected module for " + name)
    require(kinds.get(ENTRY) == kinds.get(MODEL) == "theorem", "Missing sight_return or sight_model")
    return kinds


def external(sources):
    """Resolve cached mathematical imports to their owning sources."""
    names = {d for p in sources for d in imports(p)} - {p.stem for p in sources}
    result = {}
    for p in [*ROOT.glob("*.lean"), *ROOT.glob("*/*.lean")]:
        if p.stem in names and not p.relative_to(ROOT).parts[0].startswith("."):
            require(p.stem not in result, "Ambiguous module " + p.stem)
            result[p.stem] = p
    require(result.keys() == names, "Unknown mathematical imports " + str(sorted(names - result.keys())))
    return result


def fingerprints(sources):
    return {str(p.relative_to(ROOT)): sha(p.read_bytes())
            for p in [prior.PATCH, *sources, *external(sources).values()]}


def setup(sources):
    lock.sources()
    sys.path.insert(0, str(prior.BASE))
    import check as base
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Compiler or budget")
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    require(base.digest(prior.pivot.AUDIT) == prior.pivot.AUDIT_SHA, "Changed audit driver")
    require(base.digest(base.BUILD / "proofs") ==
            "74eac5af1451f89f00b838cc9532b284a4b5eff385c874b8f7c281347d555490",
            "Changed predecessor proof data")
    signatures = {}
    for name, source in external(sources).items():
        built = base.BUILD / source.name
        tag = json.loads(built.with_suffix(".json").read_text())
        require(source.read_bytes() == built.read_bytes() and
                base.digest(built.with_suffix(".olean")) == tag[1], "Refresh " + name)
        signatures[name] = tag[1]
    return base, signatures


def general_roots(kinds):
    return [n for n in kinds if n != MODEL] + [WRITE]


def extra_recursors(data, scope):
    """The replay driver counts kernel-generated recursors absent from the input."""
    return {n + ".rec" for n in scope if data[n][1] == "inductive"} - scope


def foundation(data, roots, scopes):
    """Inventory inherited host rules and project primitives after lock.validate."""
    lock.no_new_foundation(data, roots)
    original = lock.closure(data, lock.ANCHOR)
    reached = set.union(*(scopes[n] for n in roots))
    require(original <= reached, "Missing locked selection")
    added = sorted(n for n in reached - original if data[n][1] in PRIMITIVES)
    require(not added, "Additional project primitives " + ", ".join(added[:10]))
    generated = extra_recursors(data, original)
    require(extra_recursors(data, reached) == generated, "Changed generated recursors")

    # The retained archive includes private local suppliers. Keep these
    # separate from Init's private declarations and record both explicitly.
    private = {n for n in original if n.startswith("_private.") and ".0.Concise." in n}
    host = {n for n in original if not n.startswith(("Concise.", "Contact."))} - private
    primitives = {n for n in original - host if data[n][1] in PRIMITIVES}
    inherited = host | primitives
    users = {n: set() for n in inherited}
    for caller in reached:
        for n in inherited.intersection(data[caller][3]):
            if caller != n:
                users[n].add(caller)
    # Deduplicate identical downstream lists while retaining a lookup for
    # every inherited declaration. All direct edges remain in kernel.json.gz.
    downstream = {}
    inventory = {}
    for n in sorted(inherited):
        claims = tuple(sorted(k[len(NS):] for k in roots if k.startswith(NS) and n in scopes[k]))
        group = downstream.setdefault(claims, len(downstream))
        inventory[n] = {"kind": data[n][1], "source": "host" if n in host else "project",
                        "example_user": min(users[n], default=None),
                        "direct_users": len(users[n]), "downstream_group": group}
    return {"anchor": lock.ANCHOR, "host_declarations": len(host),
            "project_primitives": len(primitives), "private_project_declarations": sorted(private),
            "generated_recursors": sorted(generated), "inherited": inventory,
            "downstream_groups": [list(claims) for claims in downstream],
            "elimination": "Open. Lean still supplies types, propositions, binding, predicate "
                           "quantification, reduction and kernel checking. No replacement "
                           "has been checked with the inherited suppliers disabled."}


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
    script = script.replace(".hs_response_exists]?", ".RH.sight_return]?").replace(
        "Corrupted existence proof", "Corrupted sight_return proof").replace(
        "Missing constructed solution", "Missing sight_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Check audit hooks")
    target = stage / "CheckSight.lean"
    target.write_text(script.replace(marker, general_replay(kinds) + marker + lock.kernel_probe(PUBLIC)))
    (stage / "roots").write_text("\n".join([*general_roots(kinds), MODEL]))
    (stage / "groups").write_text("\n".join(n[len(NS):] + " " + n for n in kinds))
    return target


@contextmanager
def guarded(base, stage):
    while True:
        try:
            fd = base.guard.exclusive(base.guard.LOCK)
            break
        except base.guard.Stopped as err:
            if "Another guarded process is active" not in str(err):
                raise
            time.sleep(2)
    cwd, old = Path.cwd(), os.environ.get("LEAN_PATH")
    try:
        os.chdir(stage)
        os.environ["LEAN_PATH"] = os.pathsep.join([str(stage), str(base.BUILD)])
        yield fd
    finally:
        os.chdir(cwd)
        if old is None:
            os.environ.pop("LEAN_PATH", None)
        else:
            os.environ["LEAN_PATH"] = old
        os.close(fd)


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
            require(base.guard.supervise(cmd, fd) == 0, "Failed " + p.name)

        for p in sources:
            local = stage / p.name
            key = [base.COMPILER, base.FLAGS, base.digest(prior.PATCH),
                   base.digest(local), [signatures[d] for d in imports(local)]]
            sig = sha(json.dumps(key).encode())
            out = local.with_suffix(".olean")
            cached = CACHE / out.name
            tag = cached.with_suffix(".json")
            if not audit and tag.exists() and cached.exists() and (
                    json.loads(tag.read_text()) == [sig, base.digest(cached)]):
                shutil.copyfile(cached, out)
            else:
                compile_one(local)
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
    lock.validate(data, args, PUBLIC)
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
    require(set(kinds) - {MODEL} <= entry, "Unused observation claim")
    require(all(NS + "SightLaws" in data[n][4] for n in (ENTRY, MODEL)),
            "Missing public conclusion")
    for name, expected in {
        "sight_views": {"views_inverse", "polar_read", "polar_local_motion", "affine_separate"},
        "sight_scale": {"am_inverse", "am_cancel", "ri_double"},
        "sight_readback": {"hs_both_inputs", "axisread_level", "unitrow_readback", "polar_recover"},
        "sight_collision": {"sixth_pair", "rr_root", "hs_cube_product", "hs_match_ambiguity"},
        "sight_cubic": {"sight_balance", "sight_square", "hs_cube_product", "ri_half_unique"},
        "sight_single_fact": {"sight_double_fact", "sight_exchange", "rr_square_split", "probe_match"},
        "sight_loss": {"sight_center", "sight_collision", "sight_balance", "sight_scale", "sight_half", "sight_two",
                       "sight_no_rule", "sight_single_fact", "sight_equal_cubes"},
    }.items():
        require(expected <= {x.split(".")[-1] for x in scopes[NS + name]},
                "Incomplete proof route for " + name)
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
    mode.add_argument("--build", nargs="?", const="", metavar="SightModule.lean")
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
        require(gzip.decompress(ledger.read_bytes()) == raw, "Fresh replay differs from the ledger")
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
    if result["other_helpers"]:
        print("Additional checked helpers outside sight_return:", ", ".join(result["other_helpers"]))


if __name__ == "__main__":
    main()
