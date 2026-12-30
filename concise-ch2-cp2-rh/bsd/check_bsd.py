"""Check the BSD package against the original return datum.

--build [BSDModule ...] incrementally elaborates the requested modules.
--replay elaborates the full merged source list without incremental objects,
saving the first ledger and comparing subsequent runs. --record explicitly
replaces a ledger after a fresh replay. --inventory verifies saved evidence.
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
sys.path[:0] = [str(ROOT / p) for p in ("hp-coefficient", "sight-fibres", "number-theory")]
import check_coefficient as coefficient
import check_fibres as fibres
import check_counts as counts
from check_counts import (FIELD, FORBIDDEN, NS, PRIMITIVES, WRITE, extra_recursors,
                          fingerprints, imports, lock, prior, require, sha)

CACHE = ROOT / ".build/bsd"
SAVED = ROOT / "verification/bsd"
ENTRY, MODEL, RESULT = (NS + n for n in ("bsd_return", "bsd_model", "BSDResult"))
SUPPLIERS = {
    coefficient: "0ed1b2d05608e5aabd3beb811df7d8d9e49263ca8d4576f81ee563dd4a73bb24",
    fibres: "ee97e515af637c0db3d6cc15af297db1c5006a7591bdcbd7bbd814825ebbc5df",
    counts: "30788211beca541c272f0d977570ec9ec55215a79742bb7db76eba4357c0e6b8",
}
# Short names refer to the shared RH namespace. A fully qualified name may
# also be used. Routes are transitive, statement components are direct.
ROUTES = {
    "bsd_return": ("polar_select", "bsd_result", "bsd_graph", "bsd_select", "bsd_chord_points",
                   "count_prime_examples", "bsd_leading", "bsd_rational", "bsd_gram",
                   "bsd_label", "bsd_missed", "bsd_one_cell"),
    "bsd_one_cell": ("bsd_hidden", "sight_collision", "bsd_split"),
    "bsd_label": ("fibre_unique", "BSDCubic"),
    "bsd_missed": ("bsd_vertical", "hj_trace"),
    "bsd_hidden": ("sight_two", "sight_collision", "bsd_split"),
    "bsd_select": ("bsd_hidden", "hj_trace", "bsd_class", "hj_prime_divides_product"),
    "bsd_coefficient": ("bsd_prime_trial", "hv_unique", "hv_order", "hv_at"),
    "bsd_prime_trial": ("hj_same_norm", "HVDelta"),
    "bsd_minor": ("hm_simple", "hm_propagate"),
    "bsd_balance": ("bsd_minor", "hv_live", "hv_law", "hv_unique"),
    "bsd_gram": ("bsd_scale", "bsd_midpoint", "hm_edge_seed", "ho_metric"),
    "bsd_cubic": ("bsd_pullback", "bsd_factor", "bsd_rational", "bsd_hidden"),
    "bsd_descent": ("bsd_reciprocal", "fibre_joint", "bsd_hidden", "field_inverse", "field_rational"),
    "bsd_detection": ("bsd_descent", "bsd_rational", "bsd_detect_order"),
    "bsd_detect_order": ("hv_trace", "hv_order", "hv_live", "hv_at"),
    "bsd_graph": ("BSDBalance", "BSDHidden", "BSDRankOne", "bsd_descent"),
    "bsd_junction": ("bsd_select", "bsd_leading", "bsd_coefficient", "fibre_joint_test", "hj_odd"),
    "bsd_chord_points": ("bsd_diagonal", "bsd_chord"),
    "bsd_model": ("bsd_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BSDResult": ("BSDFamily", "BSDGraph", "BSDCubic", "BSDChord", "BSDJunction", "BSDDetection", "CountPrime"),
    "BSDDetection": ("BSDOrderOne", "UnitField", "HVSequence", "Associate"),
    "BSDHidden": ("SameCell",),
    "BSDGraph": ("UnitField", "BSDRankOne", "BSDOrderOne", "BSDHidden"),
    "BSDRankOne": ("HMCore", "HMEigen", "HTPair"),
    "BSDOrderOne": ("HVAt",),
    "BSDBalance": ("BSDRankOne", "BSDOrderOne", "HRSlope"),
    "BSDCubic": ("ProbeTrace", "FibrePoint", "UnitField", "BSDHidden"),
    "BSDJunction": ("BSDGram", "BSDLeading", "JointCritical", "BSDHidden", "BSDOrderOne"),
    "bsd_return": ("BSDResult",),
    "bsd_model": ("BSDResult",),
}


# Reject circular measurements even when the enclosing result type is unchanged.
INDEPENDENT = {
    "BSDHidden": ("ProbeTrace", "PrimeEquation", "FibrePoint", "BSDRankOne", "HVAt"),
    "bsd_descent": ("ProbeTrace", "PrimeEquation", "HMEigen", "HVAt", "BSDRankOne"),
    "bsd_one_cell": ("ProbeTrace", "HMEigen", "PrimeEquation", "FibrePoint", "HVAt"),
    "bsd_hidden": ("ProbeTrace", "HMEigen", "PrimeEquation", "FibrePoint", "HVAt"),
    "BSDOrderOne": ("HMEigen", "HTPair", "BSDHidden", "BSDRankOne"),
    "bsd_minor": ("ProbeTrace", "HVAt", "BSDOrderOne", "BSDHidden"),
    "bsd_coefficient": ("HMEigen", "HTPair", "BSDRankOne", "BSDHidden"),
    "bsd_positive": ("ProbeTrace", "HMEigen", "BSDHidden"),
}


def summary(package):
    raw = (package.SAVED / "summary.json").read_bytes()
    require(sha(raw) == SUPPLIERS[package], "Changed reference for " + package.HERE.name)
    return json.loads(raw)


def predecessors():
    """Preserve the common selection prefix, including both direct-cycle replacements."""
    sources = {}
    for package in SUPPLIERS:
        group = package.files()
        require(fingerprints(group) == summary(package)["sources"],
                "Changed sources for " + package.HERE.name)
        for p in group:
            require(sources.setdefault(p.stem, p) == p, "Ambiguous supplier " + p.stem)
    return list(sources.values())


def files(target=None):
    sources = predecessors()
    approved = {p.stem for p in sources}
    approved.update(n for n in counts.external(sources) if n.startswith("RH"))
    modules = {p.stem: p for p in sorted(HERE.glob("BSD*.lean"))}
    require(modules and set(modules.values()) == set(HERE.glob("*.lean")), "Check BSD*.lean coverage")
    require(not approved.intersection(modules), "Duplicate BSD module")
    approved.update(modules)
    active, done = set(), set()

    def visit(name):
        if name in done:
            return
        require(name in modules, "Unknown BSD module " + name)
        require(name not in active, "Import cycle at " + name)
        active.add(name)
        p = modules[name]
        lock.local_header(p.read_text(), approved)
        for dep in imports(p):
            require(dep in approved, "Unapproved import in " + p.name)
            if dep in modules:
                visit(dep)
        active.remove(name)
        sources.append(p)
        done.add(name)

    if isinstance(target, (str, Path)) and target:
        target = [target]
    for name in target or modules:
        visit(Path(name).stem)
    return sources


def declarations(sources):
    """Every mathematical declaration has a corresponding axiom report."""
    kinds = {}
    for path in sources:
        if path.parent != HERE:
            continue
        src = re.sub(r"/-.*?-/|--[^\n]*", "", path.read_text(), flags=re.S)
        require(re.findall(r"^namespace (.+)$", src, re.M) == [NS[:-1]], "Namespace in " + path.name)
        require(not re.search(r"\b(sorry|admit|axiom|opaque|unsafe|partial|Classical|classical|sorryAx)\b", src),
                "Unexpected foundation in " + path.name)
        decls = re.findall(r"^(theorem|def|abbrev) (\w+)", src, re.M)
        require(decls and len(decls) == len(re.findall(
            r"^\s*(?:(?:private|protected|noncomputable)\s+)*"
            r"(?:theorem|def|abbrev|inductive|structure|instance|class|lemma)\b", src, re.M)),
            "Untracked declaration in " + path.name)
        require([n for _, n in decls] == re.findall(r"^#print axioms (\w+)$", src, re.M),
                "Check axiom reports in " + path.name)
        for kind, short in decls:
            name = NS + short
            require(name not in kinds, "Duplicate declaration " + name)
            kinds[name] = "theorem" if kind == "theorem" else "definition"
            if name in (ENTRY, MODEL):
                require(path.stem == ("BSDReturn" if name == ENTRY else "BSDModel"),
                        "Unexpected module for " + short)
    require(kinds.get(ENTRY) == kinds.get(MODEL) == "theorem" and kinds.get(RESULT) == "definition",
            "Missing bsd_return, bsd_model or BSDResult")
    return kinds


def driver(stage, sources, kinds):
    general = [n for n in kinds if n != MODEL]
    modules = "\n".join("import " + p.stem for p in sources if p.parent == HERE)
    script = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", modules)
    script = script.replace(".hs_response_exists]?", ".RH.bsd_return]?").replace(
        "Corrupted existence proof", "Corrupted bsd_return proof").replace(
        "Missing constructed solution", "Missing bsd_return")
    marker = "  let (checked, generated) ← replay input\n"
    separate = counts.general_replay(general).replace(counts.MODEL, MODEL)
    require(ENTRY + "]?" in script and script.count(marker) == 1 and MODEL in separate
            and WRITE in separate, "Check audit hooks")
    target = stage / "CheckBSD.lean"
    target.write_text(script.replace(marker, separate + marker + lock.kernel_probe([ENTRY])))
    (stage / "roots").write_text("\n".join([*general, WRITE, MODEL]))
    (stage / "groups").write_text("\n".join(n[len(NS):] + " " + n for n in kinds))
    return target


def run(sources, audit):
    before = fingerprints(sources)
    kinds = declarations(sources) if audit else None
    base, _ = counts.setup(sources)
    CACHE.mkdir(exist_ok=True)
    print("Waiting for shared guard,", base.BUDGET, "MiB maximum,", len(sources), "sources", flush=True)
    with TemporaryDirectory(dir=CACHE) as tmp, coefficient.guarded(base, Path(tmp)) as fd:
        _, signatures = counts.setup(sources)
        require(before == fingerprints(sources), "Sources changed while waiting for guard")
        stage = Path(tmp)
        for p in sources:
            shutil.copyfile(p, stage / p.name)
        subprocess.run(["patch", "-s", "-p1", "-i", str(prior.PATCH)], check=True, cwd=stage)

        def compile_one(p):
            print("Checking", p.name, flush=True)
            args = [*base.FLAGS, "-R", ".", "-o", p.stem + ".olean", p.name]
            cmd = base.guard.command(str(base.LEAN), args)
            if p.stem == "CheckBSD":
                return base.guard.supervise(cmd, fd)
            return coefficient.compile_source(base, fd, p, cmd)

        # Only --build borrows objects. The key includes patched source, flags,
        # compiler and every direct import's transitive build signature.
        caches = () if audit else (CACHE, *(p.CACHE for p in SUPPLIERS))
        failed = set()
        for p in sources:
            local = stage / p.name
            deps = imports(local)
            if failed.intersection(deps):
                failed.add(p.stem)
                continue
            key = [base.COMPILER, base.FLAGS, base.digest(prior.PATCH),
                   base.digest(local), [signatures[d] for d in deps]]
            sig = sha(json.dumps(key).encode())
            out = local.with_suffix(".olean")
            for folder in caches:
                cached = folder / out.name
                tag = cached.with_suffix(".json")
                if (tag.is_file() and cached.is_file() and
                        json.loads(tag.read_text()) == [sig, base.digest(cached)]):
                    shutil.copyfile(cached, out)
                    break
            else:
                code = compile_one(local)
                if not audit and p.parent == HERE and code == 1:
                    failed.add(p.stem)
                    continue
                require(code == 0, "Failed " + p.name)
                cached = CACHE / out.name
                shutil.copyfile(out, cached)
                cached.with_suffix(".json").write_text(json.dumps([sig, base.digest(out)]))
            signatures[p.stem] = sig
        require(not failed, "Failed or skipped: " + ", ".join(sorted(failed)))
        if audit:
            require(compile_one(driver(stage, sources, kinds)) == 0, "Failed BSD kernel replay")
        require(before == fingerprints(sources), "Sources changed while checking")
        return (stage / "audit.json").read_bytes() if audit else None


def check_predecessors(data, records):
    for package in SUPPLIERS:
        raw = gzip.decompress((package.SAVED / "kernel.json.gz").read_bytes())
        require(sha(raw) == summary(package)["kernel_sha256"], "Changed kernel for " + package.HERE.name)
        rows, proofs, *_ = json.loads(raw)
        for table, previous in ((data, rows), (records, proofs)):
            for r in previous:
                if r[0] in table:
                    require(table[r[0]] == r, "Changed inherited declaration " + r[0])
    coefficient.check_predecessors(data, records)
    fibres.check_predecessor(data, records)


def check_routes(data, scopes):
    def names(required):
        return {n if "." in n else NS + n for n in required}

    for name, required in ROUTES.items():
        require(names(required) <= scopes[NS + name], "Missing supplier for " + name)
    for name, forbidden in INDEPENDENT.items():
        require(not names(forbidden).intersection(scopes[NS + name]),
                "Dependent measurements in " + name)
    for name, required in STATEMENTS.items():
        row = data[NS + name]
        require(names(required) <= set(row[3 if row[1] == "definition" else 4]),
                "Missing statement component in " + name)


def inspect_kernel(kernel, kinds):
    rows, records, groups, generated, count = kernel
    data = {r[0]: r for r in rows}
    args = {r[0]: r[1] for r in records}
    require(len(rows) == len(data) and len(records) == len(args) == count, "Duplicate or missing entry")
    require(args.keys() == {r[0] for r in rows if r[1] == "theorem"}, "Missing theorem recording")
    require(all(r[1] in {"theorem", "definition", *PRIMITIVES} and
                r[0].split(".")[0] not in {"Mathlib", "Classical"} for r in rows),
            "Unexpected dependency")
    lock.validate(data, args, [ENTRY])
    require(all(set(r[4]) <= set(r[3]) for r in rows), "Untraced dependency in a declaration type")
    require(args[MODEL] == [], "Model must be closed")
    require([n[len(NS):] for n in kinds] == [g[0] for g in groups], "Different declaration list")
    scopes = {n: lock.closure(data, n) for n in [*kinds, WRITE]}
    roots = [n for n in scopes if n != MODEL]
    # counts.foundation runs lock.no_new_foundation on every non-model root,
    # checks generated recursors and records inherited host declarations.
    inherited = counts.foundation(data, roots, scopes)
    general = set.union(*(scopes[n] for n in roots))
    entry, model = scopes[ENTRY], scopes[MODEL]
    require(general | model == data.keys(), "Wrong closure")
    require(not general.intersection({MODEL, FIELD, *(p.MODEL for p in SUPPLIERS)}),
            "Model used in general proof")
    require({ENTRY, FIELD, NS + "polar_recover"} <= set(data[MODEL][3]),
            "Model must instantiate the general proof")
    outside, todo = set(), [MODEL]
    while todo:
        n = todo.pop()
        if n != FIELD and n not in outside:
            outside.add(n)
            todo.extend(data[n][3])
    require(all(n.split(".")[0] not in FORBIDDEN and not n.startswith("Concise.FieldModel.")
                and not n.endswith(".DistinctAxis") for n in general | outside),
            "External arithmetic or distinct-axis premise outside polar_closed")
    require(set(kinds) - {MODEL} <= entry, "BSD helper unused by the general theorem")
    check_routes(data, scopes)
    check_predecessors(data, {r[0]: r for r in records})
    for label, size, proofs, recursors in groups:
        n = NS + label
        scope = scopes[n]
        require(data[n][1] == kinds[n] and len(scope) == size and len(scope & args.keys()) == proofs,
                "Wrong group " + label)
        require(len(extra_recursors(data, scope)) == recursors, "Wrong recursor count for " + label)
    require(len(extra_recursors(data, data.keys())) == generated, "Wrong kernel recursor count")
    return {"declarations": len(rows), "generated_recursors": generated, "foundation": inherited,
            "recorded_theorems": count, "groups": groups,
            "general_declarations": len(general), "general_theorems": len(general & args.keys()),
            "entry_declarations": len(entry), "entry_theorems": len(entry & args.keys()),
            "model_nat_declarations": sum(n.split(".")[0] == "Nat" for n in model)}


def inventory(raw):
    sources = files()
    return {**inspect_kernel(json.loads(raw), declarations(sources)),
            "kernel_sha256": sha(raw), "sources": fingerprints(sources),
            "suppliers": {p.HERE.name: digest for p, digest in SUPPLIERS.items()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", nargs="*", metavar="BSDModule.lean")
    mode.add_argument("--replay", action="store_true")
    mode.add_argument("--record", action="store_true")
    mode.add_argument("--inventory", action="store_true")
    args = parser.parse_args()
    if args.build is not None:
        run(files(args.build), False)
        print("Guarded build complete. Kernel replay is separate.")
        return
    ledger, saved = SAVED / "kernel.json.gz", SAVED / "summary.json"
    if args.replay or args.record:
        raw = run(files(), True)
        # Keep the last kernel output available for diagnosing rejected
        # inventories. No build or verification path reads this file.
        (CACHE / "fresh-kernel.json.gz").write_bytes(gzip.compress(raw, mtime=0))
        result = inventory(raw)
        if args.record or not (ledger.exists() or saved.exists()):
            SAVED.mkdir(parents=True, exist_ok=True)
            ledger.write_bytes(gzip.compress(raw, mtime=0))
            saved.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        require(gzip.decompress(ledger.read_bytes()) == raw, "Fresh replay differs from ledger")
    else:
        require(ledger.is_file() and saved.is_file(), "No saved inventory. Run --replay first.")
        result = inventory(gzip.decompress(ledger.read_bytes()))
    require(result == json.loads(saved.read_text()), "Changed inventory or source")
    print("Checked", result["recorded_theorems"], "theorem statements,",
          result["general_theorems"], "in the general proof without Nat.")


if __name__ == "__main__":
    main()
