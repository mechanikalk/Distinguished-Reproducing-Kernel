"""Check the rational-point extension against the BSD ledger and locked return datum.

--build [BPModule ...] incrementally elaborates the requested modules.
--replay elaborates the entire merged source list without incremental objects,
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
sys.path.insert(0, str(ROOT / "bsd"))
import check_bsd as bsd
from check_bsd import (FIELD, FORBIDDEN, NS, PRIMITIVES, WRITE, coefficient, counts,
                       extra_recursors, fingerprints, imports, lock, prior, require, sha)

# Both branches use this same audit. Only the local declarations, pinned
# predecessor and observable dependency tests change between them.
DEFAULT = sys.modules[__name__]
PREFIX = "BP"
LEDGER_KEY = "bsd_summary_sha256"
CACHE = ROOT / ".build/bsd-points"
SAVED = ROOT / "verification/bsd-points"
ENTRY, MODEL, RESULT = (NS + n for n in ("bp_return", "bp_model", "BPResult"))
BSD_LEDGER = "593faa7debe23c2841930b56cf6931badac5c99a67d3f9e7fadb58c9e3492d1a"

# Short names refer to the RH namespace. A fully qualified supplier name
# is also allowed. Routes are transitive, statement components are direct.
ROUTES = {
    "bp_return": ("polar_select", "bsd_result", "bp_secant", "bp_double", "bp_partner",
                  "bp_triple", "bp_filter", "bp_escape", "bp_infinite"),
    "bp_gap": ("bp_square_gap",),
    "bp_cut": ("bp_line", "hj_trace", "bsd_vertical"),
    "bp_third": ("bp_all", "bp_cut"),
    "bp_meet": ("bp_repeat", "bp_third"),
    "bp_secant": ("bp_meet", "bp_slope"),
    "bp_double": ("bp_meet", "bp_square_distance"),
    "bp_partner": ("bp_anchor", "bp_separate", "bp_reverse"),
    "bp_three": ("bp_norm_descent", "gaussian_prime_three"),
    "bp_triple": ("bp_product", "bp_anchor_product", "bp_zero", "bp_roll"),
    "bp_filter": ("bp_trace_square", "bp_nonsquare"),
    "bp_obstruction": ("bp_triple", "bp_double"),
    "bp_escape": ("bp_quarter", "bp_obstruction", "bsd_diagonal", "bsd_chord"),
    "bp_infinite": ("bp_list", "bp_scale", "bp_obstruction"),
    "bp_scale": ("bp_extend", "bp_drop", "bp_both", "row_count_descent", "cd_decide"),
    "bp_extend": ("bp_clear", "bp_grow", "bp_double"),
    "bp_both": ("bp_divides", "bp_trace_odd", "bp_even_product", "hj_trace"),
    "bp_model": ("bp_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "bp_return": ("BPResult",),
    "bp_model": ("BPResult",),
    "BPResult": ("BSDResult", "BSDCubic", "BSDChord", "BPLaws", "BPInfinite",
                 "BPTrace", "BPSquare", "BPFromContact", "FibrePoint"),
    "BPLaws": ("BPSecant", "BPDouble", "BPPartner", "BPTrace", "BPThird",
               "BPContact", "BPFromContact", "BPSquare"),
    "BPTrace": ("ProbeTrace",),
    "BPCut": ("BPLineAt", "FibrePoint"),
    "BPThird": ("BPLineAt", "FibrePoint", "BPCut", "ZRational"),
    "BPFromContact": ("BPContact", "FibrePoint", "ZRational"),
    "BPPartner": ("BPMatch", "FibrePoint"),
    "BPVisit": ("BPContact", "BPLineAt", "FibrePoint"),
    "BPOutside": ("BPVisit", "BPTrace", "BPFromContact", "Whole"),
    "BPInfinite": ("BPOutside", "BPVisit", "BPTrace", "BPSquare", "IndexSum"),
}
INDEPENDENT = {
    "BPResult": ("bp_return", "bp_model"),
    "BPLineAt": ("FibrePoint", "ProbeTrace"),
    "BPContact": ("BPThird", "BPColumn", "ProbeTrace", "FibrePoint"),
    "BPFromContact": ("BPTrace", "BPSquare", "BPThird"),
    "BPTrace": ("BPContact", "BPLineAt", "BPThird", "FibrePoint"),
    "BPVisit": ("BPThird", "BPEven", "BPOutside", "BPSquare", "ProbeTrace", "ZRational"),
    "BPMatch": ("FibrePoint", "BPThird", "BPSquare", "ProbeTrace"),
    "bp_three": ("ProbeTrace", "BPTrace"),
    "bp_root": ("FibrePoint", "ProbeTrace"),
    "bp_grow": ("BPTrace", "ProbeTrace", "BPInfinite"),
    "bp_list": ("BPTrace", "FibrePoint", "BPVisit"),
}


def summary():
    raw = (bsd.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed BSD reference")
    return json.loads(raw)


def predecessors():
    """Retain the full pinned BSD build, including its three supplier branches."""
    sources = bsd.files()
    require(fingerprints(sources) == summary()["sources"], "Changed BSD sources")
    return sources


def files(target=None, pkg=DEFAULT):
    sources = pkg.predecessors()
    approved = {p.stem for p in sources}
    approved.update(n for n in counts.external(sources) if n.startswith("RH"))
    modules = {p.stem: p for p in sorted(pkg.HERE.glob(pkg.PREFIX + "*.lean"))}
    require(modules and set(modules.values()) == set(pkg.HERE.glob("*.lean")), f"Check {pkg.PREFIX}*.lean coverage")
    require(not approved.intersection(modules), f"Duplicate {pkg.PREFIX} module")
    approved.update(modules)
    active, done = set(), set()

    def visit(name):
        if name in done:
            return
        require(name in modules, f"Unknown {pkg.PREFIX} module " + name)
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


def declarations(sources, pkg=DEFAULT):
    """Every mathematical declaration has a corresponding axiom report."""
    kinds = {}
    for path in sources:
        if path.parent != pkg.HERE:
            continue
        src = re.sub(r"/-.*?-/|--[^\n]*", "", path.read_text(), flags=re.S)
        require(re.findall(r"^namespace (.+)$", src, re.M) == [NS[:-1]], "Namespace in " + path.name)
        require(not re.search(r"\b(sorry|admit|axiom|opaque|unsafe|partial|Classical|classical|sorryAx)\b", src),
                "Unexpected foundation in " + path.name)
        decls = re.findall(r"^(theorem|def) (\w+)", src, re.M)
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
            if name in (pkg.ENTRY, pkg.MODEL):
                require(path.stem == (pkg.PREFIX + ("Return" if name == pkg.ENTRY else "Model")),
                        "Unexpected module for " + short)
    require(kinds.get(pkg.ENTRY) == kinds.get(pkg.MODEL) == "theorem" and kinds.get(pkg.RESULT) == "definition",
            "Missing public theorem, closed proof or result")
    return kinds


def driver(stage, sources, kinds, pkg=DEFAULT):
    general = [n for n in kinds if n != pkg.MODEL]
    modules = "\n".join("import " + p.stem for p in sources if p.parent == pkg.HERE)
    script = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", modules)
    script = script.replace(".hs_response_exists]?", ".RH." + pkg.ENTRY[len(NS):] + "]?").replace(
        "Corrupted existence proof", "Corrupted " + pkg.ENTRY[len(NS):] + " proof").replace(
        "Missing constructed solution", "Missing " + pkg.ENTRY[len(NS):])
    marker = "  let (checked, generated) ← replay input\n"
    separate = counts.general_replay(general).replace(counts.MODEL, pkg.MODEL)
    require(pkg.ENTRY + "]?" in script and script.count(marker) == 1 and pkg.MODEL in separate
            and WRITE in separate, "Check audit hooks")
    target = stage / f"Check{pkg.PREFIX}.lean"
    target.write_text(script.replace(marker, separate + marker + lock.kernel_probe([pkg.ENTRY])))
    (stage / "roots").write_text("\n".join([*general, WRITE, pkg.MODEL]))
    (stage / "groups").write_text("\n".join(n[len(NS):] + " " + n for n in kinds))
    return target


def run(sources, audit, pkg=DEFAULT):
    before = fingerprints(sources)
    kinds = declarations(sources, pkg) if audit else None
    base, _ = counts.setup(sources)
    pkg.CACHE.mkdir(exist_ok=True)
    print("Waiting for shared guard,", base.BUDGET, "MiB maximum,", len(sources), "sources", flush=True)
    with TemporaryDirectory(dir=pkg.CACHE) as tmp, coefficient.guarded(base, Path(tmp)) as fd:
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
            if p.stem == f"Check{pkg.PREFIX}":
                return base.guard.supervise(cmd, fd)
            return coefficient.compile_source(base, fd, p, cmd)

        # Only --build borrows objects. The key includes patched source, flags,
        # compiler and every direct import's transitive build signature.
        caches = () if audit else (pkg.CACHE, CACHE, bsd.CACHE, *(p.CACHE for p in bsd.SUPPLIERS))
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
                if not audit and p.parent == pkg.HERE and code == 1:
                    failed.add(p.stem)
                    continue
                require(code == 0, "Failed " + p.name)
                cached = pkg.CACHE / out.name
                shutil.copyfile(out, cached)
                cached.with_suffix(".json").write_text(json.dumps([sig, base.digest(out)]))
            signatures[p.stem] = sig
        require(not failed, "Failed or skipped: " + ", ".join(sorted(failed)))
        if audit:
            require(compile_one(driver(stage, sources, kinds, pkg)) == 0, f"Failed {pkg.PREFIX} kernel replay")
        require(before == fingerprints(sources), "Sources changed while checking")
        return (stage / "audit.json").read_bytes() if audit else None


def check_predecessors(data, records):
    raw = gzip.decompress((bsd.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed BSD kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    bsd.check_predecessors(data, records)


def check_routes(data, scopes, pkg=DEFAULT):
    def names(required):
        return {n if "." in n else NS + n for n in required}

    for name, required in pkg.ROUTES.items():
        require(names(required) <= scopes[NS + name], "Missing supplier for " + name)
    for name, forbidden in pkg.INDEPENDENT.items():
        require(not names(forbidden).intersection(scopes[NS + name]),
                "Dependent measurements in " + name)
    for name, required in pkg.STATEMENTS.items():
        row = data[NS + name]
        require(names(required) <= set(row[3 if row[1] == "definition" else 4]),
                "Missing statement component in " + name)


def inspect_kernel(kernel, kinds, pkg=DEFAULT):
    rows, records, groups, generated, count = kernel
    data = {r[0]: r for r in rows}
    args = {r[0]: r[1] for r in records}
    require(len(rows) == len(data) and len(records) == len(args) == count, "Duplicate or missing entry")
    require(args.keys() == {r[0] for r in rows if r[1] == "theorem"}, "Missing theorem recording")
    require(all(r[1] in {"theorem", "definition", *PRIMITIVES} and
                r[0].split(".")[0] not in {"Mathlib", "Classical"} for r in rows),
            "Unexpected dependency")
    lock.validate(data, args, [pkg.ENTRY])
    require(all(set(r[4]) <= set(r[3]) for r in rows), "Untraced dependency in a declaration type")
    require(args[pkg.MODEL] == [], "Model must be closed")
    require([n[len(NS):] for n in kinds] == [g[0] for g in groups], "Different declaration list")
    scopes = {n: lock.closure(data, n) for n in [*kinds, WRITE]}
    roots = [n for n in scopes if n != pkg.MODEL]
    # counts.foundation runs lock.no_new_foundation on every non-model root,
    # checks generated recursors and records inherited host declarations.
    inherited = counts.foundation(data, roots, scopes)
    general = set.union(*(scopes[n] for n in roots))
    entry, model = scopes[pkg.ENTRY], scopes[pkg.MODEL]
    require(general | model == data.keys(), "Wrong closure")
    require(not general.intersection({pkg.MODEL, MODEL, FIELD, bsd.MODEL, *(p.MODEL for p in bsd.SUPPLIERS)}),
            "Model used in general proof")
    require({pkg.ENTRY, FIELD, NS + "polar_recover"} <= set(data[pkg.MODEL][3]),
            "Model must instantiate the general proof")
    outside, todo = set(), [pkg.MODEL]
    while todo:
        n = todo.pop()
        if n != FIELD and n not in outside:
            outside.add(n)
            todo.extend(data[n][3])
    require(all(n.split(".")[0] not in FORBIDDEN and not n.startswith("Concise.FieldModel.")
                and not n.endswith(".DistinctAxis") for n in general | outside),
            "External arithmetic or distinct-axis premise outside polar_closed")
    require(set(kinds) - {pkg.MODEL} <= entry, f"{pkg.PREFIX} helper unused by the general theorem")
    check_routes(data, scopes, pkg)
    pkg.check_predecessors(data, {r[0]: r for r in records})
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


def inventory(raw, pkg=DEFAULT):
    sources = files(pkg=pkg)
    return {**inspect_kernel(json.loads(raw), declarations(sources, pkg), pkg),
            "kernel_sha256": sha(raw), "sources": fingerprints(sources),
            pkg.LEDGER_KEY: pkg.BSD_LEDGER}


def main(pkg=DEFAULT):
    parser = argparse.ArgumentParser(description=pkg.__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", nargs="*", metavar=f"{pkg.PREFIX}Module.lean")
    mode.add_argument("--replay", action="store_true")
    mode.add_argument("--record", action="store_true")
    mode.add_argument("--inventory", action="store_true")
    args = parser.parse_args()
    if args.build is not None:
        run(files(args.build, pkg), False, pkg)
        print("Guarded build complete. Kernel replay is separate.")
        return
    ledger, saved = pkg.SAVED / "kernel.json.gz", pkg.SAVED / "summary.json"
    if args.replay or args.record:
        raw = run(files(pkg=pkg), True, pkg)
        # Keep the last kernel output available for diagnosing rejected
        # inventories. No build or verification path reads this file.
        (pkg.CACHE / "fresh-kernel.json.gz").write_bytes(gzip.compress(raw, mtime=0))
        result = inventory(raw, pkg)
        if args.record or not (ledger.exists() or saved.exists()):
            pkg.SAVED.mkdir(parents=True, exist_ok=True)
            ledger.write_bytes(gzip.compress(raw, mtime=0))
            saved.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        require(gzip.decompress(ledger.read_bytes()) == raw, "Fresh replay differs from ledger")
    else:
        require(ledger.is_file() and saved.is_file(), "No saved inventory. Run --replay first.")
        result = inventory(gzip.decompress(ledger.read_bytes()), pkg)
    require(result == json.loads(saved.read_text()), "Changed inventory or source")
    print("Checked", result["recorded_theorems"], "theorem statements,",
          result["general_theorems"], "in the general proof without Nat.")


if __name__ == "__main__":
    main()
