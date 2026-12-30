"""Check the prime endpoint trace and observable comparison from the locked datum.

--build [HJName.lean] runs a guarded incremental build. --replay elaborates
all sources anew, recording the first successful audit. --inventory checks
the saved proof inventory offline. --record explicitly replaces the ledger
after a successful fresh replay.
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
sys.path.insert(0, str(ROOT / "hp-observable"))
import check_observable as ho
from check_observable import (NS, lock, prior, require, sha, WRITE, FIELD, FORBIDDEN, imports,
                              fingerprints, setup, guarded, foundation, extra_recursors)

SAVED = ROOT / "verification/hp-prime"
CACHE = ROOT / ".build/hp-prime"
HO_LEDGER = "ca864043ea84faa96be65ed35931beb813b9c8618aa79f52a1f2c0976098c13d"
ENTRY, MODEL = NS + "hj_return", NS + "hj_model"
TRACE, COMPARE = NS + "hj_trace", NS + "hj_compare"
ODD, PATTERN, HIT = (NS + "hj_" + n for n in ("odd", "pattern", "hit"))
ARITHMETIC = {NS + "hj_" + n for n in (
    "odd", "cycle", "recur", "double", "trace", "unique", "trace_total", "factors")}
WITNESSES = {NS + "hj_" + n for n in ("center", "double", "agree")}
SIGHT, BRIDGE = NS + "hj_sight", NS + "incidence_probe_iff"
JOIN = {NS + "JoinedMode", NS + "WeakString"}
PROBE_TRACE, WALK = NS + "ProbeTrace", NS + "ProbeWalk"
PRIME, PROBE = NS + "PrimeEquation", NS + "PrimeProbe"
JOINT = NS.removesuffix("RH.")
PUBLIC = [ENTRY]


def prelude():
    """Retain the complete observable package and its suppliers in build order."""
    raw = (ho.SAVED / "summary.json").read_bytes()
    require(sha(raw) == HO_LEDGER, "Changed observable reference")
    sources = ho.files()
    require(len(sources) == 130 and fingerprints(sources) == json.loads(raw)["sources"],
            "Changed observable sources")
    return sources


def files(target=None):
    sources = prelude()
    modules = {p.stem: p for p in sorted(HERE.glob("HJ*.lean"))}
    require(modules and set(modules.values()) == set(HERE.glob("*.lean")), "Check HJ*.lean coverage")
    require(not set(modules).intersection(p.stem for p in sources), "Duplicate module")
    active, done = set(), set()

    def visit(name):
        if name not in modules or name in done:
            return
        require(name not in active, "Import cycle at " + name)
        active.add(name)
        for dep in imports(modules[name]):
            visit(dep)
        active.remove(name)
        sources.append(modules[name])
        done.add(name)

    if target:
        require(Path(target).stem in modules, "Unknown prime module " + target)
        visit(Path(target).stem)
    else:
        for name in modules:
            visit(name)
    approved = set(modules) | {"HOReturn", "RHProbeWalk", "RHIncidenceReturn"}
    for n in done:
        lock.local_header(modules[n].read_text(), approved)
    expected = [("HJWalk", "RHProbeWalk"), ("HJCompare", "HOReturn"),
                ("HJSight", "RHIncidenceReturn")]
    actual = [(n, dep) for n in done for dep in imports(modules[n]) if dep not in modules]
    require(sorted(actual) == sorted(pair for pair in expected if not target or pair[0] in done),
            "Review the imports from the walk and observable packages")
    return sources


def prime_route(scopes):
    """The two derivations must meet only at the comparison."""
    require({COMPARE, TRACE, ho.LIVE} <= scopes[ENTRY], "Missing public comparison")
    require({TRACE, ho.LIVE, PROBE_TRACE, NS + "HOEigen"} <= scopes[COMPARE],
            "Comparison needs the trace and observable proofs")
    require({ODD, COMPARE} <= scopes[PATTERN], "Missing parity comparison")
    require(WITNESSES <= scopes[HIT], "Missing centered walk witnesses")
    require(SIGHT in scopes[ENTRY] and JOIN | {PATTERN, BRIDGE} <= scopes[SIGHT],
            "Missing visible-join comparison")
    require({PROBE_TRACE, WALK, PRIME, PROBE, ho.PROBE} <= scopes[TRACE],
            "Missing original walk, prime equation or probe evaluation")
    arithmetic = set.union(*(scopes[n] for n in ARITHMETIC))
    forbidden = {"JoinedMode", "StationaryForm", "Columns", "Critical", "prime_probe_return",
                 "residual_zero", "PathTrace", "probe_trace_iff", "TraceApproach"}
    for n in arithmetic:
        short = n.rsplit(".", 1)[-1]
        require(short not in forbidden and not short.startswith(
            ("HO", "HT", "HP", "ho_", "ht_", "hp_", "incidence_", "Graph", "graph_")),
            "Trace assumes an observable, graph or incidence result " + n)
    # The old incidence equivalence is used only after both derivations.
    core = arithmetic | scopes[PATTERN] | scopes[COMPARE] | scopes[HIT] | scopes[ho.LIVE]
    require(not (JOIN | {BRIDGE, SIGHT}) & core, "Early use of the visible-join test")
    old_trace = {NS + s for s in ("PathTrace", "incidence_trace_iff", "probe_trace_iff")}
    require(old_trace <= scopes[BRIDGE] and not old_trace & core, "Unexpected incidence trace path")
    for n in (scopes[ENTRY] | core) - old_trace:
        short = n.rsplit(".", 1)[-1]
        require(("trace" not in short.lower() or n == PROBE_TRACE or short.startswith("hj_"))
                and "zeta" not in short.lower() and short not in {"prime_probe_return", "residual_zero"},
                "Unexpected earlier trace or zeta dependency " + n)
    require(not {TRACE, COMPARE, WALK, PROBE_TRACE, PRIME, PROBE, ho.PROBE,
                 NS + "HODiagonal", ho.DIAG} & scopes[ho.LIVE],
            "Observable result assumes the prime comparison")


def check_predecessors(data, records):
    """Match reused signatures, dependencies and theorem recordings to both pinned ledgers."""
    for folder, digest in ((ho.SAVED, HO_LEDGER), (ho.hp.incidence.SAVED, ho.hp.INCIDENCE_LEDGER)):
        summary = (folder / "summary.json").read_bytes()
        require(sha(summary) == digest, "Changed predecessor summary")
        raw = gzip.decompress((folder / "kernel.json.gz").read_bytes())
        require(sha(raw) == json.loads(summary)["kernel_sha256"], "Changed predecessor kernel")
        rows, proofs, *_ = json.loads(raw)
        for row in rows:
            if row[0] in data:
                require(row == data[row[0]], "Changed inherited declaration " + row[0])
        for proof in proofs:
            if proof[0] in records:
                require(proof == records[proof[0]], "Changed inherited recording " + proof[0])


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
        require(len(decls) == len(re.findall(
            r"^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*"
            r"(?:theorem|def|abbrev|inductive|structure|instance|class|lemma)\b", src, re.M)),
            "Untracked declaration in " + p.name)
        require(decls and [n for _, n in decls] == re.findall(r"^#print axioms (\w+)$", src, re.M),
                "Check axiom reports in " + p.name)
        for kind, short in decls:
            name = NS + short
            require(name not in kinds, "Duplicate declaration " + name)
            kinds[name] = {"abbrev": "definition", "def": "definition",
                           "structure": "inductive"}.get(kind, kind)
    for name in (ENTRY, MODEL, TRACE, COMPARE):
        require(kinds.get(name) == "theorem", "Missing theorem " + name)
    return kinds


def general_roots(kinds):
    return [n for n in kinds if n != MODEL] + [WRITE]


def driver(stage, sources, kinds):
    modules = "\n".join("import " + p.stem for p in sources if p.parent == HERE)
    script = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", modules)
    script = script.replace(".hs_response_exists]?", ".RH.hj_return]?").replace(
        "Corrupted existence proof", "Corrupted hj_return proof").replace(
        "Missing constructed solution", "Missing hj_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Check audit hooks")
    target = stage / "CheckPrime.lean"
    # The HP driver appends hs_member_write and excludes its own model.
    # Pass the prime declarations without hj_model, then explicitly
    # guard against this model in the standalone kernel as well.
    separate = ho.hp.general_replay([n for n in kinds if n != MODEL]).replace(ho.hp.MODEL, MODEL)
    require(MODEL in separate and WRITE in separate, "Check standalone model exclusion")
    target.write_text(script.replace(marker, separate + marker + lock.kernel_probe(PUBLIC)))
    (stage / "roots").write_text("\n".join([*general_roots(kinds), MODEL]))
    (stage / "groups").write_text("\n".join(n[len(NS):] + " " + n for n in kinds))
    return target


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
            # As in the observable package, only a source module can be
            # retried on a lost exit reading. The audit has one attempt.
            code = (base.guard.supervise(cmd, fd) if p.stem == "CheckPrime" else
                    ho.compile_guarded(base, fd, p, cmd))
            require(code == 0, "Failed " + p.name)

        for p in sources:
            local = stage / p.name
            key = [base.COMPILER, base.FLAGS, base.digest(prior.PATCH),
                   base.digest(local), [signatures[d] for d in imports(local)]]
            sig = sha(json.dumps(key).encode())
            out = local.with_suffix(".olean")
            # Fresh replay rechecks all 130 observable sources. Only an incremental
            # build may reuse a verified object from a prior build.
            for folder in ([] if audit else [CACHE, ho.CACHE, ho.ht.CACHE, ho.hp.CACHE]):
                cached = folder / out.name
                tag = cached.with_suffix(".json")
                if (tag.is_file() and cached.is_file() and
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
        print("Peak child RSS", round(ho.peak_mib(), 1), "MiB", flush=True)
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
    require({ENTRY, FIELD, NS + "polar_recover"} <= set(data[MODEL][3]),
            "Model must instantiate the general proof")
    require([n[len(NS):] for n in kinds] == [g[0] for g in groups], "Different declaration list")
    scopes = {n: lock.closure(data, n) for n in [*kinds, WRITE]}
    scopes[ho.LIVE] = lock.closure(data, ho.LIVE)
    scopes[BRIDGE] = lock.closure(data, BRIDGE)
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
    require(not general & {FIELD, MODEL, ho.MODEL, ho.ht.MODEL, ho.hp.MODEL}, "Model used in the general derivation")
    # No arithmetic path may enter through the closed example except via polar_closed.
    todo, outside = [MODEL], set()
    while todo:
        n = todo.pop()
        if n != FIELD and n not in outside:
            outside.add(n)
            todo.extend(data[n][3])
    require(outside <= general | lock.closure(data, NS + "polar_recover") | {MODEL},
            "Additional supplier outside polar_closed and polar_recover")
    require(all(n.split(".")[0] not in FORBIDDEN and not n.startswith("Concise.FieldModel.")
                and not n.endswith(".DistinctAxis") for n in general | outside),
            "External arithmetic or distinct-axis premise outside polar_closed")
    entry = scopes[ENTRY]
    prime_route(scopes)
    require(PROBE_TRACE in data[TRACE][4], "Prime statement lacks the original trace")
    require(JOIN <= set(data[ENTRY][4]), "Missing visible join in public conclusion")
    for name in (ENTRY, MODEL):
        require({NS + "HJHit", PRIME, NS + "NormAt"} <= set(data[name][4]),
                "Missing prime, norm or joint witness in " + name)
    for name in (ENTRY, PATTERN, COMPARE):
        require({PROBE_TRACE, NS + "HOEigen"} <= set(data[name][4]),
                "Missing trace or state in " + name)
    for name in (ENTRY, ODD, NS + "hj_recur"):
        require({PROBE_TRACE, JOINT + "rpow_at"} <= set(data[name][4]),
                "Missing trace or power in " + name)
    require({PROBE_TRACE, WALK, NS + "HOEigen", JOINT + "am_star"} <= scopes[NS + "HJHit"],
            "Joint witness lacks the centered state or original walk")
    check_predecessors(data, {r[0]: r for r in records})
    require(set(kinds) - {MODEL} <= entry, "Unused prime claim")
    return {"kernel_sha256": sha(raw), "declarations": len(rows), "generated_recursors": generated,
            "foundation": inherited, "ho_summary_sha256": HO_LEDGER,
            "recorded_theorems": count, "groups": groups, "sources": fingerprints(sources),
            "general_declarations": len(general), "general_theorems": len(general & args.keys()),
            "entry_declarations": len(entry), "entry_theorems": len(entry & args.keys()),
            "other_helpers": sorted(n[len(NS):] for n in kinds if n != MODEL and n not in entry),
            "model_nat_declarations": sum(n.split(".")[0] == "Nat" for n in model)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", nargs="?", const="", metavar="HJName.lean")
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
        print("Additional checked helpers outside hj_return:", ", ".join(result["other_helpers"]))


if __name__ == "__main__":
    main()
