"""Check the observable restriction from the locked datum.

--build [HOName.lean] runs a guarded incremental build. --replay elaborates
all sources anew, recording the first successful audit. --inventory checks
the saved proof inventory offline. --record explicitly replaces the ledger
after a successful fresh replay.
"""
import argparse
import gzip
import json
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "hp-transport"))
import check_transport as ht
import check_hp as hp
from check_hp import (NS, JOINT, lock, prior, require, sha, WRITE, FIELD, FORBIDDEN,
                      imports, fingerprints, setup, guarded, foundation, extra_recursors)

SAVED = ROOT / "verification/hp-observable"
CACHE = ROOT / ".build/hp-observable"
HT_LEDGER = "3f42dbc585317aee86db0bff1040595dbb6fc013eeb657240e0e1bbb03c99ef9"
ENTRY, MODEL = NS + "ho_return", NS + "ho_model"
SPACE, ACTION, EDGE = NS + "HOSpace", NS + "HOAction", NS + "HOEdge"
INPUT, RESPONSE = NS + "ho_input", NS + "ho_response"
ENDS, FORTH = NS + "ho_ends", NS + "ho_forth"
SELF, SQUARE, LIVE = NS + "ho_self", NS + "ho_square", NS + "ho_live"
DIAG, GRAPH, COMPARE = NS + "ho_diagonal", NS + "ho_graph", NS + "ho_compare"
PROBE = NS + "prime_probe_value"
SHIFT, RESOLVE = NS + "HOShift", NS + "ho_resolve"
PUBLIC = [ENTRY]


def prelude():
    """Pin the transport package at 7f90b1319, including all earlier suppliers."""
    raw = (ht.SAVED / "summary.json").read_bytes()
    require(sha(raw) == HT_LEDGER, "Changed transport reference")
    sources = ht.files()
    require(len(sources) == 114 and fingerprints(sources) == json.loads(raw)["sources"],
            "Changed transport sources")
    return sources


def files(target=None):
    prelude_sources = prelude()
    sources = list(prelude_sources)
    modules = {p.stem: p for p in sorted(HERE.glob("HO*.lean"))}
    require(modules and set(modules.values()) == set(HERE.glob("*.lean")), "Check HO*.lean coverage")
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
        require(Path(target).stem in modules, "Unknown observable module " + target)
        visit(Path(target).stem)
    else:
        for name in modules:
            visit(name)
    approved = set(modules) | {"HTReturn"}
    for n in done:
        lock.local_header(modules[n].read_text(), approved)
    require({(n, dep) for n in done for dep in imports(modules[n]) if dep not in modules}
            == {("HOVisible", "HTReturn")}, "Review the import from paired transport")
    return sources


def observable_route(scopes):
    """Separate the restriction from the spectral tests used for comparison."""
    entry = scopes[ENTRY]
    require({SPACE, ACTION, EDGE, INPUT, RESPONSE, SELF, SQUARE, LIVE, ht.MISSED, ht.EXCLUDE} <= entry,
            "Missing observable restriction, action, square, live result or boundary obstruction")
    require({SPACE, ht.ACTION} <= scopes[ACTION], "Missing restriction of HTAction to HOSpace")
    require(NS + "HTEdge" in scopes[EDGE], "Missing original edge relation")
    require(not {ACTION, SELF, SQUARE, LIVE} & scopes[SPACE], "Space assumes the result")
    require({NS + "HOSeen", NS + "HTRead"} <= scopes[SPACE], "Missing original slot readings")
    require({ENDS, FORTH} <= entry and {ENDS, INPUT, RESPONSE, NS + "ho_forward"} <= scopes[FORTH],
            "Missing comparison with the two ends of the forward graph")
    require({NS + "HTForth", NS + "HTBack", NS + "HOSeen"} <= scopes[ENDS] and
            not {EDGE, NS + "HTEdge", NS + "HOAt", NS + "HORsp", NS + "HORep"} & scopes[ENDS],
            "Forward inclusion must use the original transport for an arbitrary relation")
    for name in (ENDS, FORTH):
        require(not {ACTION, SELF, SQUARE, LIVE, DIAG, GRAPH, NS + "HOEigen", NS + "HTEigen",
                     NS + "HPMode", NS + "GraphNull", NS + "PrimeProbe"} & scopes[name],
                "Forward comparison depends on the restricted action or spectral tests")
    for name in (SPACE, ACTION, EDGE):
        require(not {NS + "HORep", NS + "HORsp", NS + "ho_make", NS + "ho_law",
                     INPUT, RESPONSE, SELF, SQUARE} & scopes[name],
                "Definition assumes the coordinate solution")
    for name in (SPACE, ACTION, EDGE, SELF, SQUARE):
        require(not {NS + "HOEigen", NS + "ho_eigen", NS + "ho_roots", LIVE,
                     SHIFT, RESOLVE} & scopes[name],
                "Construction assumes a spectral result")
    require({SELF, SQUARE, LIVE, DIAG, GRAPH, COMPARE, NS + "ho_zero", NS + "ho_only",
             NS + "ho_exists", NS + "ho_roots", NS + "ho_boundary", NS + "ho_eigen"} <= entry,
            "Missing observable consequence")
    require({DIAG, GRAPH, LIVE} <= scopes[COMPARE], "Comparison lacks one of the three tests")
    require(PROBE in scopes[DIAG], "Missing original probe")
    require({ht.LIFT, ht.RECOVER} <= scopes[GRAPH], "Missing graph recovery")
    require({SHIFT, RESOLVE} <= entry and {ACTION, SHIFT} <= scopes[RESOLVE],
            "Missing inverse for the shifted action")
    require(not {LIVE, NS + "HOEigen", NS + "HTEigen", NS + "GraphNull", PROBE,
                 DIAG, NS + "ho_roots"} & scopes[RESOLVE], "Shifted inverse uses the spectral list")
    require(not {SQUARE, NS + "ho_law", NS + "ho_eliminate"} & scopes[SHIFT],
            "Shift definition assumes the computed formula")
    for name in (SPACE, ACTION, SELF, SQUARE, LIVE, GRAPH):
        require(not {PROBE, NS + "PrimeProbe", DIAG, NS + "HODiagonal"} & scopes[name],
                "Operator or graph assumed the probe comparison")
    require(not {ACTION, SPACE, EDGE, LIVE, GRAPH, NS + "HTAction", NS + "HOEigen", NS + "GraphNull"}
            & scopes[DIAG], "Probe assumed the observable comparison")
    spectral = {hp.MODE, NS + "GraphNull", NS + "Critical", NS + "HTEigen",
                NS + "incidence_line", NS + "hp_skew", ht.LIFT, ht.RECOVER}
    for name in (SPACE, ACTION, EDGE, SELF, SQUARE, LIVE):
        require(not spectral & scopes[name], name + " assumes a graph mode or line theorem")
    forbidden = {"StationaryForm", "JoinedMode", "prime_probe_return", "residual_zero"}
    for name in (SPACE, ACTION, EDGE, SELF, SQUARE, ENTRY):
        require(not any("trace" in n.lower() or "zeta" in n.lower() or
                        n.rsplit(".", 1)[-1] in forbidden for n in scopes[name]),
                "Unexpected trace or zeta dependency in " + name)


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
    for name in (ENTRY, MODEL, INPUT, RESPONSE, SELF, SQUARE, LIVE):
        require(kinds.get(name) == "theorem", "Missing theorem " + name)
    for name in (SPACE, ACTION, EDGE):
        require(kinds.get(name) == "definition", "Missing definition " + name)
    return kinds


def general_roots(kinds):
    return [n for n in kinds if n != MODEL] + [WRITE]


def driver(stage, sources, kinds):
    modules = "\n".join("import " + p.stem for p in sources if p.parent == HERE)
    script = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", modules)
    script = script.replace(".hs_response_exists]?", ".RH.ho_return]?").replace(
        "Corrupted existence proof", "Corrupted ho_return proof").replace(
        "Missing constructed solution", "Missing ho_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Check audit hooks")
    target = stage / "CheckObservable.lean"
    # The HP driver appends hs_member_write and excludes its own model.
    # Pass the observable declarations without ho_model, then explicitly
    # guard against this model in the standalone kernel as well.
    separate = hp.general_replay([n for n in kinds if n != MODEL]).replace(hp.MODEL, MODEL)
    require(MODEL in separate and WRITE in separate, "Check standalone model exclusion")
    target.write_text(script.replace(marker, separate + marker + lock.kernel_probe(PUBLIC)))
    (stage / "roots").write_text("\n".join([*general_roots(kinds), MODEL]))
    (stage / "groups").write_text("\n".join(n[len(NS):] + " " + n for n in kinds))
    return target


def peak_mib():
    # Darwin reports bytes, Linux reports KiB.
    units = {"darwin": 1024 ** 2, "linux": 1024}.get(sys.platform)
    if not units:
        return 0
    return resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / units


def compile_guarded(base, fd, source, cmd):
    """Rebuild once on a lost RSS reading at exit. Never accept a stopped build."""
    try:
        return base.guard.supervise(cmd, fd)
    except base.guard.Stopped as err:
        # supervise has already stopped and reaped the child. Require an
        # independent sub-limit peak and a completed write. Never retry a
        # budget breach, a missing monitor, a competing job or the audit.
        peak = peak_mib()
        if (str(err) != "Resident memory is unavailable or above the guard threshold."
                or not 0 < peak < base.guard.RSS_MB or source.stem == "CheckObservable"
                or not source.with_suffix(".olean").is_file()):
            raise
        print("Guard stopped", source.name, "after object write. Peak child RSS",
              round(peak, 1), "MiB. Discarding output and repeating under the guard.", flush=True)
        with TemporaryDirectory(dir=source.parent) as rejected:
            for out in source.parent.glob(source.stem + ".*"):
                if out != source and out.is_file():
                    out.rename(Path(rejected) / out.name)
            return base.guard.supervise(cmd, fd)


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
            require(compile_guarded(base, fd, p, cmd) == 0, "Failed " + p.name)

        for p in sources:
            local = stage / p.name
            key = [base.COMPILER, base.FLAGS, base.digest(prior.PATCH),
                   base.digest(local), [signatures[d] for d in imports(local)]]
            sig = sha(json.dumps(key).encode())
            out = local.with_suffix(".olean")
            # Fresh replay rechecks all 114 transport sources. Only an incremental
            # build may reuse a verified object from a prior build.
            for folder in ([] if audit else [CACHE, ht.CACHE, hp.CACHE]):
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
        print("Peak child RSS", round(peak_mib(), 1), "MiB", flush=True)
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
    require(not general & {FIELD, MODEL, ht.MODEL, hp.MODEL}, "Model used in the general derivation")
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
    observable_route(scopes)
    require(set(kinds) - {MODEL} <= entry, "Unused observable claim")
    return {"kernel_sha256": sha(raw), "declarations": len(rows), "generated_recursors": generated,
            "foundation": inherited, "ht_summary_sha256": HT_LEDGER,
            "recorded_theorems": count, "groups": groups, "sources": fingerprints(sources),
            "general_declarations": len(general), "general_theorems": len(general & args.keys()),
            "entry_declarations": len(entry), "entry_theorems": len(entry & args.keys()),
            "other_helpers": sorted(n[len(NS):] for n in kinds if n != MODEL and n not in entry),
            "model_nat_declarations": sum(n.split(".")[0] == "Nat" for n in model)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", nargs="?", const="", metavar="HOName.lean")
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
        print("Additional checked helpers outside ho_return:", ", ".join(result["other_helpers"]))


if __name__ == "__main__":
    main()
