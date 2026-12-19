"""Check signed transport from the locked datum.

--build [HTName.lean] runs a guarded incremental build. --replay elaborates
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
sys.path.insert(0, str(ROOT / "hilbert-polya"))
import check_hp as hp
from check_hp import (NS, JOINT, lock, prior, require, sha, WRITE, FIELD, FORBIDDEN,
                      imports, fingerprints, setup, guarded, foundation, extra_recursors)

SAVED = ROOT / "verification/hp-transport"
CACHE = ROOT / ".build/hp-transport"
HP_LEDGER = "0c211b13b731335996cf82d3acaf71d573b7f78fad163eb5808d012a4c0b951c"
ENTRY, MODEL = NS + "ht_return", NS + "ht_model"
ACTION, SELF, LIFT = NS + "HTAction", NS + "ht_self", NS + "ht_lift"
ORTHOGONAL = NS + "ht_orthogonal"
DOMAIN, REAL, RECOVER = NS + "ht_domain", NS + "ht_real", NS + "ht_recover"
SIGNS, EXAMPLE = NS + "ht_signs", NS + "ht_example"
BALANCE, FORCED = NS + "ht_balance", NS + "ht_forced"
EDGE, MISSED, EXCLUDE = NS + "ht_edge", NS + "ht_miss", NS + "ht_edge_nonzero"
PUBLIC = [ENTRY]


def prelude():
    """Pin the 772bc31dd HP source sequence, its cycle patch and direct suppliers."""
    raw = (hp.SAVED / "summary.json").read_bytes()
    require(sha(raw) == HP_LEDGER, "Changed Hilbert–Pólya reference")
    sources = hp.files()
    require(len(sources) == 101 and fingerprints(sources) == json.loads(raw)["sources"],
            "Changed Hilbert–Pólya sources")
    return sources


def files(target=None):
    sources = prelude()
    modules = {p.stem: p for p in sorted(HERE.glob("HT*.lean"))}
    require(modules and set(modules.values()) == set(HERE.glob("*.lean")), "Check HT*.lean coverage")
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
        require(Path(target).stem in modules, "Unknown transport module " + target)
        visit(Path(target).stem)
    else:
        for name in modules:
            visit(name)
    approved = {p.stem for p in sources} | {n for n in hp.external(sources) if n.startswith("RH")}
    for n in done:
        lock.local_header(modules[n].read_text(), approved)
    return sources


def transport_route(data, scopes):
    """The action and signed orthogonality must be independent of the mode test."""
    entry = scopes[ENTRY]
    require({ACTION, SELF, DOMAIN, REAL, LIFT, RECOVER, SIGNS, ORTHOGONAL, EXAMPLE, hp.EXAMPLE,
             BALANCE, FORCED, EDGE} <= entry,
            "Missing adjoint, output test, recovery, signed comparison or witness")
    require({ACTION, hp.MODE} <= set(data[ENTRY][4]), "Missing action or mode in the public statement")
    required = {NS + n for n in ("HPMode", "hp_skew", "hp_mixed", "graph_pair_iff")}
    require(required | {JOINT + "hs_decode_pair"} <= entry, "Missing mixed comparison or skew law")
    require(not {hp.MODE, NS + "GraphNull", NS + "Critical", LIFT, ORTHOGONAL, SELF} & scopes[ACTION],
            "Action assumes modes or a conclusion")
    for name in (SELF, DOMAIN, REAL, ORTHOGONAL, BALANCE):
        require(not {hp.MODE, NS + "GraphNull", NS + "Critical", NS + "hp_skew",
                     NS + "incidence_line", LIFT, RECOVER} & scopes[name],
                name + " assumes a graph mode or line theorem")
    require({NS + "hp_adjoint", LIFT, ORTHOGONAL} <= scopes[SIGNS], "Missing sign proof")
    require({NS + "hp_mixed", NS + "ht_origin"} <= scopes[RECOVER], "Missing reverse comparison")
    require({SIGNS, hp.EXAMPLE, LIFT} <= scopes[EXAMPLE], "Missing simultaneous example")
    require(not {ACTION, NS + "HTPair", NS + "HTEigen", ORTHOGONAL} & scopes[FORCED],
            "Relative weights assumed the paired comparison")
    require({NS + "ht_back", BALANCE, NS + "ht_mass"} <= scopes[FORCED],
            "Missing response, balance or live mass")
    require({MISSED, EXCLUDE, NS + "pulls_column_iff", NS + "HTEdge", NS + "HTEigen",
             NS + "GraphNull"} <= scopes[EDGE], "Missing boundary obstruction")
    require(not {NS + "HTEigen", ACTION, NS + "HTPair", NS + "GraphNull", hp.MODE}
            & scopes[NS + "HTEdge"], "Edge assumes the spectral comparison")
    forbidden = {"ProbeTrace", "PathTrace", "StationaryForm", "JoinedMode", "prime_probe_return",
                 "incidence_trace_return", "residual_trace", "residual_zero"}
    require(not any(n.rsplit(".", 1)[-1] in forbidden or "zeta" in n.lower() for n in entry),
            "Unexpected trace or zeta dependency")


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
    for name in (ENTRY, MODEL, ORTHOGONAL, SELF, LIFT, DOMAIN, REAL, RECOVER, SIGNS, EXAMPLE,
                 BALANCE, FORCED, EDGE, MISSED, EXCLUDE):
        require(kinds.get(name) == "theorem", "Missing theorem " + name)
    require(kinds.get(ACTION) == "definition", "Missing HTAction")
    return kinds


def general_roots(kinds):
    return [n for n in kinds if n != MODEL] + [WRITE]


def driver(stage, sources, kinds):
    modules = "\n".join("import " + p.stem for p in sources if p.parent == HERE)
    script = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", modules)
    script = script.replace(".hs_response_exists]?", ".RH.ht_return]?").replace(
        "Corrupted existence proof", "Corrupted ht_return proof").replace(
        "Missing constructed solution", "Missing ht_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Check audit hooks")
    target = stage / "CheckTransport.lean"
    # The HP driver appends hs_member_write and excludes its own model.
    # Pass the transport declarations without ht_model, then explicitly
    # guard against this model in the standalone kernel as well.
    separate = hp.general_replay([n for n in kinds if n != MODEL]).replace(hp.MODEL, MODEL)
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
            require(base.guard.supervise(cmd, fd) == 0, "Failed " + p.name)

        for p in sources:
            local = stage / p.name
            key = [base.COMPILER, base.FLAGS, base.digest(prior.PATCH),
                   base.digest(local), [signatures[d] for d in imports(local)]]
            sig = sha(json.dumps(key).encode())
            out = local.with_suffix(".olean")
            # Fresh replay rechecks all 101 HP sources. Only an incremental
            # build may reuse a verified object from either cache.
            for folder in ([] if audit else [CACHE, hp.CACHE]):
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
    require(not general & {FIELD, MODEL, hp.MODEL}, "Model used in the general derivation")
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
    transport_route(data, scopes)
    require(set(kinds) - {MODEL} <= entry, "Unused transport claim")
    return {"kernel_sha256": sha(raw), "declarations": len(rows), "generated_recursors": generated,
            "foundation": inherited, "hp_summary_sha256": HP_LEDGER,
            "recorded_theorems": count, "groups": groups, "sources": fingerprints(sources),
            "general_declarations": len(general), "general_theorems": len(general & args.keys()),
            "entry_declarations": len(entry), "entry_theorems": len(entry & args.keys()),
            "other_helpers": sorted(n[len(NS):] for n in kinds if n != MODEL and n not in entry),
            "model_nat_declarations": sum(n.split(".")[0] == "Nat" for n in model)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", nargs="?", const="", metavar="HTName.lean")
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
        print("Additional checked helpers outside ht_return:", ", ".join(result["other_helpers"]))


if __name__ == "__main__":
    main()
