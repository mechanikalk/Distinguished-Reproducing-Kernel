"""Check the join comparison from the locked datum.

--build [HKName.lean] runs a guarded incremental build. --replay elaborates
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
import time
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "hp-prime"))
import check_prime as hj
from check_prime import (NS, JOINT, ho, lock, prior, require, sha, WRITE, FIELD, FORBIDDEN,
                         imports, fingerprints, setup, guarded, foundation, extra_recursors)

SAVED = ROOT / "verification/hp-join"
CACHE = ROOT / ".build/hp-join"
HJ_LEDGER = "01239eefee6bf4660f93f2d34f57a9df9b365b2a5f965351dd2ee1e7776cdb2b"
ENTRY, MODEL = NS + "hk_return", NS + "hk_model"
PUBLIC = [ENTRY]
DESIGN = ("HKJoin", "HKCell", "HKReady", "hk_ready_join", "hk_total",
          "hk_unique", "hk_self", "hk_law", "hk_segment", "hk_twin", "hk_family")
COMPARE = ("hk_pair_gap", "hk_full", "hk_normal", "hk_mode", "hk_exact", "hk_reflect")
ROUTES = {
    "hk_ready_join": ("hk_fill_join", "hk_spike_join", "hk_dual_join", "hk_head"),
    "hk_total": ("hk_total_iff", "hk_input", "hk_supply", "hk_back"),
    "hk_unique": ("hk_single", "hk_pair_gap", "ht_domain"),
    "hk_self": ("hk_only", "hk_replace", "hk_symmetry", "HOTest"),
    "hk_law": ("hk_total", "hk_self", "hk_unique"),
    "hk_family": ("hk_index", "hk_glue", "hk_law", "hk_ready_cell", "hk_ready_join", "hk_twin"),
    "hk_full": ("hk_vector", "hk_continue", "ht_real", "hk_pair_change"),
    "hk_normal": ("hk_full", "hk_supply", "hk_unique", "hk_replace"),
    "hk_mode": ("hk_stationary", "HPMode", "JoinedMode", "HKMatch"),
    "hk_exact": ("hk_mode", "hk_normal", "ht_recover", "ht_lift", "ho_retain"),
    "hk_diagonal": ("hk_exact", "joined_mode_iff", "Diagonal"),
    "hk_trace": ("hk_exact", "hk_family", "hk_at", "hk_word", "incidence_probe_iff", "ProbeTrace"),
    "hk_pattern": ("hk_trace", "hj_odd"),
    "hk_example": ("hk_three", "hk_both", "hk_reflect", "ht_orthogonal", "hj_double", "hj_agree"),
    "hk_return": ("hk_centered", "hk_diagonal", "columns_of_string", "hk_example", "hk_pattern"),
}


def prelude():
    """Pin the prime endpoint comparison and its complete build sequence."""
    raw = (hj.SAVED / "summary.json").read_bytes()
    require(sha(raw) == HJ_LEDGER, "Changed prime reference")
    sources = hj.files()
    require(len(sources) == 146 and fingerprints(sources) == json.loads(raw)["sources"],
            "Changed prime sources")
    return sources


def files(target=None):
    sources = prelude()
    modules = {p.stem: p for p in sorted(HERE.glob("HK*.lean"))}
    require(modules and set(modules.values()) == set(HERE.glob("*.lean")), "Check HK*.lean coverage")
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
        require(Path(target).stem in modules, "Unknown join module " + target)
        visit(Path(target).stem)
    else:
        for name in modules:
            visit(name)
    approved = set(modules) | {"HOReturn", "HJReturn"}
    for n in done:
        lock.local_header(modules[n].read_text(), approved)
    actual = [(n, dep) for n in done for dep in imports(modules[n]) if dep not in modules]
    expected = [("HKRead", "HOReturn"), ("HKTrace", "HJReturn")]
    require(sorted(actual) == sorted(pair for pair in expected if not target or pair[0] in done),
            "Review the observable and arithmetic imports")
    return sources


def join_route(scopes):
    """Test actual dependency paths, separately from source imports."""
    entry = scopes[ENTRY]
    require(lock.ANCHOR in entry, "Missing locked selection")
    require(not {FIELD, MODEL, hj.MODEL, ho.MODEL, ho.ht.MODEL, ho.hp.MODEL} & entry,
            "Model used in the public proof")
    for name, suppliers in ROUTES.items():
        for supplier in suppliers:
            require(NS + supplier in scopes[NS + name],
                    "Missing comparison in " + name + " through " + supplier)
    for name in (*DESIGN, *COMPARE):
        for n in scopes[NS + name]:
            short = n.rsplit(".", 1)[-1]
            require("trace" not in short.lower() and not short.startswith(("hj_", "incidence_"))
                    and short not in {"Diagonal", "Columns", "PrimeProbe", "Critical",
                                      "residual_zero", "prime_probe_return"},
                    "Premature arithmetic or line result in " + name + " via " + n)
            if name in DESIGN:
                require(short not in {"HKEigen", "HKValue", "HKVisible", "HTEigen", "HOEigen",
                                      "JoinedMode", "GraphNull", "HPMode", "StationaryForm",
                                      "ho_roots", "ho_live", "hk_mode", "hk_full", "hk_exact"},
                        "Construction assumes spectral data in " + name + " via " + n)
    for name in ("HKCell", "HKJoin", "HKReady", "hk_total", "hk_law"):
        require(not {NS + n for n in ("GraphPair", "WeakEdge", "HKMatch", "HKWord", "HKSum")}
                & scopes[NS + name], "Construction used a displacement comparison in " + name)
    for name in ("HKEigen", "HKVisible"):
        require(not {NS + n for n in ("HKFamily", "HKReady", "HPMode", "HTEigen", "HKMatch",
                                      "HKWord", "ProbeTrace", "JoinedMode")} & scopes[NS + name],
                "Spectral test assumes the correspondence in " + name)
    require(not any("zeta" in n.lower() or n.rsplit(".", 1)[-1] in {
        "Critical", "incidence_line", "prime_probe_return", "residual_zero", "incidence_trace_return"}
        for n in entry), "External identification or prior line result used")


def check_predecessors(data, records):
    """Include transport, since ht_domain is absent from the prime inventory."""
    for folder, digest in ((hj.SAVED, HJ_LEDGER), (ho.ht.SAVED, ho.HT_LEDGER),
                           (ho.hp.SAVED, ho.ht.HP_LEDGER)):
        summary = (folder / "summary.json").read_bytes()
        require(sha(summary) == digest, "Changed reference " + folder.name)
        raw = gzip.decompress((folder / "kernel.json.gz").read_bytes())
        require(sha(raw) == json.loads(summary)["kernel_sha256"], "Changed kernel " + folder.name)
        rows, proofs, *_ = json.loads(raw)
        for row in rows:
            if row[0] in data:
                require(row == data[row[0]], "Changed inherited declaration " + row[0])
        for proof in proofs:
            if proof[0] in records:
                require(proof == records[proof[0]], "Changed inherited recording " + proof[0])
    hj.check_predecessors(data, records)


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
    for name in (ENTRY, MODEL):
        require(kinds.get(name) == "theorem", "Missing theorem " + name)
    return kinds


def general_roots(kinds):
    return [n for n in kinds if n != MODEL] + [WRITE]


def driver(stage, sources, kinds):
    modules = "\n".join("import " + p.stem for p in sources if p.parent == HERE)
    script = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", modules)
    script = script.replace(".hs_response_exists]?", ".RH.hk_return]?").replace(
        "Corrupted existence proof", "Corrupted hk_return proof").replace(
        "Missing constructed solution", "Missing hk_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Check audit hooks")
    target = stage / "CheckJoin.lean"
    # The HP driver appends hs_member_write and excludes its own model.
    # Pass the join declarations without hk_model, then explicitly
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
    start = time.monotonic()
    print("Waiting for the shared guard.", flush=True)
    with TemporaryDirectory(dir=CACHE) as tmp, guarded(base, Path(tmp)) as fd:
        print("Acquired guard after", round(time.monotonic() - start, 1), "seconds.", flush=True)
        # A long queue can outlive an edit or a change to the base proof archive.
        require(before == fingerprints(sources), "Sources changed while waiting for guard")
        if time.monotonic() - start >= 2:
            _, signatures = setup(sources)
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
            code = (base.guard.supervise(cmd, fd) if p.stem == "CheckJoin" else
                    ho.compile_guarded(base, fd, p, cmd))
            require(code == 0, "Failed " + p.name)

        for p in sources:
            local = stage / p.name
            key = [base.COMPILER, base.FLAGS, base.digest(prior.PATCH),
                   base.digest(local), [signatures[d] for d in imports(local)]]
            sig = sha(json.dumps(key).encode())
            out = local.with_suffix(".olean")
            # Fresh replay rechecks all 146 predecessor sources. Only an incremental
            # build may reuse a verified object from a prior build.
            for folder in ([] if audit else [CACHE, hj.CACHE, ho.CACHE, ho.ht.CACHE, ho.hp.CACHE]):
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
    require(not general & {FIELD, MODEL, hj.MODEL, ho.MODEL, ho.ht.MODEL, ho.hp.MODEL}, "Model used in the general derivation")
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
    join_route(scopes)
    for name, required in (
            ("hk_return", ("HKFamily", "HKLaw", "HKValue", "HKEndpoint", "ProbeTrace",
                           "HKExample", "JoinedMode", "Diagonal", "HKEigen")),
            ("hk_model", ("HKExample",)),
            ("hk_exact", ("HKValue", "JoinedMode")),
            ("hk_trace", ("HKEndpoint", "ProbeTrace")),
            ("hk_self", ("HOAction", "HOTest")),
            ("hk_unique", ("HOAction", "HKSame"))):
        require({NS + x for x in required} <= set(data[NS + name][4]),
                "Missing public statement component in " + name)
    check_predecessors(data, {r[0]: r for r in records})
    require(set(kinds) - {MODEL} <= entry, "Unused join claim")
    return {"kernel_sha256": sha(raw), "declarations": len(rows), "generated_recursors": generated,
            "foundation": inherited, "hj_summary_sha256": HJ_LEDGER,
            "recorded_theorems": count, "groups": groups, "sources": fingerprints(sources),
            "general_declarations": len(general), "general_theorems": len(general & args.keys()),
            "entry_declarations": len(entry), "entry_theorems": len(entry & args.keys()),
            "other_helpers": sorted(n[len(NS):] for n in kinds if n != MODEL and n not in entry),
            "model_nat_declarations": sum(n.split(".")[0] == "Nat" for n in model)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", nargs="?", const="", metavar="HKName.lean")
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
        print("Additional checked helpers outside hk_return:", ", ".join(result["other_helpers"]))


if __name__ == "__main__":
    main()
