"""Check the two boundary measurements from the locked datum.

--build [HQName.lean] runs a guarded incremental build. --replay elaborates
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
sys.path.insert(0, str(ROOT / "hp-return"))
import check_return as hn
from check_return import (NS, JOINT, hm, hk, hj, ho, lock, prior, require, sha, WRITE, FIELD,
                            FORBIDDEN, imports, fingerprints, setup, guarded, foundation,
                            extra_recursors)

SAVED = ROOT / "verification/hp-source"
CACHE = ROOT / ".build/hp-source"
HN_LEDGER = "6e62742f5d5084b8abca3f389abbb7542cfd14c669cda75e13c718e88e86bb73"
ENTRY, MODEL = NS + "hq_return", NS + "hq_model"
PUBLIC = [ENTRY]
ROUTES = {
    "hq_trial": ("HQTrial", "HKFit", "HKRep", "HKSum", "BoundaryRead"),
    "hq_realize": ("hq_trial", "string_realize"),
    "hq_area": ("gap_count", "area_step", "norm_mul", "gaussian_norm"),
    "hq_double": ("double_column", "am_zero", "ag_distrib"),
    "hq_stop": ("hq_double", "hq_area", "hq_end", "hq_diagonal", "hq_trial",
                "weak_second", "am_cancel"),
    "hq_run": ("hq_realize", "HQRun"),
    "hq_value": ("hq_stop", "hq_run"),
    "hq_unique": ("hq_value", "diagonal_total"),
    "hq_units": ("hq_trial", "weak_second", "defect_assoc"),
    "hq_pair": ("hq_units", "hq_realize"),
    "hq_twin": ("hk_index", "hm_probe"),
    "hq_built": ("hn_reach_end", "hn_scene", "hn_chart_split", "hk_twin", "hn_mid_zero"),
    "hq_law": ("hq_stop", "hq_run", "hq_unique", "hq_pair", "hq_twin", "hq_built",
               "hm_law", "hn_diagonal", "columns_of_string"),
    "hq_trace": ("probe_trace_iff", "hq_empty", "string_of_columns", "hk_word", "hn_copy",
                 "hq_value", "columns_of_string"),
    "hq_blank": ("weak_second", "hq_trial", "am_zero"),
    "hq_blind": ("hq_run", "hq_blank", "hq_unique", "hq_value", "hn_copy"),
    "hq_example": ("hq_trace", "first_atom", "ho_roots", "hj_double", "probe_to_columns",
                   "string_of_columns", "hq_blind"),
    "hq_return": ("hn_copy", "hq_law", "hq_trace", "hq_example"),
}
STATEMENTS = {
    "hq_return": ("HKWord", "HNCopy", "HQLaw", "HQEndpoint", "ProbeTrace", "HQExample"),
    "hq_model": ("HQExample",),
    "HQLaw": ("HQTrial", "HQRun", "HQRead", "HQUnits", "HQEnd", "SameRow", "Columns",
              "RepresentsForm", "Diagonal", "HQTwin", "HNBuilt", "HMLaw", "HMEigen", "HMCore"),
    "hq_stop": ("HQRun", "HQTrial", "HQEnd", "Diagonal", "Columns", "RepresentsForm"),
    "hq_unique": ("HQRead", "HQTrial", "SameRow"),
    "hq_pair": ("HQUnits", "HQTrial", "Diagonal"),
    "hq_built": ("HNCopy", "HQTwin", "HNBuilt"),
    "hq_trace": ("HQEndpoint", "ProbeTrace"),
    "hq_blank": ("SameRow", "HQRun", "HQTrial"),
    "HQBlind": ("HNCopy", "HQRun", "SameRow", "HQRead", "HQTrial"),
    "HQExample": ("HQEndpoint", "HQBlind", "PrimeEquation", "NormAt"),
}
CONSTRUCTION = ("HQRead", "HQTrial", "HQRun", "HQEnd", "HQUnits", "HQIdle", "HQTwin",
                "HQEndpoint", "hq_trial", "hq_realize", "hq_run", "hq_twin", "hq_built")
COMPARISON = ("hq_area", "hq_double", "hq_stop", "hq_value", "hq_unique", "hq_units",
              "hq_pair", "hq_blank", "hq_blind", "hq_empty")


def prelude():
    """Pin the finite converse comparison and its complete build sequence."""
    raw = (hn.SAVED / "summary.json").read_bytes()
    require(sha(raw) == HN_LEDGER, "Changed finite converse reference")
    sources = hn.files()
    require(len(sources) == 209 and fingerprints(sources) == json.loads(raw)["sources"],
            "Changed finite converse sources")
    return sources


def files(target=None):
    sources = prelude()
    modules = {p.stem: p for p in sorted(HERE.glob("HQ*.lean"))}
    require(modules and set(modules.values()) == set(HERE.glob("*.lean")), "Check HQ*.lean coverage")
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
        require(Path(target).stem in modules, "Unknown boundary module " + target)
        visit(Path(target).stem)
    else:
        for name in modules:
            visit(name)
    approved = set(modules) | {"HNReturn"}
    for n in done:
        lock.local_header(modules[n].read_text(), approved)
        require(set(imports(modules[n])) <= approved, "Unapproved boundary import in " + n)
    return sources


def qualified(name):
    if name == "SameRow":
        return "Concise.NativeIncidenceDiagram.LocalBook.SameRow"
    if name in {"am_zero", "am_cancel", "ag_distrib"}:
        return JOINT + name
    return NS + name


def source_route(scopes):
    """Test actual dependency paths separately from source imports."""
    entry = scopes[ENTRY]
    require(lock.ANCHOR in entry, "Missing locked selection")
    require(not {FIELD, MODEL, hn.MODEL, hm.MODEL, hk.MODEL, hj.MODEL, ho.MODEL, ho.ht.MODEL, ho.hp.MODEL} & entry,
            "Model used in the public proof")
    for name, suppliers in ROUTES.items():
        for supplier in suppliers:
            require(qualified(supplier) in scopes[NS + name],
                    "Missing comparison in " + name + " through " + supplier)
    for name in CONSTRUCTION + COMPARISON:
        short = {n.rsplit(".", 1)[-1] for n in scopes[NS + name]}
        require(not any("trace" in n.lower() or n.startswith(("hj_", "incidence_")) or
                        n in {"ProbeWalk", "JoinedMode", "Critical", "ho_roots", "hk_exact",
                              "hk_diagonal", "weak_midpoint_live", "HMEigen", "HKEigen", "HOEigen",
                              "HTEigen", "HKVisible", "HKValue", "hm_detect"} for n in short),
                "Premature spectral or trace comparison in " + name)
        if name in CONSTRUCTION:
            require(not short & {"Columns", "Diagonal", "RepresentsForm", "HQBlind", "HQLaw"},
                    "Construction assumes the column answer in " + name)
    for name, forbidden in {
        "hq_value": ("HQUnits", "hq_units", "hq_pair", "hq_blank", "hn_diagonal"),
        "hq_pair": ("HQRead", "HQRun", "HQEnd", "hq_area", "hq_double", "hq_stop", "hq_value"),
        "hq_blank": ("hq_value", "hq_stop", "HQEnd", "hq_pair", "HQUnits"),
        "hq_trace": ("hq_law", "hq_example", "hn_return", "hn_diagonal", "HMEigen", "hk_trace"),
    }.items():
        require(not scopes[NS + name] & {NS + n for n in forbidden},
                "Dependent comparison in " + name)
    require(NS + "trace_zero" not in entry, "Dependency on the distinct-axis zero-shift theorem")
    require(not any("zeta" in n.lower() or n.rsplit(".", 1)[-1] in {
        "Critical", "incidence_line", "prime_probe_return", "residual_zero", "incidence_trace_return"}
        for n in entry), "External identification or prior line result used")


def check_statements(data):
    """Check theorem types and the contents of the predicates they conclude."""
    for name, required in STATEMENTS.items():
        row = data[NS + name]
        require({qualified(x) for x in required} <= set(row[3 if row[1] == "definition" else 4]),
                "Missing public statement component in " + name)


def check_predecessors(data, records):
    """Match inherited declarations and theorem recordings through the finite converse package."""
    summary = (hn.SAVED / "summary.json").read_bytes()
    require(sha(summary) == HN_LEDGER, "Changed finite converse reference")
    raw = gzip.decompress((hn.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == json.loads(summary)["kernel_sha256"], "Changed finite converse kernel")
    rows, proofs, *_ = json.loads(raw)
    for row in rows:
        if row[0] in data:
            require(row == data[row[0]], "Changed inherited declaration " + row[0])
    for proof in proofs:
        if proof[0] in records:
            require(proof == records[proof[0]], "Changed inherited recording " + proof[0])
    hn.check_predecessors(data, records)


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
    script = script.replace(".hs_response_exists]?", ".RH.hq_return]?").replace(
        "Corrupted existence proof", "Corrupted hq_return proof").replace(
        "Missing constructed solution", "Missing hq_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Check audit hooks")
    target = stage / "CheckSource.lean"
    # The HP driver appends hs_member_write and excludes its own model.
    # Pass the boundary declarations without hq_model, then explicitly
    # guard against this model in the standalone kernel as well.
    separate = ho.hp.general_replay([n for n in kinds if n != MODEL]).replace(ho.hp.MODEL, MODEL)
    require(MODEL in separate and WRITE in separate, "Check standalone model exclusion")
    target.write_text(script.replace(marker, separate + marker + lock.kernel_probe(PUBLIC)))
    (stage / "roots").write_text("\n".join([*general_roots(kinds), MODEL]))
    (stage / "groups").write_text("\n".join(n[len(NS):] + " " + n for n in kinds))
    return target


def compile_source(base, fd, source, cmd):
    """Discard every stopped object. Allow at most three fresh source retries."""
    for attempt in range(4):
        try:
            return base.guard.supervise(cmd, fd)
        except base.guard.Stopped as err:
            # A child can exit between the RSS snapshot and the next poll.
            # Require the independent peak to exclude a budget breach and
            # require an object write. Never accept this attempt's output.
            peak = ho.peak_mib()
            if (attempt == 3 or source.stem == "CheckSource" or
                    str(err) != "Resident memory is unavailable or above the guard threshold." or
                    not 0 < peak < base.guard.RSS_MB or not source.with_suffix(".olean").is_file()):
                raise
            print("Guard stopped", source.name, "after object write. Peak child RSS",
                  round(peak, 1), "MiB. Discarding output and repeating under the guard.", flush=True)
            with TemporaryDirectory(dir=source.parent) as rejected:
                for out in source.parent.glob(source.stem + ".*"):
                    if out != source and out.is_file():
                        out.rename(Path(rejected) / out.name)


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

        failed = set()

        def compile_one(p):
            print("Checking", p.name, flush=True)
            args = [*base.FLAGS, "-R", ".", "-o", p.stem + ".olean", p.name]
            cmd = base.guard.command(str(base.LEAN), args)
            # As in the observable package, only a source module can be
            # retried on a lost exit reading. The audit has one attempt.
            code = (base.guard.supervise(cmd, fd) if p.stem == "CheckSource" else
                    compile_source(base, fd, p, cmd))
            # During development collect independent type errors in the same
            # guarded run. Never cache a failed object or check its consumers.
            if not audit and p.stem.startswith("HQ") and code == 1:
                failed.add(p.stem)
                return
            require(code == 0, "Failed " + p.name)

        for p in sources:
            local = stage / p.name
            if failed.intersection(imports(local)):
                failed.add(p.stem)
                continue
            key = [base.COMPILER, base.FLAGS, base.digest(prior.PATCH),
                   base.digest(local), [signatures[d] for d in imports(local)]]
            sig = sha(json.dumps(key).encode())
            out = local.with_suffix(".olean")
            # Fresh replay rechecks all 209 predecessor sources. Only an incremental
            # build may reuse a verified object from a prior build.
            for folder in ([] if audit else [CACHE, hn.CACHE, hm.CACHE, hk.CACHE, hj.CACHE, ho.CACHE, ho.ht.CACHE, ho.hp.CACHE]):
                cached = folder / out.name
                tag = cached.with_suffix(".json")
                if (tag.is_file() and cached.is_file() and
                        json.loads(tag.read_text()) == [sig, base.digest(cached)]):
                    shutil.copyfile(cached, out)
                    break
            else:
                compile_one(local)
                if p.stem in failed:
                    continue
                cached = CACHE / out.name
                shutil.copyfile(out, cached)
                cached.with_suffix(".json").write_text(json.dumps([sig, base.digest(out)]))
            signatures[p.stem] = sig
        require(not failed, "Failed or skipped: " + ", ".join(sorted(failed)))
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
    require(not general & {FIELD, MODEL, hn.MODEL, hm.MODEL, hk.MODEL, hj.MODEL, ho.MODEL, ho.ht.MODEL, ho.hp.MODEL}, "Model used in the general derivation")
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
    source_route(scopes)
    check_statements(data)
    check_predecessors(data, {r[0]: r for r in records})
    require(set(kinds) - {MODEL} <= entry, "Unused boundary claim")
    return {"kernel_sha256": sha(raw), "declarations": len(rows), "generated_recursors": generated,
            "foundation": inherited, "hn_summary_sha256": HN_LEDGER,
            "recorded_theorems": count, "groups": groups, "sources": fingerprints(sources),
            "general_declarations": len(general), "general_theorems": len(general & args.keys()),
            "entry_declarations": len(entry), "entry_theorems": len(entry & args.keys()),
            "other_helpers": sorted(n[len(NS):] for n in kinds if n != MODEL and n not in entry),
            "model_nat_declarations": sum(n.split(".")[0] == "Nat" for n in model)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", nargs="?", const="", metavar="HQName.lean")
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
        print("Additional checked helpers outside hq_return:", ", ".join(result["other_helpers"]))


if __name__ == "__main__":
    main()
