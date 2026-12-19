"""Check the midpoint comparison from the locked datum.

--build [HMName.lean] runs a guarded incremental build. --replay elaborates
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
sys.path.insert(0, str(ROOT / "hp-join"))
import check_join as hk
from check_join import (NS, JOINT, hj, ho, lock, prior, require, sha, WRITE, FIELD, FORBIDDEN,
                        imports, fingerprints, setup, guarded, foundation, extra_recursors)

SAVED = ROOT / "verification/hp-midpoint"
CACHE = ROOT / ".build/hp-midpoint"
HK_LEDGER = "2ff6a615f17fac5ff4165b1a6cda664457cdb62bf41692bfe97a9c6562e69baa"
ENTRY, MODEL = NS + "hm_return", NS + "hm_model"
PUBLIC = [ENTRY]
ROUTES = {
    "hm_family": ("hm_seed_join", "hm_needle_join", "hm_keep_join", "hm_make_probe",
                  "hk_twin", "hk_index", "hk_ready_join", "hk_law", "hk_total"),
    "hm_probe_unique": ("hm_two_tests", "hk_pair_gap"),
    "hm_determined": ("hm_weight", "hk_scale", "HMOrbit", "HMSame"),
    "hm_invariant": ("hm_stable", "hm_shift", "hm_step", "hk_symmetry"),
    "hm_self": ("hm_two_tests", "hk_replace", "hk_pair_gap"),
    "hm_full": ("hm_two_tests", "hk_pair_change", "hk_scale"),
    "hm_detect": ("hm_propagate", "hm_signal", "hm_full", "HMCore"),
    "hm_simple": ("hm_detect", "hm_scaled", "ho_cancel"),
    "hm_law": ("hm_simple", "hm_self", "hm_invariant", "hm_determined", "hm_narrow", "hk_unique"),
    "hm_axis": ("HMNeedle", "frame_separates", "hk_start"),
    "hm_both_axes": ("hm_axis", "hm_transverse", "HMKeep", "hk_supply", "hk_unique"),
    "hm_core_axis": ("hm_both_axes", "hm_transverse", "HMCore", "hk_input"),
    "hm_visible": ("hm_core_axis", "hm_detect", "hm_full", "HMProbe"),
    "hm_diagonal": ("hm_visible", "hk_diagonal", "joined_mode_iff"),
    "hm_edge_exact": ("hm_join_reads", "hm_narrow", "hm_edge_read", "ho_metric", "ho_live"),
    "hm_prime": ("hm_edge_exact", "hm_edge_seed", "hj_compare", "ho_roots", "ht_orthogonal"),
    "hm_return": ("hm_family", "hm_probe_unique", "hm_diagonal", "hm_prime", "hm_example",
                  "hm_law", "hk_trace", "columns_of_string"),
}
STATEMENTS = {
    "hm_return": ("HMLaw", "HMPrime", "HMExample", "HMCore", "HKVisible", "HMEigen", "HMProbe",
                  "HMKeep", "HMNeedle", "HMAxis", "HKFamily", "Diagonal", "ProbeTrace"),
    "hm_model": ("HMExample",),
    "hm_family": ("HKFamily", "HKLaw", "HMProbe", "HMKeep", "HMNeedle"),
    "hm_core_axis": ("HMCore", "HMProbe", "HMAxis"),
    "hm_prime": ("HMPrime",),
    "hm_law": ("HMLaw",),
    "hm_visible": ("HKVisible", "HMEigen", "HKEigen"),
    "hm_self": ("HMAction", "HMTest"),
    "hm_simple": ("HKSame", "HTPair", "HMEigen"),
    "hm_determined": ("HMCore", "HMSame"),
}
CONSTRUCTION = ("HMOrbit", "HMCore", "HMAction", "HMTest", "HMProbe", "hm_family",
                "hm_probe_unique", "hm_edge_seed", "hm_invariant", "hm_self", "hm_determined",
                "hm_core_axis", "hm_both_axes")
COMPARISON = ("hm_simple", "hm_law", "hm_visible", "hm_edge_exact", "hm_detect", "hm_full")


def prelude():
    """Pin the join comparison and its complete build sequence."""
    raw = (hk.SAVED / "summary.json").read_bytes()
    require(sha(raw) == HK_LEDGER, "Changed join reference")
    sources = hk.files()
    require(len(sources) == 167 and fingerprints(sources) == json.loads(raw)["sources"],
            "Changed join sources")
    return sources


def files(target=None):
    sources = prelude()
    modules = {p.stem: p for p in sorted(HERE.glob("HM*.lean"))}
    require(modules and set(modules.values()) == set(HERE.glob("*.lean")), "Check HM*.lean coverage")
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
        require(Path(target).stem in modules, "Unknown midpoint module " + target)
        visit(Path(target).stem)
    else:
        for name in modules:
            visit(name)
    approved = set(modules) | {"HKReturn"}
    for n in done:
        lock.local_header(modules[n].read_text(), approved)
        require(set(imports(modules[n])) <= approved, "Unapproved midpoint import in " + n)
    return sources


def midpoint_route(scopes):
    """Test actual dependency paths separately from source imports."""
    entry = scopes[ENTRY]
    require(lock.ANCHOR in entry, "Missing locked selection")
    require(not {FIELD, MODEL, hk.MODEL, hj.MODEL, ho.MODEL, ho.ht.MODEL, ho.hp.MODEL} & entry,
            "Model used in the public proof")
    for name, suppliers in ROUTES.items():
        for supplier in suppliers:
            require(NS + supplier in scopes[NS + name],
                    "Missing comparison in " + name + " through " + supplier)
    require(JOINT + "ap_divide" in scopes[NS + "hm_simple"], "Missing division by the live reading")
    for name in CONSTRUCTION + COMPARISON:
        short = {n.rsplit(".", 1)[-1] for n in scopes[NS + name]}
        require(not any("trace" in n.lower() or n.startswith(("hj_", "incidence_")) or
                        n in {"Columns", "Diagonal", "JoinedMode", "Critical", "ho_roots",
                              "hk_exact", "hk_diagonal", "PrimeProbe"} for n in short),
                "Premature trace comparison in " + name)
        if name in CONSTRUCTION:
            require(not short & {"HMEigen", "HKEigen", "HOEigen", "HTEigen", "HKVisible",
                                 "HKValue", "HPMode", "GraphNull", "ho_live", "hm_detect"},
                    "Construction assumes spectral information in " + name)
    for name in ("HMOrbit", "HMCore", "HMRead", "HMEigen", "hm_simple", "hm_detect"):
        require(not scopes[NS + name] & {NS + n for n in (
            "HMProbe", "HMAxis", "HMKeep", "HMNeedle", "HKVisible", "HMSeed", "HMPrime")},
            "Observation assumes visibility in " + name)
    require(not any("zeta" in n.lower() or n.rsplit(".", 1)[-1] in {
        "Critical", "incidence_line", "prime_probe_return", "residual_zero", "incidence_trace_return"}
        for n in entry), "External identification or prior line result used")


def check_statements(data):
    """Check named components of each theorem type, separately from proof dependencies."""
    for name, required in STATEMENTS.items():
        require({NS + x for x in required} <= set(data[NS + name][4]),
                "Missing public statement component in " + name)


def check_predecessors(data, records):
    """Match inherited declarations and theorem recordings through the join package."""
    summary = (hk.SAVED / "summary.json").read_bytes()
    require(sha(summary) == HK_LEDGER, "Changed join reference")
    raw = gzip.decompress((hk.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == json.loads(summary)["kernel_sha256"], "Changed join kernel")
    rows, proofs, *_ = json.loads(raw)
    for row in rows:
        if row[0] in data:
            require(row == data[row[0]], "Changed inherited declaration " + row[0])
    for proof in proofs:
        if proof[0] in records:
            require(proof == records[proof[0]], "Changed inherited recording " + proof[0])
    hk.check_predecessors(data, records)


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
    script = script.replace(".hs_response_exists]?", ".RH.hm_return]?").replace(
        "Corrupted existence proof", "Corrupted hm_return proof").replace(
        "Missing constructed solution", "Missing hm_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Check audit hooks")
    target = stage / "CheckMidpoint.lean"
    # The HP driver appends hs_member_write and excludes its own model.
    # Pass the midpoint declarations without hm_model, then explicitly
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
            code = (base.guard.supervise(cmd, fd) if p.stem == "CheckMidpoint" else
                    ho.compile_guarded(base, fd, p, cmd))
            require(code == 0, "Failed " + p.name)

        for p in sources:
            local = stage / p.name
            key = [base.COMPILER, base.FLAGS, base.digest(prior.PATCH),
                   base.digest(local), [signatures[d] for d in imports(local)]]
            sig = sha(json.dumps(key).encode())
            out = local.with_suffix(".olean")
            # Fresh replay rechecks all 167 predecessor sources. Only an incremental
            # build may reuse a verified object from a prior build.
            for folder in ([] if audit else [CACHE, hk.CACHE, hj.CACHE, ho.CACHE, ho.ht.CACHE, ho.hp.CACHE]):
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
    require(not general & {FIELD, MODEL, hk.MODEL, hj.MODEL, ho.MODEL, ho.ht.MODEL, ho.hp.MODEL}, "Model used in the general derivation")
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
    midpoint_route(scopes)
    check_statements(data)
    check_predecessors(data, {r[0]: r for r in records})
    require(set(kinds) - {MODEL} <= entry, "Unused midpoint claim")
    return {"kernel_sha256": sha(raw), "declarations": len(rows), "generated_recursors": generated,
            "foundation": inherited, "hk_summary_sha256": HK_LEDGER,
            "recorded_theorems": count, "groups": groups, "sources": fingerprints(sources),
            "general_declarations": len(general), "general_theorems": len(general & args.keys()),
            "entry_declarations": len(entry), "entry_theorems": len(entry & args.keys()),
            "other_helpers": sorted(n[len(NS):] for n in kinds if n != MODEL and n not in entry),
            "model_nat_declarations": sum(n.split(".")[0] == "Nat" for n in model)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", nargs="?", const="", metavar="HMName.lean")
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
        print("Additional checked helpers outside hm_return:", ", ".join(result["other_helpers"]))


if __name__ == "__main__":
    main()
