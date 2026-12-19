"""Check the action on the part missed by a finite family of signed modes from the locked datum.

--build [HZName.lean] runs a guarded incremental build. --replay elaborates
all sources anew, recording the first successful audit. --inventory checks
the saved proof inventory offline. --record explicitly replaces the ledger
after a successful fresh replay.
"""
import argparse
from contextlib import contextmanager
import os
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
sys.path.insert(0, str(ROOT / "hp-aggregate"))
import check_aggregate as hy
from check_aggregate import (NS, JOINT, hx, hw, hv, hr, hq, hn, hm, hk, hj, ho, lock, prior, require, sha, WRITE, FIELD,
                            FORBIDDEN, imports, fingerprints, setup, foundation,
                            extra_recursors)

SAVED = ROOT / "verification/hp-residual"
CACHE = ROOT / ".build/hp-residual"
HY_LEDGER = "e2a2384a0d1e634ad92ae4c2d3c4d95daeaba6271b01107639d91dc1bf3013f6"
ENTRY, MODEL = NS + "hz_return", NS + "hz_model"
PUBLIC = [ENTRY]
ROUTES = {
    "hz_return": ("hy_copy", "hq_twin", "hz_ready", "hz_project", "hz_power", "hz_example"),
    "hz_add": ("hy_read", "hy_seen_add", "hy_right", "hm_join_reads"),
    "hz_difference": ("hz_add", "hy_keep", "hk_scale"),
    "hz_unique": ("hm_two_tests", "HZCut"),
    "hz_adjoint": ("ht_pair_star", "HZQuiet"),
    "hz_next": ("hz_stable", "hy_signal", "hk_symmetry"),
    "hz_remove": ("hw_part", "hw_scale", "hw_test", "hz_difference", "hz_cancel", "hz_retain"),
    "hz_build": ("hz_remove", "ht_orthogonal", "hm_full"),
    "hz_orbit": ("hz_next", "hm_step"),
    "hz_generate": ("hz_orbit", "hz_adjoint", "hm_determined"),
    "hz_inside": ("hm_stable", "hz_stable"),
    "hz_eigen": ("hm_full", "hm_narrow", "ht_orthogonal", "hz_stable"),
    "hz_cycle": ("hz_eigen", "hz_generate", "hz_inside", "hk_unique", "hm_self"),
    "hz_project": ("hz_rows", "hz_build", "hz_unique", "hz_adjoint", "hz_cycle"),
    "hz_split": ("hz_difference", "hz_silent", "hy_hit"),
    "hz_gap": ("hz_unique", "hz_split", "hk_pair_change"),
    "hz_mass": ("hz_single", "hz_project", "hz_gap"),
    "hz_ready": ("hk_ready_join", "hk_total"),
    "hz_power": ("hy_share", "hy_power", "hz_mass", "hz_ready", "hy_choose_join"),
    "hz_further": ("hz_three", "HZMass", "hm_seed_core"),
    "hz_example": ("hx_seven", "hy_copy", "hy_two", "hv_trace", "hz_power", "hz_further"),
}
STATEMENTS = {
    "HZQuiet": ("HMEigen", "HMCore", "HTPair", "SameRow"),
    "HZCut": ("HOSpace", "HZQuiet", "HMSame"),
    "hz_difference": ("HYChoose", "HOSpace", "HMCore", "HYPlus"),
    "hz_build": ("IndexSum", "HZCut", "HYChoose", "HMEigen", "HMCore"),
    "hz_adjoint": ("HZCut", "HTPair", "SameRow"),
    "hz_next": ("HOAction", "HZCut"),
    "hz_generate": ("HMCore", "HZQuiet", "HZCut"),
    "hz_eigen": ("HMCore", "HZQuiet", "HMEigen", "SameRow"),
    "HZCycle": ("HZCut", "HMCore", "HZQuiet", "HMAction", "HKSame", "HMTest", "HMEigen", "SameRow"),
    "HZProject": ("HOSpace", "HZCut", "HKSame", "HMCore", "HTPair", "SameRow", "HOAction", "HZCycle"),
    "hz_project": ("HYChoose", "IndexSum", "HMEigen", "HZProject"),
    "hz_gap": ("HYList", "HYSum", "HZCut", "HYPlus", "HTPair", "IntrinsicSum"),
    "hz_single": ("HZCut", "HMEigen", "HWShare", "IntrinsicSum", "am_mul"),
    "HZMass": ("HZProject", "HYSum", "HZCut", "HYPlus", "HTPair", "am_mul", "IntrinsicSum",
               "ro_real_square", "HMEigen", "HMCore"),
    "hz_power": ("PrimeEquation", "NormAt", "rpow_at", "Associate", "HVSequence", "HVCopy",
                 "HQTwin", "HYChoose", "IndexSum", "HMEigen", "HYList", "HZMass"),
    "HZFurther": ("HZCut", "HTPair", "am_mul", "HMAction", "HMCore", "HMRead"),
    "HZExample": ("HVSequence", "HVCopy", "HQTwin", "HVAt", "HYList", "HMEigen", "HZMass",
                  "PrimeEquation", "NormAt", "ProbeTrace", "IntrinsicSum", "rpow_at", "HZFurther"),
    "hz_return": ("PrimeEquation", "NormAt", "rpow_at", "Associate", "HVSequence", "HVCopy",
                  "HQTwin", "HYChoose", "IndexSum", "HMEigen", "HYList", "HZMass", "HZExample", "HZProject"),
    "hz_model": ("Turn", "HZExample"),
}
SEPARATE = {
    "hz_difference": ("HMEigen", "HZQuiet", "HZCut", "HWPart", "HYSum"),
    "hz_build": ("HZCycle", "HZProject", "hz_cycle", "hz_eigen", "hz_next", "hy_count"),
    "hz_adjoint": ("hz_unique", "hz_build", "hz_next", "HYChoose"),
    "hz_next": ("hz_adjoint", "hz_build", "hz_orbit", "HYChoose"),
    "hz_generate": ("hz_inside", "hz_build", "hz_eigen", "hz_split", "hz_project", "HYChoose"),
    "hz_inside": ("hz_generate", "hz_build", "HZCut", "hz_adjoint", "hz_orbit"),
    "hz_eigen": ("hz_build", "hz_cycle", "hz_generate", "hz_inside", "HYSum"),
    "hz_project": ("HYSum", "HYSpans", "HYAccount", "HZMass", "hz_mass", "hz_further",
                   "ProbeTrace", "HVCoefficient", "HWZero", "HWRoot", "HVWalk", "HQTwin", "PrimeEquation",
                   "hx_power", "hj_odd", "HWShare"),
    "hz_gap": ("hz_build", "hz_project", "hz_mass", "hz_single", "HZCycle", "hy_power"),
    "hz_single": ("hz_mass", "hz_gap", "hz_further", "hz_power", "hy_power"),
    "hz_power": ("hz_further", "hz_three", "hy_two", "hx_seven", "hz_example"),
    "hz_further": ("hz_power", "hy_power", "hz_mass", "hz_example", "hx_seven"),
}


def prelude():
    """Pin the aggregate comparison and its complete build sequence."""
    raw = (hy.SAVED / "summary.json").read_bytes()
    require(sha(raw) == HY_LEDGER, "Changed aggregate reference")
    sources = hy.files()
    require(len(sources) == 301 and fingerprints(sources) == json.loads(raw)["sources"],
            "Changed aggregate sources")
    return sources


def files(target=None):
    sources = prelude()
    modules = {p.stem: p for p in sorted(HERE.glob("HZ*.lean"))}
    require(modules and set(modules.values()) == set(HERE.glob("*.lean")), "Check HZ*.lean coverage")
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
        require(Path(target).stem in modules, "Unknown residual module " + target)
        visit(Path(target).stem)
    else:
        for name in modules:
            visit(name)
    approved = set(modules) | {"HYReturn"}
    for n in done:
        lock.local_header(modules[n].read_text(), approved)
        require(set(imports(modules[n])) <= approved, "Unapproved residual import in " + n)
    return sources


def qualified(name):
    if name == "SameRow":
        return "Concise.NativeIncidenceDiagram.LocalBook.SameRow"
    if name == "IntrinsicSum":
        return "Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum"
    if name in {"rc_count", "am_mul", "am_star", "am_compose", "aq_quad", "rpow_at", "rpow_total",
                "rpow_induct", "ro_quot", "ro_positive", "ro_proper", "ro_real_square"}:
        return JOINT + name
    return NS + name


def residual_route(scopes):
    """Test actual dependency paths separately from source imports."""
    entry = scopes[ENTRY]
    require(lock.ANCHOR in entry, "Missing locked selection")
    require(not {FIELD, MODEL, hy.MODEL, hx.MODEL, hw.MODEL, hv.MODEL, hr.MODEL, hq.MODEL, hn.MODEL, hm.MODEL, hk.MODEL, hj.MODEL, ho.MODEL, ho.ht.MODEL, ho.hp.MODEL} & entry,
            "Model used in the public proof")
    for name, suppliers in ROUTES.items():
        for supplier in suppliers:
            require(qualified(supplier) in scopes[NS + name],
                    "Missing comparison in " + name + " through " + supplier)
    for name, forbidden in SEPARATE.items():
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
    """Match inherited declarations and theorem recordings through the aggregate package."""
    summary = (hy.SAVED / "summary.json").read_bytes()
    require(sha(summary) == HY_LEDGER, "Changed aggregate reference")
    raw = gzip.decompress((hy.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == json.loads(summary)["kernel_sha256"], "Changed aggregate kernel")
    rows, proofs, *_ = json.loads(raw)
    for row in rows:
        if row[0] in data:
            require(row == data[row[0]], "Changed inherited declaration " + row[0])
    for proof in proofs:
        if proof[0] in records:
            require(proof == records[proof[0]], "Changed inherited recording " + proof[0])
    hy.check_predecessors(data, records)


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
    script = script.replace(".hs_response_exists]?", ".RH.hz_return]?").replace(
        "Corrupted existence proof", "Corrupted hz_return proof").replace(
        "Missing constructed solution", "Missing hz_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Check audit hooks")
    target = stage / "CheckResidual.lean"
    # The HP driver appends hs_member_write and excludes its own model.
    # Pass the residual declarations without hz_model, then explicitly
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
            if (attempt == 3 or source.stem == "CheckResidual" or
                    str(err) != "Resident memory is unavailable or above the guard threshold." or
                    not 0 < peak < base.guard.RSS_MB or not source.with_suffix(".olean").is_file()):
                raise
            print("Guard stopped", source.name, "after object write. Peak child RSS",
                  round(peak, 1), "MiB. Discarding output and repeating under the guard.", flush=True)
            with TemporaryDirectory(dir=source.parent) as rejected:
                for out in source.parent.glob(source.stem + ".*"):
                    if out != source and out.is_file():
                        out.rename(Path(rejected) / out.name)


@contextmanager
def guarded(base, stage):
    """Use the shared exclusive lock with the supervisor's polling interval."""
    while True:
        try:
            fd = base.guard.exclusive(base.guard.LOCK)
            break
        except base.guard.Stopped as err:
            if "Another guarded process is active" not in str(err):
                raise
            time.sleep(0.25)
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
            code = (base.guard.supervise(cmd, fd) if p.stem == "CheckResidual" else
                    compile_source(base, fd, p, cmd))
            # During development collect independent type errors in the same
            # guarded run. Never cache a failed object or check its consumers.
            if not audit and p.stem.startswith("HZ") and code == 1:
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
            # Fresh replay rechecks all 301 predecessor sources. Only an incremental
            # build may reuse a verified object from a prior build.
            for folder in ([] if audit else [CACHE, hy.CACHE, hx.CACHE, hw.CACHE, hv.CACHE, hr.CACHE, hq.CACHE, hn.CACHE, hm.CACHE, hk.CACHE, hj.CACHE, ho.CACHE, ho.ht.CACHE, ho.hp.CACHE]):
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
    require(not general & {FIELD, MODEL, hy.MODEL, hx.MODEL, hw.MODEL, hv.MODEL, hr.MODEL, hq.MODEL, hn.MODEL, hm.MODEL, hk.MODEL, hj.MODEL, ho.MODEL, ho.ht.MODEL, ho.hp.MODEL}, "Model used in the general derivation")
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
    residual_route(scopes)
    check_statements(data)
    check_predecessors(data, {r[0]: r for r in records})
    require(set(kinds) - {MODEL} <= entry, "Unused residual claim")
    return {"kernel_sha256": sha(raw), "declarations": len(rows), "generated_recursors": generated,
            "foundation": inherited, "hy_summary_sha256": HY_LEDGER,
            "recorded_theorems": count, "groups": groups, "sources": fingerprints(sources),
            "general_declarations": len(general), "general_theorems": len(general & args.keys()),
            "entry_declarations": len(entry), "entry_theorems": len(entry & args.keys()),
            "other_helpers": sorted(n[len(NS):] for n in kinds if n != MODEL and n not in entry),
            "model_nat_declarations": sum(n.split(".")[0] == "Nat" for n in model)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", nargs="?", const="", metavar="HZName.lean")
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
        print("Additional checked helpers outside hz_return:", ", ".join(result["other_helpers"]))


if __name__ == "__main__":
    main()
