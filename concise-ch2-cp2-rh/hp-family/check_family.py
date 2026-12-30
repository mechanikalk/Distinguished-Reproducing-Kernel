"""Check transfer on finite families of shared signed values from the locked datum.

--build [HCName.lean] runs a guarded incremental build. --replay elaborates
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
sys.path.insert(0, str(ROOT / "hp-scale"))
import check_scale as hb
from check_scale import (NS, JOINT, ha, hz, hy, hx, hw, hv, hr, hq, hn, hm, hk, hj, ho, lock, prior, require, sha, WRITE, FIELD,
                            FORBIDDEN, imports, fingerprints, setup, foundation,
                            extra_recursors)

SAVED = ROOT / "verification/hp-family"
CACHE = ROOT / ".build/hp-family"
HB_LEDGER = "5e46886419ed9b5af0477ca1edf3ce9482aee1d48b89426e48e4ba7d1d451945"
ENTRY, MODEL = NS + "hc_return", NS + "hc_model"
PUBLIC = [ENTRY]
ROUTES = {
    "hc_at": ("hw_part", "ha_force", "hy_keep"),
    "hc_single": ("hm_two_tests", "hk_pair_change"),
    "hc_off": ("hm_full", "ht_orthogonal", "ha_force"),
    "hc_add": ("hy_empty", "hy_add"),
    "hc_silent": ("hc_scale", "hm_scaled", "ha_force"),
    "hc_hit": ("ha_find", "hb_unique", "hc_off", "hy_pick"),
    "hc_build": ("hb_action", "hc_add", "hc_hit", "hc_span", "hc_silent"),
    "hc_subtract": ("hz_difference", "hz_cancel", "hb_eigen", "hb_unique"),
    "hc_unique": ("hc_subtract", "hm_two_tests"),
    "hc_split": ("hc_build", "hc_silent", "hc_subtract", "hz_retain"),
    "hc_expand": ("hc_get", "hc_unique", "hc_span"),
    "hc_gram": ("hc_expand", "hc_get", "index_map", "ht_pair_star"),
    "hc_project": ("hc_split", "hc_unique"),
    "hc_stable": ("hz_stable", "hk_symmetry"),
    "hc_step": ("hb_step", "hk_symmetry", "hc_single"),
    "hc_decide": ("hs_row_cases", "IndexSum"),
    "hc_eigen": ("hc_decide", "ht_orthogonal", "hm_full", "hm_narrow"),
    "hc_family": ("hc_build", "hc_project", "hc_gram", "hm_self", "hc_eigen"),
    "hc_gain": ("hc_view", "hb_root", "hb_single"),
    "hc_forward": ("hc_build", "hc_single", "hc_view", "hb_single"),
    "hc_determined": ("hc_unique", "hc_gain"),
    "hc_back": ("hb_inverse", "hb_root"),
    "hc_path": ("hb_path", "hc_get", "hb_root"),
    "hc_pair": ("hc_gram", "hc_gain", "hy_sum_scale"),
    "hc_next": ("hc_step", "hc_stable", "packet_commute"),
    "hc_bridge": ("hc_pair", "hc_next", "hc_forward", "hc_determined", "hc_back"),
    "hc_move": ("hm_full", "ht_pair_total", "hm_two_tests"),
    "hc_force": ("hc_eigen", "hc_move"),
    "hc_admit": ("hc_force", "hc_forward", "hc_pair", "hc_next"),
    "hc_try": ("hc_forward", "hc_project"),
    "hc_norm": ("hc_project", "hc_compress", "hc_pair", "hm_two_tests", "ht_positive"),
    "hc_full": ("hc_exhaust", "hc_whole", "hc_norm", "hc_forward"),
    "hc_frame": ("hy_choose_join", "hz_ready"),
    "hc_power": ("hy_power", "hy_share", "hz_mass"),
    "hc_two": ("hv_trace", "hv_order", "hy_copy", "hq_twin", "hw_zero", "hc_frame", "hc_power"),
    "hc_trace": ("hj_trace_total", "hj_unique", "hv_values", "hv_diagonal", "hv_walk", "hv_law"),
    "hc_select": ("hc_trace", "hc_frame", "hm_full"),
    "hc_odd": ("hc_trace", "hj_odd"),
    "hc_example": ("hy_example", "hc_two", "hc_bridge", "hc_full", "hz_further"),
    "hc_return": ("hm_law", "hv_law", "hc_family", "hc_try", "hc_admit", "hc_bridge", "hc_path", "hc_norm", "hc_whole",
                  "hc_full", "hc_example", "hc_select", "hc_odd", "hc_power"),
}
SEPARATE = {
    "HCFrame": ("HCAt", "HCSpan", "HCLink", "HCCarry", "HZMass"),
    "HCSpan": ("HCAt", "HCSum", "HCGram", "HCLink"),
    "HCTrial": ("HCSpan", "HCCarry", "HCBridge", "HCGram"),
    "HCCarry": ("HCAt", "HCLink", "HCTrial", "HBPositive", "HCFrame"),
    "hc_force": ("hc_bridge", "hc_forward", "hc_select", "hb_root", "HBPositive"),
    "hc_gram": ("hc_pair", "hc_bridge", "hc_power", "hc_trace"),
    "hc_pair": ("hc_next", "hc_norm", "hc_power"),
    "hc_next": ("hc_pair", "hc_norm", "hc_power"),
    "hc_norm": ("hc_whole", "hc_power", "HZMass"),
    "hc_trace": ("hc_odd", "hc_power", "hc_example", "hc_bridge", "hc_frame"),
    "hc_select": ("hc_admit", "hc_bridge", "hc_example", "hc_full"),
    "hc_odd": ("hc_example", "hc_two", "hc_family"),
}
STATEMENTS = {
    "HCFrame": ("IndexSum", "HYChoose", "HOSpace", "HOAction", "SameRow", "HMEigen", "HMCore"),
    "HCAt": ("HBLine", "HMSame"),
    "HCSpan": ("HMCore", "HZQuiet", "HTPair", "SameRow"),
    "HCTerm": ("HBLine", "HTPair"),
    "HCSum": ("HMCore", "HTValid", "HCTerm", "HTPair"),
    "HCGram": ("HCAt", "HBGram"),
    "HCTrial": ("HCAt", "HBPositive", "HBGram", "am_mul"),
    "HCLink": ("HCSpan", "HCTrial"),
    "HCBridge": ("HCSpan", "HCLink", "HKSame", "HTPair", "SameRow", "HOAction"),
    "HCCarry": ("HCSpan", "HMCore", "HTPair", "SameRow", "HOAction"),
    "HCWhole": ("HMCore", "HCSpan"),
    "HCFull": ("HMCore", "HCSpan", "HCTrial", "HTPair"),
    "HCFamily": ("HCSpan", "HCSum", "HCAt", "Aligned", "HZCut", "HKSame", "HYPlus", "HCGram",
                 "HTPair", "HMAction", "HMTest", "HMEigen", "HMCore", "SameRow"),
    "HCExample": ("PrimeEquation", "ProbeTrace", "rpow_at", "HVSequence", "HVCopy", "HQTwin", "HCFrame",
                  "HCBridge", "HCWhole", "HCSpan", "HCFull", "HZFurther", "IntrinsicSum", "SameRow"),
    "hc_build": ("HCFrame", "Aligned", "SameRow", "HCAt", "HCSpan", "HCSum"),
    "hc_project": ("HCFrame", "HMCore", "HCSpan", "HZCut", "HYPlus", "HKSame", "HCAt"),
    "hc_expand": ("HCSpan", "HCSum", "HCAt"),
    "hc_gram": ("HCGram", "HTPair", "HCSpan", "HMCore"),
    "hc_eigen": ("HCSpan", "HMEigen", "HMCore", "SameRow"),
    "hc_step": ("HCAt", "am_mul", "HOAction"),
    "hc_pair": ("HCLink", "HTPair", "SameRow"),
    "hc_next": ("HCLink", "HOAction"),
    "hc_path": ("HCFrame", "HCLink"),
    "hc_move": ("IndexSum", "HCCarry", "HMEigen", "HCSpan", "HMCore", "HOAction"),
    "hc_admit": ("HCCarry", "HCFrame", "HYChoose", "IndexSum", "HOSpace", "HOAction"),
    "hc_norm": ("HMCore", "HCSpan", "HCTrial", "SameRow", "HZCut", "HTPair", "IntrinsicSum", "ro_real_square"),
    "hc_full": ("HCFrame", "HCFull", "HYSpans", "SameRow", "HZMass"),
    "hc_trace": ("PrimeEquation", "rpow_at", "Associate", "HVSequence", "HVCopy", "HQTwin", "Aligned",
                 "ProbeTrace", "am_mul", "HMEigen", "HMCore"),
    "hc_select": ("ProbeTrace", "am_mul", "Aligned", "HCFrame", "IndexSum", "SameRow", "Associate"),
    "hc_odd": ("HMEigen", "HMCore", "ProbeTrace", "rpow_at", "rc_count", "IntrinsicSum"),
    "hc_power": ("HVSequence", "HVCopy", "HQTwin", "HYList", "HZMass", "HYSpans"),
    "hc_return": ("Turn", "HMLaw", "HVLaw", "HVSequence", "HVCopy", "HYChoose", "HQTwin", "PrimeEquation", "ProbeTrace",
                  "rpow_at", "rc_count", "Associate", "HMEigen", "HYList", "HZMass", "HYSpans", "HCFrame",
                  "HCFamily", "HCCarry", "HCBridge", "HCTrial", "HZCut", "HTPair", "IntrinsicSum",
                  "ro_real_square", "HCWhole", "HCFull", "HCLink", "HCExample"),
}



def prelude():
    """Pin the scale comparison and its complete build sequence."""
    raw = (hb.SAVED / "summary.json").read_bytes()
    require(sha(raw) == HB_LEDGER, "Changed scale reference")
    sources = hb.files()
    require(len(sources) == 331 and fingerprints(sources) == json.loads(raw)["sources"],
            "Changed scale sources")
    return sources


def files(target=None):
    sources = prelude()
    modules = {p.stem: p for p in sorted(HERE.glob("HC*.lean"))}
    require(modules and set(modules.values()) == set(HERE.glob("*.lean")), "Check HC*.lean coverage")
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
        require(Path(target).stem in modules, "Unknown family module " + target)
        visit(Path(target).stem)
    else:
        for name in modules:
            visit(name)
    approved = set(modules) | {"HBReturn"}
    for n in done:
        lock.local_header(modules[n].read_text(), approved)
        require(set(imports(modules[n])) <= approved, "Unapproved family import in " + n)
    return sources


def qualified(name):
    if name == "Aligned":
        return "Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned"
    if name == "SameRow":
        return "Concise.NativeIncidenceDiagram.LocalBook.SameRow"
    if name == "IntrinsicSum":
        return "Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum"
    if name in {"hs_row_cases", "rc_count", "am_mul", "am_star", "am_compose", "aq_quad", "rpow_at", "rpow_total",
                "rpow_induct", "ro_quot", "ro_positive", "ro_proper", "ro_real_square",
                "am_assoc", "am_cancel", "rr_root", "rr_norm", "ro_times", "ag_distrib",
                "ac_star_product", "ap_divide", "rr_square_product", "rr_square_split", "ri_half_unique"}:
        return JOINT + name
    return NS + name


def family_route(scopes):
    """Test actual dependency paths separately from source imports."""
    entry = scopes[ENTRY]
    require(lock.ANCHOR in entry, "Missing locked selection")
    require(not {FIELD, MODEL, hb.MODEL, ha.MODEL, hz.MODEL, hy.MODEL, hx.MODEL, hw.MODEL, hv.MODEL, hr.MODEL, hq.MODEL, hn.MODEL, hm.MODEL, hk.MODEL, hj.MODEL, ho.MODEL, ho.ht.MODEL, ho.hp.MODEL} & entry,
            "Model used in the public proof")
    for name, suppliers in ROUTES.items():
        for supplier in suppliers:
            require(qualified(supplier) in scopes[NS + name],
                    "Missing comparison in " + name + " through " + supplier)
    for name, forbidden in SEPARATE.items():
        require(not scopes[NS + name] & {qualified(n) for n in forbidden},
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
    """Match inherited declarations and theorem recordings through the scale package."""
    summary = (hb.SAVED / "summary.json").read_bytes()
    require(sha(summary) == HB_LEDGER, "Changed scale reference")
    raw = gzip.decompress((hb.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == json.loads(summary)["kernel_sha256"], "Changed scale kernel")
    rows, proofs, *_ = json.loads(raw)
    for row in rows:
        if row[0] in data:
            require(row == data[row[0]], "Changed inherited declaration " + row[0])
    for proof in proofs:
        if proof[0] in records:
            require(proof == records[proof[0]], "Changed inherited recording " + proof[0])
    hb.check_predecessors(data, records)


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
    script = script.replace(".hs_response_exists]?", ".RH.hc_return]?").replace(
        "Corrupted existence proof", "Corrupted hc_return proof").replace(
        "Missing constructed solution", "Missing hc_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Check audit hooks")
    target = stage / "CheckFamily.lean"
    # The HP driver appends hs_member_write and excludes its own model.
    # Pass the family declarations without hc_model, then explicitly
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
            if (attempt == 3 or source.stem == "CheckFamily" or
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
            code = (base.guard.supervise(cmd, fd) if p.stem == "CheckFamily" else
                    compile_source(base, fd, p, cmd))
            # During development collect independent type errors in the same
            # guarded run. Never cache a failed object or check its consumers.
            if not audit and p.stem.startswith("HC") and code == 1:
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
            # Fresh replay rechecks all 331 predecessor sources. Only an incremental
            # build may reuse a verified object from a prior build.
            for folder in ([] if audit else [CACHE, hb.CACHE, ha.CACHE, hz.CACHE, hy.CACHE, hx.CACHE, hw.CACHE, hv.CACHE, hr.CACHE, hq.CACHE, hn.CACHE, hm.CACHE, hk.CACHE, hj.CACHE, ho.CACHE, ho.ht.CACHE, ho.hp.CACHE]):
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
    require(not general & {FIELD, MODEL, hb.MODEL, ha.MODEL, hz.MODEL, hy.MODEL, hx.MODEL, hw.MODEL, hv.MODEL, hr.MODEL, hq.MODEL, hn.MODEL, hm.MODEL, hk.MODEL, hj.MODEL, ho.MODEL, ho.ht.MODEL, ho.hp.MODEL}, "Model used in the general derivation")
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
    family_route(scopes)
    check_statements(data)
    check_predecessors(data, {r[0]: r for r in records})
    require(set(kinds) - {MODEL} <= entry, "Unused family claim")
    return {"kernel_sha256": sha(raw), "declarations": len(rows), "generated_recursors": generated,
            "foundation": inherited, "hb_summary_sha256": HB_LEDGER,
            "recorded_theorems": count, "groups": groups, "sources": fingerprints(sources),
            "general_declarations": len(general), "general_theorems": len(general & args.keys()),
            "entry_declarations": len(entry), "entry_theorems": len(entry & args.keys()),
            "other_helpers": sorted(n[len(NS):] for n in kinds if n != MODEL and n not in entry),
            "model_nat_declarations": sum(n.split(".")[0] == "Nat" for n in model)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", nargs="?", const="", metavar="HCName.lean")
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
        print("Additional checked helpers outside hc_return:", ", ".join(result["other_helpers"]))


if __name__ == "__main__":
    main()
