"""Replay the reciprocal-row comparison in isolation with the locked selection."""
import argparse
import gzip
import fcntl
import json
import os
from pathlib import Path
from contextlib import chdir, contextmanager
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "audit"))
import check_exact_line as prior
import datum_lock as lock
from check_exact_line import NS, require, sha

SAVED = ROOT / "verification/reciprocal-return"
STAGE = ROOT / ".build/reciprocal-return-dev"


def setup():
    global base
    sys.path.insert(0, str(prior.BASE))
    import check as base
    lock.sources()
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Compiler or budget")
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    require(base.digest(prior.pivot.AUDIT) == prior.pivot.AUDIT_SHA, "Unexpected audit driver")
    require(base.digest(base.BUILD / "proofs") ==
            "74eac5af1451f89f00b838cc9532b284a4b5eff385c874b8f7c281347d555490",
            "Unexpected base proofs")

def imports(p):
    return re.findall(r"^import (\w+)$", p.read_text(), re.M)

def sources(targets):
    paths = {p.stem:p for p in prior.inputs()}
    # A clean inventory and a prepared replay must resolve the same graph.
    for sub in ["residual", "trace-gap", "trace-radius", "trace-powers", "trace-window",
                "zeta-axis", "zeta-cuts", HERE.name]:
        for p in (ROOT/sub).glob('*.lean'):
            paths[p.stem] = p
    ordered, external = {}, {}
    def visit(n):
        if n in ordered or n in external:
            return
        if n not in paths:
            p = ROOT/(n+".lean")
            if not p.is_file():
                candidates = [p for p in ROOT.glob("*/"+n+".lean") if not p.parent.name.startswith(".")]
                require(len(candidates) == 1, "Unresolved supplier "+n)
                p = candidates[0]
            external[n] = p
            return
        p = paths[n]
        for dep in imports(p):
            visit(dep)
        ordered[n] = p
    for n in [*prior.SHEAR, "RHPolarSelection", *targets]:
        visit(n.removesuffix(".lean"))
    return ordered, external

def prepared(external):
    for name, source in external.items():
        built = base.BUILD/source.name
        tag = json.loads(built.with_suffix(".json").read_text())
        require(source.read_bytes() == built.read_bytes()
                and base.digest(built.with_suffix(".olean")) == tag[1], "Refresh " + name)

@contextmanager
def worker():
    """One reservation of the repository guard across a serial build."""
    while True:
        try:
            fd = base.guard.exclusive(base.guard.LOCK)
            break
        except base.guard.Stopped as exc:
            if "Another guarded process" not in str(exc):
                raise
            print("Waiting for the existing guarded job", flush=True)
            with base.guard.LOCK.open("rb") as pending:
                fcntl.flock(pending, fcntl.LOCK_EX)
    try:
        yield fd
    finally:
        os.close(fd)


def guarded(p, fd):
    args = [*base.FLAGS, "-R", ".", "-o", p.stem+".olean", p.name]
    cmd = base.guard.command(str(base.LEAN), args)
    for retry in range(3):
        try:
            return base.guard.supervise(cmd, fd)
        except base.guard.Stopped as exc:
            if retry == 2 or str(exc) not in {
                "Could not find the monitored process.",
                "Resident memory is unavailable or above the guard threshold."
            }:
                raise
            print("Discarding stopped attempt and retrying under the same guard", p.name, flush=True)


def compile_all(stage, files, external, fd):
    require(Path.cwd() == stage, "Working directory")
    prepared(external)
    stage.mkdir(exist_ok=True, parents=True)
    os.environ["LEAN_PATH"] = os.pathsep.join([str(stage), str(base.BUILD)])
    for p in files.values():
        (stage/p.name).write_bytes(p.read_bytes())
    subprocess.run(["patch", "-s", "-p1", "-i", str(prior.PATCH)], cwd=stage, check=True)
    fingerprints = {n:base.digest(base.BUILD / (n+".olean")) for n in external}
    failed = set()
    for n,source in files.items():
        p = stage/source.name
        if failed.intersection(imports(p)):
            failed.add(n)
            continue
        key = sha(p.read_bytes()+''.join(fingerprints[d] for d in imports(p)).encode())
        tag, obj = p.with_suffix(".stamp"), p.with_suffix(".olean")
        if not (obj.exists() and tag.exists() and tag.read_text()==key):
            print("Checking", p.name, flush=True)
            if guarded(p, fd):
                failed.add(n)
                continue
            tag.write_text(key)
        fingerprints[n] = key
    require(not failed, "Check failed: "+str(sorted(failed)))
    print("Compiled",len(files),"modules with",len(external),"prepared imports", flush=True)

ENTRY = NS + "rr_return"
DIRECT = NS + "rr_direct"
MODEL = NS + "rr_model"
PUBLIC = [DIRECT, ENTRY]
UPSTREAM = set("RHChartArea RHCutBound RHCutTerm RHEarlyJoint RHPolarSelection "
               "RHScalarNorm RHShift RHSixUnit".split())


def declarations(files):
    local = [p for p in files.values() if p.parent == HERE]
    require(set(local) == set(HERE.glob("*.lean")), "The bundle must include every local source")
    approved = {p.stem for p in local} | UPSTREAM
    result = {}
    for p in local:
        text = p.read_text()
        lock.local_header(text, approved)
        require(set(imports(p)) <= approved, "Unreviewed import in " + p.name)
        require(not re.search(r"\b(axiom|sorry|admit|unsafe|noncomputable|opaque|partial|Classical|Nat)\b",
                              re.sub(r"/-.*?-/", "", text, flags=re.S)), "Review source " + p.name)
        names = re.findall(r"^(?:def|theorem) (\w+)", text, re.M)
        require(names and names == re.findall(r"^#print axioms (\w+)$", text, re.M),
                "Axiom reports in " + p.name)
        for m in re.finditer(r"^(def|theorem) (\w+)", text, re.M):
            name = NS + m[2]
            require(name not in result, "Duplicate declaration " + name)
            result[name] = (p.name, text.count("\n", 0, m.start())+1, m[1])
    require(set([*PUBLIC, MODEL]) <= result.keys(), "Missing public or model theorem")
    return result


def driver(stage, names):
    general = [n for n in names if n != MODEL]
    general.append(prior.JOINT + "hs_member_write")
    proof = """
  let general ← collect src [GENERAL_ROOTS]
  let (standalone, _) ← replay general
  for (n, _) in standalone.constants.toList do
    if [§Nat, §OfNat, §HAdd, §HMul, §Add, §Mul, §Concise.FieldModel, §Concise.ClaudeModel,
        §DECL_MODEL, §DECL_CLOSED].any (fun p => p.isPrefixOf n) then
      throwError s!"External construction in datum proof: {n}"
  let recorded ← record general standalone
  IO.println s!"General kernel without Nat or field model: {general.size} declarations, {recorded} theorems"
""".replace("GENERAL_ROOTS", ", ".join(chr(96)+n for n in general)).replace("§", chr(96))
    proof = proof.replace("DECL_MODEL", MODEL).replace("DECL_CLOSED", NS + "polar_closed")
    script = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", "import RRModel")
    script = script.replace(".hs_response_exists]?", ".RH.rr_return]?").replace(
        "Corrupted existence proof", "Corrupted rr_return proof").replace(
        "Missing constructed solution", "Missing rr_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Audit hooks")
    target = stage / "CheckReturn.lean"
    target.write_text(script.replace(marker, proof + marker + lock.kernel_probe(PUBLIC)))
    (stage / "roots").write_text("\n".join([*general, MODEL]))
    (stage / "groups").write_text("\n".join(n.split(".")[-1]+" "+n for n in [*PUBLIC, MODEL]))
    return target


def boundary(data, names):
    general = set().union(*(lock.closure(data, n) for n in names if n != MODEL))
    closed = lock.closure(data, MODEL)
    direct = lock.closure(data, DIRECT)
    main = lock.closure(data, ENTRY)
    anchor = NS + "polar_closed"
    require(anchor in closed and ENTRY in closed and not {MODEL, anchor} & general, "Model boundary")
    seen, todo = set(), [MODEL]
    while todo:
        n = todo.pop()
        if n == anchor or n in seen:
            continue
        seen.add(n)
        todo.extend(data[n][3])
    require(not any(n.split(".")[0] in {"Nat", "OfNat", "HMul", "HAdd", "Add", "Mul"} or
                    n.startswith(("Concise.FieldModel.", "Concise.ClaudeModel."))
                    for n in general | seen), "Field model outside the isolated example")
    lock.no_new_foundation(data, [n for n in names if n != MODEL])
    direct_names = {n.rsplit(".",1)[1] for n in direct if "." in n}
    require({"rr_at_input", "rr_gap_square", "rr_through_iff", "rr_advance", "rr_step",
             "rr_exact", "rr_recurrence_unit", "rr_children", "rr_native_split", "rr_initial",
             "rr_predecessor", "rr_undo_hit", "rr_hit_swap", "rr_characterization", "rr_undo_iff", "rr_view_iff", "rr_free_view", "rr_diagonal", "RRInitial", "RRGap", "RRThrough", "RRWeight",
             "rr_power_graph", "hs_decode_pair", "rr_sweep", "rr_contact", "rr_outer_hit",
             "rr_neutral_iff", "rr_signs", "rr_sign_pair", "RRTwice", "rr_transport",
             "rr_transition", "rr_one_entry", "rr_step_view_iff", "rr_index_product", "rr_split_division",
             "rr_selected", "rr_sign_test", "rr_selection", "rr_same_iff", "rr_second",
             "rr_either"} <= direct_names, "Incomplete arithmetic proof")
    require(not {"CutWeight", "cut_decode", "cut_weight_unique", "cut_dirichlet", "RRShifted",
                 "cut_term", "rr_weight_read", "CutSum", "rr_cut_power", "RRComparison"}
                & direct_names, "The earlier weight graph entered the direct proof")
    require({NS+n for n in ["rr_arithmetic","rr_selection","rr_second","rr_either","rr_scale","rr_comparison","rr_turn_chart","rr_turn_phase",
                            "rr_split_laws","rr_alternative","rr_probe_laws","rr_probe_split","rr_face",
                            "cut_read","cut_injective","rr_weight_read","polar_recover"]} <= main, "Incomplete return")
    require(not {NS+n for n in ["LocatedCut", "CutSum", "CutInterval", "cut_dirichlet",
                                 "cut_exists", "cut_unique_value"]} & main,
            "An external series or cut construction entered the return")
    require(not {NS+n for n in ["RRWeight", "RRThrough", "RRInitial", "RRSplit", "CutWeight"]}
            & lock.closure(data, NS + "RRGap"), "The gap test has a hidden weight input")
    step = lock.closure(data, NS + "RRStepView")
    require(not {NS+n for n in ["am_mul", "RRNeutral", "RRRaw", "RRReads", "RRWeight",
                                "RRInitial", "CutWeight", "RRSplit", "RRUndo", "RRDivision"]}
            & step, "The successor test prescribes a multiplier, return or weight")
    action = lock.closure(data, NS + "rr_step_view_iff")
    require(not {NS+n for n in ["RRInitial", "RRWeight", "CutWeight", "RRSplit", "rr_undo_hit",
                                "RRRaw", "RRContact", "rr_view_law", "rr_contact_law",
                                "rr_neutral_iff", "rr_undo_iff", "RRUndo"]}
            & action, "The transfer argument presupposes a weight or the contact criterion")
    same = lock.closure(data, NS + "RRSameAction")
    require(not {NS+n for n in ["RRInitial", "RRWeight", "CutWeight", "RRSplit", "RRUndo",
                                "RRNeutral", "RRRaw", "am_mul", "RRDivision"]}
            & same, "The shared action prescribes a target or weight")
    primitive = lock.closure(data, NS + "RRRaw")
    expected = set("And And.intro Contact.A Contact.Row Exists Exists.intro False Iff "
                   "Iff.intro Not Or Or.inl Or.inr".split())
    expected.update(NS+n for n in ("RRRaw", "RRReads", "ReadThrough", "SameViews", "VisibleRows"))
    require(primitive == expected, "Changed dependencies of the single-contact test")
    twice = lock.closure(data, NS + "RRTwice")
    require(twice == ((expected - {NS + "RRRaw"}) | {NS + "RRTwice", NS + "RRNeutral"}),
            "Extra dependency in the two returns")
    contact = lock.closure(data, NS + "rr_contact")
    avoid = set("am_mul am_inverse ap_value hs_decode ro_positive rc_count rax_solution "
                "CutWeight RRWeight RRInitial RRUndo polar_select".split())
    require(not {n.rsplit(".",1)[-1] for n in contact} & avoid, "Arithmetic used to select the contact")
    sweep = lock.closure(data, NS + "rr_sweep")
    require(not {NS+n for n in ["RRRaw","RRNeutral","RRReads","rr_contact","rr_undo_hit"]}
            & sweep, "The permutation proof already assumes a return test")
    require((names.keys() - {DIRECT, MODEL}) <= main, "Unused declaration in the full return")
    return dict(original_selection=len(lock.closure(data, lock.ANCHOR)),
                direct_declarations=len(direct), full_return_declarations=len(main),
                general_declarations=len(general),
                general_theorems=sum(data[n][1]=="theorem" for n in general),
                model_declarations=len(closed),
                model_nat_names=sum(n.split(".")[0] == "Nat" for n in closed),
                general_nat_names=0, new_host_names=[], model_gate="polar_closed",
                direct_uses_old_weights=False,
                contact_proof_declarations=len(contact), contact_proof_uses_arithmetic=False,
                sweep_declarations=len(sweep), step_test_declarations=len(step),
                shared_action_declarations=len(same), transfer_declarations=len(action),
                transfer_uses_weight_or_contact_criterion=False,
                two_return_dependencies=sorted(n.removeprefix(NS) for n in twice),
                contact_test_dependencies=sorted(n.removeprefix(NS) for n in primitive),
                standalone_helpers=sorted(n[len(NS):] for n in names
                                          if n not in main|direct and n != MODEL))


def inspect(raw, names):
    rows, records, runs, generated, count = json.loads(raw)
    data = {r[0]:r for r in rows}
    binders = {r[0]:r[1] for r in records}
    require(len(data) == len(rows) and len(binders) == len(records) == count, "Ledger cardinality")
    require(set(binders) == {n for n,r in data.items() if r[1] == "theorem"}, "Recording coverage")
    require({r[1] for r in rows} <= {"theorem","definition","constructor","recursor","inductive"},
            "Unexpected declaration kind")
    require(all(set(r[3]) <= data.keys() for r in rows), "Incomplete graph")
    require(all(set(r[4]) <= set(r[3]) for r in rows), "Incomplete type dependency graph")
    require(names.keys() <= data.keys(), "Missing local declarations")
    require([r[0] for r in runs] == ["rr_direct", "rr_return", "rr_model"], "Missing subset replay")
    require(binders[MODEL] == [], "A closed example must have no input")
    lock.validate(data, binders, PUBLIC)
    cuts = boundary(data, names)
    direct = lock.closure(data, DIRECT)
    tsv = ["scope\tfile\tline\tkind\tname\tbinder_count\tstatement\tlocal_dependencies"]
    for n,(filename,line,kind) in names.items():
        row = data[n]
        require(row[1] == ("theorem" if kind == "theorem" else "definition"), "Declaration kind")
        local = " ".join(sorted(t[len(NS):] for t in row[3] if t in names))
        scope = "direct" if n in direct else ("model" if n == MODEL else "support")
        tsv.append("\t".join([scope, filename, str(line), kind, n[len(NS):], str(len(binders.get(n, []))),
                              " ".join(row[2].split()), local or '""']))
    summary = dict(kernel_sha256=sha(raw), declarations=len(data), recorded_theorems=count,
                   recursors=generated, groups=runs, public_binder_counts=[len(binders[n]) for n in PUBLIC],
                   direct_local_theorems=sum(n in binders and n in direct for n in names),
                   direct_local_definitions=sum(n not in binders and n in direct for n in names),
                   local_theorems=sum(n in binders for n in names),
                   local_definitions=sum(n not in binders for n in names), **cuts)
    return summary, ("\n".join(tsv)+"\n").encode()


def manifest(files, external):
    sources = [*files.values(), *external.values(), prior.PATCH, Path(__file__).resolve(),
               HERE/"test_return.py", ROOT/"audit/datum_lock.py", ROOT/"audit/check_exact_line.py"]
    return dict(sorted((str(p.relative_to(ROOT)), sha(p.read_bytes())) for p in sources))


def load_saved(files, external, names):
    raw = gzip.decompress((SAVED/"kernel.json.gz").read_bytes())
    check, tsv = inspect(raw, names)
    result = json.loads((SAVED/"summary.json").read_text())
    require(result == check, "Changed verification results")
    require(tsv == (SAVED/"theorems.tsv").read_bytes(), "Stale declaration index")
    require(manifest(files, external) == json.loads((SAVED/"sources.json").read_text()),
            "Source fingerprint mismatch")
    return raw


def replay(stage, files, external, names):
    stage.mkdir(parents=True, exist_ok=True)
    with worker() as fd, chdir(stage):
        compile_all(stage, files, external, fd)
        p = driver(stage, names)
        print("Replaying the general proof, closed example and public entries", flush=True)
        require(guarded(p, fd) == 0, "Kernel check failed")
        return (stage / "audit.json").read_bytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", action="store_true", help="Incremental development compile")
    mode.add_argument("--trial", action="store_true", help="Development compile and inspect, without saving")
    mode.add_argument("--record", action="store_true", help="Fresh compile, kernel replay and save")
    mode.add_argument("--replay", action="store_true", help="Fresh compile and compare with saved results")
    opt = parser.parse_args()
    files, external = sources(["RRModel"])
    names = declarations(files)
    before = manifest(files, external)
    if not (opt.record or opt.build or opt.trial):
        saved = load_saved(files, external, names)
        if not opt.replay:
            print("Verified saved kernel, signatures and source fingerprints")
            return
    setup()
    if opt.build:
        STAGE.mkdir(parents=True, exist_ok=True)
        with worker() as fd, chdir(STAGE):
            compile_all(STAGE, files, external, fd)
        return
    if opt.trial:
        raw = replay(STAGE, files, external, names)
    else:
        with tempfile.TemporaryDirectory(dir=ROOT/".build", prefix="reciprocal-fresh-") as tmp:
            raw = replay(Path(tmp), files, external, names)
    require(manifest(files, external) == before, "Sources changed during replay")
    check, tsv = inspect(raw, names)
    if opt.record:
        SAVED.mkdir(parents=True, exist_ok=True)
        (SAVED/"kernel.json.gz").write_bytes(gzip.compress(raw, mtime=0))
        (SAVED/"theorems.tsv").write_bytes(tsv)
        for name, data in [("summary",check),("sources",before)]:
            (SAVED/(name+".json")).write_text(json.dumps(data, indent=2, sort_keys=True)+"\n")
        require(load_saved(files, external, names) == raw, "Saved result did not round trip")
    if opt.replay:
        require(raw == saved, "New ledger differs from saved replay")
    print(json.dumps(check, indent=2))


if __name__ == "__main__":
    main()
