"""Replay recovery of the two-input table at fixed ratio from the locked input."""
import fcntl
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "covariance"))
import check_covariance as prior
from check_covariance import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-probe"
MODULES = """
ParticleProbeSlice ParticleProbeSplit ParticleProbeScale ParticleProbePure
ParticleProbeCollision ParticleProbeDecide ParticleProbeClassify ParticleProbeAxis
ParticleProbeOuter ParticleProbeMotion ParticleProbeMix ParticleProbePhase
ParticleProbeDiagonal ParticleProbeRead ParticleProbeTransport ParticleProbeRestore
ParticleProbeParts ParticleProbeShift ParticleProbeFrame ParticleProbeReturn
ParticleProbeModel
""".split()
NAMES = """
particle_probe_slice
particle_probe_split
particle_probe_scale particle_probe_zero particle_probe_count
particle_probe_pure
particle_probe_collision
particle_probe_decide
particle_probe_classify
particle_probe_gain particle_probe_axis
particle_probe_outer
particle_probe_motion
particle_probe_mix
particle_probe_phase
particle_probe_diagonal
particle_probe_read
particle_probe_pull particle_probe_transport particle_probe_table
particle_probe_restore
particle_probe_parts
particle_probe_shift
particle_probe_frame
particle_probe_return
particle_probe_model
""".split()
PUBLIC = NS + "particle_probe_return"
MODEL = NS + "particle_probe_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleCovarianceReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered probe source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed probe claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream covariance sources changed")
    files["verification/particle-covariance/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
    for path in sources():
        files[str(path.relative_to(ROOT))] = sha(path.read_bytes())
    return files


def driver(stage):
    # Reuse the verified proof-writing and corruption checks. Replay the
    # new public entry and the old ones together without either field model.
    check = prior.driver(stage)
    src = check.read_text()
    old = "  let general ← collect src [" + ", ".join("`"+n for n in prior.GENERAL) + "]"
    probe = lock.kernel_probe(ENTRIES)
    require(src.count(old) == src.count(probe) == 1, "Review changed replay driver")
    src = src.replace(old, old[:-1] + ", `" + PUBLIC + "]")
    src = src.replace(probe, lock.kernel_probe([*ENTRIES, PUBLIC]))
    src = src.replace(prior.PUBLIC + "]?", PUBLIC + "]?")
    require(PUBLIC + "]?" in src, "Review corrupted proof target")
    check.write_text("import ParticleProbeModel\n" + src)
    (stage / "roots").write_text("\n".join(ROOTS))
    (stage / "groups").write_text("\n".join(n + " " + NS + n for n in NAMES))
    return check


def replay(prepared=False):
    base = sections.thermal.setup()
    before = hashes()
    shift = ROOT / "thermodynamics" / "ThermalPairShift.lean"
    require(shift.read_bytes() == (ROOT / ".build/thermal-stage" / shift.name).read_bytes(),
            "Refresh the thermal supplier")
    for name in [*sections.GEOMETRY, "RHZonalSymbol", "RHSixClass", "RHSixUnit"]:
        source = base.BUILD / (name + ".lean")
        tag = json.loads(source.with_suffix(".json").read_text())
        require(source.read_bytes() == (ROOT / source.name).read_bytes() and
                base.digest(source.with_suffix(".olean")) == tag[1], "Refresh " + name)
    dependency = [path for pkg in PACKAGES for path in pkg.sources()]
    files = sources()
    cwd = Path.cwd()
    print("One guarded worker,", base.BUDGET, "MiB maximum", flush=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".build") as folder:
        stage = Path(folder)
        for path in [*dependency, *files]:
            shutil.copyfile(path, stage / path.name)
        subprocess.run(["patch", "-s", "-p1", "-i", str(sections.thermal.prior.PATCH)], cwd=stage, check=True)
        paths = [folder]
        if prepared:
            # Only use already checked local proofs as dependencies. The new
            # sources are rebuilt. Both transitive closures still replay.
            roots = [ROOT / ".build" / name for name in ("particles-stage", "thermal-stage")]
            for path in dependency:
                copy = next((r / path.name for r in roots
                             if (r / path.name).with_suffix(".olean").exists()), None)
                require(copy and copy.read_bytes() == (stage / path.name).read_bytes(),
                        "Missing matching prepared source " + path.name)
            paths.extend(map(str, roots))
            print("Using", len(dependency), "prepared upstream modules", flush=True)
        else:
            files = [*dependency, *files]
        check = driver(stage)
        old_path = os.environ.get("LEAN_PATH")
        try:
            os.chdir(stage)
            os.environ["LEAN_PATH"] = os.pathsep.join([*paths, str(base.BUILD)])
            for p in [*files, check]:
                print("Checking", p.name, flush=True)
                args = [*base.FLAGS, "-R", ".", "-o", p.stem + ".olean", p.name]
                while True:
                    try:
                        result = base.guard.main(str(base.LEAN), args)
                        break
                    except base.guard.Stopped as exc:
                        if "Another guarded process is active" not in str(exc):
                            raise
                        with open(base.guard.LOCK, "rb") as handle:
                            fcntl.flock(handle.fileno(), fcntl.LOCK_SH)
                require(result == 0, "Failed " + p.name)
            require(hashes() == before, "Inputs changed during verification")
            return (stage / "audit.json").read_bytes()
        finally:
            os.chdir(cwd)
            if old_path is None:
                os.environ.pop("LEAN_PATH", None)
            else:
                os.environ["LEAN_PATH"] = old_path

def selection(data):
    def closure(name):
        return {n.rsplit(".", 1)[-1] for n in lock.closure(data, NS + name)}

    # Separate the product, ratio, phase and motion arguments.
    for name, forbidden in {
        "slice": {"particle_probe_decide", "particle_probe_split"},
        "split": {"particle_probe_slice", "particle_third_census"},
        "count": {"particle_probe_classify"},
        "pure": {"particle_probe_phase", "particle_probe_decide"},
        "collision": {"particle_probe_classify", "particle_probe_decide"},
        "decide": {"particle_probe_slice", "particle_probe_phase", "particle_probe_motion"},
        "classify": {"particle_probe_pure", "particle_probe_phase", "particle_probe_motion", "particle_probe_collision"},
        "axis": {"particle_probe_classify", "particle_probe_phase"},
        "motion": {"particle_probe_classify", "particle_probe_mix", "particle_probe_restore"},
        "mix": {"particle_probe_axis", "particle_probe_classify"},
        "phase": {"particle_probe_classify", "particle_probe_decide"},
        "diagonal": {"particle_probe_classify", "particle_probe_collision"},
        "read": {"particle_probe_decide", "particle_probe_classify"},
        "pull": {"particle_probe_decide", "particle_probe_classify"},
        "restore": {"particle_probe_motion", "particle_probe_classify", "particle_probe_decide"},
        "parts": {"particle_probe_decide", "particle_probe_classify", "particle_probe_phase", "particle_probe_diagonal"},
        "shift": {"particle_probe_decide", "particle_probe_classify", "particle_probe_phase", "particle_probe_read"},
    }.items():
        unexpected = closure("particle_probe_" + name) & (forbidden | {
            "particle_covariance_frame", "particle_probe_return", "particle_probe_model",
            "particle_probe_frame", "particle_covariance_return"})
        require(not unexpected, "Imported conclusion at " + name + " " + str(sorted(unexpected)))
    edges = {
        "particle_probe_slice": {"particle_product_make", "particle_coupling_expand", "particle_power_space", "particle_primitive_label", "raq_cross", "ag_distrib"},
        "particle_probe_split": {"particle_trace_cancel", "raq_medial", "particle_section_single", "particle_section_rows"},
        "particle_probe_scale": {"particle_trace_commute", "particle_merge"},
        "particle_probe_zero": {"particle_section_single", "am_zero_left", "am_one_right"},
        "particle_probe_count": {"thermal_census_shape", "rc_succ", "CensusGain"},
        "particle_probe_pure": {"particle_coupling_outer", "particle_coupling_unique", "particle_primitive_basis", "particle_section_rows"},
        "particle_probe_collision": {"particle_coupling_distinct", "particle_primitive_basis", "am_compose", "particle_reassociate"},
        "particle_probe_decide": {"particle_probe_scale", "particle_probe_split", "particle_probe_zero", "particle_probe_count", "particle_space_blank", "particle_space_test", "particle_third_census", "particle_trace_choice", "particle_trace_row"},
        "particle_probe_classify": {"particle_probe_slice", "particle_probe_decide", "particle_product_power", "particle_coupling_expand", "particle_section_single"},
        "particle_probe_gain": {"particle_span", "particle_trace_commute"},
        "particle_probe_axis": {"particle_probe_gain", "particle_primitive_perp", "particle_resolution_labels", "particle_factor_axis", "particle_factor_unique", "particle_factor_eigen", "particle_action_cancel"},
        "particle_probe_outer": {"particle_power_space", "particle_section_aligned", "particle_section_rows"},
        "particle_probe_motion": {"particle_factor_flip", "particle_probe_axis", "particle_probe_outer", "particle_resolution_labels"},
        "particle_probe_mix": {"particle_area_total", "particle_mean_entry", "particle_closure_polar", "particle_closure_diagonal", "norm_zero", "ri_two_live"},
        "particle_probe_phase": {"particle_reassociate", "particle_factor_six", "particle_factor_eigen", "particle_primitive_label", "particle_action_cancel", "particle_probe_pure"},
        "particle_probe_diagonal": {"particle_coupling_diagonal", "particle_chart_unique", "particle_chart_equiv", "particle_coupling_recover", "particle_chart_rows"},
        "particle_probe_read": {"particle_probe_outer", "particle_probe_pure", "particle_probe_phase", "particle_probe_diagonal", "particle_probe_collision"},
        "particle_probe_pull": {"particle_space_pull", "particle_power_space", "particle_covariance_census"},
        "particle_probe_transport": {"particle_probe_pull", "hs_action_reverse"},
        "particle_probe_table": {"OuterReading", "SectionMove"},
        "particle_probe_restore": {"particle_space_pull", "particle_power_space", "particle_probe_table", "particle_probe_transport"},
        "particle_probe_frame": {"particle_coupling_basis", "particle_coupling_select", "particle_covariance_frame", "particle_trace_gain_add", "particle_trace_gain_product", "particle_joint_peak", "particle_probe_classify", "particle_probe_read", "particle_probe_motion", "particle_probe_restore", "particle_primitive_swap", "particle_cyclic_mean", "particle_cyclic_mixed", "particle_shared_fit", "particle_probe_mix", "particle_probe_shift"},
        "particle_probe_return": {"polar_select", "hs_member_rule", "particle_probe_frame", "particle_third_balance", "particle_factor_gap", "particle_center_roots"},
        "particle_probe_model": {"particle_probe_return", "polar_recover", "polar_closed"},
        "particle_probe_parts": {"particle_trace_cancel", "particle_factor_six", "particle_primitive_label", "ap_add", "particle_coupling_expand", "particle_reassociate", "particle_section_single", "particle_section_rows"},
        "particle_probe_shift": {"particle_probe_parts", "particle_probe_diagonal", "particle_coupling_outer", "particle_coupling_unique", "particle_primitive_basis"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_probe_return")
    require({"graph_line_witness", "thermal_reading", "thermal_projection_count",
             "particle_factor_complete", "particle_diagonal_exact", "particle_third_census",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_probe_model"} - reached
    require(not unused, "Unused public proof components " + str(sorted(unused)))


def inventory(raw):
    rows, records, groups, generated, count = json.loads(raw)
    data = {r[0]: r for r in rows}
    args = {r[0]: r[1] for r in records}
    require(len(data) == len(rows) and len(records) == len(args) == count, "Duplicate records")
    require(args.keys() == {r[0] for r in rows if r[1] == "theorem"}, "Missing theorem record")
    require(all(r[1] in {"theorem", "definition", "inductive", "constructor", "recursor"} and
                r[0].split(".")[0] not in {"Mathlib", "Classical"} for r in rows), "Unexpected declaration")
    original = gzip.decompress((prior.SAVED / "kernel.json.gz").read_bytes())
    require(prior.inventory(original) == json.loads((prior.SAVED / "summary.json").read_text()),
            "Changed covariance proof")
    previous, statements, *_ = json.loads(original)
    now = {r[0]: r for r in records}
    require(all(data.get(r[0]) == r for r in previous) and all(now.get(r[0]) == r for r in statements),
            "Changed upstream declarations or binders")
    lock.validate(data, args, [*ENTRIES, PUBLIC])
    lock.no_new_foundation(data, GENERAL)
    require(set().union(*(lock.closure(data, n) for n in ROOTS)) == data.keys(), "Unexpected root")
    require([g[0] for g in groups] == NAMES, "Changed claim list")
    require(args[MODEL] == [], "Open instance")
    for name, size, proofs, _ in groups:
        scope = lock.closure(data, NS + name)
        require(len(scope) == size and len(scope & args.keys()) == proofs, "Wrong closure size " + name)
        if NS + name != MODEL:
            require(not {*EXAMPLES, MODEL, NS + "polar_closed"} & scope and
                    not any(n.split(".")[0] in {"Nat", "OfNat", "HAdd", "HMul", "Add", "Mul"}
                            or n.endswith(".DistinctAxis") or n.startswith("Concise.FieldModel.")
                            for n in scope), "Additional general input " + name)
    todo, seen = [MODEL], set()
    while todo:
        n = todo.pop()
        if n == NS + "polar_closed" or n in seen:
            continue
        seen.add(n)
        require(n.split(".")[0] != "Nat" and not n.startswith("Concise.FieldModel."),
                "Field construction outside the isolated example")
        todo.extend(data[n][3])
    selection(data)
    return {"declarations": len(data), "theorems": count, "generated_recursors": generated,
            "kernel_sha256": sha(raw), "sources": hashes()}


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--replay"], ["--prepared"]), "Use --replay, --prepared or no flag")
    ledger = gzip.decompress((SAVED / "kernel.json.gz").read_bytes())
    summary = inventory(ledger)
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed probe proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified recovery of the two-input table at fixed ratio,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
