"""Replay joint return under independent changes of frame from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "probe"))
import check_probe as prior
from check_probe import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-together"
MODULES = """
ParticleTogetherTest ParticleTogetherAxis ParticleTogetherDivide ParticleTogetherFour
ParticleTogetherTerm ParticleTogetherSingle ParticleTogetherPull ParticleTogetherOdd
ParticleTogetherMinus ParticleTogetherExclude ParticleTogetherRotate ParticleTogetherGain
ParticleTogetherCycle ParticleTogetherFree ParticleTogetherDouble ParticleTogetherCompare
ParticleTogetherPair ParticleTogetherRows ParticleTogetherPoint ParticleTogetherBoth
ParticleTogetherTransport ParticleTogetherFamilies ParticleTogetherWitness ParticleTogetherIndependent
ParticleTogetherBlock ParticleTogetherSelect ParticleTogetherFrame ParticleTogetherReturn
ParticleTogetherModel
""".split()
NAMES = """
CoupledTrace CouplingMove particle_together_row
particle_together_axis
particle_together_divide
particle_together_four
particle_together_term
particle_together_single
particle_together_pull particle_together_move
particle_together_odd particle_together_cancel
particle_together_minus
particle_together_exclude
particle_together_rotate
particle_together_gain
particle_together_cycle particle_together_next
particle_together_close particle_together_free
particle_together_double
particle_together_compare particle_together_all
particle_together_pair particle_together_separate
particle_together_rows
particle_together_point
particle_together_both
particle_together_transport
particle_together_families
particle_together_witness
particle_together_independent
particle_together_block
particle_together_select
particle_together_frame
particle_together_return
particle_together_model
""".split()
PUBLIC = NS + "particle_together_return"
MODEL = NS + "particle_together_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleProbeReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered together source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed together claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream probe sources changed")
    files["verification/particle-probe/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleTogetherModel\n" + src)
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

    # Keep the geometric, scalar, and component tests independent.
    for name, forbidden in {
        "row": {"particle_together_single"},
        "axis": {"particle_together_four", "particle_together_single"},
        "divide": {"particle_together_axis", "particle_together_single"},
        "term": {"particle_together_axis", "particle_together_four"},
        "four": {"particle_together_single", "particle_together_compare"},
        "single": {"particle_together_four", "particle_together_free"},
        "pull": {"particle_together_single", "particle_together_free"},
        "odd": {"particle_together_single", "particle_together_exclude"},
        "minus": {"particle_together_single", "particle_together_four"},
        "exclude": {"particle_together_free", "particle_together_cycle"},
        "rotate": {"particle_together_minus", "particle_together_compare"},
        "gain": {"particle_together_free", "particle_together_independent"},
        "cycle": {"particle_together_exclude", "particle_together_compare"},
        "close": {"particle_together_free", "particle_together_exclude"},
        "free": {"particle_together_gain", "particle_together_exclude", "particle_together_compare"},
        "double": {"particle_together_gain", "particle_together_exclude"},
        "compare": {"particle_together_single", "particle_together_free"},
        "pair": {"particle_together_gain", "particle_together_free"},
        "separate": {"particle_together_gain", "particle_together_independent"},
        "rows": {"particle_together_single", "particle_together_compare"},
        "point": {"particle_together_compare", "particle_together_single"},
        "both": {"particle_together_single", "particle_together_compare"},
        "transport": {"particle_together_single", "particle_together_compare"},
        "families": {"particle_together_free", "particle_together_independent"},
        "witness": {"particle_together_free", "particle_together_compare"},
        "independent": {"particle_together_gain", "particle_together_compare"},
        "select": {"particle_together_free", "particle_together_gain"},
    }.items():
        unexpected = closure("particle_together_" + name) & (forbidden | {
            "particle_probe_frame", "particle_together_return", "particle_together_model",
            "particle_together_frame", "particle_probe_return"})
        require(not unexpected, "Imported conclusion at " + name + " " + str(sorted(unexpected)))
    edges = {
        "particle_together_row": {"CoupledTrace", "am_move"},
        "particle_together_axis": {"CoupledTrace", "particle_span", "particle_alternating_order", "sixth_cube", "particle_factor_six", "particle_factor_eigen", "particle_trace_twice", "sixth_reverse", "particle_section_rows", "particle_trace_distinct", "particle_action_cancel"},
        "particle_together_divide": {"particle_factor_divide", "particle_primitive_swap", "particle_primitive_basis", "particle_space_pull", "particle_power_space", "particle_primitive_move"},
        "particle_together_four": {"particle_together_divide", "particle_coupling_expand", "particle_merge", "frame_separates", "particle_span", "particle_section_rows"},
        "particle_together_single": {"CoupledTrace", "particle_together_axis", "sixth_reverse", "particle_together_divide", "particle_coupling_expand", "particle_together_term"},
        "particle_together_pull": {"CouplingMove", "hs_same_group", "particle_coupling_pull", "particle_power_space", "particle_space_pull"},
        "particle_together_move": {"CouplingMove"},
        "particle_together_odd": {"particle_alternating_order"},
        "particle_together_cancel": {"particle_merge", "particle_action_cancel"},
        "particle_together_minus": {"CoupledTrace", "particle_factor_inverse", "particle_factor_three", "particle_span", "particle_together_cancel", "particle_together_odd"},
        "particle_together_exclude": {"CouplingMove", "CoupledTrace", "particle_together_minus", "particle_closure_move", "particle_span", "particle_together_odd"},
        "particle_together_rotate": {"particle_turns_cycle", "particle_closure_move"},
        "particle_together_gain": {"CouplingMove", "CoupledTrace", "particle_closure_area", "particle_together_rotate", "particle_rotation_signs", "particle_together_exclude"},
        "particle_together_cycle": {"CouplingMove", "CoupledTrace", "particle_closure_move", "hs_action_linear", "hs_point_rows", "particle_span", "particle_section_rows"},
        "particle_together_next": {"particle_closure_move", "particle_span"},
        "particle_together_close": {"ri_double", "roc_live"},
        "particle_together_free": {"CouplingMove", "CoupledTrace", "particle_together_minus", "particle_together_odd", "particle_together_cycle", "particle_together_next", "particle_span", "particle_together_close"},
        "particle_together_double": {"CouplingMove", "CoupledTrace", "particle_together_odd", "particle_span", "particle_trace_commute"},
        "particle_together_compare": {"CoupledTrace", "CouplingMove", "particle_primitive_basis", "hs_action_linear", "particle_together_four", "particle_together_move"},
        "particle_together_all": {"CoupledTrace", "CouplingMove", "particle_together_row", "particle_together_move"},
        "particle_together_pair": {"CoupledTrace", "CouplingMove", "particle_together_row", "particle_together_all"},
        "particle_together_separate": {"CoupledTrace", "CouplingMove", "particle_section_single", "particle_together_pull", "hs_action_reverse", "particle_together_move"},
        "particle_together_rows": {"particle_power_space", "particle_space_blank", "particle_primitive_label", "particle_section_aligned", "particle_coupling_realize", "particle_section_rows", "particle_section_single", "particle_probe_diagonal", "particle_space_test"},
        "particle_together_point": {"particle_product_unit_label", "particle_primitive_orbit", "particle_primitive_basis", "particle_together_pull", "particle_together_move", "particle_primitive_label"},
        "particle_together_both": {"particle_section_single", "particle_coupling_expand"},
        "particle_together_transport": {"particle_together_pull", "hs_action_reverse", "particle_together_move", "particle_probe_transport"},
        "particle_together_families": {"particle_together_rows", "particle_together_both", "particle_alternating_lift", "particle_line_quarter", "particle_alternating_pair", "particle_alternating_iff", "particle_together_point", "particle_together_transport", "particle_alternating_indices", "particle_alternating_detect"},
        "particle_together_witness": {"CoupledTrace", "particle_line_unit_product", "particle_probe_collision", "particle_primitive_basis", "particle_span", "particle_section_rows"},
        "particle_together_independent": {"CouplingMove", "CoupledTrace", "particle_closure_area", "particle_together_rotate", "particle_rotation_signs", "particle_together_move", "particle_together_pull", "particle_together_double", "particle_together_free"},
        "particle_together_block": {"CoupledTrace", "CouplingMove", "particle_together_compare", "particle_together_pair", "particle_together_gain", "particle_together_independent"},
        "particle_together_select": {"CoupledTrace", "CouplingMove", "particle_together_pull", "particle_together_move"},
        "particle_together_frame": {"hs_cube", "CoupledTrace", "CouplingMove", "particle_coupling_basis", "particle_coupling_select", "particle_probe_frame", "particle_line_unit_product", "particle_together_single", "particle_together_block", "particle_together_pull", "particle_together_compare", "particle_together_select", "particle_together_witness", "particle_together_separate", "particle_together_families"},
        "particle_together_return": {"hs_cube", "CoupledTrace", "CouplingMove", "hs_member", "polar_select", "hs_member_rule", "particle_third_balance", "particle_four_atoms", "particle_composition_obstruction", "particle_primitive_basis", "sixth_pair", "particle_factor_six", "particle_factor_gap", "particle_trace_phase", "sixth_reverse", "particle_center_roots", "particle_together_frame"},
        "particle_together_model": {"hs_cube", "CoupledTrace", "CouplingMove", "polar_closed", "particle_together_return", "polar_recover"},
        "particle_together_term": {"aq_quad", "ag_distrib", "am_compose", "ap_add"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_together_return")
    require({"graph_line_witness", "thermal_reading", "thermal_projection_count",
             "particle_factor_complete", "particle_diagonal_exact", "particle_third_census",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_together_model"} - reached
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
            "Changed probe proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed together proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified joint return under independent changes of frame,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
