"""Replay quadratic transport and the fixed cycle from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "mixing"))
import check_mixing as prior
from check_mixing import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-rotations"
MODULES = """
ParticleRotationArea ParticleRotationKernel ParticleRotationLift ParticleRotationSigns
ParticleRotationPick ParticleRotationSpan ParticleRotationOrder ParticleRotationAxes
ParticleRotationCycle ParticleRotationProduct ParticleRotationWitness ParticleRotationFrame
ParticleRotationReturn ParticleRotationModel
""".split()
NAMES = """
particle_rotation_transport particle_rotation_det particle_rotation_area
particle_rotation_kernel
particle_rotation_lift particle_rotation_opposite
particle_rotation_signs
particle_rotation_scale particle_rotation_pick
particle_rotation_shift particle_rotation_span
particle_rotation_order particle_rotation_row
particle_rotation_zero particle_rotation_axes
particle_rotation_intertwine particle_rotation_cycle
particle_rotation_reciprocal particle_rotation_product
particle_rotation_witness
particle_rotation_frame
particle_rotation_return
particle_rotation_model
""".split()
PUBLIC = NS + "particle_rotation_return"
MODEL = NS + "particle_rotation_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleMixingReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered rotation source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed rotation claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream mixing sources changed")
    files["verification/particle-mixing/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleRotationModel\n" + src)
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

    # Keep the product, cycle and two-motion span arguments separate.
    for name, forbidden in {
        "transport": {"particle_rotation_det"},
        "det": {"particle_rotation_axes", "particle_rotation_signs"},
        "area": {"particle_rotation_kernel"},
        "kernel": {"particle_rotation_axes", "particle_rotation_lift"},
        "lift": {"particle_rotation_kernel", "particle_rotation_opposite"},
        "signs": {"particle_rotation_kernel", "particle_rotation_cycle", "particle_rotation_area"},
        "pick": {"particle_rotation_signs", "particle_rotation_kernel"},
        "shift": {"particle_rotation_pick"},
        "span": {"particle_rotation_signs", "particle_rotation_axes", "particle_rotation_area", "particle_generate"},
        "order": {"particle_rotation_kernel", "particle_rotation_axes"},
        "zero": {"particle_rotation_lift", "particle_rotation_kernel"},
        "cycle": {"particle_rotation_kernel", "particle_rotation_lift", "particle_rotation_signs", "particle_rotation_area"},
        "reciprocal": {"particle_rotation_area", "particle_rotation_cycle"},
        "product": {"particle_rotation_kernel", "particle_rotation_lift", "particle_rotation_signs", "particle_rotation_witness"},
        "witness": {"particle_rotation_product", "particle_rotation_lift", "particle_rotation_cycle"},
    }.items():
        unexpected = closure("particle_rotation_" + name) & (forbidden | {
            "particle_mixing_frame", "particle_rotation_return", "particle_rotation_model",
            "particle_rotation_frame", "particle_mixing_return"})
        require(not unexpected, "Imported conclusion at " + name + " " + str(sorted(unexpected)))
    edges = {
        "particle_rotation_transport": {"hs_action_linear", "am_total", "ag_distrib"},
        "particle_rotation_det": {"particle_rotation_transport", "particle_alternating_area", "particle_area_total", "particle_closure_twice", "particle_closure_scale", "particle_area_unique", "particle_power_space", "am_cancel"},
        "particle_rotation_area": {"particle_rotation_det", "particle_rephase_carry", "particle_turns_cycle", "hs_action_reverse"},
        "particle_rotation_kernel": {"section_add", "section_scale", "particle_center_axis", "particle_factor_unique", "particle_joint_scalar_gain", "particle_orbit_product_zero", "particle_resolution_labels", "am_cancel", "particle_factor_read"},
        "particle_rotation_lift": {"action_chain", "hs_action_reverse", "hs_action_linear", "an_order_two", "an_unique", "sign_unit", "hs_point_rows"},
        "particle_rotation_opposite": {"sign_unit", "hs_phase_central", "action_chain", "hs_same_group", "an_not_two"},
        "particle_rotation_signs": {"particle_closure_symmetry", "particle_area_unique", "particle_turns_area", "particle_turns_gain", "sign_mul"},
        "particle_rotation_scale": {"particle_reassociate", "am_compose", "aq_comm"},
        "particle_rotation_pick": {"particle_rotation_scale", "particle_space_pull", "particle_power_space", "particle_linear_pair", "particle_tripod_equal", "am_inverse", "ag_distrib"},
        "particle_rotation_shift": {"az_rotate", "an_swap"},
        "particle_rotation_span": {"particle_rotation_shift", "particle_rotation_pick", "ro_cases", "am_zero"},
        "particle_rotation_order": {"an_distinct", "particle_action_cancel", "particle_section_rows"},
        "particle_rotation_row": {"OuterReading", "SectionMove"},
        "particle_rotation_zero": {"particle_factor_eigen", "particle_factor_six", "hs_action_linear", "particle_action_cancel", "ad_right"},
        "particle_rotation_axes": {"particle_rotation_zero", "particle_primitive_basis", "particle_center_axis", "sixth_reverse"},
        "particle_rotation_intertwine": {"SectionMove", "Chain"},
        "particle_rotation_cycle": {"particle_rotation_axes", "particle_rotation_intertwine", "particle_factor_unique", "particle_mixing_chain", "action_chain"},
        "particle_rotation_reciprocal": {"particle_factor_eigen", "area_scale_right", "wa_scale", "wa_unique", "particle_closure_area"},
        "particle_rotation_product": {"particle_rotation_area", "particle_rotation_cycle", "particle_rotation_reciprocal", "particle_rephase_carry"},
        "particle_rotation_witness": {"particle_rotation_order", "particle_space_pull", "particle_rotation_area", "particle_rotation_intertwine", "particle_rephase_carry"},
        "particle_rotation_frame": {"particle_mixing_frame", "particle_rotation_row", "particle_rotation_opposite", "particle_closure_area", "particle_rotation_signs", "particle_rotation_witness", "particle_rotation_kernel", "particle_rotation_lift", "particle_rotation_span", "particle_rotation_product"},
        "particle_rotation_return": {"polar_select", "hs_member_rule", "particle_rotation_frame", "particle_third_balance", "particle_factor_gap", "particle_center_roots"},
        "particle_rotation_model": {"particle_rotation_return", "polar_recover", "polar_closed"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_rotation_return")
    require({"graph_line_witness", "thermal_reading", "thermal_projection_count",
             "particle_factor_complete", "particle_diagonal_exact", "particle_third_census",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_rotation_model"} - reached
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
            "Changed mixing proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed rotation proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified quadratic transport and the fixed cycle,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
