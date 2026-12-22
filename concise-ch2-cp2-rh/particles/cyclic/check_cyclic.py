"""Replay the three-probe comparison and its invariant reading from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "alternating"))
import check_alternating as prior
from check_alternating import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-cyclic"
MODULES = """
ParticleCyclicPoints ParticleCyclicSum ParticleCyclicStep ParticleCyclicEdges ParticleCyclicSeed
ParticleCyclicRecover ParticleCyclicRotate ParticleCyclicScalar ParticleCyclicFirst
ParticleCyclicSynthesis ParticleCyclicFixed ParticleCyclicMean ParticleCyclicNecessary
ParticleCyclicBasis ParticleCyclicChoose ParticleCyclicMixed ParticleCyclicGroup
ParticleCyclicFrame ParticleCyclicReturn ParticleCyclicModel
""".split()
NAMES = """
particle_cyclic_points particle_cyclic_sum particle_cyclic_step particle_cyclic_rotation
particle_cyclic_edges particle_cyclic_last particle_cyclic_seed particle_cyclic_read
particle_cyclic_recover particle_cyclic_unique particle_cyclic_move particle_cyclic_rotate
particle_cyclic_fixed particle_cyclic_scalar particle_cyclic_outer particle_cyclic_first
particle_cyclic_synthesis particle_cyclic_total particle_cyclic_apart particle_cyclic_invariant
particle_cyclic_obstruction particle_cyclic_exclude CyclicMean particle_cyclic_mean
particle_cyclic_necessary particle_cyclic_descent particle_cyclic_basis CycleReading
particle_cyclic_choose particle_cyclic_mixed particle_cyclic_values particle_cyclic_group
particle_cyclic_frame particle_cyclic_return particle_cyclic_model
""".split()
PUBLIC = NS + "particle_cyclic_return"
MODEL = NS + "particle_cyclic_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleAlternatingReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered cyclic source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed cyclic claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream alternating sources changed")
    files["verification/particle-alternating/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleCyclicModel\n" + src)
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

    # The inverse measurements, their realization and the restriction
    # on full symmetry must have separate proof paths.
    late = {"particle_cyclic_group", "particle_cyclic_frame", "particle_cyclic_return",
            "particle_cyclic_model"}
    probes = {"particle_cyclic_seed", "particle_cyclic_rotate", "particle_cyclic_basis"}
    values = {"CensusGain", "ProductReading", "particle_alternating_read"}
    for short, forbidden in {
        "particle_cyclic_unique": late | probes | values | {"Coupling", "CyclicMean", "CycleReading"},
        "particle_cyclic_seed": late | values | {"particle_cyclic_unique", "CyclicMean", "CycleReading"},
        "particle_cyclic_points": late | probes | values | {"particle_cyclic_recover"},
        "particle_cyclic_rotation": late | probes | values | {"particle_cyclic_unique"},
        "particle_cyclic_first": late | values | {"CyclicMean", "CycleReading", "particle_cyclic_basis"},
        "CycleReading": late | probes | values | {"CyclicMean", "PlaneFit", "BlockTwo", "particle_cyclic_mean"},
        "CyclicMean": late | probes | values | {"CycleReading", "TableAction", "SectionMove", "PowerSpace"},
        "particle_cyclic_necessary": late | probes | values | {"CycleReading", "particle_cyclic_mean",
                                                              "particle_cyclic_scalar"},
        "particle_cyclic_mean": late | probes | values | {"particle_cyclic_necessary", "particle_cyclic_unique"},
        "particle_cyclic_scalar": late | probes | values | {"CyclicMean", "CycleReading", "particle_cyclic_unique"},
    }.items():
        require(not closure(short) & forbidden, "Imported a conclusion in " + short +
                " " + str(sorted(closure(short) & forbidden)))
    edges = {
        "particle_cyclic_points": {"particle_frame_at", "ap_coordinates", "particle_section_rows"},
        "particle_cyclic_step": {"particle_factor_inverse", "particle_factor_three", "particle_power_gain"},
        "particle_cyclic_rotation": {"particle_cyclic_step", "particle_factor_inverse"},
        "particle_cyclic_sum": {"particle_blend_swap", "particle_blend_add", "particle_blend_same"},
        "particle_cyclic_edges": {"particle_blend_add", "particle_blend_scale", "particle_blend_same"},
        "particle_cyclic_last": {"particle_cyclic_edges"},
        "particle_cyclic_seed": {"particle_block_realize", "particle_coupling_read", "particle_blend_scale"},
        "particle_cyclic_read": {"particle_blend_weights", "particle_section_single"},
        "particle_cyclic_recover": {"particle_cyclic_sum", "particle_cyclic_edges",
                                      "particle_cyclic_last", "particle_cyclic_read"},
        "particle_cyclic_unique": {"particle_cyclic_recover", "particle_block_complete",
                                    "particle_fit_same", "am_cancel"},
        "particle_cyclic_move": {"particle_cyclic_rotation", "particle_space_pull"},
        "particle_cyclic_rotate": {"particle_cyclic_move", "particle_cyclic_rotation", "particle_space_pull"},
        "particle_cyclic_fixed": {"particle_cyclic_move", "particle_factor_inverse"},
        "particle_cyclic_scalar": {"turn_exists", "hs_phase_central", "particle_joint_scalar_gain", "an_fixed"},
        "particle_cyclic_first": {"particle_coupling_weight", "OuterReading", "AxisWeight"},
        "particle_cyclic_outer": {"OuterReading", "SectionMove"},
        "particle_cyclic_synthesis": {"particle_power_space", "SectionAdd", "SectionScale"},
        "particle_cyclic_total": {"particle_power_space", "SectionAdd"},
        "particle_cyclic_apart": {"SectionRatio", "am_one_live"},
        "particle_cyclic_invariant": {"particle_cyclic_fixed", "particle_power_space"},
        "particle_cyclic_obstruction": {"CensusGain", "am_zero_right"},
        "particle_cyclic_exclude": {"particle_cyclic_obstruction", "particle_cyclic_step"},
        "CyclicMean": {"IntrinsicSum", "am_mul"},
        "particle_cyclic_mean": {"particle_cyclic_rotation", "am_inverse", "particle_section_single",
                                  "raq_medial"},
        "particle_cyclic_necessary": {"particle_cyclic_rotation", "particle_cyclic_move", "particle_space_pull"},
        "particle_cyclic_descent": {"PreservesDiagonal", "am_zero_right"},
        "particle_cyclic_basis": {"particle_cyclic_unique", "particle_cyclic_seed", "particle_cyclic_rotate",
                                  "particle_cyclic_synthesis", "particle_cyclic_descent", "particle_cyclic_total",
                                  "particle_cyclic_apart", "particle_cyclic_exclude", "particle_cyclic_outer",
                                  "particle_cyclic_invariant"},
        "CycleReading": {"SectionMove", "SectionScale", "SectionAdd", "PowerSpace"},
        "particle_cyclic_choose": {"CycleReading", "particle_cyclic_scalar", "particle_cyclic_necessary",
                                    "particle_cyclic_mean"},
        "particle_cyclic_mixed": {"particle_cyclic_sum", "PlaneFit", "CyclicMean"},
        "particle_cyclic_values": {"CyclicMean", "an_group"},
        "particle_cyclic_group": {"particle_cyclic_basis", "particle_cyclic_choose",
                                  "particle_cyclic_mixed", "particle_cyclic_values"},
        "particle_cyclic_frame": {"particle_cyclic_group", "particle_cyclic_first", "particle_cyclic_points",
                                  "particle_factor_complete", "particle_trace_lines", "particle_coupling_basis",
                                  "particle_coupling_rigid", "particle_coupling_select", "particle_alternating_read",
                                  "particle_alternating_center"},
        "particle_cyclic_return": {"particle_cyclic_frame", "particle_cyclic_scalar", "polar_select",
                                   "hs_member_rule", "particle_third_balance", "particle_factor_gap",
                                   "particle_center_roots", "particle_four_atoms"},
        "particle_cyclic_model": {"particle_cyclic_return", "polar_recover", "polar_closed"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_cyclic_return")
    require({"graph_line_witness", "thermal_reading", "thermal_projection_count",
             "particle_factor_complete", "particle_diagonal_exact", "particle_third_census",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_cyclic_model"} - reached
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
            "Changed alternating proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed cyclic proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the cyclic comparison,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
