"""Replay the closure of the ordered products from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "area"))
import check_area as prior
from check_area import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-closure"
MODULES = """
ParticleClosureSymmetry ParticleClosureMove ParticleClosureShift ParticleClosureGap
ParticleClosureProduct ParticleClosureRecover ParticleClosureRotate ParticleClosureTable
ParticleClosureOrbit ParticleClosureScalar ParticleClosureExact ParticleClosureNormalize
ParticleClosureSelect ParticleClosureFrame ParticleClosureReturn ParticleClosureModel
""".split()
NAMES = """
particle_closure_polar particle_closure_symmetry particle_closure_area particle_closure_move
particle_closure_shift particle_closure_gap particle_closure_product particle_closure_diagonal
particle_closure_unique particle_closure_scale particle_closure_rotate particle_closure_table
particle_closure_orbit particle_closure_scalar particle_closure_twice particle_closure_exact
particle_closure_turn particle_closure_four particle_closure_normalize particle_closure_select
particle_closure_frame particle_closure_return particle_closure_model
""".split()
PUBLIC = NS + "particle_closure_return"
MODEL = NS + "particle_closure_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleAreaReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered closure source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed closure claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream area sources changed")
    files["verification/particle-area/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleClosureModel\n" + src)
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

    # The test of composition leaves both the representative and multiplier open.
    # Separate its necessity from the calculation of the product on a cycle.
    selected = {"CyclicAxis", "particle_tripod_select", "particle_area_select",
                "particle_area_frame", "particle_closure_select", "particle_closure_frame",
                "particle_closure_return", "particle_closure_model"}
    measured = {"ColumnPair", "particle_tripod_orthogonal", "SplitMotion", "PartnerRead"}
    transport = {"particle_closure_product", "particle_closure_orbit", "particle_closure_rotate"}
    # SectionMove itself occurs upstream in particle_partner_input via particle_pull.
    # Exclude the new motion argument and its proof separately.
    require("SectionMove" not in {n.rsplit(".", 1)[-1]
            for n in data[NS + "particle_closure_symmetry"][3]}, "Added a motion to symmetry")
    for short, forbidden in {
        "particle_closure_symmetry": selected | measured | transport |
            {"particle_closure_shift", "CyclicMean", "particle_closure_move", "particle_area_order",
             "particle_area_sum", "particle_closure_table", "particle_area_compare"},
        "particle_closure_unique": selected | measured | transport | {"particle_closure_symmetry"},
        "particle_closure_gap": selected | measured | transport | {"AreaOutput", "PowerSpace"},
        "particle_closure_move": selected | measured | transport | {"CyclicMean"},
        "particle_closure_shift": selected | measured | transport |
            {"particle_closure_gap", "particle_area_square", "particle_area_order"},
        "particle_closure_product": selected | measured |
            {"particle_closure_symmetry", "particle_area_scale", "particle_closure_table",
             "particle_area_order", "particle_closure_rotate", "particle_closure_orbit"},
        "particle_closure_rotate": selected | measured | {"particle_closure_product"},
        "particle_closure_table": selected | measured | transport | {"particle_closure_gap"},
        "particle_closure_orbit": selected | measured | {"particle_area_compare", "particle_area_sum",
                                                          "particle_closure_normalize"},
        "particle_closure_exact": selected | measured | transport | {"particle_closure_normalize",
                                                                     "particle_closure_gap"},
        "particle_closure_normalize": selected | measured | transport | {"particle_closure_table"},
    }.items():
        require(not closure(short) & forbidden, "Imported a conclusion in " + short +
                " " + str(sorted(closure(short) & forbidden)))
    edges = {
        "particle_closure_polar": {"particle_section_single", "wa_unique", "wa_compat"},
        "particle_closure_symmetry": {"particle_closure_polar", "particle_area_total", "frame_separates"},
        "particle_closure_area": {"MotionGain", "aq_quad"},
        "particle_closure_move": {"SectionMove", "AreaOutput", "hs_action_linear"},
        "particle_closure_gap": {"residual_line", "particle_factor_six", "particle_reassociate"},
        "particle_closure_shift": {"particle_area_coords", "raq_cross", "frame_separates"},
        "particle_closure_product": {"particle_closure_move", "particle_closure_gap",
                                     "particle_factor_three", "hs_action_linear"},
        "particle_closure_diagonal": {"ri_double", "particle_power_gain", "rpow_step"},
        "particle_closure_unique": {"particle_closure_diagonal", "particle_tripod_equal", "ri_two_live"},
        "particle_closure_scale": {"wa_scale", "AreaOutput", "SectionScale"},
        "particle_closure_rotate": {"particle_closure_move", "hs_action_linear"},
        "particle_closure_table": {"particle_closure_symmetry", "particle_closure_unique",
                                   "particle_closure_scale", "particle_cyclic_mean"},
        "particle_closure_orbit": {"particle_closure_table", "particle_closure_shift", "particle_closure_area",
                                   "particle_closure_product", "particle_closure_rotate"},
        "particle_closure_scalar": {"particle_closure_polar", "area_scale_right", "frame_separates"},
        "particle_closure_twice": {"particle_closure_scale", "particle_closure_scalar", "particle_area_unique"},
        "particle_closure_exact": {"particle_closure_twice", "am_cancel", "roc_live"},
        "particle_closure_turn": {"particle_closure_twice", "particle_closure_gap"},
        "particle_closure_four": {"particle_closure_turn", "an_unique", "an_fixed"},
        "particle_closure_normalize": {"particle_closure_four", "particle_closure_exact", "am_inverse"},
        "particle_closure_select": {"particle_closure_normalize", "particle_closure_symmetry", "particle_area_total",
                                    "particle_tripod_form", "particle_closure_orbit"},
        "particle_closure_frame": {"particle_area_frame", "particle_cyclic_mixed", "particle_cyclic_mean",
                                   "particle_cyclic_unique", "particle_tripod_sum", "particle_closure_select"},
        "particle_closure_return": {"particle_closure_frame", "polar_select", "hs_member_rule",
                                   "particle_third_balance", "particle_factor_gap", "particle_center_roots"},
        "particle_closure_model": {"particle_closure_return", "polar_recover", "polar_closed"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_closure_return")
    require({"graph_line_witness", "thermal_reading", "thermal_projection_count",
             "particle_factor_complete", "particle_diagonal_exact", "particle_third_census",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_closure_model"} - reached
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
            "Changed area proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed closure proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the ordered products,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
