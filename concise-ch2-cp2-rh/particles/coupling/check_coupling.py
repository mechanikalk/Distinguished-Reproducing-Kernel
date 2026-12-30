"""Replay the classification of two-input readings and their diagonal from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "center"))
import check_center as prior
from check_center import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-coupling"
MODULES = """
ParticleCouplingTest ParticleCouplingThree ParticleCouplingQuadratic ParticleCouplingOverlap
ParticleCouplingSelect ParticleCouplingCross ParticleCouplingSix ParticleCouplingShift
ParticleCouplingDiagonal ParticleCouplingLift ParticleCouplingWeight ParticleCouplingHidden
ParticleCouplingBasis ParticleCouplingScalar ParticleCouplingCompare ParticleCouplingRigid
ParticleCouplingMotion ParticleCouplingFrame ParticleCouplingReturn ParticleCouplingModel
""".split()
NAMES = """
Coupling particle_coupling_inverse particle_coupling_keep particle_coupling_read
particle_coupling_two particle_coupling_three particle_coupling_orders particle_coupling_linear
particle_coupling_quadratic particle_coupling_slice particle_coupling_overlap
particle_coupling_select CrossEvaluation particle_coupling_right particle_coupling_transpose
particle_coupling_realize particle_coupling_unique particle_coupling_expand
particle_coupling_six particle_coupling_shift_read particle_coupling_shift
particle_coupling_value particle_coupling_coeff particle_coupling_diagonal
particle_coupling_chart particle_coupling_recover particle_coupling_lift OuterReading
particle_coupling_outer particle_coupling_weight particle_coupling_hidden
particle_coupling_basis particle_coupling_scalar PreservesDiagonal particle_coupling_product
particle_coupling_compare particle_coupling_transport particle_coupling_rigid
particle_coupling_pull particle_coupling_exchange particle_coupling_swap
particle_coupling_distinct particle_coupling_frame particle_coupling_return
particle_coupling_model
""".split()
PUBLIC = NS + "particle_coupling_return"
MODEL = NS + "particle_coupling_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleCenterReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered coupling source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed coupling claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream center sources changed")
    files["verification/particle-center/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleCouplingModel\n" + src)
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

    # Keep the tests independent of the factorization and the coordinate census.
    late = {"particle_coupling_frame", "particle_coupling_return", "particle_coupling_model"}
    supplied = {"particle_coupling_basis", "CensusGain", "ProductReading", "particle_center_roots"}
    for short, forbidden in {
        "PreservesDiagonal": late | supplied | {"OuterReading", "CrossEvaluation", "NormAt",
                                                  "particle_coupling_scalar", "particle_coupling_rigid"},
        "particle_coupling_scalar": late | supplied | {"PreservesDiagonal", "OuterReading"},
        "Coupling": late | supplied | {"CrossEvaluation", "OuterReading", "AxisWeight", "SectionChart",
                                      "MotionGain", "hs_cube", "particle_coupling_select"},
        "particle_coupling_orders": late | supplied | {"Coupling", "particle_coupling_three"},
        "particle_coupling_select": late | supplied | {"CrossEvaluation", "OuterReading",
                                                       "particle_coupling_six", "particle_coupling_three"},
        "particle_coupling_basis": late | {"Coupling", "particle_coupling_select", "OuterReading"},
        "particle_coupling_weight": late | supplied | {"CrossEvaluation", "particle_coupling_six"},
        "particle_coupling_three": late | supplied | {"Coupling", "CrossEvaluation"},
        "particle_coupling_overlap": late | supplied | {"Coupling", "particle_coupling_lift"},
        "particle_coupling_lift": late | supplied | {"particle_coupling_overlap", "OuterReading"},
        "particle_coupling_six": late | supplied | {"particle_coupling_lift", "OuterReading"},
    }.items():
        require(not closure(short) & forbidden, "Imported a conclusion in " + short +
                " " + str(sorted(closure(short) & forbidden)))
    edges = {
        "Coupling": {"SectionSpan", "SectionProduct", "TableAction", "PowerSpace", "SectionMove"},
        "particle_coupling_inverse": {"particle_joint_scalar_gain", "am_assoc"},
        "particle_coupling_keep": {"particle_joint_scalar_gain", "rpow_succ", "am_assoc"},
        "particle_coupling_orders": {"particle_dilate_law", "particle_ray_scale", "particle_law_unique",
                                     "particle_joint_scalar_gain", "particle_ray_same"},
        "particle_coupling_select": {"particle_square_exact", "particle_coupling_inverse",
                                     "particle_coupling_quadratic", "particle_coupling_keep"},
        "particle_coupling_two": {"particle_block_complete", "particle_block_realize", "particle_fit_same"},
        "particle_coupling_three": {"particle_block_realize", "particle_block_complete",
                                    "particle_fit_same", "ap_coordinates"},
        "particle_coupling_overlap": {"particle_factor_divide", "particle_product_make",
                                      "particle_coupling_slice", "raq_cross"},
        "particle_coupling_basis": {"particle_center_classify", "particle_trace_lines",
                                    "particle_composition_select", "particle_composition_gain",
                                    "particle_factor_complete", "particle_line_products"},
        "particle_coupling_realize": {"particle_coupling_right", "particle_coupling_transpose",
                                      "particle_primitive_basis"},
        "particle_coupling_unique": {"particle_coupling_two", "particle_section_aligned"},
        "particle_coupling_six": {"particle_coupling_three", "particle_coupling_realize",
                                  "particle_coupling_unique"},
        "particle_coupling_weight": {"particle_coupling_outer", "particle_line_ratio"},
        "particle_coupling_outer": {"particle_line_scale", "particle_power_space"},
        "particle_coupling_shift": {"particle_coupling_shift_read", "particle_block_realize"},
        "particle_coupling_coeff": {"particle_coupling_shift", "particle_coupling_value",
                                    "particle_chart_add", "particle_block_chart"},
        "particle_coupling_diagonal": {"particle_coupling_coeff", "particle_block_complete"},
        "particle_coupling_recover": {"particle_coupling_diagonal", "particle_coupling_unique",
                                      "particle_chart_unique", "particle_coupling_chart"},
        "particle_coupling_lift": {"particle_coupling_recover", "particle_coupling_realize",
                                   "particle_coupling_coeff", "particle_block_realize"},
        "particle_coupling_hidden": {"particle_coupling_overlap", "particle_coupling_expand", "raq_cross"},
        "PreservesDiagonal": {"Coupling", "Iff"},
        "particle_coupling_compare": {"particle_coupling_outer", "particle_coupling_product"},
        "particle_coupling_scalar": {"particle_center_axis", "particle_orbit_product_zero",
                                     "particle_factor_unique", "am_cancel"},
        "particle_coupling_rigid": {"particle_coupling_compare", "particle_coupling_scalar",
                                    "particle_coupling_transport", "hs_phase_central"},
        "particle_coupling_pull": {"particle_space_pull", "particle_power_space"},
        "particle_coupling_swap": {"particle_primitive_swap", "particle_coupling_exchange", "ap_linear"},
        "particle_coupling_frame": {"particle_coupling_pull", "particle_coupling_swap",
                                    "particle_coupling_hidden", "particle_coupling_rigid","particle_coupling_basis", "particle_coupling_select",
                                    "particle_coupling_lift", "particle_coupling_overlap",
                                    "particle_coupling_weight", "particle_coupling_six",
                                    "particle_coupling_expand", "particle_coupling_distinct"},
        "particle_coupling_return": {"polar_select", "hs_member_rule", "particle_factor_gap",
                                     "particle_four_atoms", "particle_coupling_frame",
                                     "particle_center_roots", "particle_third_balance"},
        "particle_coupling_model": {"particle_coupling_return", "polar_closed", "polar_recover"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_coupling_return")
    require({"graph_line_witness", "thermal_reading", "thermal_projection_count",
             "particle_factor_complete", "particle_diagonal_exact", "particle_third_census",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_coupling_model"} - reached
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
            "Changed center proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed coupling proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the two-input classification,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
