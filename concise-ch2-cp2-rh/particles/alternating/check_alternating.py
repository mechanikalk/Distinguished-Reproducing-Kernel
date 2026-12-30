"""Replay the area factor and the two simultaneous weights from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "coupling"))
import check_coupling as prior
from check_coupling import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-alternating"
MODULES = """
ParticleAlternatingArea ParticleAlternatingFactor ParticleAlternatingSwap
ParticleAlternatingLift ParticleAlternatingGain ParticleAlternatingCenter
ParticleAlternatingDetect ParticleAlternatingMix ParticleAlternatingOrder
ParticleAlternatingRatio ParticleAlternatingRead ParticleAlternatingPair
ParticleAlternatingClass ParticleAlternatingFrame ParticleAlternatingReturn
ParticleAlternatingModel
""".split()
NAMES = """
particle_alternating_area particle_alternating_phase particle_alternating_live
particle_alternating_factor particle_alternating_swap particle_alternating_swap_iff AreaProduct
particle_alternating_zero particle_alternating_injective particle_alternating_lift
particle_alternating_iff JointGain JointWeight particle_alternating_gain
particle_alternating_weight particle_alternating_scalar particle_alternating_force
particle_alternating_center particle_alternating_hit particle_alternating_detect
particle_alternating_single particle_alternating_mix particle_alternating_order
particle_alternating_order_unique particle_alternating_ratio particle_alternating_indices
particle_alternating_read particle_alternating_pair particle_alternating_class
particle_alternating_frame particle_alternating_return particle_alternating_model
""".split()
PUBLIC = NS + "particle_alternating_return"
MODEL = NS + "particle_alternating_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleCouplingReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered alternating source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed alternating claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream coupling sources changed")
    files["verification/particle-coupling/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleAlternatingModel\n" + src)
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

    # Test the gain, the blank diagonal and the reading independently.
    late = {"particle_alternating_pair", "particle_alternating_class",
            "particle_alternating_frame", "particle_alternating_return", "particle_alternating_model"}
    values = {"particle_alternating_read", "CensusGain", "ProductReading", "particle_coupling_basis"}
    for short, forbidden in {
        "AreaProduct": late | values | {"JointWeight", "JointGain", "PowerSpace", "Coupling"},
        "JointGain": late | values | {"AreaProduct", "JointWeight", "PlaneDet", "AxisWeight", "Coupling"},
        "JointWeight": late | values | {"AreaProduct", "PlaneDet", "AxisWeight", "Coupling"},
        "particle_alternating_force": late | values | {"Coupling", "particle_center_classify", "particle_center_force"},
        "particle_alternating_center": late | values | {"Coupling"},
        "particle_alternating_read": late | {"JointWeight", "AreaProduct", "Coupling"},
        "particle_alternating_order": late | values | {"JointWeight", "AreaProduct", "PlaneDet"},
        "particle_alternating_area": late | values | {"AreaProduct", "JointGain", "Coupling"},
        "particle_alternating_gain": late | values | {"JointWeight", "particle_alternating_detect"},
        "particle_alternating_detect": late | values | {"particle_alternating_mix"},
        "particle_alternating_swap": late | values | {"AreaProduct", "JointWeight", "JointGain"},
        "particle_alternating_lift": late | values | {"JointGain", "JointWeight"},
    }.items():
        require(not closure(short) & forbidden, "Imported a conclusion in " + short +
                " " + str(sorted(closure(short) & forbidden)))
    edges = {
        "AreaProduct": {"wa", "am_mul"},
        "JointGain": {"am_mul"},
        "JointWeight": {"JointGain", "TableAction", "AxisPhase", "rpow_at"},
        "particle_alternating_area": {"area_all", "hs_action_linear", "frame_phase", "frame_complete"},
        "particle_alternating_phase": {"particle_line_axis", "area_scale_right"},
        "particle_alternating_live": {"ah_anisotropic", "frame_complete"},
        "particle_alternating_factor": {"particle_coupling_expand", "wa_unique", "wa_scale", "wa_add"},
        "particle_alternating_swap": {"particle_section_rows", "an_fixed"},
        "particle_alternating_swap_iff": {"particle_alternating_swap", "particle_section_single"},
        "particle_alternating_zero": {"particle_primitive_label", "ap_zero"},
        "particle_alternating_injective": {"particle_alternating_zero", "particle_alternating_live", "am_cancel"},
        "particle_alternating_lift": {"particle_product_make", "particle_coupling_realize",
                                      "particle_alternating_factor", "wa_self", "wa_total"},
        "particle_alternating_iff": {"particle_coupling_hidden", "particle_alternating_factor",
                                     "particle_alternating_injective"},
        "particle_alternating_gain": {"particle_alternating_area", "particle_alternating_zero",
                                      "particle_alternating_live", "am_cancel", "aq_quad"},
        "particle_alternating_weight": {"particle_alternating_gain", "particle_alternating_phase",
                                        "rpow_succ", "rpow_unique"},
        "particle_alternating_scalar": {"wa_scale", "area_scale_right"},
        "particle_alternating_force": {"particle_alternating_scalar", "particle_alternating_gain",
                                       "particle_factor_unique", "particle_joint_scalar_gain"},
        "particle_alternating_center": {"particle_alternating_force", "particle_center_suffices"},
        "particle_alternating_hit": {"particle_alternating_live", "aq_live"},
        "particle_alternating_detect": {"particle_alternating_hit", "particle_alternating_gain",
                                        "particle_line_detect", "particle_line_domain", "particle_alternating_weight"},
        "particle_alternating_single": {"particle_phase_distinct", "particle_line_quarter", "particle_action_cancel"},
        "particle_alternating_mix": {"particle_alternating_gain", "particle_alternating_phase", "particle_power_gain"},
        "particle_alternating_order": {"particle_joint_scalar_gain", "am_compose", "rpow_succ"},
        "particle_alternating_order_unique": {"particle_alternating_order", "particle_phase_distinct"},
        "particle_alternating_ratio": {"particle_alternating_weight", "particle_line_ratio", "raq_cross"},
        "particle_alternating_indices": {"particle_alternating_detect", "particle_alternating_single"},
        "particle_alternating_read": {"particle_composition_select", "particle_composition_cubic",
                                      "particle_line_domain", "particle_composition_single"},
        "particle_alternating_pair": {"particle_alternating_ratio", "particle_alternating_lift",
                                      "particle_alternating_mix", "particle_coupling_two"},
        "particle_alternating_class": {"particle_alternating_pair", "particle_alternating_indices",
                                       "particle_alternating_iff", "particle_alternating_order_unique",
                                       "particle_alternating_swap_iff", "turn_exists"},
        "particle_alternating_frame": {"particle_coupling_basis", "particle_coupling_select",
                                       "particle_alternating_read", "particle_alternating_class",
                                       "particle_alternating_center"},
        "particle_alternating_return": {"polar_select", "hs_member_rule", "particle_factor_gap",
                                        "particle_four_atoms", "particle_alternating_frame",
                                        "particle_center_roots", "particle_third_balance"},
        "particle_alternating_model": {"particle_alternating_return", "polar_closed", "polar_recover"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_alternating_return")
    require({"graph_line_witness", "thermal_reading", "thermal_projection_count",
             "particle_factor_complete", "particle_diagonal_exact", "particle_third_census",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_alternating_model"} - reached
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
            "Changed coupling proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed alternating proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the two simultaneous weights,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
