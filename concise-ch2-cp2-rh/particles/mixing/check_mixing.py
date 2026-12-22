"""Replay the two row spaces and their mixing from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "shared"))
import check_shared as prior
from check_shared import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-mixing"
MODULES = """
ParticleMixingColumn ParticleMixingBasis ParticleMixingThirds ParticleMixingTurn
ParticleMixingPull ParticleMixingRows ParticleMixingDiagonal ParticleMixingCommute
ParticleMixingMeasured ParticleMixingOpposite ParticleMixingCycle ParticleMixingSix
ParticleMixingCapture ParticleMixingSelect ParticleMixingFrame ParticleMixingReturn
ParticleMixingModel
""".split()
NAMES = """
particle_mixing_column particle_mixing_chart particle_mixing_basis particle_mixing_thirds
particle_mixing_gains particle_mixing_chain particle_mixing_turn particle_mixing_pull particle_mixing_signs
particle_mixing_axes particle_mixing_compensate particle_mixing_rows particle_mixing_commute
particle_mixing_measured particle_mixing_separate particle_mixing_opposite particle_mixing_cycle
particle_mixing_six particle_mixing_capture particle_mixing_select particle_mixing_frame
particle_mixing_return particle_mixing_model
""".split()
PUBLIC = NS + "particle_mixing_return"
MODEL = NS + "particle_mixing_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleSharedReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered mixing source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed mixing claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream shared sources changed")
    files["verification/particle-shared/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleMixingModel\n" + src)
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

    # Keep the interpolation proof independent of the thirds. The
    # necessity argument must not depend on constructing a mixture.
    final = {"particle_mixing_return", "particle_mixing_model", "particle_mixing_frame"}
    selection = {"particle_shared_return", "particle_shared_model", "particle_mean_frame",
                 "particle_mean_equation", "particle_mean_graph", "particle_shared_six",
                 "particle_shared_frame", "particle_mean_witness", "particle_rephase_frame"}
    for name, forbidden in {
        "column": {"CyclicMean", "SectionChart", "particle_mixing_thirds"},
        "chart": {"CyclicMean", "particle_mixing_thirds", "particle_mixing_basis"},
        "basis": {"CyclicMean", "particle_mixing_thirds", "particle_mixing_measured"},
        "thirds": {"particle_mixing_basis", "particle_third_balance", "CyclicMean"},
        "chain": {"particle_turns_chain", "particle_mixing_turn"},
        "turn": {"particle_mixing_select", "particle_mixing_capture", "particle_mixing_thirds"},
        "pull": {"particle_mixing_basis", "particle_mixing_turn", "particle_mixing_measured"},
        "signs": {"particle_mixing_thirds", "particle_mixing_turn", "particle_mixing_pull"},
        "axes": {"particle_mixing_compensate", "particle_mixing_rows", "CyclicMean"},
        "compensate": {"particle_mixing_axes", "particle_shared_gain", "CyclicMean"},
        "rows": {"particle_mixing_basis", "particle_mixing_commute", "particle_mixing_capture"},
        "commute": {"particle_mixing_rows", "particle_mixing_axes", "particle_mixing_turn"},
        "measured": {"particle_mixing_thirds", "particle_mixing_basis", "particle_mixing_turn"},
        "opposite": {"particle_mixing_measured", "particle_mixing_separate", "particle_mixing_cycle"},
        "cycle": {"particle_mixing_select", "particle_mixing_thirds", "particle_mixing_turn"},
        "six": {"particle_mixing_basis", "particle_mixing_thirds", "particle_mixing_cycle"},
        "capture": {"particle_mixing_thirds", "particle_mixing_measured", "particle_mixing_turn"},
        "select": {"particle_mixing_capture", "particle_mixing_cycle", "particle_mixing_turn"},
    }.items():
        unexpected = closure("particle_mixing_" + name) & (final | selection | forbidden)
        require(not unexpected, "Imported conclusion at " + name + " " + str(sorted(unexpected)))
    edges = {
        "particle_mixing_column": {"particle_blend_scale", "particle_blend_swap", "an_swap"},
        "particle_mixing_chart": {"particle_mixing_column", "particle_cyclic_read", "particle_chart_scale",
                                  "particle_chart_add", "particle_power_space"},
        "particle_mixing_basis": {"particle_mixing_chart", "particle_block_complete", "particle_block_realize",
                                  "ap_divide", "particle_chart_unique", "particle_coupling_chart", "am_cancel"},
        "particle_mixing_thirds": {"az_rotate", "ad_right", "sign_mul"},
        "particle_mixing_gains": {"particle_frame_at", "ap_coordinates", "ap_unique"},
        "particle_mixing_chain": {"particle_span", "am_compose"},
        "particle_mixing_turn": {"particle_mixing_gains", "particle_mixing_chain", "particle_transverse", "particle_line_motion",
                                 "an_order_two", "particle_factor_unique", "frame_separates"},
        "particle_mixing_pull": {"particle_dilate", "particle_space_pull", "particle_coupling_chart"},
        "particle_mixing_signs": {"aq_quad", "particle_reassociate", "sign_unit"},
        "particle_mixing_axes": {"particle_shared_gain", "particle_center_axis", "particle_primitive_perp",
                                 "hs_action_linear", "ah_anisotropic"},
        "particle_mixing_compensate": {"particle_power_space", "aq_quad", "particle_reassociate"},
        "particle_mixing_rows": {"particle_mixing_axes", "particle_mixing_compensate", "particle_shared_gain",
                                 "particle_shared_scalar", "particle_joint_scalar_gain", "particle_action_cancel"},
        "particle_mixing_commute": {"particle_factor_unique", "particle_factor_scale", "particle_square_motion",
                                    "particle_mixing_chain", "action_chain", "aq_comm"},
        "particle_mixing_measured": {"particle_mixing_chart", "particle_block_realize", "particle_blend_same"},
        "particle_mixing_separate": {"particle_shared_ratio", "sign_unit", "an_not_two"},
        "particle_mixing_opposite": {"particle_chart_unique", "particle_blend_move", "ac_star_product",
                                     "particle_rephase_negative"},
        "particle_mixing_cycle": {"particle_shared_fit", "particle_rephase_fit", "particle_mixing_basis",
                                  "particle_mixing_measured", "particle_mixing_opposite", "particle_mixing_pull",
                                  "particle_mixing_signs", "particle_mixing_separate"},
        "particle_mixing_six": {"particle_coupling_realize", "particle_coupling_unique"},
        "particle_mixing_capture": {"particle_shared_fit", "particle_shared_gain", "particle_chart_scale",
                                    "particle_dilate", "particle_chart_unique", "particle_action_cancel"},
        "particle_mixing_select": {"particle_line_motion", "particle_mixing_gains", "particle_factor_unique",
                                   "particle_shared_scalar", "particle_center_suffices", "an_order_two"},
        "particle_mixing_frame": {"particle_mean_frame", "particle_cyclic_mixed", "particle_cyclic_synthesis",
                                  "particle_cyclic_seed", "particle_cyclic_unique", "particle_cyclic_rotate",
                                  "particle_center_classify", "particle_coupling_shift", "particle_coupling_select",
                                  "particle_mixing_rows", "particle_mixing_commute", "particle_mixing_turn",
                                  "particle_mixing_thirds", "particle_mixing_cycle", "particle_mixing_capture",
                                  "particle_mixing_select", "particle_mixing_six"},
        "particle_mixing_return": {"polar_select", "hs_member_rule", "particle_mixing_frame",
                                   "particle_third_balance", "particle_factor_gap", "particle_center_roots"},
        "particle_mixing_model": {"particle_mixing_return", "polar_recover", "polar_closed"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_mixing_return")
    require({"graph_line_witness", "thermal_reading", "thermal_projection_count",
             "particle_factor_complete", "particle_diagonal_exact", "particle_third_census",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_mixing_model"} - reached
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
            "Changed shared proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed mixing proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the two row spaces and their mixing,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
