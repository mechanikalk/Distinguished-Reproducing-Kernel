"""Replay the product, exchange and quarter-turn tests from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "operators"))
import check_operators as prior
from check_operators import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-grading"
MODULES = """
ParticleProductRule ParticlePhaseGrade ParticleAffineFlux ParticleAffineMode ParticleGradeValue
ParticleProductGrade ParticleGradeSpace ParticleGradeSelection ParticleHalfGrade
ParticleGradeAdjoint ParticleGradePhase ParticleGradeBranches ParticleGradeParity
ParticleGradingReturn ParticleGradingModel
""".split()
NAMES = """
ProductRule particle_product_read particle_product_unit particle_product_steps
particle_phase_values particle_phase_distinct particle_gain_space particle_phase_grade
particle_flux_stop particle_affine_flux particle_half_step particle_affine_coordinates
particle_affine_mode particle_half_mode particle_grade_blank particle_grade_value
particle_product_grade particle_product_iff OperatorGain particle_multiplier_space
particle_multiplier_at particle_multiplier_grade ExchangeReading ChangesSection
particle_grade_normal particle_grade_selection particle_grade_change particle_grade_changing
particle_grade_step particle_grade_double particle_grade_spectrum particle_grade_star_mul
particle_grade_columns particle_grade_adjoint particle_phase_live particle_grade_phase
particle_grade_table particle_grade_branches particle_grade_primitive particle_grade_parity
particle_grading_return particle_grading_model
""".split()
PUBLIC = NS + "particle_grading_return"
MODEL = NS + "particle_grading_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleOperatorReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered grading source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed grading claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream operator sources changed")
    files["verification/particle-operators/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleGradingModel\n" + src)
    (stage / "roots").write_text("\n".join(ROOTS))
    (stage / "groups").write_text("\n".join(n + " " + NS + n for n in NAMES))
    return check


def replay(prepared=False):
    base = sections.thermal.setup()
    before = hashes()
    for name in [*sections.GEOMETRY, "RHZonalSymbol"]:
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

    # Test the definitions separately. The operator gain does not contain
    # a phase or order. The unnormalized measurement does not use the
    # answer, a product rule or a condition on the initial value.
    measured = {"ExchangeMode", "ExchangeReading", "OperatorMode", "ZLabel", "SectorCensus"}
    grading = {"SectionPower", "SectionOrder", "PowerSpace", "SectionGain", "OperatorGain"}
    for name in ("ChangesSection", "ProductRule", "OperatorGain"):
        require(not closure(name) & (measured | (grading - {name}) |
                                      {"WeightedSections", "OperatorRead", "DegreeRow"}),
                "Assumed eigenvalues or response in " + name)
    require(not closure("ExchangeReading") & {"WeightedSections", "OperatorMode", "ProductRule",
                                              "ChangesSection", "OperatorGain", "ZLabel", "SectorCensus"},
            "Circular exchange test")
    require(not closure("particle_phase_grade") & (measured | {"OperatorGain", "ProductRule"}),
            "Circular phase test")
    require(not closure("particle_product_iff") & (measured | {"OperatorGain", "ChangesSection"}),
            "Circular product test")
    require(not closure("particle_affine_mode") & {"ProductRule", "OperatorMode", "OperatorGain",
                                                   "particle_exchange_spectrum", "particle_labels"},
            "Assumed selection in the affine calculation")
    edges = {
        "particle_product_unit": {"ac_unit", "particle_product_read", "particle_four_atoms"},
        "particle_product_steps": {"particle_column_products", "particle_product_read", "az_difference"},
        "particle_grade_blank": {"particle_weighted_read", "am_zero"},
        "particle_grade_value": {"particle_grade_blank", "particle_weighted_scalar", "particle_spectrum"},
        "particle_product_grade": {"particle_atoms", "particle_product_power", "particle_grade_value"},
        "particle_product_iff": {"particle_product_unit", "particle_product_steps", "particle_product_grade"},
        "particle_phase_values": {"turn_star", "an_no_real_root"},
        "particle_phase_distinct": {"particle_phase_values", "particle_spectrum"},
        "particle_gain_space": {"hs_action_linear", "section_pull"},
        "particle_phase_grade": {"particle_phase_distinct", "particle_sector_inclusion", "particle_gain_space"},
        "particle_flux_stop": {"zflux_iff", "am_zero"},
        "particle_affine_flux": {"particle_flux_stop", "particle_flux_blank"},
        "particle_half_step": {"particle_merge", "raq_medial", "am_cancel"},
        "particle_affine_coordinates": {"particle_increments", "am_zero"},
        "particle_affine_mode": {"particle_exchange_normal", "particle_mode_unit",
                                 "particle_affine_coordinates", "particle_affine_flux"},
        "particle_half_mode": {"particle_affine_mode", "particle_half_step", "particle_increments"},
        "particle_grade_normal": {"particle_operator_tomography", "particle_product_unit"},
        "particle_grade_selection": {"particle_grade_normal", "particle_affine_mode", "particle_product_iff"},
        "particle_grade_change": {"particle_affine_mode", "particle_column_products", "particle_blend_ray"},
        "particle_grade_changing": {"particle_grade_selection", "particle_grade_change"},
        "particle_grade_branches": {"particle_grade_changing", "particle_operator_labels",
                                    "particle_operator_distinct", "particle_grade_change"},
        "particle_grade_primitive": {"particle_operator_primitive", "particle_operator_distinct"},
        "particle_multiplier_at": {"particle_grade_value", "particle_action_cancel"},
        "particle_multiplier_grade": {"particle_multiplier_space", "particle_sector_inclusion",
                                     "particle_multiplier_at", "particle_grade_value"},
        "particle_grade_double": {"ri_double", "raq_medial", "am_cancel"},
        "particle_grade_spectrum": {"particle_grade_double", "particle_grade_step", "particle_multiplier_grade",
                                    "particle_half_mode", "particle_space_live"},
        "particle_grade_star_mul": {"am_anti", "aq_comm"},
        "particle_grade_columns": {"particle_grade_star_mul", "aq_star", "particle_column_law",
                                   "particle_weighted_read", "ap_star_add"},
        "particle_grade_adjoint": {"particle_grade_columns", "particle_half_mode", "ro_difference"},
        "particle_grade_parity": {"particle_phase_values", "particle_spectrum", "am_star_congr"},
        "particle_phase_live": {"particle_space_live", "particle_gain_space", "particle_action_cancel"},
        "particle_grade_phase": {"particle_grade_spectrum", "particle_phase_grade"},
        "particle_grade_table": {"particle_grade_phase", "particle_half_mode", "particle_phase_values"},
        "particle_grading_return": {"polar_select", "hs_member_rule", "particle_grade_branches",
                                    "particle_grade_parity", "particle_phase_live", "particle_grade_table",
                                    "particle_grade_adjoint", "particle_grade_primitive",
                                    "particle_transfer_test", "particle_report_rates"},
        "particle_grading_model": {"polar_closed", "polar_recover", "particle_grading_return"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_grading_return")
    require({"graph_line_witness", "graph_null_line", "thermal_reading", "thermal_projection_count",
             "particle_transfer_critical", "particle_exchange_mode", "particle_rectangle",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_grading_model"} - reached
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
            "Changed operator proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed grading proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the product and phase grading,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
