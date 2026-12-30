"""Replay unit stabilizer lines and complementary reports from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "partners"))
import check_partners as prior
from check_partners import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-lines"
MODULES = """
ParticleLineMotion ParticleLineChart ParticleLineAxis ParticleLineLive ParticleLinePartner
ParticleLineRead ParticleLineTurn ParticleLineDetect ParticleLineReports ParticleLineRatio
ParticleLineComplement ParticleLineJoint ParticleLineMirror ParticleLineProducts ParticleLineAdd
ParticleLineBasis ParticleLineTen ParticleLineDomain ParticleLineReturn ParticleLineModel
""".split()
NAMES = """
particle_line_motion particle_line_phase_unique particle_line_chart AxisPhase particle_line_axis
particle_line_live particle_line_partner particle_line_partner_gain MotionGain UnitLine
AxisWeight particle_line_phase particle_line_realize particle_line_coeff particle_line_turn
particle_line_quarter particle_line_support particle_line_detect particle_line_equiv
particle_line_unique particle_line_reports particle_line_ratio particle_line_scale
particle_line_complement particle_line_gap particle_line_balance particle_line_measure
particle_line_joint particle_line_pair particle_line_fixed particle_line_mirror
particle_line_products particle_line_add particle_line_unit_product particle_line_basis
particle_line_constant particle_line_ten particle_line_domain particle_line_return
particle_line_model
""".split()
PUBLIC = NS + "particle_line_return"
MODEL = NS + "particle_line_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticlePartnerReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered lines source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed lines claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream partners sources changed")
    files["verification/particle-partners/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleLineModel\n" + src)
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

    # The two observations precede the comparison with thermal reports.
    hidden = {"SectionOrder", "SectionPower", "Turn", "ShellProjection", "SectionRatio", "FramePoint",
              "ReverseReading", "PairResolution", "PlaneFrame", "SectionSpan", "OperatorGain", "PartnerRead"}
    for name in ("MotionGain", "UnitLine", "AxisWeight", "AxisPhase"):
        require(not closure(name) & hidden, "Assumed a line classification in " + name)
    require(not closure("UnitLine") & {"AxisWeight", "AxisPhase", "rpow_at", "rc_count"},
            "Unit stabilizer assumed a power response")
    require(not closure("AxisPhase") & {"MotionGain", "AxisWeight", "UnitLine", "NormAt"},
            "Phase test assumed its classification")
    require(not closure("particle_line_domain") & {"AxisWeight", "UnitLine", "PartnerRead"},
            "Thermal index enumeration assumed a state list")
    require(not closure("particle_line_products") & {"AxisWeight", "UnitLine", "particle_line_ten"},
            "Product witnesses assumed their measured weights")
    require(not closure("particle_line_pair") & {"particle_line_ten", "particle_line_mirror",
                "particle_line_domain", "particle_line_products", "particle_line_fixed"},
            "Response classification used the enumerated examples")
    require(not closure("particle_line_partner") & {"AxisWeight", "PartnerRead", "MotionGain"},
            "Point identity assumed the section response")
    require(not closure("particle_line_balance") & {"AxisWeight", "PartnerRead", "MotionGain"},
            "Balance assumed the line classification")
    edges = {
        "particle_line_motion": {"hs_action_linear", "frame_phase", "particle_primitive_basis", "am_compose"},
        "particle_line_phase_unique": {"particle_frame_unique", "am_one_right"},
        "particle_line_axis": {"particle_line_motion", "particle_action_cancel", "particle_primitive_perp"},
        "particle_line_chart": {"particle_space_pull", "particle_chart_unique", "particle_chart_complete",
                                "particle_ray_scale", "particle_dilate", "particle_chart_scale"},
        "particle_line_live": {"particle_space_blank", "particle_space_test", "particle_chart_unique", "ro_cases"},
        "particle_line_partner": {"particle_reverse_pin", "particle_reverse_phase", "particle_line_axis"},
        "particle_line_partner_gain": {"particle_line_partner", "particle_partner_onto",
                                       "particle_power_gain", "ac_star_product"},
        "particle_line_phase": {"particle_line_motion", "particle_line_axis", "particle_line_phase_unique"},
        "particle_line_realize": {"particle_transverse", "particle_line_axis"},
        "particle_line_coeff": {"particle_line_chart", "particle_line_axis", "particle_action_cancel", "rpow_succ"},
        "particle_line_turn": {"particle_phase_distinct", "particle_spectrum", "particle_line_coeff"},
        "particle_line_quarter": {"particle_line_realize", "turn_star"},
        "particle_line_support": {"particle_line_quarter", "particle_line_turn", "particle_line_coeff", "turn_exists"},
        "particle_line_detect": {"particle_line_turn", "particle_line_support", "particle_line_live",
                                 "particle_slot_index", "particle_line_coeff"},
        "particle_line_equiv": {"particle_line_detect", "particle_line_phase", "particle_line_quarter"},
        "particle_line_unique": {"particle_line_support", "particle_line_live"},
        "particle_line_reports": {"particle_slot_iff", "thermal_projection_count", "particle_line_live",
                                  "particle_line_unique", "particle_line_equiv", "particle_line_support"},
        "particle_line_ratio": {"particle_line_support", "particle_line_live", "particle_slot_scale",
                                "particle_chart_complete", "particle_action_cancel", "ap_divide"},
        "particle_line_scale": {"particle_span", "particle_reassociate", "am_compose"},
        "particle_line_complement": {"particle_line_partner_gain", "particle_partner_norm", "rpow_add"},
        "particle_line_gap": {"thermal_projection_count", "particle_order_range"},
        "particle_line_balance": {"raq_medial", "ri_half_unique"},
        "particle_line_measure": {"particle_phase_live", "particle_phase_grade", "particle_line_detect"},
        "particle_line_joint": {"particle_line_measure", "particle_phase_grade"},
        "particle_line_pair": {"particle_line_measure", "particle_line_ratio", "particle_line_reports",
                               "particle_line_turn", "particle_power_gain"},
        "particle_line_fixed": {"particle_line_complement", "particle_line_ratio", "particle_partner_sign",
                                "particle_reverse_exists", "particle_partner_odd", "ri_half_unique"},
        "particle_line_mirror": {"particle_line_fixed", "particle_line_balance", "particle_line_gap",
                                 "particle_line_unique", "particle_line_scale", "particle_line_complement",
                                 "particle_line_ratio", "particle_partner_preserve"},
        "particle_line_products": {"particle_second_basis", "particle_third_basis", "particle_plane_terms",
                                   "particle_frame_at", "ap_coordinates", "particle_section_single"},
        "particle_line_add": {"particle_product_power", "aq_quad", "rpow_add"},
        "particle_line_unit_product": {"particle_section_rows", "particle_span", "am_congr"},
        "particle_line_basis": {"particle_primitive_label", "particle_line_complement", "particle_partner_resolution",
                                "particle_resolution_labels", "hs_action_linear", "ap_coordinates"},
        "particle_line_constant": {"particle_column", "ap_null", "ac_unit"},
        "particle_line_ten": {"particle_line_add", "particle_line_basis", "particle_line_products",
                              "particle_line_constant", "particle_line_unit_product"},
        "particle_line_domain": {"particle_slot_index", "thermal_projection_count", "thermal_projection_iff",
                                 "particle_spectrum", "particle_order_range"},
        "particle_line_return": {"polar_select", "hs_member_rule", "particle_transfer_critical",
                                 "thermal_census_shape", "particle_rectangle", "particle_contrast_selection",
                                 "particle_contrast_mode", "particle_grade_spectrum", "particle_line_domain",
                                 "particle_line_joint", "particle_line_pair", "particle_line_ten",
                                 "particle_line_mirror", "particle_line_reports", "particle_line_equiv",
                                 "particle_reverse_exists", "particle_calibration", "particle_primitive_critical"},
        "particle_line_model": {"polar_closed", "polar_recover", "particle_line_return"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_line_return")
    require({"graph_line_witness", "graph_null_line", "thermal_reading", "thermal_projection_count",
             "particle_transfer_critical", "particle_exchange_mode", "particle_rectangle",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_line_model"} - reached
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
            "Changed partners proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed lines proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the joint section lines and thermal reports,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
