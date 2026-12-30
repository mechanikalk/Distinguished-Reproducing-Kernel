"""Replay quadratic selection and simultaneous completion from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "orbits"))
import check_orbits as prior
from check_orbits import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-products"
MODULES = """
ParticleProductTilt ParticleProductMake ParticleProductLabels ParticleProductFrame
ParticleProductAdditive ParticleProductLive ParticleProductMotion ParticleProductCommon
ParticleProductSplit ParticleProductClass ParticleProductAxis ParticleProductPull
ParticleProductSame ParticleProductDual ParticleProductReverse ParticleProductThermal
ParticleProductRecover ParticleProductLine ParticleProductUnique ParticleProductWitness
ParticleProductRoot ParticleProductUnit ParticleProductZero ParticleProductSelection
ParticleProductTurn ParticleProductEven ParticleProductSingle ParticleProductTwo
ParticleProductStable ParticleProductReturn ParticleProductModel
""".split()
NAMES = """
particle_product_tilt particle_product_make particle_product_pair particle_product_phase
particle_product_nonzero particle_product_frame particle_product_additive particle_product_live
particle_product_motion particle_product_common particle_product_split particle_product_class
particle_product_axis particle_product_pull particle_product_same particle_product_dual
particle_product_reverse particle_product_thermal particle_product_recover particle_product_line
particle_product_unique particle_product_witness particle_product_root
particle_product_unit_label particle_product_zero particle_product_selection
particle_product_gain KeepsPartnerLine particle_product_turn particle_product_double
particle_product_even particle_product_flat particle_product_single particle_product_suffices
particle_product_two particle_product_stable particle_product_return particle_product_model
""".split()
PUBLIC = NS + "particle_product_return"
MODEL = NS + "particle_product_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleOrbitReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered product source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed product claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream orbit sources changed")
    files["verification/particle-orbits/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleProductModel\n" + src)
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

    require(not closure("KeepsPartnerLine") & {"FrameZeros", "AxisWeight", "PowerSpace", "OperatorGain",
            "SectionOrder", "SectionProduct", "PairResolution", "ShellProjection", "ResolvedLine", "Turn"},
            "Partner observation assumes its classification")
    # Keep independent derivations disjoint until the actual comparison.
    for short, forbidden in {
        "root": {"SectionProduct", "PartnerRead", "PairResolution", "FrameZeros", "AxisWeight"},
        "unit_label": {"SectionProduct", "PartnerRead", "PairResolution", "FrameZeros", "AxisWeight"},
        "zero": {"PartnerRead", "FrameZeros", "PairResolution", "ResolvedLine", "SectionProduct"},
        "turn": {"SectionOrder", "FrameZeros", "ResolvedLine", "PairResolution", "OperatorGain"},
        "make": {"LineAt", "PartnerRead", "PairResolution", "FrameZeros", "ResolvedLine"},
        "tilt": {"PairResolution", "SectionProduct", "FrameZeros", "SectionRatio"},
        "axis": {"PairResolution", "SectionProduct", "FrameZeros", "ResolvedLine", "PartnerRead"},
        "frame": {"particle_product_additive", "ResolvedLine", "AxisWeight"},
        "additive": {"particle_product_frame", "ResolvedLine", "AxisWeight"},
        "reverse": {"particle_product_make", "particle_product_class", "particle_product_thermal",
                    "particle_product_recover", "particle_product_witness", "ResolvedLine"},
        "thermal": {"particle_product_reverse", "particle_product_witness", "particle_product_recover"},
        "recover": {"particle_product_reverse", "particle_product_thermal", "particle_product_witness"},
        "class": {"particle_product_witness", "particle_product_reverse", "particle_product_recover"},
    }.items():
        require(not closure("particle_product_" + short) & forbidden,
                "Imported a conclusion in " + short)
    edges = {
        "particle_product_tilt": {"turn_exists", "turn_star", "az_expand", "am_inverse", "aq_quad",
                                  "particle_frame_make", "ap_formula"},
        "particle_product_make": {"particle_primitive_label", "particle_block_realize", "particle_frame_pair",
                                  "particle_merge", "aq_quad"},
        "particle_product_pair": {"particle_resolution_labels", "particle_label_unique"},
        "particle_product_phase": {"frame_phase", "aq_second"},
        "particle_product_nonzero": {"am_zero", "am_one_live"},
        "particle_product_frame": {"particle_product_pair", "frame_phase", "frame_separates"},
        "particle_product_additive": {"particle_product_phase", "frame_complete", "particle_product_nonzero",
                                      "ap_add"},
        "particle_product_live": {"ap_add", "ro_cases"},
        "particle_product_motion": {"particle_primitive_move", "particle_product_pair",
                                    "particle_product_phase"},
        "particle_product_common": {"particle_power_gain", "particle_product_live", "aq_quad"},
        "particle_product_split": {"particle_orbit_split", "particle_orbit_class", "particle_orbit_additive",
                                   "particle_orbit_square"},
        "particle_product_class": {"particle_product_frame", "particle_product_additive",
                                   "particle_product_motion", "particle_product_common",
                                   "particle_product_split"},
        "particle_product_axis": {"particle_block_complete", "particle_blend_same", "particle_block_chart",
                                  "particle_line_support"},
        "particle_product_pull": {"particle_space_pull", "particle_product_axis"},
        "particle_product_same": {"particle_product_pull", "frame_action", "particle_line_ratio"},
        "particle_product_dual": {"particle_reverse_frame", "frame_phase", "aq_star_zero"},
        "particle_product_reverse": {"particle_partner_preserve", "particle_partner_ratio",
                                     "particle_product_dual", "particle_product_same",
                                     "particle_reverse_frame", "particle_partner_double",
                                     "particle_partner_sign"},
        "particle_product_thermal": {"particle_product_pull", "particle_orbit_motion",
                                     "particle_line_reports", "particle_line_ratio", "particle_orbit_zeros",
                                     "particle_product_frame", "ri_half_unique"},
        "particle_product_recover": {"particle_product_make", "particle_product_same",
                                     "particle_product_class", "particle_orbit_zeros"},
        "particle_product_line": {"particle_product_class", "particle_orbit_product_zero",
                                  "particle_product_reverse"},
        "particle_product_unique": {"particle_product_make", "particle_section_rows"},
        "particle_product_witness": {"particle_product_line", "particle_product_tilt",
                                     "particle_product_unique", "particle_line_basis", "frame_complete"},
        "particle_product_root": {"rr_root", "ap_divide", "ri_double", "az_expand", "ad_right"},
        "particle_product_unit_label": {"ro_diag", "ah_anisotropic", "ro_quot", "aq_norm"},
        "particle_product_zero": {"particle_product_root", "particle_product_unit_label", "particle_block_complete",
                                  "particle_ray_same", "particle_block_chart"},
        "particle_product_selection": {"particle_product_zero",
                                       "particle_product_recover", "particle_product_thermal",
                                       "particle_product_reverse", "particle_partner_unique",
                                       "particle_orbit_preserve"},
        "particle_product_gain": {"am_move"},
        "KeepsPartnerLine": {"ReverseReading", "PartnerRead", "SectionRatio", "SectionSpan"},
        "particle_product_turn": {"particle_partner_onto", "particle_partner_live",
                                  "am_cancel", "ap_divide"},
        "particle_product_double": {"particle_product_turn", "particle_phase_grade", "particle_partner_odd",
                                  "particle_product_zero", "particle_product_reverse"},
        "particle_product_flat": {"particle_block_complete", "ap_divide"},
        "particle_product_even": {"particle_product_double", "particle_reverse_phase", "turn_exists"},
        "particle_product_single": {"particle_product_even", "particle_partner_parity", "particle_product_zero"},
        "particle_product_suffices": {"particle_product_flat", "particle_product_selection"},
        "particle_product_two": {"particle_reverse_phase", "particle_product_double", "particle_product_suffices"},
        "particle_product_stable": {"particle_product_even", "particle_product_suffices", "particle_product_selection",
                                    "particle_orbit_class", "particle_orbit_power", "particle_orbit_zeros"},
        "particle_product_return": {"particle_product_single", "particle_product_two",
                                    "particle_product_stable", "particle_line_constant",
                                    "polar_select", "hs_member_rule", "particle_transfer_critical",
                                    "particle_calibration", "particle_primitive_critical",
                                    "thermal_census_shape", "particle_rectangle",
                                    "particle_contrast_selection", "particle_contrast_mode",
                                    "particle_grade_spectrum", "particle_product_gain",
                                    "particle_primitive_gain", "particle_product_selection",
                                    "particle_product_unique", "particle_product_line",
                                    "particle_product_witness", "particle_reverse_exists"},
        "particle_product_model": {"polar_closed", "polar_recover", "particle_product_return"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_product_return")
    require({"graph_line_witness", "graph_null_line", "thermal_reading", "thermal_projection_count",
             "particle_transfer_critical", "particle_exchange_mode", "particle_rectangle",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_product_model"} - reached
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
            "Changed orbit proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed product proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the quadratic products, partner test and thermal balance,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
