"""Replay section partners and reversal parity from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "primitive"))
import check_primitive as prior
from check_primitive import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-partners"
MODULES = """
ParticlePartnerSpan ParticlePartnerSign ParticlePartnerLine ParticlePartnerTransport
ParticlePartnerEven ParticlePartnerLabels ParticlePartnerDouble ParticlePartnerPhase
ParticlePartnerParity ParticlePartnerReturn ParticlePartnerModel
""".split()
NAMES = """
PartnerRead particle_partner_span particle_partner_sign particle_partner_alternative
particle_partner_power_star SectionRatio particle_partner_ratio particle_partner_no_minus
particle_partner_input particle_partner_onto particle_partner_unique particle_partner_preserve
particle_partner_even particle_partner_labels particle_partner_resolution
particle_partner_double particle_partner_back particle_partner_odd particle_partner_live
particle_partner_norm particle_partner_phase particle_partner_global particle_partner_parity
particle_partner_twice particle_partner_return particle_partner_model
""".split()
PUBLIC = NS + "particle_partner_return"
MODEL = NS + "particle_partner_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticlePrimitiveReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered partners source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed partners claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream primitive sources changed")
    files["verification/particle-primitive/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticlePartnerModel\n" + src)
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

    # Neither observation can assume an order, a square or a fixed line.
    hidden = {"SectionOrder", "SectionPower", "Turn", "NormAt", "rpow_at", "PowerSpace",
              "ReverseReading", "PairResolution", "PlaneFrame", "SectionSpan", "OperatorGain"}
    for name, other in (("PartnerRead", "SectionRatio"), ("SectionRatio", "PartnerRead")):
        require(not closure(name) & (hidden | {other}), "Assumed a partner law in " + name)
    require(not closure("particle_partner_span") & {"particle_reverse_square", "SectionOrder",
                "particle_reverse_exists", "SectionRatio", "particle_primitive_label"},
            "Transport assumed the square, a special reversal or an order")
    require(not closure("particle_partner_double") & {"particle_partner_sign", "particle_partner_even",
                "particle_partner_odd", "particle_grade_parity", "particle_partner_no_minus"},
            "Double reversal used the sign classification")
    require(not closure("particle_partner_even") & {"particle_partner_sign", "particle_partner_odd",
                "particle_partner_alternative", "particle_partner_double"},
            "Fixed section assumed the sign test")
    require(not closure("particle_partner_sign") & {"PartnerRead", "SectionRatio", "ReverseReading",
                "particle_grade_parity"}, "Dependent sign computation")
    edges = {
        "particle_partner_span": {"particle_reverse_pair", "particle_column", "aq_star",
                                  "ac_star_product", "ap_star_add", "am_star_total"},
        "particle_partner_sign": {"particle_spectrum", "an_distinct", "rpow_unique"},
        "particle_partner_alternative": {"particle_partner_sign", "particle_spectrum"},
        "particle_partner_power_star": {"particle_spectrum", "rpow_succ", "ac_star_product"},
        "particle_partner_ratio": {"particle_span", "aq_star_zero", "particle_grade_star_mul",
                                   "am_compose", "particle_action_cancel"},
        "particle_partner_no_minus": {"norm_pair_axis", "ro_diag", "ro_rise", "ro_unit"},
        "particle_partner_input": {"particle_pull", "am_move"},
        "particle_partner_onto": {"particle_reverse_square", "an_unique"},
        "particle_partner_unique": {"particle_partner_onto", "particle_partner_input",
                                    "am_star_congr", "particle_section_rows"},
        "particle_partner_preserve": {"particle_partner_power_star", "particle_partner_onto",
                                      "particle_reverse_linear", "particle_partner_input"},
        "particle_partner_even": {"particle_power_space", "particle_span", "ro_cases", "turn_star",
                                  "am_cancel", "an_unique", "an_fixed", "ac_star_product", "ap_star_add"},
        "particle_partner_labels": {"particle_reverse_pair", "frame_separates", "ap_swap", "aq_star"},
        "particle_partner_resolution": {"particle_resolution_labels", "particle_reverse_all",
                                        "particle_primitive_label", "particle_partner_labels",
                                        "particle_partner_unique", "particle_reverse_frame", "particle_frame_resolves"},
        "particle_partner_double": {"particle_reverse_square", "particle_power_gain",
                                    "particle_partner_input", "am_star_congr"},
        "particle_partner_back": {"particle_partner_double", "particle_partner_span", "particle_section_rows"},
        "particle_partner_odd": {"particle_partner_span", "particle_partner_double",
                                 "particle_partner_ratio", "particle_partner_no_minus"},
        "particle_partner_live": {"particle_span", "aq_star_zero"},
        "particle_partner_norm": {"rpow_product", "rc_induct", "particle_partner_power_star"},
        "particle_partner_phase": {"particle_partner_onto", "particle_partner_input",
                                   "particle_power_gain", "am_star_congr"},
        "particle_partner_global": {"particle_reverse_global", "particle_partner_norm", "particle_partner_phase",
                                    "particle_partner_preserve", "particle_action_cancel"},
        "particle_partner_parity": {"particle_partner_alternative", "particle_partner_back",
                                    "particle_partner_even", "particle_partner_odd", "particle_partner_preserve"},
        "particle_partner_twice": {"particle_partner_preserve", "particle_partner_double", "particle_partner_unique",
                                   "particle_partner_span", "particle_partner_live"},
        "particle_partner_return": {"polar_select", "hs_member_rule", "particle_transfer_critical",
                                    "thermal_census_shape", "particle_rectangle", "particle_contrast_selection",
                                    "particle_contrast_mode", "particle_grade_spectrum", "particle_grade_parity",
                                    "particle_partner_parity", "particle_partner_twice", "particle_partner_global",
                                    "particle_partner_sign", "particle_partner_resolution", "particle_reverse_exists",
                                    "particle_reverse_phase", "particle_calibration", "particle_primitive_critical"},
        "particle_partner_model": {"polar_closed", "polar_recover", "particle_partner_return"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_partner_return")
    require({"graph_line_witness", "graph_null_line", "thermal_reading", "thermal_projection_count",
             "particle_transfer_critical", "particle_exchange_mode", "particle_rectangle",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_partner_model"} - reached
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
            "Changed primitive proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed partners proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified partners and reversal parity,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
