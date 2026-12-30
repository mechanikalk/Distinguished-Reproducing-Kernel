"""Replay the minimal shared invariant spaces against the locked section proof."""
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
sys.path.insert(0, str(HERE.parent / "rank"))
import check_rank as prior
from check_rank import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-sectors"
MODULES = """
ParticleSector ParticlePowerSpace ParticleSectorPair ParticleSectorPhases ParticleSectorSplit
ParticleSectorMotion ParticleTransverseRead ParticleAxisGenerate ParticleSectorColumns
ParticleSectorSpan ParticleGenerate ParticleAtoms ParticleSectorBlank ParticleSectorInclusion
ParticleSectorCensus ParticleSectorModes ParticleFourAtoms ParticleSectorReturn
ParticleSectorModel
""".split()
NAMES = """
LinearFamily SharedSpace LiveFamily SharedAtom PowerSpace particle_space_pull
particle_power_space particle_space_both particle_linear_pair particle_phase_pair
particle_phase_family particle_space_split particle_space_live particle_label_orbit
particle_transverse particle_at_unit particle_transverse_read particle_unit_slice
particle_flat_chart particle_axis_generate particle_space_columns particle_space_span
particle_space_recover particle_generate particle_atoms particle_order_separate
particle_sector_equal particle_space_blank particle_space_test particle_sector_inclusion
SectorCensus particle_sector_census particle_sector_modes particle_sector_distinct
particle_sector_profiles particle_four_atoms particle_sector_return particle_sector_model
""".split()
PUBLIC = NS + "particle_sector_return"
MODEL = NS + "particle_sector_model"
exchange = prior.prior
response = exchange.prior
sections = response.prior
PACKAGES = (sections, response, exchange, prior)
ENTRIES = [*sections.PUBLIC, response.PUBLIC, exchange.PUBLIC, prior.PUBLIC]
EXAMPLES = [*sections.MODELS, response.MODEL, exchange.MODEL, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleRankReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered sector source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed sector claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream rank sources changed")
    files["verification/particle-rank/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleSectorModel\n" + src)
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

    # Minimality and scaling are different questions. Neither definition
    # contains the answer to the other or a prescribed number of sectors.
    external = {"ProjectionCensus", "SectorCensus", "ShellProjection", "ReportSlots", "ZLabel",
                "TransferTest", "ReportRates", "ExchangeMode", "RadialMode", "SectionChart"}
    for name in ("SharedSpace", "SharedAtom", "LinearFamily", "LiveFamily"):
        require(not closure(name) & (external | {"SectionOrder", "SectionPower", "PowerSpace"}),
                "Assumed scaling law or response in " + name)
    require(not closure("PowerSpace") & (external | {"SharedSpace", "SharedAtom", "TableAction"}),
            "Scaling presupposes invariance")
    require(not closure("SectorCensus") & {"SharedSpace", "SharedAtom", "ZLabel", "ExchangeMode",
                                           "ReportRates", "TransferTest"}, "Circular sector measurement")
    for name in ("particle_atoms", "particle_generate", "particle_four_atoms", "particle_sector_inclusion"):
        require(not closure(name) & {"ZLabel", "ProjectionCensus", "SectorCensus", "ExchangeMode",
                                     "RadialMode", "ReportRates", "TransferTest"},
                "Prescribed spectral label or census in " + name)
    edges = {
        "particle_power_space": {"hs_action_linear", "section_pull", "hs_action_reverse"},
        "particle_phase_family": {"turn_star", "particle_linear_pair", "particle_phase_pair"},
        "particle_space_split": {"hs_phase_central", "hs_same_group", "particle_phase_family",
                                 "particle_parts_unique", "particle_space_pull"},
        "particle_space_live": {"particle_components", "particle_space_split", "particle_ray_live"},
        "particle_label_orbit": {"shell_orbit", "ro_diag", "hs_action_linear"},
        "particle_transverse": {"fix_realize", "hs_action_linear", "ap_coordinates"},
        "particle_transverse_read": {"particle_transverse", "particle_phase_family", "particle_dilate"},
        "particle_axis_generate": {"particle_at_unit", "particle_transverse_read", "particle_space_both",
                                   "particle_power_space", "particle_chart_complete", "particle_chart_unique"},
        "particle_space_columns": {"particle_label_orbit", "section_image", "aq_second", "ap_linear",
                                   "particle_column_law", "particle_power_gain"},
        "particle_space_span": {"particle_ray_add", "particle_ray_scale"},
        "particle_space_recover": {"particle_space_span", "particle_space_columns", "particle_section_rows"},
        "particle_generate": {"particle_reference", "particle_axis_generate", "particle_spectrum",
                              "particle_space_recover", "particle_pure_coeff"},
        "particle_atoms": {"particle_power_space", "particle_space_live", "particle_generate"},
        "particle_sector_equal": {"particle_order_separate"},
        "particle_order_separate": {"rpow_faithful", "am_cancel"},
        "particle_four_atoms": {"particle_atoms", "particle_spectrum", "particle_sector_equal"},
        "particle_space_test": {"particle_interpolate", "particle_frame_make", "particle_chart_complete"},
        "particle_sector_inclusion": {"particle_atoms", "particle_generate", "particle_space_split",
                                      "particle_space_test", "particle_direct_sum", "particle_space_blank"},
        "particle_sector_census": {"particle_rank_census", "particle_atoms", "thermal_census_shape",
                                   "particle_order_separate"},
        "particle_sector_modes": {"particle_exchange_spectrum", "particle_atoms", "particle_census",
                                  "particle_label_rows"},
        "particle_sector_distinct": {"particle_sector_equal", "particle_label_rows", "particle_sector_census"},
        "particle_sector_profiles": {"particle_sector_distinct", "particle_exchange_separate"},
        "particle_sector_return": {"polar_select", "hs_member_rule", "particle_sector_inclusion",
                                   "particle_sector_census", "particle_sector_modes", "particle_sector_profiles",
                                   "particle_four_atoms", "particle_transfer_test", "particle_report_rates"},
        "particle_sector_model": {"polar_closed", "polar_recover", "particle_sector_return"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_sector_return")
    require({"graph_line_witness", "graph_null_line", "thermal_reading", "thermal_projection_count",
             "particle_transfer_critical", "particle_exchange_mode", "particle_rectangle",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_sector_model"} - reached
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
            "Changed rank proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed sector proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the invariant spaces,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
