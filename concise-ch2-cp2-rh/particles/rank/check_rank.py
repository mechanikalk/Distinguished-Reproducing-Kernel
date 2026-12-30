"""Replay the frame coefficients against the locked particle and exchange proofs."""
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
sys.path.insert(0, str(HERE.parent / "exchange"))
import check_exchange as prior
from check_exchange import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-rank"
MODULES = """
ParticlePlaneTerms ParticleFrame ParticleBinomial ParticleFamily ParticleBlocks ParticleBlendRay
ParticleSynthesis ParticlePlaneColumn ParticlePlaneSpan ParticleLabelSlices ParticleFrameBasis
ParticlePure ParticleBlockRealize ParticleBlockComplete ParticleSlope ParticleSlots
ParticleFitSame ParticleBlockChart ParticleSlotRealize ParticleChartComplete ParticleSlotIff
ParticleParts ParticlePartsJoin ParticleDirectSum ParticleReadout ParticleTen
ParticleTenComplete ParticleRankCensus ParticleRankReturn ParticleRankModel
""".split()
NAMES = """
FramePoint PlaneTerms particle_plane_terms particle_plane_aligned particle_frame_scale
particle_frame_at particle_frame_make particle_frame_unique particle_frame_pair
particle_frame_dual particle_binomial_parity particle_binomial particle_family_pair
particle_family BlockOne BlockTwo BlockThree particle_blocks_scale particle_block_one
particle_block_two particle_block_three particle_blend_ray particle_blend_blank
particle_blend_linear particle_blend_quadratic particle_blend_swap PlaneFit
particle_section_aligned particle_synthesis PlaneExpansion PlaneCoefficients
particle_plane_column particle_plane_span particle_label_slices particle_ray_rows FrameBasis
particle_first_basis particle_second_basis particle_third_basis particle_pure_coeff
particle_blend_weights particle_block_realize particle_block_complete SectionChart
particle_chart_unique particle_chart_add particle_chart_scale particle_chart_equiv ReportSlots
particle_slots particle_slot_index particle_section_rows particle_fit_same
particle_constant_same particle_block_chart particle_chart_rows particle_constant_chart
particle_power_rows particle_constant_section particle_slots_realize particle_chart_complete
particle_slot_iff particle_slot_add particle_slot_scale RayParts particle_parts_sum
particle_parts_unique particle_parts_join particle_direct_sum SectionReadout particle_plane_read
particle_readout_charts particle_readout_rows particle_readout_compare particle_readout_unique
particle_ten_realize particle_plane_agree particle_ten_complete particle_rank_census
particle_rank_return particle_rank_model
""".split()
PUBLIC = NS + "particle_rank_return"
MODEL = NS + "particle_rank_model"
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleExchangeReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered rank source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed rank claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream exchange sources changed")
    files["verification/particle-exchange/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
    for path in sources():
        files[str(path.relative_to(ROOT))] = sha(path.read_bytes())
    return files


def driver(stage):
    # Reuse the verified proof-writing and corruption checks. Replay the
    # new public entry and the old ones together without either field model.
    check = prior.driver(stage)
    src = check.read_text()
    old = "  let general ← collect src [" + ", ".join("`"+n for n in prior.GENERAL) + "]"
    probe = lock.kernel_probe([*prior.prior.prior.PUBLIC, prior.prior.PUBLIC, prior.PUBLIC])
    require(src.count(old) == src.count(probe) == 1, "Review changed replay driver")
    src = src.replace(old, old[:-1] + ", `" + PUBLIC + "]")
    src = src.replace(probe, lock.kernel_probe([*prior.prior.prior.PUBLIC, prior.prior.PUBLIC, prior.PUBLIC, PUBLIC]))
    src = src.replace(prior.PUBLIC + "]?", PUBLIC + "]?")
    require(PUBLIC + "]?" in src, "Review corrupted proof target")
    check.write_text("import ParticleRankModel\n" + src)
    (stage / "roots").write_text("\n".join(ROOTS))
    (stage / "groups").write_text("\n".join(n + " " + NS + n for n in NAMES))
    return check


def replay(prepared=False):
    base = prior.prior.prior.thermal.setup()
    before = hashes()
    for name in [*prior.prior.prior.GEOMETRY, "RHZonalSymbol"]:
        source = base.BUILD / (name + ".lean")
        tag = json.loads(source.with_suffix(".json").read_text())
        require(source.read_bytes() == (ROOT / source.name).read_bytes() and
                base.digest(source.with_suffix(".olean")) == tag[1], "Refresh " + name)
    dependency = [*prior.prior.prior.sources(), *prior.prior.sources(), *prior.sources()]
    files = sources()
    cwd = Path.cwd()
    print("One guarded worker,", base.BUDGET, "MiB maximum", flush=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".build") as folder:
        stage = Path(folder)
        for path in [*dependency, *files]:
            shutil.copyfile(path, stage / path.name)
        subprocess.run(["patch", "-s", "-p1", "-i", str(prior.prior.prior.thermal.prior.PATCH)], cwd=stage, check=True)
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

    # Both directions of the coefficient calculation have to work
    # before any comparison with report counts or exchange labels.
    independent = {"SectionChart", "SectionReadout", "PlaneExpansion", "FrameBasis", "PlaneFit",
                   "particle_plane_span", "particle_block_realize", "particle_block_complete",
                   "particle_ten_realize", "particle_ten_complete", "particle_direct_sum"}
    excluded = {"ReportSlots", "ProjectionCensus", "ShellProjection", "ZLabel", "ExchangeMode",
                "TransferTest", "ReportRates", "RadialMode"}
    for name in independent:
        require(not closure(name) & excluded, "Circular coefficient calculation in " + name)
    for name in ("SectionChart", "SectionReadout", "RayParts"):
        require(not closure(name) & {"SectionPower", "SectionOrder", "SectionSpan", "PlaneExpansion",
                                     "PlaneFit", "FrameBasis"}, "Assumed expansion in " + name)
    require(not closure("ReportSlots") & {"SectionChart", "SectionReadout", "PlaneExpansion"},
            "Report test presupposes a chart")
    edges = {
        "particle_frame_at": {"raq_span", "particle_frame_scale"},
        "particle_frame_unique": {"ap_coordinates", "ap_unique"},
        "particle_plane_column": {"particle_frame_pair", "particle_binomial", "particle_column_law"},
        "particle_plane_span": {"particle_plane_column", "particle_blend_add", "particle_blend_scale"},
        "particle_label_slices": {"particle_frame_dual", "particle_components", "particle_binomial"},
        "particle_family": {"particle_family_pair", "particle_bisect"},
        "particle_block_realize": {"particle_synthesis", "particle_first_basis", "particle_second_basis",
                                   "particle_third_basis"},
        "particle_block_complete": {"particle_plane_span", "particle_pure_coeff"},
        "particle_chart_unique": {"particle_frame_make", "particle_interpolate"},
        "particle_slots": {"thermal_projection_count", "thermal_projection_iff"},
        "particle_slot_index": {"thermal_projection_iff", "particle_spectrum"},
        "particle_chart_complete": {"particle_block_complete", "particle_chart_unique", "particle_fit_same"},
        "particle_slots_realize": {"particle_block_realize", "particle_slots"},
        "particle_slot_iff": {"particle_slots_realize", "particle_chart_complete"},
        "particle_direct_sum": {"particle_components", "particle_parts_unique", "particle_parts_join",
                                "particle_parts_sum"},
        "particle_ten_realize": {"particle_parts_join", "particle_block_realize", "particle_readout_compare"},
        "particle_ten_complete": {"particle_plane_span", "particle_plane_agree", "particle_readout_unique"},
        "particle_rank_census": {"particle_slot_iff", "particle_slot_index", "particle_chart_complete",
                                 "thermal_census_shape", "particle_census", "particle_exchange_spectrum"},
        "particle_rank_return": {"polar_select", "hs_member_rule", "particle_rank_census", "particle_direct_sum",
                                 "particle_slot_add", "particle_slot_scale", "particle_ten_realize",
                                 "particle_ten_complete", "particle_transfer_test", "particle_report_rates"},
        "particle_rank_model": {"polar_closed", "polar_recover", "particle_rank_return"},
    }
    for degree in ("first", "second", "third"):
        edges["particle_" + degree + "_basis"] = {"particle_family", "particle_label_slices"}
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_rank_return")
    require({"graph_line_witness", "graph_null_line", "thermal_reading", "thermal_projection_count",
             "particle_transfer_critical", "particle_exchange_mode", "particle_rectangle"} <= reached,
            "Missing critical, thermal or exchange comparison")
    unused = set(NAMES) - {"particle_rank_model"} - reached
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
            "Changed exchange proof")
    previous, statements, *_ = json.loads(original)
    now = {r[0]: r for r in records}
    require(all(data.get(r[0]) == r for r in previous) and all(now.get(r[0]) == r for r in statements),
            "Changed upstream declarations or binders")
    lock.validate(data, args, [*prior.prior.prior.PUBLIC, prior.prior.PUBLIC, prior.PUBLIC, PUBLIC])
    lock.no_new_foundation(data, GENERAL)
    require(set().union(*(lock.closure(data, n) for n in ROOTS)) == data.keys(), "Unexpected root")
    require([g[0] for g in groups] == NAMES, "Changed claim list")
    require(args[MODEL] == [], "Open instance")
    for name, size, proofs, _ in groups:
        scope = lock.closure(data, NS + name)
        require(len(scope) == size and len(scope & args.keys()) == proofs, "Wrong closure size " + name)
        if NS + name != MODEL:
            require(not {*prior.prior.prior.MODELS, prior.prior.MODEL, prior.MODEL, MODEL, NS + "polar_closed"} & scope and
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed rank proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified section ranks,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
