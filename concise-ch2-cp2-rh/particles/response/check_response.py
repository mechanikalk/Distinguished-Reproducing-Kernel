"""Replay the measured radial response against the locked particle proof."""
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
sys.path.insert(0, str(HERE.parent))
import check_particles as prior
from check_particles import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-response"
MODULES = """
ParticleRoots ParticleMetric ParticleWeights ParticleBlend ParticleMoments
ParticleDegreeRow ParticleTruncate ParticleTransport ParticleChannels
ParticleCoordinates ParticleBasis ParticleContraction ParticleIndependent
ParticleIdentify ParticleOrigin ParticleLabels ParticleWeight ParticleAction
ParticleProbe ParticleEigen ParticleComparison ParticleCalibration
ParticleResponseReturn ParticleResponseModel
""".split()
NAMES = """
particle_root_cancel particle_root_reduce particle_root_pair particle_roots
particle_symbol_unique particle_metric particle_weighted_ray Blend particle_blend_same
particle_blend_add particle_blend_scale particle_moments DegreeRow particle_row_at
particle_row_count particle_row_terms particle_zero_before particle_order_range
particle_truncate particle_flux_adjacent particle_flux_chain particle_flux_exists
RadialFlux particle_channels particle_channel_unique particle_channel_label
DegreeCoordinates particle_coordinates particle_coordinates_back particle_basis
particle_row_normal particle_contraction particle_row_moments particle_independent
particle_blend_total particle_distinguish particle_basis_at particle_triangular
particle_identify particle_flux_blank particle_origin_live particle_flux_scale
particle_origin_scale particle_labels ContractionLaw particle_weight
particle_weight_unique FluxEntry FluxAction particle_entry particle_action
particle_entry_flux RadialGain RadialLive RadialMode particle_ray_total
particle_live_origin particle_gain_readings particle_mode_chain particle_mode_unit
particle_mode_normal particle_label_move particle_constant particle_comparison
particle_calibration particle_change particle_response_return
particle_response_model
""".split()
PUBLIC = NS + "particle_response_return"
MODEL = NS + "particle_response_model"
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = set(prior.MODULES + ["RHZonalSymbol", "RHPolarSelection", "ThermalCurveOrder"])
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered response source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed response claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.fingerprints()
    require(files == summary["sources"], "Upstream particle sources changed")
    files["verification/particles/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
    for path in [*sources(), ROOT / "RHZonalSymbol.lean"]:
        files[str(path.relative_to(ROOT))] = sha(path.read_bytes())
    return files


def driver(stage):
    # Reuse the verified proof-writing and corruption checks. Replay the
    # new public entry and the old ones together without either field model.
    check = prior.driver(stage)
    src = check.read_text()
    old = "  let general ← collect src [" + ", ".join("`"+n for n in prior.GENERAL) + "]"
    probe = lock.kernel_probe(prior.PUBLIC)
    require(src.count(old) == src.count(probe) == 1, "Review changed replay driver")
    src = src.replace(old, old[:-1] + ", `" + PUBLIC + "]")
    src = src.replace(probe, lock.kernel_probe([*prior.PUBLIC, PUBLIC]))
    src = src.replace(prior.PUBLIC[0] + "]?", PUBLIC + "]?")
    require(PUBLIC + "]?" in src, "Review corrupted proof target")
    check.write_text("import ParticleResponseModel\n" + src)
    (stage / "roots").write_text("\n".join(ROOTS))
    (stage / "groups").write_text("\n".join(n + " " + NS + n for n in NAMES))
    return check


def replay(prepared=False):
    base = prior.thermal.setup()
    before = hashes()
    for name in [*prior.GEOMETRY, "RHZonalSymbol"]:
        source = base.BUILD / (name + ".lean")
        tag = json.loads(source.with_suffix(".json").read_text())
        require(source.read_bytes() == (ROOT / source.name).read_bytes() and
                base.digest(source.with_suffix(".olean")) == tag[1], "Refresh " + name)
    dependency = prior.sources()
    files = sources()
    cwd = Path.cwd()
    print("One guarded worker,", base.BUDGET, "MiB maximum", flush=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".build") as folder:
        stage = Path(folder)
        for path in [*dependency, *files]:
            shutil.copyfile(path, stage / path.name)
        subprocess.run(["patch", "-s", "-p1", "-i", str(prior.thermal.prior.PATCH)], cwd=stage, check=True)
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

    # Inspect dependencies of the tests themselves, before examining their proofs.
    for name, forbidden in {
        "DegreeRow": {"ContractionLaw", "ZLabel", "ZFlux", "RadialMode", "FluxAction"},
        "ContractionLaw": {"ZLabel", "ZFlux", "RadialMode", "FluxAction"},
        "FluxAction": {"RadialGain", "RadialMode", "ZLabel", "ZFlux", "ZCoeff", "SectionOrder"},
        "RadialMode": {"ZLabel", "ZStep", "ZFlux", "ZCoeff", "RadialFlux", "ProjectionCensus"},
    }.items():
        require(not closure(name) & forbidden, "Unexpected premise in " + name)
    edges = {
        "particle_metric": {"zonal_symbol"},
        "particle_contraction": {"particle_metric", "particle_row_normal"},
        "particle_row_terms": {"particle_law_unique", "particle_column_law", "particle_symbols"},
        "particle_independent": {"particle_roots", "particle_weighted_ray", "particle_spectrum"},
        "particle_identify": {"particle_triangular", "particle_distinguish", "particle_basis_at"},
        "particle_weight_unique": {"particle_identify", "particle_weight"},
        "particle_change": {"particle_coordinates", "particle_coordinates_back", "particle_basis_at"},
        "particle_gain_readings": {"particle_identify", "particle_ray_scale"},
        "particle_mode_chain": {"particle_gain_readings", "particle_entry_flux", "particle_action"},
        "particle_mode_normal": {"particle_origin_scale", "particle_origin_live", "particle_mode_unit"},
        "particle_channels": {"particle_flux_chain", "particle_truncate", "particle_flux_exists"},
        "particle_comparison": {"particle_channel_label", "particle_channel_unique", "particle_mode_normal",
                                "particle_channels", "particle_constant"},
        "particle_response_return": {"polar_select", "hs_member_rule", "particle_calibration",
                                     "particle_change", "particle_weight_unique", "particle_contraction",
                                     "particle_comparison", "particle_labels"},
        "particle_response_model": {"polar_closed", "polar_recover", "particle_response_return"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_response_return")
    require({"graph_line_witness", "graph_null_line", "thermal_reading", "thermal_projection_count",
             "particle_gain_terms", "particle_contraction"} <= reached,
            "Missing critical, thermal or compact comparison")
    require(set(NAMES) - {"particle_response_model"} <= reached, "Unused public proof component")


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
            "Changed particle proof")
    previous, statements, *_ = json.loads(original)
    now = {r[0]: r for r in records}
    require(all(data.get(r[0]) == r for r in previous) and all(now.get(r[0]) == r for r in statements),
            "Changed upstream declarations or binders")
    lock.validate(data, args, [*prior.PUBLIC, PUBLIC])
    lock.no_new_foundation(data, GENERAL)
    require(set().union(*(lock.closure(data, n) for n in ROOTS)) == data.keys(), "Unexpected root")
    require([g[0] for g in groups] == NAMES, "Changed claim list")
    require(args[MODEL] == [], "Open instance")
    for name, size, proofs, _ in groups:
        scope = lock.closure(data, NS + name)
        require(len(scope) == size and len(scope & args.keys()) == proofs, "Wrong closure size " + name)
        if NS + name != MODEL:
            require(not {*prior.MODELS, MODEL, NS + "polar_closed"} & scope and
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed response proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified measured radial response,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
