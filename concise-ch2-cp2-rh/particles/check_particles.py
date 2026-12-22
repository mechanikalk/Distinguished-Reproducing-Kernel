"""Replay only particle claims, retaining the locked selection and thermal imports."""
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "thermodynamics"))
import check_thermal as thermal
from check_thermal import NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particles"
MODULES = [
    "ParticleCensus", "ParticleShell", "ParticleShellModel", "ParticleRay", "ParticleOrders",
    "ParticleExpand", "ParticleNormalize", "ParticlePull", "ParticleInterpolate",
    "ParticleBisect", "ParticleLinear", "ParticleSpan", "ParticleDilation", "ParticleSample",
    "ParticleSplit", "ParticleCutoff", "ParticleGain", "ParticleComponents", "ParticleSpectrum",
    "ParticleSymbols", "ParticlePath", "ParticleSupport", "ParticleTerminal", "ParticleReversal",
    "ParticleModeReturn", "ParticleModeModel",
]
NAMES = [
    "particle_census", "particle_shell_return", "particle_shell_model", "RayValue",
    "particle_action_cancel", "particle_ray_live", "particle_orders", "particle_cube_parts",
    "particle_expand", "particle_normalize", "particle_pull", "particle_opposites",
    "particle_ray_factor", "particle_parity", "particle_interpolate", "particle_bisect",
    "particle_ray_same", "particle_ray_add", "particle_ray_scale", "RayLaw", "particle_column",
    "particle_column_law", "particle_span", "particle_section_single", "particle_reassociate",
    "particle_dilate", "particle_dilate_law", "RaySample", "particle_sample",
    "particle_sample_unique", "particle_samples", "particle_law_unique", "particle_split_pair",
    "particle_split", "SectionPower", "SectionOrder", "SectionGain", "particle_power_gain",
    "particle_output_law", "particle_gain_terms", "particle_cutoff", "particle_transfer",
    "particle_gain_power", "particle_gain_iff", "particle_components", "particle_reference",
    "particle_order_at", "particle_spectrum", "particle_symbols", "particle_path_total",
    "particle_path_single", "particle_label_rows", "particle_step_support",
    "particle_projection_succ", "particle_support", "particle_terminal", "particle_reversal",
    "particle_mode_return", "particle_mode_model",
]
PUBLIC = [NS + "particle_shell_return", NS + "particle_mode_return"]
MODELS = [NS + "particle_shell_model", NS + "particle_mode_model"]
GENERAL = PUBLIC + [JOINT + "hs_member_write"]
ROOTS = GENERAL + MODELS
GEOMETRY = ["RHZonalFlux", "RHZonalLabel", "RHCasimir", "RHSectionSpan", "RHLattice",
            "RHEnergy", "RHShift", "RHScalarNorm", "RHPlaneGap", "RHFirst", "RHPlaneFrame",
            "RHIndexPair"]
LINE = [ROOT / (n + ".lean") for n in (
    "residual/RHResidualSquare", "residual/RHResidualIdentity", "residual/RHResidualSharp",
    "residual/RHResidualLine", "prime-selection/RHPrimeProbe", "incidence-line/RHGraphPair",
    "incidence-line/RHGraphLine",
)]


def sources():
    lock.sources()
    thermal.proof_imports()
    files = [HERE / (n + ".lean") for n in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered particle source")
    approved = set(GEOMETRY + ["RHGraphLine", "RHPolarSelection", "ThermalCurveOrder", "ThermalProjectionCensus",
                               "ThermalPowers", "ThermalReading", "ThermalDifference"])
    names = []
    used = set()
    for p in files:
        src = p.read_text()
        lock.local_header(src, approved)
        decls = re.findall(r"^(?:theorem|def) (\w+)", src, re.M)
        require(decls == re.findall(r"^#print axioms (\w+)$", src, re.M), "Missing axiom report")
        names.extend(decls)
        approved.add(p.stem)
        used.update(re.findall(r"^import (\w+)$", src, re.M))
    require(names == NAMES, "Changed list of claims")
    # Keep the direct-cycle replay patch used by the critical-line proof.
    old = thermal.prior.inputs()[:-1]
    for p in reversed(thermal.NEW):
        if p.stem in used:
            used.update(re.findall(r"^import (\w+)$", p.read_text(), re.M))
    return [*old, *LINE, *(p for p in thermal.NEW if p.stem in used), *files]


def fingerprints():
    files = sources()
    thermal_sources = json.loads((thermal.SAVED / "summary.json").read_text())["sources"]
    line_sources = json.loads((ROOT / "verification/incidence-line/summary.json").read_text())["sources"]
    for p in files:
        if p.parent == HERE:
            continue
        saved = line_sources if p in LINE else thermal_sources
        require(saved[str(p.relative_to(ROOT))] == sha(p.read_bytes()),
                "Changed dependency " + p.name)
    return {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in
            [*files, thermal.prior.PATCH, *(ROOT / (n + ".lean") for n in GEOMETRY)]}


def driver(stage):
    script = thermal.prior.pivot.AUDIT.read_text()
    script = script.replace("import Response\nimport Model",
                            "import ParticleShellModel\nimport ParticleModeModel")
    script = script.replace(".hs_response_exists]?", ".RH.particle_shell_return]?")
    marker = "  let (checked, generated) ← replay input\n"
    require(PUBLIC[0] + "]?" in script and script.count(marker) == 1, "Changed audit driver")
    roots = ", ".join("`" + n for n in GENERAL)
    general = f"""
  let general ← collect src [{roots}]
  let (standalone, _) ← replay general
  for (n, _) in standalone.constants.toList do
    if [`Nat, `OfNat, `HAdd, `HMul, `Add, `Mul].any (fun p => p.isPrefixOf n) ||
       n == `{MODELS[0]} || n == `{MODELS[1]} || n == `{NS}polar_closed then
      throwError s!"Additional dependency in general result {{n}}"
  let recorded ← record general standalone
  IO.println s!"Independent kernel without Nat or the field model: {{general.size}} declarations, {{recorded}} theorems"
"""
    target = stage / "ParticleCheck.lean"
    target.write_text(script.replace(marker, general + marker + lock.kernel_probe(PUBLIC)))
    (stage / "roots").write_text("\n".join(ROOTS))
    (stage / "groups").write_text("\n".join(n + " " + NS + n for n in NAMES))
    return target


def replay():
    base = thermal.setup()
    before = fingerprints()
    for name in GEOMETRY:
        module = base.BUILD / (name + ".lean")
        tag = json.loads(module.with_suffix(".json").read_text())
        require(module.read_bytes() == (ROOT / module.name).read_bytes()
                and base.digest(module.with_suffix(".olean")) == tag[1], "Refresh " + name)
    files = sources()
    print("One guarded worker,", base.BUDGET, "MiB maximum,", len(files), "source files", flush=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".build") as tmp:
        stage = Path(tmp)
        for p in files:
            shutil.copyfile(p, stage / p.name)
        subprocess.run(["patch", "-s", "-p1", "-i", str(thermal.prior.PATCH)], cwd=stage, check=True)
        check = driver(stage)
        cwd = Path.cwd()
        try:
            os.chdir(stage)
            os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(base.BUILD)])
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
                        time.sleep(2)
                require(result == 0, "Failed " + p.name)
            require(fingerprints() == before, "Inputs changed during verification")
            return (stage / "audit.json").read_bytes()
        finally:
            os.chdir(cwd)


def check_selection(data):
    def direct(name):
        return {n.split(".")[-1] for n in data[NS + name][3]}

    def used(name):
        return {n.split(".")[-1] for n in lock.closure(data, NS + name)}

    require({"thermal_census_shape", "zlabel_square", "zflux_iff", "am_zero"}
            <= direct("particle_census"), "Count and flux must be compared independently")
    require({"particle_census", "thermal_curve_at", "thermal_coefficients", "line_at",
             "polar_select", "hs_member_rule"} <= direct("particle_shell_return"),
            "Use the original datum, shell and critical comparison together")
    require("ZLabel" not in used("ZFlux") and "ZFlux" not in used("ProjectionCensus")
            and "ZCoeff" not in used("ShellProjection") and "ShellProjection" not in used("ZCoeff"),
            "Keep the projection and coefficient tests independent")
    require(not {"RayValue", "RaySample", "RayLaw", "SectionPower", "SectionOrder", "rpow_at"}
            & used("SectionGain"), "The multiplier test must not presume an exponent")
    require(not {"RayValue", "RaySample", "RayLaw", "SectionGain", "ZLabel", "ZCoeff",
                 "ac_compact", "hs_cube"} & used("SectionOrder"),
            "The order test must not presume a degree or a radial label")
    requirements = {
        "particle_span": {"particle_column_law", "particle_ray_scale", "particle_ray_add"},
        "particle_samples": {"particle_sample_unique", "particle_span"},
        "particle_gain_terms": {"particle_law_unique", "particle_output_law", "particle_dilate_law"},
        "particle_cutoff": {"particle_orders", "particle_gain_terms", "particle_power_gain"},
        "particle_gain_iff": {"particle_gain_power", "particle_action_cancel", "rpow_faithful"},
        "particle_gain_power": {"particle_transfer", "particle_dilate_law", "particle_gain_terms"},
        "particle_components": {"particle_split", "particle_dilate_law"},
        "particle_spectrum": {"particle_cutoff", "particle_reference"},
        "particle_symbols": {"particle_normalize", "thermal_reading", "particle_column_law"},
        "particle_reversal": {"particle_symbols", "line_at", "am_cancel",
                              "graph_line_witness", "graph_null_line"},
        "particle_terminal": {"particle_path_total", "particle_path_single", "particle_support",
                              "particle_label_rows", "particle_census"},
        "particle_support": {"particle_projection_succ", "particle_step_support"},
        "particle_mode_return": {"polar_select", "hs_member_rule", "particle_spectrum",
                                 "particle_components", "particle_samples", "particle_gain_iff",
                                 "particle_terminal", "particle_reversal"},
    }
    for name, needed in requirements.items():
        require(needed <= direct(name), "Missing proof dependency in " + name + " " +
                str(sorted(needed - direct(name))))
    require(set(NAMES) - {n.split(".")[-1] for n in MODELS} <=
            used("particle_shell_return") | used("particle_mode_return"),
            "Unconnected claim in the particle package")


def inventory(raw):
    rows, statements, groups, generated, count = json.loads(raw)
    data = {r[0]: r for r in rows}
    args = {r[0]: r[1] for r in statements}
    require(len(rows) == len(data) and len(statements) == len(args) == count, "Invalid records")
    require(args.keys() == {r[0] for r in rows if r[1] == "theorem"}, "Missing theorem")
    require(all(r[1] in {"theorem", "definition", "inductive", "constructor", "recursor"}
                and r[0].split(".")[0] not in {"Mathlib", "Classical"} for r in rows),
            "Unexpected dependency")
    lock.validate(data, args, PUBLIC)
    lock.no_new_foundation(data, GENERAL)
    for example, entry in zip(MODELS, PUBLIC, strict=True):
        require(args[example] == [] and {NS + "polar_closed", NS + "polar_recover", entry}
                <= set(data[example][3]), "Check the closed witness " + example)
    outside, todo = set(), MODELS.copy()
    while todo:
        n = todo.pop()
        if n == NS + "polar_closed" or n in outside:
            continue
        outside.add(n)
        todo.extend(data[n][3])
    require(not any(n.split(".")[0] == "Nat" or n.startswith("Concise.FieldModel.")
                    for n in outside), "Construction bypasses the isolated field witness")
    require(set.union(*(lock.closure(data, n) for n in ROOTS)) == data.keys(), "Unexpected roots")
    require([g[0] for g in groups] == NAMES, "Claim list changed")
    for name, size, proofs, _ in groups:
        scope = lock.closure(data, NS + name)
        require(len(scope) == size and len(scope & args.keys()) == proofs, "Group " + name)
        if NS + name not in MODELS:
            require(not {*MODELS, NS + "polar_closed"} & scope and
                    not any(n.split(".")[0] in {"Nat", "OfNat", "HAdd", "Add", "Mul", "HMul"}
                            or n.endswith(".DistinctAxis") or n.startswith("Concise.FieldModel.")
                            for n in scope), "Check general theorem " + name)

    check_selection(data)
    for package in ("thermodynamics", "incidence-line"):
        previous = gzip.decompress((ROOT / "verification" / package / "kernel.json.gz").read_bytes())
        baseline = {r[0]: r for r in json.loads(previous)[0]}
        require(all(data[n] == baseline[n] for n in data.keys() & baseline.keys()),
                "Different proof records from " + package)
    return {"kernel_sha256": sha(raw), "declarations": len(rows), "theorems": count,
            "generated_recursors": generated, "sources": fingerprints()}


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--replay"]), "Use --replay or no arguments")
    ledger = gzip.decompress((SAVED / "kernel.json.gz").read_bytes())
    summary = inventory(ledger)
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed proof archive")
    if sys.argv[1:]:
        require(replay() == ledger, "Changed replay")
    print("Verified particle orders and measured shells,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
