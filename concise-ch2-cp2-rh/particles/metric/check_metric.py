"""Replay the quadratic pairing and cyclic overlaps from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "cyclic"))
import check_cyclic as prior
from check_cyclic import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-metric"
MODULES = """
ParticleMetricColumn ParticleMetricPair ParticleMetricNumbers ParticleMetricPoints
ParticleMetricReproduce ParticleMetricRight ParticleMetricLift ParticleMetricHermitian
ParticleMetricDual ParticleMetricMotion ParticleMetricFull ParticleMetricTable
ParticleMetricMean ParticleMetricReading ParticleMetricPositive ParticleMetricSeparation
ParticleMetricAxis ParticleMetricDefinite ParticleMetricLaws ParticleMetricWeights
ParticleMetricGroup ParticleMetricFrame ParticleMetricReturn ParticleMetricModel
""".split()
NAMES = """
QuadraticColumn particle_metric_column particle_metric_value particle_metric_conjugate
ColumnPair particle_metric_base particle_metric_scale particle_metric_add particle_metric_move
particle_metric_numbers particle_metric_points particle_metric_member particle_metric_reproduce
particle_metric_right_move particle_metric_right_sum particle_metric_right_scale
particle_metric_lift particle_metric_hermitian particle_metric_single particle_metric_divide
particle_metric_dual particle_metric_live particle_metric_motion particle_metric_transport
particle_metric_full particle_metric_table particle_metric_mean particle_metric_mean_sum
particle_metric_reading particle_metric_weighted particle_metric_split particle_metric_positive
particle_metric_separation particle_metric_expansion particle_metric_axis
particle_metric_axis_value particle_metric_blank particle_metric_definite particle_metric_laws
particle_metric_gain particle_metric_weights particle_metric_group particle_metric_frame
particle_metric_return particle_metric_model
""".split()
PUBLIC = NS + "particle_metric_return"
MODEL = NS + "particle_metric_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleCyclicReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered metric source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed metric claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream cyclic sources changed")
    files["verification/particle-cyclic/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleMetricModel\n" + src)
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

    # Exclude measured results and the response basis from the definitions.
    late = {"particle_metric_group", "particle_metric_frame", "particle_metric_return",
            "particle_metric_model"}
    cyclic = {"particle_cyclic_basis", "particle_cyclic_points", "particle_cyclic_seed",
              "CyclicMean", "CycleReading", "CensusGain", "ProductReading"}
    gram = {"particle_metric_lift", "particle_metric_axis", "particle_metric_numbers",
            "particle_metric_table", "particle_metric_definite", "particle_metric_reading"}
    for short, forbidden in {
        "QuadraticColumn": late | gram | cyclic | {"ColumnPair", "particle_metric_value"},
        "ColumnPair": late | gram | cyclic | {"particle_metric_reproduce", "particle_metric_value"},
        "particle_metric_points": late | gram | cyclic | {"ColumnPair", "QuadraticColumn"},
        "particle_metric_laws": late | gram | cyclic | {"particle_metric_full"},
        "particle_metric_positive": late | gram | cyclic | {"ColumnPair"},
        "particle_metric_table": late | cyclic | {"particle_metric_reading", "particle_metric_definite"},
        "particle_metric_reading": late | {"particle_metric_table", "particle_metric_lift"},
        "particle_metric_definite": late | cyclic | {"particle_metric_lift", "particle_metric_table"},
    }.items():
        require(not closure(short) & forbidden, "Imported a conclusion in " + short +
                " " + str(sorted(closure(short) & forbidden)))
    edges = {
        "QuadraticColumn": {"RayLaw", "PowerSpace"},
        "ColumnPair": {"QuadraticColumn", "SectionScale", "SectionAdd", "am_star"},
        "particle_metric_column": {"particle_components", "particle_column", "particle_span"},
        "particle_metric_value": {"particle_column_law"},
        "particle_metric_conjugate": {"particle_metric_value", "aq_star"},
        "particle_metric_reproduce": {"particle_metric_conjugate"},
        "particle_metric_hermitian": {"particle_metric_reproduce", "particle_metric_right_sum",
                                      "particle_metric_right_scale", "particle_metric_right_move"},
        "particle_metric_motion": {"particle_metric_column", "particle_metric_value", "hs_action_linear"},
        "particle_metric_single": {"particle_metric_hermitian"},
        "particle_metric_separation": {"particle_metric_column", "particle_metric_reproduce"},
        "particle_metric_laws": {"particle_metric_single", "particle_metric_motion",
                                 "particle_metric_separation", "particle_metric_reproduce"},
        "particle_metric_table": {"particle_metric_dual", "particle_metric_motion"},
        "particle_metric_full": {"particle_metric_transport", "particle_metric_scale", "particle_metric_add"},
        "particle_metric_live": {"particle_metric_dual"},
        "particle_metric_dual": {"particle_metric_divide", "particle_metric_base"},
        "particle_metric_positive": {"particle_metric_split", "ro_proper", "ro_add"},
        "particle_metric_definite": {"particle_metric_positive", "particle_metric_axis_value",
                                     "particle_metric_expansion", "particle_metric_blank"},
        "particle_metric_reading": {"particle_metric_mean_sum", "particle_metric_hermitian"},
        "particle_metric_group": {"particle_metric_table", "particle_metric_lift", "particle_metric_laws",
                                  "particle_metric_definite", "particle_metric_reading", "particle_metric_mean",
                                  "particle_metric_numbers", "particle_metric_live", "particle_metric_full",
                                  "particle_metric_column", "particle_metric_value"},
        "particle_metric_gain": {"particle_metric_value", "raq_cross", "aq_quad"},
        "particle_metric_weights": {"particle_metric_gain", "particle_primitive_basis",
                                    "particle_metric_base", "particle_metric_hermitian"},
        "particle_metric_frame": {"particle_metric_group", "particle_metric_points", "particle_cyclic_frame",
                                  "particle_metric_weights",
                                  "particle_cyclic_unique", "particle_line_unit_product"},
        "particle_metric_return": {"particle_metric_frame", "particle_cyclic_scalar", "polar_select",
                                   "hs_member_rule", "particle_third_balance", "particle_factor_gap",
                                   "particle_center_roots", "particle_four_atoms"},
        "particle_metric_model": {"particle_metric_return", "polar_recover", "polar_closed"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_metric_return")
    require({"graph_line_witness", "thermal_reading", "thermal_projection_count",
             "particle_factor_complete", "particle_diagonal_exact", "particle_third_census",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_metric_model"} - reached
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
            "Changed cyclic proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed metric proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the quadratic pairing,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
