"""Replay factor recovery and displacement symmetries from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "diagonal"))
import check_diagonal as prior
from check_diagonal import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-factors"
MODULES = """
ParticleFactorAxis ParticleFactorScale ParticleFactorCancel ParticleFactorExact
ParticleFactorMotion ParticleFactorExchange ParticleFactorInverse ParticleFactorTrace
ParticleFactorTest ParticleFactorPeriod ParticleFactorSix ParticleFactorSelect
ParticleFactorRealize ParticleFactorUnique ParticleFactorComplete ParticleFactorGap
ParticleFactorCritical ParticleFactorExamples ParticleFactorEven ParticleFactorDivide
ParticleFactorNormalize ParticleFactorAll ParticleFactorTransfer ParticleFactorCentered
ParticleFactorAgreement ParticleFactorVariable ParticleFactorCases ParticleFactorReturn
ParticleFactorModel
""".split()
NAMES = """
particle_factor_axis particle_factor_scale particle_factor_cancel particle_factor_keep
particle_factor_total particle_factor_swap particle_factor_exact particle_factor_class
particle_factor_motion particle_factor_exchange particle_factor_inverse
particle_factor_reciprocal particle_factor_trace particle_factor_eigen SplitMotion
particle_factor_three particle_factor_second particle_factor_period particle_factor_six
particle_factor_select particle_factor_realize particle_factor_preserve particle_factor_sum
particle_factor_unique particle_factor_apart particle_factor_flip particle_factor_complete
particle_factor_iff particle_factor_gap particle_factor_critical particle_factor_examples
particle_factor_even_ray particle_factor_even particle_factor_divide particle_factor_normalize
particle_factor_all particle_factor_read particle_factor_transfer particle_factor_multiple
particle_factor_translate particle_factor_centered particle_factor_recover
particle_factor_agreement particle_factor_variable particle_factor_cases particle_factor_return
particle_factor_model
""".split()
PUBLIC = NS + "particle_factor_return"
MODEL = NS + "particle_factor_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleDiagonalReturn", "ThermalPairShift"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered factor source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed factor claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream diagonal sources changed")
    files["verification/particle-diagonal/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
    for path in [ROOT / "thermodynamics" / "ThermalPairShift.lean", ROOT / "RHSixClass.lean",
                 ROOT / "RHSixUnit.lean", *sources()]:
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
    check.write_text("import ParticleFactorModel\n" + src)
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

    # The displacement test must not mention factors, orders or the
    # target phases. Derive the period *before* the product classification.
    answer = {"SixthPair", "Critical", "MotionGain", "FrameZeros",
              "KeepsPartnerLine", "particle_factor_select", "particle_factor_complete"}
    for short, forbidden in {
        "SplitMotion": answer | {"SectionProduct", "PairResolution", "PowerSpace", "SectionSpan"},
        "particle_factor_inverse": answer | {"SectionProduct", "PairResolution"},
        "particle_factor_period": answer | {"SectionProduct", "PairResolution"},
        "particle_factor_exact": {"SixthPair", "SplitMotion", "particle_factor_select", "particle_factor_iff"},
        "particle_factor_select": {"particle_factor_complete", "particle_factor_iff",
                                   "particle_factor_examples", "particle_factor_all", "particle_factor_realize"},
        "particle_factor_even": {"SplitMotion", "SectionProduct", "particle_factor_select"},
        "particle_factor_all": {"SplitMotion", "particle_factor_iff", "particle_factor_agreement"},
        "particle_factor_recover": {"particle_factor_agreement", "particle_product_stable",
                                    "particle_factor_examples", "particle_factor_variable"},
    }.items():
        require(not closure(short) & forbidden, "Imported a conclusion in " + short +
                " " + str(sorted(closure(short) & forbidden)))
    edges = {
        "SplitMotion": {"TableAction", "SectionMove", "IntrinsicSum"},
        "particle_factor_exact": {"particle_factor_axis", "particle_factor_cancel", "particle_factor_keep"},
        "particle_factor_axis": {"frame_phase", "aq_second"},
        "particle_factor_cancel": {"ap_add", "am_cancel", "aq_quad", "ag_distrib"},
        "particle_factor_inverse": {"hs_action_linear", "ap_add", "ah_add_right", "frame_separates"},
        "particle_factor_period": {"particle_factor_inverse", "particle_factor_three", "particle_factor_second"},
        "particle_factor_six": {"sixth_norm", "sixth_cube", "sixth_odd", "an_order_two"},
        "particle_factor_motion": {"particle_factor_exact", "particle_primitive_move"},
        "particle_factor_select": {"particle_factor_inverse", "particle_factor_motion",
                                   "particle_factor_exchange", "particle_factor_eigen",
                                   "particle_factor_reciprocal", "particle_factor_trace",
                                   "particle_product_pair", "particle_factor_six"},
        "particle_factor_scale": {"particle_diagonal_exact", "particle_diagonal_phase"},
        "particle_factor_realize": {"particle_factor_scale", "particle_square_motion", "particle_factor_six"},
        "particle_factor_complete": {"particle_factor_realize", "particle_factor_sum", "particle_factor_preserve",
                                     "particle_factor_apart", "particle_factor_unique", "particle_factor_select",
                                     "particle_factor_six", "particle_factor_inverse"},
        "particle_factor_gap": {"particle_diagonal_even_axis", "graph_line_witness", "particle_factor_six",
                                "particle_reversal"},
        "particle_factor_critical": {"graph_line_witness", "graph_null_line", "particle_factor_complete",
                                     "particle_factor_trace", "particle_factor_inverse"},
        "particle_factor_examples": {"particle_product_witness", "particle_factor_iff", "particle_product_line"},
        "particle_factor_all": {"particle_product_zero", "particle_primitive_orbit",
                                "particle_space_pull", "particle_factor_divide", "particle_factor_normalize"},
        "particle_factor_even": {"particle_diagonal_coeff", "particle_factor_even_ray"},
        "particle_factor_divide": {"particle_block_complete", "particle_frame_dual"},
        "particle_factor_normalize": {"particle_product_unit_label", "particle_product_make"},
        "particle_factor_centered": {"particle_factor_period", "particle_factor_even"},
        "particle_factor_recover": {"particle_factor_all", "particle_factor_centered",
                                    "particle_factor_multiple", "particle_factor_iff", "particle_factor_complete"},
        "particle_factor_agreement": {"particle_factor_recover", "particle_product_reverse", "particle_product_even",
                                      "particle_pair_keep", "particle_product_thermal", "particle_orbit_power"},
        "particle_factor_variable": {"particle_square_center", "particle_factor_translate", "particle_factor_recover",
                                     "particle_factor_agreement", "particle_factor_multiple", "particle_factor_complete"},
        "particle_factor_cases": {"particle_diagonal_exact", "particle_product_unique",
                                  "particle_factor_class", "particle_factor_iff"},
        "particle_factor_return": {"polar_select", "hs_member_rule", "thermal_census_shape", "particle_rectangle",
                                   "sixth_pair", "particle_factor_six", "particle_factor_gap",
                                   "particle_factor_period", "particle_factor_examples", "particle_factor_cases",
                                   "particle_factor_complete", "particle_factor_critical", "particle_factor_all",
                                   "particle_factor_agreement", "particle_factor_variable"},
        "particle_factor_model": {"polar_closed", "polar_recover", "particle_factor_return"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_factor_return")
    require({"graph_line_witness", "graph_null_line", "thermal_reading", "thermal_projection_count",
             "particle_product_thermal", "particle_diagonal_exact", "particle_rectangle",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_factor_model"} - reached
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
            "Changed diagonal proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed factor proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the factor and displacement tests,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
