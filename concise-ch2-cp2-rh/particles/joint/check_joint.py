"""Replay the joint scaling and response classification from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "traces"))
import check_traces as prior
from check_traces import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-joint"
MODULES = """
ParticleJointLow ParticleJointPower ParticleJointPeak ParticleJointRead ParticleJointAxis
ParticleJointFrame ParticleJointTransport ParticleJointSplit ParticleJointUnique
ParticleJointOnly ParticleJointCensus ParticleJointPair ParticleJointWitnesses
ParticleJointCarry ParticleJointReference ParticleJointReturnLine ParticleJointAlign
ParticleJointCover ParticleJointEigen ParticleJointScalar ParticleJointProduct
ParticleJointBranch ParticleJointSix ParticleJointFour ParticleJointCases ParticleJointRecover
ParticleJointLine ParticleJointCritical ParticleJointAll ParticleJointReturn ParticleJointModel
""".split()
NAMES = """
particle_joint_low particle_joint_read particle_joint_inherit particle_joint_power
particle_joint_peak JointMode JointParts particle_joint_add particle_joint_axis
particle_joint_frame particle_joint_transport particle_joint_split particle_joint_ray
particle_joint_unique particle_joint_decompose particle_joint_indices particle_joint_row
particle_joint_only particle_joint_census particle_joint_exchange particle_joint_pair
JointWitnesses particle_joint_carry particle_joint_reference particle_joint_return_line
particle_joint_relabel particle_joint_align particle_joint_distinct particle_joint_cover
particle_joint_eigen_step particle_joint_eigen particle_joint_scalar_actions
particle_joint_scalar_gain particle_joint_scalar_linear particle_joint_scalar
particle_joint_product particle_joint_branch particle_joint_alternative particle_joint_six
particle_joint_four particle_joint_cases particle_joint_recover particle_joint_line
particle_joint_critical particle_joint_all particle_joint_return particle_joint_model
""".split()
PUBLIC = NS + "particle_joint_return"
MODEL = NS + "particle_joint_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleTraceReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered joint source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed joint claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream trace sources changed")
    files["verification/particle-traces/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleJointModel\n" + src)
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

    # Classify arbitrary readings and construct the fixed quadratic
    # before using the aligned examples in the converse direction.
    examples = {"JointWitnesses", "particle_joint_reference", "particle_joint_cover",
                "particle_joint_align", "particle_joint_carry", "particle_joint_cases"}
    for short, forbidden in {
        "JointMode": examples | {"JointParts", "SharedRay", "FrameZeros", "SixthPair",
                                 "ResolvedLine", "MotionGain", "SplitMotion", "Critical"},
        "JointParts": examples | {"ResolvedLine", "SixthPair"},
        "particle_joint_split": examples | {"particle_joint_unique", "particle_joint_only"},
        "particle_joint_only": examples | {"JointParts", "particle_joint_six"},
        "particle_joint_critical": examples | {"particle_joint_alternative"},
        "particle_joint_alternative": examples | {"JointMode", "JointParts", "ResolvedLine",
                                                  "FrameZeros", "particle_joint_four"},
        "particle_joint_recover": examples | {"particle_joint_return"},
        "particle_joint_peak": examples | {"JointMode", "JointParts"},
        "particle_joint_census": examples | {"particle_joint_six"},
    }.items():
        require(not closure(short) & forbidden, "Imported a conclusion in " + short +
                " " + str(sorted(closure(short) & forbidden)))
    edges = {
        "JointMode": {"PowerSpace", "TraceGain"},
        "JointParts": {"JointMode", "SectionAdd", "Equivalent"},
        "JointWitnesses": {"JointMode", "ResolvedLine"},
        "particle_joint_low": {"particle_block_complete", "particle_primitive_label"},
        "particle_joint_peak": {"particle_trace_sign", "particle_trace_move", "particle_factor_reciprocal"},
        "particle_joint_inherit": {"particle_power_gain", "particle_trace_cancel", "particle_joint_read"},
        "particle_joint_power": {"particle_trace_split", "particle_joint_inherit"},
        "particle_joint_split": {"particle_direct_sum", "particle_joint_power", "particle_joint_low"},
        "particle_joint_ray": {"particle_direct_sum", "particle_parts_sum"},
        "particle_joint_unique": {"particle_joint_ray", "particle_parts_unique", "particle_trace_unique"},
        "particle_joint_decompose": {"particle_joint_split", "particle_joint_unique"},
        "particle_joint_only": {"particle_joint_power", "particle_joint_low", "particle_trace_choice",
                                 "particle_spectrum", "particle_joint_indices"},
        "particle_joint_census": {"particle_atoms", "particle_order_separate", "thermal_census_shape"},
        "particle_joint_axis": {"particle_factor_eigen", "particle_product_axis", "particle_power_gain"},
        "particle_joint_frame": {"particle_line_basis", "particle_product_line", "particle_line_products"},
        "particle_joint_pair": {"particle_factor_inverse", "particle_joint_exchange"},
        "particle_joint_reference": {"particle_factor_complete", "particle_joint_frame", "particle_joint_axis",
                                      "particle_trace_gain_product", "particle_joint_peak"},
        "particle_joint_align": {"particle_joint_pair", "particle_joint_reference", "particle_joint_carry",
                                  "particle_joint_transport", "particle_joint_return_line"},
        "particle_joint_distinct": {"particle_orbit_distinct", "particle_orbit_class"},
        "particle_joint_cover": {"particle_joint_distinct"},
        "particle_joint_scalar": {"particle_joint_scalar_gain", "particle_trace_phase"},
        "particle_joint_branch": {"particle_line_basis", "particle_joint_eigen", "particle_factor_unique"},
        "particle_joint_product": {"particle_trace_gain_product", "particle_orbit_product_zero"},
        "particle_joint_alternative": {"particle_joint_branch", "particle_joint_product", "particle_factor_inverse"},
        "particle_joint_four": {"particle_joint_scalar", "particle_joint_low", "particle_joint_indices"},
        "particle_joint_six": {"particle_joint_only", "particle_joint_row"},
        "particle_joint_cases": {"particle_joint_alternative", "particle_joint_peak", "particle_joint_four",
                                  "particle_joint_align", "particle_joint_six"},
        "particle_joint_recover": {"particle_joint_alternative", "particle_joint_pair", "particle_joint_scalar"},
        "particle_joint_critical": {"particle_joint_indices", "particle_joint_low", "particle_factor_reciprocal",
                                     "graph_line_witness", "graph_null_line", "particle_joint_scalar_actions"},
        "particle_joint_all": {"particle_factor_inverse", "particle_joint_cases", "particle_joint_line",
                                "particle_joint_decompose", "particle_joint_peak", "particle_joint_recover"},
        "particle_joint_return": {"polar_select", "hs_member_rule", "particle_factor_six", "particle_factor_gap",
                                   "sixth_pair", "particle_joint_all", "particle_joint_reference",
                                   "particle_joint_critical", "particle_joint_scalar_actions",
                                   "particle_joint_census", "particle_joint_cover"},
        "particle_joint_model": {"polar_closed", "polar_recover", "particle_joint_return"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_joint_return")
    require({"graph_line_witness", "thermal_reading", "thermal_projection_count",
             "particle_factor_three", "particle_diagonal_exact", "graph_null_line",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_joint_model"} - reached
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
            "Changed trace proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed joint proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the joint response classification,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
