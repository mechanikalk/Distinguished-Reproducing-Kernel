"""Replay diagonal recovery from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "squares"))
import check_squares as prior
from check_squares import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-diagonal"
MODULES = """
ParticleDiagonalRead ParticleDiagonalNorm ParticleDiagonalScale ParticleDiagonalEven
ParticleDiagonalRadius ParticleDiagonalBasis ParticleDiagonalCube ParticleDiagonalSplit
ParticleDiagonalOdd ParticleDiagonalTurn ParticleDiagonalRay ParticleDiagonalLinear
ParticleDiagonalExact ParticleDiagonalKernel ParticleDiagonalSingle ParticleDiagonalOutside
ParticleDiagonalClosure ParticleDiagonalReturn ParticleDiagonalModel
""".split()
NAMES = """
JointNorm DiagonalPair particle_diagonal_total particle_diagonal_pos particle_diagonal_zero
particle_diagonal_rows particle_diagonal_scale particle_diagonal_phase particle_diagonal_input
particle_diagonal_sample particle_diagonal_even_axis particle_diagonal_even
particle_diagonal_balance particle_diagonal_two particle_diagonal_radius
particle_diagonal_basis_perp particle_diagonal_basis_sum particle_diagonal_basis_split
particle_diagonal_basis particle_diagonal_cube particle_diagonal_unwrap particle_diagonal_axes
particle_diagonal_split particle_diagonal_opposite particle_diagonal_square
particle_diagonal_odd particle_diagonal_turn particle_diagonal_average particle_diagonal_ray
particle_diagonal_center particle_diagonal_coeff particle_diagonal_read particle_diagonal_linear
particle_diagonal_self particle_diagonal_flip particle_diagonal_exact particle_diagonal_kernel
particle_diagonal_actions particle_diagonal_single particle_diagonal_outside
particle_diagonal_closure particle_diagonal_return particle_diagonal_model
""".split()
PUBLIC = NS + "particle_diagonal_return"
MODEL = NS + "particle_diagonal_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleSquareReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered diagonal source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed diagonal claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream square sources changed")
    files["verification/particle-squares/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleDiagonalModel\n" + src)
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

    # No conclusion inside the test. Recover linearity before using
    # labels, full comparisons, partners, or the gain classification.
    downstream = {"particle_square_exact", "particle_partner_resolution", "particle_square_diagonal",
                  "particle_square_complete", "particle_square_motion", "OperatorGain"}
    for name, forbidden in {
        "JointNorm": {"PairResolution", "SectionSpan", "OperatorGain", "SectionProduct", "PartnerRead",
                      "PlaneFrame", "PowerSpace"},
        "DiagonalPair": {"PairResolution", "SectionSpan", "OperatorGain", "SectionProduct", "PartnerRead",
                         "PlaneFrame", "PowerSpace"},
        "particle_diagonal_ray": downstream | {"particle_primitive_label", "PairResolution"},
        "particle_diagonal_linear": downstream | {"particle_primitive_label", "PairResolution"},
        "particle_diagonal_basis": downstream | {"particle_diagonal_linear", "particle_primitive_label"},
        "particle_diagonal_cube": downstream | {"particle_diagonal_exact", "PairResolution"},
        "particle_diagonal_exact": downstream,
        "particle_diagonal_single": downstream | {"particle_diagonal_exact"},
        "particle_diagonal_outside": downstream | {"particle_diagonal_single"},
    }.items():
        require(not closure(name) & forbidden, "Imported a conclusion in " + name)
    edges = {
        "DiagonalPair": {"JointNorm", "ap_value"},
        "particle_diagonal_odd": {"particle_diagonal_opposite", "particle_diagonal_balance",
                                  "particle_diagonal_scale", "particle_diagonal_square"},
        "particle_diagonal_average": {"particle_diagonal_turn", "particle_diagonal_odd",
                                      "particle_diagonal_balance", "particle_diagonal_scale"},
        "particle_diagonal_turn": {"turn_exists", "turn_star", "particle_diagonal_phase"},
        "particle_diagonal_radius": {"ro_proper"},
        "particle_diagonal_ray": {"particle_diagonal_average", "particle_diagonal_two",
                                  "particle_diagonal_radius", "particle_diagonal_zero"},
        "particle_diagonal_coeff": {"particle_components", "particle_square_blank"},
        "particle_diagonal_linear": {"particle_diagonal_ray", "particle_diagonal_center",
                                     "particle_diagonal_coeff", "particle_diagonal_read"},
        "particle_diagonal_basis": {"particle_frame_resolves", "particle_diagonal_basis_split"},
        "particle_diagonal_exact": {"particle_diagonal_linear", "particle_diagonal_flip",
                                    "particle_diagonal_basis", "particle_primitive_label",
                                    "particle_resolution_labels", "particle_diagonal_self"},
        "particle_diagonal_unwrap": {"particle_diagonal_cube"},
        "particle_diagonal_kernel": {"particle_diagonal_unwrap", "particle_diagonal_exact",
                                     "particle_frame_comparison", "particle_resolution_columns"},
        "particle_diagonal_actions": {"particle_read_action", "hs_same_group"},
        "particle_diagonal_single": {"particle_diagonal_linear", "particle_diagonal_basis_perp"},
        "particle_diagonal_outside": {"turn_star", "particle_power_gain", "particle_diagonal_linear",
                                      "particle_diagonal_exact", "particle_frame_comparison"},
        "particle_diagonal_closure": {"particle_diagonal_exact", "particle_primitive_swap",
                                      "particle_square_exact", "particle_partner_resolution"},
        "particle_diagonal_return": {"polar_select", "hs_member_rule", "particle_transfer_critical",
                                     "thermal_census_shape", "particle_rectangle", "particle_calibration",
                                     "particle_primitive_gain", "particle_primitive_critical",
                                     "particle_square_motion", "particle_square_example",
                                     "particle_diagonal_single", "particle_diagonal_outside",
                                     "particle_diagonal_exact", "particle_diagonal_actions",
                                     "particle_diagonal_kernel", "particle_diagonal_closure"},
        "particle_diagonal_model": {"polar_closed", "polar_recover", "particle_diagonal_return"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_diagonal_return")
    require({"graph_line_witness", "graph_null_line", "thermal_reading", "thermal_projection_count",
             "particle_transfer_critical", "particle_exchange_mode", "particle_rectangle",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_diagonal_model"} - reached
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
            "Changed square proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed diagonal proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the complete diagonal test,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
