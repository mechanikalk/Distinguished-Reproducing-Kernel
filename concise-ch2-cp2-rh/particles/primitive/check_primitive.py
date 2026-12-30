"""Replay the primitive readings and reversal tests from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "contrast"))
import check_contrast as prior
from check_contrast import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-primitive"
MODULES = """
ParticlePrimitiveLabel ParticlePrimitiveOrbit ParticlePrimitivePerp ParticlePrimitiveRead
ParticlePrimitiveReverse ParticlePrimitiveSquare ParticlePrimitivePhase ParticlePrimitivePin
ParticlePrimitiveSwap ParticlePrimitiveComplete ParticlePrimitiveGain ParticlePrimitiveSum
ParticlePrimitiveResolution ParticlePrimitiveReturn ParticlePrimitiveModel
""".split()
NAMES = """
particle_primitive_label particle_primitive_move particle_primitive_orbit
particle_primitive_perp JointReading particle_primitive_basis particle_label_unique
particle_read_action particle_joint_labels ReverseReading particle_reverse_pair
particle_reverse_linear particle_unit_cells particle_reverse_skew particle_reverse_square
particle_reverse_cycle particle_reverse_turn particle_reverse_exists particle_reverse_frame
particle_reverse_phase particle_reverse_all particle_reverse_pin particle_reverse_global
particle_primitive_swap particle_primitive_complete particle_primitive_partner
particle_primitive_critical particle_primitive_gain particle_primitive_joint OutputRows
PairResolution particle_frame_coeff particle_frame_restore particle_frame_comparison
particle_frame_resolves particle_resolution_labels particle_resolution_single
particle_resolution_columns particle_primitive_return particle_primitive_model
""".split()
PUBLIC = NS + "particle_primitive_return"
MODEL = NS + "particle_primitive_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleContrastReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered primitive source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed primitive claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream contrast sources changed")
    files["verification/particle-contrast/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticlePrimitiveModel\n" + src)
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

    # Test the raw observations separately from their classification.
    selected = {"SectionSpan", "SectionPower", "PowerSpace", "OperatorGain",
                "VariableAtom", "SharedAtom", "ProjectionTrace", "Critical"}
    for name in ("PairResolution", "JointReading", "ReverseReading"):
        require(not closure(name) & (selected | {"PlaneFrame", "NormAt", "TableAction"}),
                "Assumed a selected state or frame in " + name)
    require(not closure("PairResolution") & {"JointReading", "ReverseReading", "hs_isometry"},
            "Pairing test assumed kernel transport")
    require(not closure("ReverseReading") & {"am_star", "ap_value", "IntrinsicSum", "Turn"},
            "Reversal assumed a scalar or sign law")
    for name in ("particle_resolution_labels", "particle_resolution_single", "particle_joint_labels"):
        require(not closure(name) & (selected | {"particle_primitive_label", "ReverseReading"}),
                "Assumed primitive classification in " + name)
    require("JointReading" not in closure("particle_resolution_labels") and
            "PairResolution" not in closure("particle_joint_labels"),
            "Dependent reconstruction tests")
    require(not closure("particle_reverse_square") & {"hs_perp_exists", "particle_reverse_exists",
                                                       "particle_reverse_global"},
            "Special example supplied the universal sign")
    require(not closure("particle_reverse_global") & {"particle_reverse_exists", "particle_reverse_all"},
            "Special example supplied phase rigidity")
    edges = {
        "particle_primitive_label": {"particle_block_complete", "particle_block_realize", "particle_frame_dual",
                                     "particle_frame_pair", "particle_section_single", "particle_section_rows"},
        "particle_primitive_move": {"hs_action_linear", "ap_unique"},
        "particle_primitive_orbit": {"particle_primitive_move", "shell_orbit"},
        "particle_primitive_perp": {"frame_complete", "frame_separates", "ap_divide", "particle_reassociate"},
        "particle_label_unique": {"particle_primitive_basis", "frame_separates", "ap_swap"},
        "particle_read_action": {"hs_complete_action", "hs_pair_to_action", "hs_action_linear"},
        "particle_joint_labels": {"particle_read_action", "particle_primitive_move", "frame_action",
                                  "frame_separates", "hs_pair_to_action"},
        "particle_reverse_pair": {"hs_table_reversal", "hs_unique", "hs_match_of_cells"},
        "particle_reverse_linear": {"hs_table_reversal", "hs_reversing_rigid", "hs_extend_total"},
        "particle_unit_cells": {"hs_match_real", "ac_unit"},
        "particle_reverse_skew": {"particle_reverse_linear", "particle_unit_cells", "ah_add_right", "ap_add"},
        "particle_reverse_square": {"particle_reverse_pair", "particle_reverse_skew", "ah_anisotropic",
                                    "hs_negate_pair", "ri_half_unique"},
        "particle_reverse_cycle": {"particle_reverse_square", "ri_half_unique"},
        "particle_reverse_turn": {"particle_reverse_linear", "turn_star"},
        "particle_reverse_exists": {"hs_perp_exists", "particle_reverse_pair", "particle_reverse_square"},
        "particle_reverse_frame": {"particle_reverse_pair", "particle_unit_cells"},
        "particle_reverse_phase": {"hs_phase_central", "particle_reverse_pair", "particle_primitive_move"},
        "particle_reverse_all": {"particle_reverse_exists", "frame_phase", "particle_reverse_phase"},
        "particle_reverse_pin": {"particle_reverse_skew", "particle_reverse_pair", "frame_separates"},
        "particle_reverse_global": {"particle_reverse_pin", "particle_reverse_phase", "particle_action_cancel"},
        "particle_primitive_swap": {"particle_primitive_perp", "particle_primitive_move", "frame_action"},
        "particle_primitive_complete": {"particle_joint_labels", "frame_complete"},
        "particle_primitive_partner": {"particle_joint_labels", "particle_reverse_all", "particle_label_unique"},
        "particle_primitive_critical": {"particle_primitive_orbit", "particle_primitive_complete",
                                        "particle_contrast_critical"},
        "particle_primitive_gain": {"ri_half_unique", "am_move"},
        "particle_primitive_joint": {"hs_same_group", "particle_joint_labels", "particle_primitive_swap",
                                     "particle_primitive_label"},
        "particle_frame_restore": {"frame_expansion", "particle_frame_coeff"},
        "particle_frame_comparison": {"particle_frame_coeff", "ah_add_right", "ah_right"},
        "particle_frame_resolves": {"particle_frame_comparison", "particle_frame_restore"},
        "particle_resolution_labels": {"particle_frame_resolves", "particle_frame_comparison",
                                       "hs_pair_to_action", "particle_primitive_move"},
        "particle_resolution_single": {"particle_resolution_labels", "am_star_zero"},
        "particle_resolution_columns": {"particle_resolution_labels", "particle_joint_labels"},
        "particle_primitive_return": {"particle_resolution_columns", "particle_calibration",
                                      "particle_transfer_critical", "thermal_census_shape", "particle_rectangle","polar_select", "hs_member_rule", "particle_primitive", "particle_grade_spectrum",
                                      "particle_contrast_selection", "particle_contrast_mode", "particle_contrast_square",
                                      "particle_primitive_joint", "particle_resolution_single", "particle_reverse_global",
                                      "particle_primitive_partner", "particle_primitive_critical"},
        "particle_primitive_model": {"polar_closed", "polar_recover", "particle_primitive_return"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_primitive_return")
    require({"graph_line_witness", "graph_null_line", "thermal_reading", "thermal_projection_count",
             "particle_transfer_critical", "particle_exchange_mode", "particle_rectangle",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_primitive_model"} - reached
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
            "Changed contrast proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed primitive proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the primitive readings and partner reversal,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
