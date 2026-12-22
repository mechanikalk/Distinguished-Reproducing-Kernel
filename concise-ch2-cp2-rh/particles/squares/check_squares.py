"""Replay the square test and one unit comparison from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "pairs"))
import check_pairs as prior
from check_pairs import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-squares"
MODULES = """
ParticleSquareEven ParticleSquareSlope ParticleSquareSample ParticleSquareRay
ParticleSquareLinear ParticleSquareCenter ParticleSquareExact ParticleSquareAffine
ParticleSquareMotion ParticleSquareDiagonal ParticleSquareComplete ParticleSquareExchange
ParticleSquareOutside ParticleSquareReturn ParticleSquareModel
""".split()
NAMES = """
particle_square_even particle_square_slope particle_square_blank particle_square_sample
particle_square_ray particle_square_linear particle_square_shift particle_square_translate
particle_square_center particle_square_center_unique particle_square_exact
particle_square_variable particle_square_affine particle_square_motion particle_square_diagonal
particle_square_resolution particle_square_complete particle_square_example
particle_square_exchange particle_square_outside particle_square_return particle_square_model
""".split()
PUBLIC = NS + "particle_square_return"
MODEL = NS + "particle_square_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticlePairReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered square source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed square claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream pair sources changed")
    files["verification/particle-pairs/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleSquareModel\n" + src)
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

    # The order and label must be derived before consulting the
    # reversal, critical, family, or gain classifications.
    for short, forbidden in {
        "ray": {"PowerSpace", "PairResolution", "OperatorGain", "SharedAtom", "particle_primitive_label"},
        "linear": {"PairResolution", "OperatorGain", "SharedAtom", "particle_primitive_label",
                   "particle_product_make", "particle_pair_order"},
        "center": {"particle_square_linear", "particle_square_ray", "particle_primitive_label"},
        "affine": {"particle_square_exchange", "particle_square_diagonal", "particle_square_motion"},
        "diagonal": {"particle_square_linear", "particle_square_resolution", "particle_partner_resolution"},
        "motion": {"particle_square_linear", "particle_square_diagonal", "particle_pair_order"},
        "exchange": {"particle_square_complete", "particle_square_diagonal"},
        "example": {"particle_square_outside", "particle_square_resolution"},
        "outside": {"particle_square_example", "particle_square_complete"},
    }.items():
        require(not closure("particle_square_" + short) & forbidden,
                "Imported a conclusion in " + short)
    edges = {
        "particle_square_even": {"raq_medial", "ri_half_unique", "ag_distrib", "ad_right"},
        "particle_square_slope": {"particle_square_even", "turn_exists", "an_fixed", "am_zero"},
        "particle_square_blank": {"particle_ray_same"},
        "particle_square_sample": {"particle_square_even", "particle_ray_factor", "particle_span"},
        "particle_square_ray": {"rr_root", "particle_square_sample", "particle_square_slope", "aq_quad",
                                "am_cancel", "am_zero"},
        "particle_square_linear": {"particle_square_ray", "particle_square_blank", "particle_components",
                                   "particle_section_aligned", "rpow_one"},
        "particle_square_exact": {"particle_square_linear", "particle_product_make", "particle_primitive_label"},
        "particle_square_shift": {"ag_distrib", "ad_right", "particle_section_aligned"},
        "particle_square_translate": {"particle_square_shift", "az_rotate"},
        "particle_square_center": {"particle_column", "particle_square_translate", "particle_section_single"},
        "particle_square_center_unique": {"particle_section_single", "particle_section_rows"},
        "particle_square_affine": {"particle_square_center", "particle_square_center_unique", "particle_square_exact",
                                   "particle_label_unique"},
        "particle_square_motion": {"particle_resolution_labels", "frame_action", "frame_separates",
                                   "particle_primitive_move", "frame_action_unique"},
        "particle_square_diagonal": {"particle_partner_onto", "particle_reverse_frame", "particle_frame_comparison",
                                     "particle_reverse_pair", "particle_partner_input"},
        "particle_square_resolution": {"particle_square_diagonal", "particle_square_exact",
                                       "particle_partner_resolution", "particle_primitive_label"},
        "particle_square_complete": {"particle_partner_span", "particle_partner_unique", "particle_square_resolution",
                                     "particle_partner_resolution"},
        "particle_square_exchange": {"particle_pair_order", "particle_pair_global", "particle_partner_odd",
                                     "rpow_cases", "particle_product_suffices", "particle_square_exact"},
        "particle_square_variable": {"particle_primitive", "particle_square_exact"},
        "particle_square_example": {"particle_reverse_frame", "particle_partner_labels", "particle_primitive_swap",
                                    "particle_frame_resolves"},
        "particle_square_outside": {"particle_product_make", "particle_unit_cells", "particle_square_exact",
                                    "particle_order_separate", "particle_partner_resolution"},
        "particle_square_return": {"polar_select", "hs_member_rule", "particle_transfer_critical", "thermal_census_shape",
                                   "particle_rectangle", "particle_contrast_selection", "particle_contrast_mode",
                                   "particle_grade_spectrum", "particle_primitive_gain", "particle_calibration",
                                   "particle_primitive_critical", "particle_reverse_exists", "particle_square_affine",
                                   "particle_square_motion", "particle_square_variable", "particle_square_exchange",
                                   "particle_square_complete", "particle_square_outside", "particle_square_example"},
        "particle_square_model": {"polar_closed", "polar_recover", "particle_square_return"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_square_return")
    require({"graph_line_witness", "graph_null_line", "thermal_reading", "thermal_projection_count",
             "particle_transfer_critical", "particle_exchange_mode", "particle_rectangle",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_square_model"} - reached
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
            "Changed pair proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed square proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the square and unit tests,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
