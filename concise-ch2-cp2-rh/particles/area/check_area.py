"""Replay the signed area comparison from the locked input."""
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
sys.path.insert(0, str(HERE.parent / "tripod"))
import check_tripod as prior
from check_tripod import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-area"
MODULES = """
ParticleAreaOutput ParticleAreaExpand ParticleAreaRead ParticleAreaTotal ParticleAreaOrder
ParticleAreaBalance ParticleAreaSum ParticleAreaSquare ParticleAreaScale ParticleAreaCompare
ParticleAreaRoot ParticleAreaNeighbor ParticleAreaSelect ParticleAreaFrame ParticleAreaReturn
ParticleAreaModel
""".split()
NAMES = """
AreaOutput particle_area_unique particle_area_expand particle_area_double particle_area_read
particle_area_build particle_area_total particle_area_coords particle_area_order
particle_area_balance particle_area_sum particle_area_square particle_area_scale
particle_area_compare particle_area_root particle_area_neighbor particle_area_select
particle_area_distinguish particle_area_frame particle_area_return particle_area_model
""".split()
PUBLIC = NS + "particle_area_return"
MODEL = NS + "particle_area_model"
sections = prior.sections
PACKAGES = (*prior.PACKAGES, prior)
ENTRIES = [*prior.ENTRIES, prior.PUBLIC]
EXAMPLES = [*prior.EXAMPLES, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleTripodReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered area source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed area claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream tripod sources changed")
    files["verification/particle-tripod/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleAreaModel\n" + src)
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

    # The area equation has no coefficient, scale, pairing or cycle in its definition.
    # Establish the two-order identity without invoking either selection method.
    selected = {"CyclicAxis", "particle_tripod_select", "particle_tripod_equation",
                "particle_tripod_classify", "particle_tripod_joint", "particle_area_select",
                "particle_area_frame", "particle_area_return", "particle_area_model"}
    measured = {"ColumnPair", "particle_tripod_orthogonal", "particle_tripod_split",
                "particle_metric_pair", "PartnerRead"}
    phase = {"particle_tripod_phase", "particle_area_root"}
    for short, forbidden in {
        "AreaOutput": selected | measured | phase | {"PlaneFit", "BlockTwo", "CyclicMean",
            "SectionMove", "am_star", "PowerSpace", "particle_area_read", "SplitMotion"},
        "particle_area_unique": selected | measured | phase | {"particle_area_read"},
        "particle_area_total": selected | measured | phase | {"particle_area_order", "CyclicMean"},
        "particle_area_order": selected | measured | phase | {"particle_area_balance"},
        "particle_area_sum": selected | measured | phase | {"particle_area_square", "particle_area_scale"},
        "particle_area_scale": selected | measured | phase | {"particle_area_sum", "particle_area_balance"},
        "particle_area_compare": selected | measured | phase,
        "particle_area_neighbor": selected | measured | phase,
        "particle_area_root": selected | measured | {"AreaOutput", "PowerSpace"},
    }.items():
        require(not closure(short) & forbidden, "Imported a conclusion in " + short +
                " " + str(sorted(closure(short) & forbidden)))
    edges = {
        "AreaOutput": {"wa", "IntrinsicSum"},
        "particle_area_unique": {"particle_section_single", "wa_read", "wa_other", "frame_separates"},
        "particle_area_expand": {"az_expand", "particle_blend_add", "particle_coupling_read"},
        "particle_area_read": {"particle_area_expand", "particle_area_double", "area_right",
                               "area_scale_right", "wa_flip", "wa_first", "wa_second"},
        "particle_area_build": {"particle_frame_make", "particle_area_read", "ap_coordinates"},
        "particle_area_total": {"particle_block_complete", "particle_area_build", "particle_area_unique"},
        "particle_area_coords": {"particle_area_build", "particle_area_unique"},
        "particle_area_order": {"particle_area_coords", "ag_distrib", "defect_assoc"},
        "particle_area_balance": {"raq_medial", "raq_cross", "ad_right"},
        "particle_area_sum": {"particle_area_order", "particle_area_balance", "frame_separates"},
        "particle_area_square": {"particle_area_order", "frame_separates"},
        "particle_area_scale": {"particle_area_square", "ri_two_live", "am_cancel"},
        "particle_area_compare": {"particle_area_sum", "particle_area_scale", "particle_area_total"},
        "particle_area_root": {"particle_tripod_phase", "rr_square_split"},
        "particle_area_neighbor": {"particle_cyclic_mean", "particle_tripod_neighbor",
                                   "particle_area_compare", "particle_block_complete"},
        "particle_area_select": {"particle_area_neighbor", "particle_area_root", "particle_space_pull",
                                 "particle_area_total", "particle_tripod_equation", "particle_tripod_form"},
        "particle_area_distinguish": {"particle_metric_single", "particle_metric_separation",
                                       "particle_metric_move", "ap_unique"},
        "particle_area_frame": {"particle_area_distinguish", "particle_area_select", "particle_metric_frame", "particle_tripod_joint",
                                "particle_primitive_swap", "particle_reverse_all", "particle_cyclic_unique"},
        "particle_area_return": {"particle_area_frame", "polar_select", "hs_member_rule",
                                 "particle_third_balance", "particle_factor_gap", "particle_center_roots"},
        "particle_area_model": {"particle_area_return", "polar_recover", "polar_closed"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_area_return")
    require({"graph_line_witness", "thermal_reading", "thermal_projection_count",
             "particle_factor_complete", "particle_diagonal_exact", "particle_third_census",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_area_model"} - reached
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
            "Changed tripod proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed area proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the signed area comparison,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
