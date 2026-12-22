"""Replay the operator and product tests against the locked sector proof."""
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
sys.path.insert(0, str(HERE.parent / "sectors"))
import check_sectors as prior
from check_sectors import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-operators"
MODULES = """
ParticleOperator ParticleWeightedBuild ParticleWeightedOperator ParticleOperatorRead
ParticleFixedChart ParticleOperatorAgreement ParticleOperatorFixed ParticleOperatorUnit
ParticleOperatorClass ParticleOperatorProbe ParticleOperatorScalar ParticleOperatorLift
ParticleOperatorProduct ParticleOperatorPowers ParticleOperatorCounts ParticleOperatorReturn
ParticleOperatorModel
""".split()
NAMES = """
SharedOperator WeightedSections OperatorRead particle_weighted_read particle_law_forward
particle_weighted_build particle_weighted_unique particle_weighted_operator
particle_operator_read particle_fixed_chart particle_operator_equalizer particle_unit_cyclic
particle_operator_agree particle_operator_fixed particle_fixed_parts particle_operator_unit
particle_operator_class particle_weighted_rows particle_operator_rows particle_operator_probes
particle_operator_tomography particle_operator_unique particle_weighted_scalar
particle_operator_scalar OperatorMode particle_operator_lift particle_operator_modes
particle_operator_distinct VariableAtom SectionProduct ProductMember particle_product_power
particle_variable_order particle_linear_indivisible particle_column_products particle_primitive
particle_operator_primitive particle_operator_labels particle_operator_return
particle_operator_model
""".split()
PUBLIC = NS + "particle_operator_return"
MODEL = NS + "particle_operator_model"
rank = prior.prior
exchange = rank.prior
response = exchange.prior
sections = response.prior
PACKAGES = (sections, response, exchange, rank, prior)
ENTRIES = [*sections.PUBLIC, response.PUBLIC, exchange.PUBLIC, rank.PUBLIC, prior.PUBLIC]
EXAMPLES = [*sections.MODELS, response.MODEL, exchange.MODEL, rank.MODEL, prior.MODEL]
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = {"ParticleSectorReturn"}
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered operator source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed operator claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream sector sources changed")
    files["verification/particle-sectors/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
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
    check.write_text("import ParticleOperatorModel\n" + src)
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

    # The operator question must not presuppose the form of its solution.
    # Likewise the product test must not encode an order or spectral label.
    support = {"ShellProjection", "ReportSlots"}
    measured = {"ProjectionCensus", "SectorCensus", "ZLabel",
                "TransferTest", "ReportRates", "ExchangeMode", "RadialMode", "OperatorMode"}
    grading = {"SectionOrder", "SectionPower", "PowerSpace", "SectionChart", "RayLaw"}
    for name in ("SharedOperator", "OperatorRead", "SectionProduct", "VariableAtom", "ProductMember"):
        require(not closure(name) & (measured | support | grading | {"WeightedSections", "DegreeRow", "Blend"}),
                "Assumed decomposition or response in " + name)
    require(not closure("OperatorMode") & {"WeightedSections", "SharedAtom", "ProductMember"},
            "Circular lift")
    require(not closure("WeightedSections") & {"SharedOperator", "OperatorRead", "TableAction"},
            "Circular representation")
    # The earlier chart and census theorems also return slot support.
    # Only destructuring those conclusions uses ReportSlots directly.
    for name in NAMES:
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        allowed = {"ReportSlots"} if name in {"particle_fixed_chart", "particle_operator_primitive"} else set()
        require(direct & support == allowed, "Unexpected direct thermal support in " + name)
    for name in ("particle_operator_class", "particle_operator_scalar", "particle_operator_tomography",
                 "particle_primitive"):
        require(not closure(name) & measured, "Prescribed spectral label or census in " + name)
    require(not closure("particle_primitive") & {"SharedOperator", "OperatorRead", "WeightedSections"},
            "Circular product criterion")
    edges = {
        "particle_weighted_build": {"particle_direct_sum", "particle_blend_move"},
        "particle_weighted_operator": {"particle_weighted_build", "particle_weighted_unique",
                                       "particle_law_forward", "particle_ray_scale", "particle_ray_add"},
        "particle_law_forward": {"hs_action_linear", "hs_action_reverse"},
        "particle_operator_read": {"particle_column_law", "particle_weighted_read", "particle_row_terms",
                                   "particle_blend_scale", "am_cancel"},
        "particle_fixed_chart": {"particle_transverse", "turn_star", "particle_interpolate",
                                 "particle_flat_chart", "particle_chart_complete"},
        "particle_unit_cyclic": {"particle_generate", "particle_space_split", "particle_direct_sum"},
        "particle_operator_agree": {"particle_operator_equalizer", "particle_unit_cyclic"},
        "particle_operator_unit": {"particle_operator_fixed", "particle_fixed_parts", "particle_fixed_chart"},
        "particle_operator_class": {"particle_operator_unit", "particle_weighted_operator",
                                    "particle_operator_agree"},
        "particle_operator_probes": {"particle_distinguish", "particle_operator_read"},
        "particle_operator_tomography": {"particle_operator_class", "particle_operator_probes",
                                        "particle_operator_rows", "particle_row_count"},
        "particle_weighted_scalar": {"particle_order_separate", "particle_space_split", "particle_pure_coeff"},
        "particle_operator_scalar": {"particle_atoms", "particle_weighted_scalar", "am_cancel"},
        "particle_operator_lift": {"particle_operator_tomography", "particle_weighted_operator",
                                   "particle_operator_read"},
        "particle_operator_modes": {"particle_sector_modes", "particle_operator_lift"},
        "particle_operator_distinct": {"particle_exchange_separate", "particle_operator_unique",
                                       "particle_operator_lift", "particle_operator_rows"},
        "particle_product_power": {"rpow_add", "particle_reassociate", "am_compose"},
        "particle_linear_indivisible": {"particle_product_power", "particle_order_separate",
                                        "particle_variable_order", "roc_gap"},
        "particle_column_products": {"particle_reference", "particle_column_law", "particle_power_space"},
        "particle_primitive": {"particle_four_atoms", "particle_linear_indivisible", "particle_column_products"},
        "particle_operator_primitive": {"particle_primitive", "particle_label_rows", "particle_sector_census",
                                        "particle_operator_lift"},
        "particle_operator_labels": {"particle_operator_distinct", "particle_exchange_spectrum",
                                     "particle_labels"},
        "particle_operator_return": {"polar_select", "hs_member_rule", "particle_operator_labels",
                                     "particle_operator_primitive", "particle_operator_modes",
                                     "particle_operator_scalar", "particle_transfer_test", "particle_report_rates"},
        "particle_operator_model": {"polar_closed", "polar_recover", "particle_operator_return"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_operator_return")
    require({"graph_line_witness", "graph_null_line", "thermal_reading", "thermal_projection_count",
             "particle_transfer_critical", "particle_exchange_mode", "particle_rectangle",
             "particle_block_realize", "particle_block_complete"} <= reached,
            "Missing critical, thermal or rank comparison")
    unused = set(NAMES) - {"particle_operator_model"} - reached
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
            "Changed sector proof")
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed operator proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified the operators and section products,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
