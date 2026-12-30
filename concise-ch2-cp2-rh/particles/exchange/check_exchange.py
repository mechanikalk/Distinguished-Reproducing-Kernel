"""Replay the discrete exchange against the locked response and particle proofs."""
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
sys.path.insert(0, str(HERE.parent / "response"))
import check_response as prior
from check_response import ROOT, NS, JOINT, lock, require, sha

SAVED = ROOT / "verification" / "particle-exchange"
MODULES = """
ParticleBalance ParticleRectangle ParticleSecant ParticleTransferTest ParticleExchange
ParticleIncrements ParticleTelescope ParticleInterior ParticleIntertwine ParticleExchangeMode
ParticleExchangeSpectrum ParticleRates ParticleHermitian ParticleEdges
ParticleRateIdentification ParticleAllReports ParticlePairing ParticleFormSum ParticleFullForm
ParticleExchangeReturn ParticleExchangeModel
""".split()
NAMES = """
ExchangeGap ExchangePair particle_gap particle_balance_factor particle_balance ReportRectangle
particle_rectangle_grid particle_rectangle SecantFactors particle_secant_rows
particle_secant_factor particle_secant particle_secant_at_unit particle_secant_unit TransferStep
TransferTest particle_transfer_row particle_transfer_critical particle_transfer_unique
particle_transfer_test ExchangeAction particle_exchange_middle particle_exchange
particle_exchange_steps particle_exchange_unique particle_regroup particle_merge
particle_increments particle_entry_read particle_flux_differences particle_telescope
particle_first_inner particle_second_inner particle_last_report particle_gap_return
particle_two_gaps particle_intertwine ExchangeMode particle_blend_move particle_exchange_output
particle_exchange_mode particle_exchange_normal particle_exchange_separate
particle_exchange_spectrum ReportRates particle_single_count particle_report_rates ExchangeForm
particle_form_factor particle_hermitian particle_edge_energy ReportEdge particle_report_edge
particle_edges particle_exchange_move particle_rate_identification particle_all_reports
WeightedTerm ReportPairing particle_weighted_total particle_weighted_congr particle_weighted_sum
particle_edge_terms particle_pairing_edges ExchangeFormSum particle_form_sum_rows
particle_form_sum particle_energy_sum particle_full_form particle_exchange_return
particle_exchange_model
""".split()
PUBLIC = NS + "particle_exchange_return"
MODEL = NS + "particle_exchange_model"
GENERAL = prior.GENERAL + [PUBLIC]
ROOTS = prior.ROOTS + [PUBLIC, MODEL]


def sources():
    approved = set(["ParticleCensus", "ParticleResponseReturn"])
    files = [HERE / (name + ".lean") for name in MODULES]
    require(set(files) == set(HERE.glob("*.lean")), "Unregistered exchange source")
    names = []
    for path in files:
        source = path.read_text()
        lock.local_header(source, approved)
        added = re.findall(r"^(?:theorem|def) (\w+)", source, re.M)
        require(added == re.findall(r"^#print axioms (\w+)$", source, re.M), "Axiom reports " + path.name)
        names.extend(added)
        approved.add(path.stem)
    require(names == NAMES, "Changed exchange claim list")
    return files


def hashes():
    summary = json.loads((prior.SAVED / "summary.json").read_text())
    files = prior.hashes()
    require(files == summary["sources"], "Upstream response sources changed")
    files["verification/particle-response/summary.json"] = sha((prior.SAVED / "summary.json").read_bytes())
    for path in [*sources(), ROOT / "RHZonalSymbol.lean"]:
        files[str(path.relative_to(ROOT))] = sha(path.read_bytes())
    return files


def driver(stage):
    # Reuse the verified proof-writing and corruption checks. Replay the
    # new public entry and the old ones together without either field model.
    check = prior.driver(stage)
    src = check.read_text()
    old = "  let general ← collect src [" + ", ".join("`"+n for n in prior.GENERAL) + "]"
    probe = lock.kernel_probe([*prior.prior.PUBLIC, prior.PUBLIC])
    require(src.count(old) == src.count(probe) == 1, "Review changed replay driver")
    src = src.replace(old, old[:-1] + ", `" + PUBLIC + "]")
    src = src.replace(probe, lock.kernel_probe([*prior.prior.PUBLIC, prior.PUBLIC, PUBLIC]))
    src = src.replace(prior.PUBLIC + "]?", PUBLIC + "]?")
    require(PUBLIC + "]?" in src, "Review corrupted proof target")
    check.write_text("import ParticleExchangeModel\n" + src)
    (stage / "roots").write_text("\n".join(ROOTS))
    (stage / "groups").write_text("\n".join(n + " " + NS + n for n in NAMES))
    return check


def replay(prepared=False):
    base = prior.prior.thermal.setup()
    before = hashes()
    for name in [*prior.prior.GEOMETRY, "RHZonalSymbol"]:
        source = base.BUILD / (name + ".lean")
        tag = json.loads(source.with_suffix(".json").read_text())
        require(source.read_bytes() == (ROOT / source.name).read_bytes() and
                base.digest(source.with_suffix(".olean")) == tag[1], "Refresh " + name)
    dependency = [*prior.prior.sources(), *prior.sources()]
    files = sources()
    cwd = Path.cwd()
    print("One guarded worker,", base.BUDGET, "MiB maximum", flush=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".build") as folder:
        stage = Path(folder)
        for path in [*dependency, *files]:
            shutil.copyfile(path, stage / path.name)
        subprocess.run(["patch", "-s", "-p1", "-i", str(prior.prior.thermal.prior.PATCH)], cwd=stage, check=True)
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

    # Neither the rectangular census nor the transfer test uses a flux,
    # a response equation, a label, or a prescribed matrix.
    observables = {"ReportRectangle", "TransferStep", "TransferTest", "ReportRates",
                   "ExchangeGap", "ExchangePair", "ExchangeForm", "ExchangeAction", "ExchangeMode"}
    excluded = {"ZLabel", "ZFlux", "ZStep", "RadialFlux", "RadialMode", "FluxAction",
                "FluxEntry", "DegreeCoordinates", "ContractionLaw", "SecantFactors"}
    for name in observables | {"particle_report_rates", "particle_rate_identification",
                                "particle_edges", "particle_transfer_test"}:
        require(not closure(name) & excluded, "Circular comparison in " + name)
    require(not closure("ExchangeAction") & {"ReportRates", "TransferTest", "ReportRectangle"},
            "Exchange action fixes the rates in advance")
    require(not closure("particle_intertwine") & {"RadialMode", "ExchangeMode", "ZLabel", "ZFlux"},
            "Comparison uses mode information")
    edges = {
        "particle_rectangle_grid": {"thermal_projection_count", "thermal_index_same", "count_remainder"},
        "particle_rectangle": {"thermal_index_cut", "particle_rectangle_grid"},
        "particle_transfer_critical": {"particle_calibration", "particle_row_normal"},
        "particle_transfer_test": {"particle_transfer_critical", "particle_transfer_unique", "particle_transfer_row"},
        "particle_report_rates": {"particle_rectangle", "particle_transfer_test"},
        "particle_rate_identification": {"particle_report_rates", "particle_exchange_unique", "particle_exchange_move"},
        "particle_edges": {"particle_report_edge"},
        "particle_report_edge": {"particle_balance", "particle_hermitian", "particle_edge_energy"},
        "particle_hermitian": {"particle_form_factor", "am_anti"},
        "particle_edge_energy": {"particle_form_factor", "ro_diag", "hs_pair_product"},
        "particle_intertwine": {"particle_flux_differences", "particle_increments", "particle_two_gaps",
                                "particle_first_inner", "particle_second_inner", "particle_last_report"},
        "particle_exchange_output": {"particle_intertwine", "particle_exchange"},
        "particle_exchange_mode": {"particle_exchange_output", "particle_basis_at", "particle_intertwine"},
        "particle_exchange_spectrum": {"particle_comparison", "particle_change", "particle_exchange_mode"},
        "particle_exchange_separate": {"particle_exchange_normal", "particle_comparison"},
        "particle_full_form": {"particle_pairing_edges", "particle_form_sum", "particle_energy_sum"},
        "particle_exchange_return": {"particle_full_form", "particle_contraction", "particle_weight_unique",
                                     "polar_select", "hs_member_rule", "particle_single_count", "particle_secant",
                                     "particle_secant_unit", "particle_transfer_test", "particle_report_rates",
                                     "particle_rate_identification", "particle_all_reports", "particle_edges",
                                     "particle_exchange_separate", "particle_exchange_spectrum", "particle_labels"},
        "particle_exchange_model": {"polar_closed", "polar_recover", "particle_exchange_return"},
    }
    for name, required in edges.items():
        direct = {n.rsplit(".", 1)[-1] for n in data[NS + name][3]}
        require(required <= direct, "Missing dependency of " + name + " " + str(sorted(required - direct)))
    reached = closure("particle_exchange_return")
    require({"graph_line_witness", "graph_null_line", "thermal_reading", "thermal_projection_count",
             "particle_gain_terms", "particle_contraction"} <= reached,
            "Missing critical, thermal or compact comparison")
    require(set(NAMES) - {"particle_exchange_model"} <= reached, "Unused public proof component")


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
            "Changed response proof")
    previous, statements, *_ = json.loads(original)
    now = {r[0]: r for r in records}
    require(all(data.get(r[0]) == r for r in previous) and all(now.get(r[0]) == r for r in statements),
            "Changed upstream declarations or binders")
    lock.validate(data, args, [*prior.prior.PUBLIC, prior.PUBLIC, PUBLIC])
    lock.no_new_foundation(data, GENERAL)
    require(set().union(*(lock.closure(data, n) for n in ROOTS)) == data.keys(), "Unexpected root")
    require([g[0] for g in groups] == NAMES, "Changed claim list")
    require(args[MODEL] == [], "Open instance")
    for name, size, proofs, _ in groups:
        scope = lock.closure(data, NS + name)
        require(len(scope) == size and len(scope & args.keys()) == proofs, "Wrong closure size " + name)
        if NS + name != MODEL:
            require(not {*prior.prior.MODELS, prior.MODEL, MODEL, NS + "polar_closed"} & scope and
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
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed exchange proof archive")
    if sys.argv[1:]:
        require(replay(sys.argv[1] == "--prepared") == ledger, "Different replay")
    print("Verified measured report exchange,", summary["declarations"], "declarations,",
          summary["theorems"], "theorems")
