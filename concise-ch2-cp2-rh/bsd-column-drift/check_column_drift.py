"""Audit signed growth across complete prime columns.

--build [BCdModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gc
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-weight-return"))
import check_weight_return as supplier
from check_weight_return import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-column-drift"
PREFIX = "BCd"
ENTRY, MODEL, RESULT = (NS + n for n in ("bcd_return", "bcd_model", "BCdResult"))
CORE_ENTRY = NS + "bcd_direct"
LEDGER_KEY = "weight_return_summary_sha256"
BSD_LEDGER = "ab654d151a49949b527bd60a43a2d05649412a9da6eb00ff1aa860d5bcbe3893"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bcd_save": ("bcd_save_step",),
    "bcd_rule": ("bcd_save", "bcd_rule_gap", "bcd_rule_count"),
    "bcd_same": ("bnp_power_prime", "bu_count"),
    "bcd_read": ("bcd_same", "bcd_pay"),
    "bcd_cover": ("bu_count", "bpg_prime"),
    "bcd_edge": ("bcd_edge_exact", "be_order"),
    "bcd_advance": ("bcd_edge", "bcd_read", "bpy_full", "bpy_column", "bv_power", "bu_prime"),
    "bcd_at_prime": ("bcd_read", "bcd_first", "bo_prime", "bcd_local_first"),
    "bcd_at_power": ("bcd_at_prime", "bcd_advance", "bcd_local_higher", "bcd_spacing"),
    "bcd_map": ("bcd_at_power", "bk_at_data"),
    "bcd_pack": ("ba_fold", "bcd_map", "bws_inj", "bws_pack", "bwy_scan", "be_skip"),
    "bcd_bound": ("bcd_cover", "bcd_pack", "bcd_order"),
    "bcd_growth": ("bcd_bound", "bpg_growth", "bcd_order"),
    "bcd_drift": ("bcd_rule", "bcd_bound", "bcd_growth"),
    "bcd_direct": ("bcd_drift", "polar_select"),
    "bcd_parts": ("bfs_add", "bpg_div_add", "bpg_total_add"),
    "bcd_forced": ("bcd_parts", "bpg_cancel_bound"),
    "bcd_mixed": ("bx_block_exists", "count_prime_factor"),
    "bcd_thin": ("bsp_layer", "bo_replace"),
    "bcd_result": ("bcd_mixed", "bcd_rest", "bcd_thin", "bcd_forced"),
    "bcd_return": ("bcd_direct", "bcd_result", "bwy_result", "bwy_bound", "polar_select",
                   "bcd_rule", "bcd_pack", "bcd_mixed", "bwy_split", "bwy_claim"),
    "bcd_model": ("bcd_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BCdGood": ("BUCount", "CountPrime", NS.removesuffix("RH.") + "rpow_at", "Within", SUM, MUL),
    "BCdPay": (SUM, MUL),
    "BCdCredit": ("BCdPay", "BUCount", "BSpAvoid", "BNpPower"),
    "bcd_rule": ("BUCoeff", "BUMask", "BORepeat", "BVOutside", "BUCount"),
    "bcd_spacing": ("BKAt", "CountPrime", MUL),
    "bcd_advance": ("BCdCredit", "BUCoeff", "BUCount", "BODiv", SUM),
    "bcd_pack": ("BUCoeff", "BCdGood", "BOTotal", "BPgUnit", "BNpOnly", "BSpRough", MUL),
    "bcd_growth": ("BUCoeff", "BORepeat", "BOTotal", "BODiv", "BNpOnly", "BSpRough", MUL, SUM),
    "BCdDrift": ("BUCoeff", "BUMask", "BORepeat", "BOTotal", "BODiv", "BPgUnit",
                 "BNpOnly", "BSpRough", "CountDvd", SUM, MUL),
    "bcd_direct": ("BCdDrift",),
    "bcd_mixed": ("BNpPower", "CountPrime", "CountDvd", "BSpAvoid", "BSpRough"),
    "BCdRest": ("BFsKeep", "BNpPower", "BSpRough", "BODiv", "BOTotal"),
    "bcd_forced": ("BCdRest", "BNpOnly", "BOThin", "BSpRough", "BOTotal", SUM, MUL),
    "BCdCore": ("BCdDrift", "BUCoeff", "BORepeat", "BCdRest", "CountDvd", "CountPrime",
                "BNpPower", "BSpAvoid", "BNpOnly", "BOThin", "BSpRough", SUM, MUL),
    "BCdResult": ("BWyResult", "BCdCore"),
    "bcd_return": ("BCdResult",),
    "bcd_model": ("BCdResult",),
}
NO_RANK = ("BUBSD", "BUClaim", "BUChain", "BUIndependent", "BUFree", "BLoChain")
INDEPENDENT = {
    **{n: NO_RANK + ("BOThin", "BOFades", "BWsRun") for n in (
        "bcd_rule", "bcd_spacing", "bcd_advance", "bcd_bound", "bcd_growth", "bcd_direct", "bcd_mixed")},
    "bcd_forced": NO_RANK,
    "bcd_result": NO_RANK + ("BWyResult", "BWsRun"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed weight_return reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed weight_return files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bcd_return", "bcd_model")}
DIRECT["bcd_return"] = ("bcd_direct", "bcd_result", "bwy_result", "bwy_bound", "blj_result", "blj_prime", "bdr_result", "blo_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bcd_result without the bcd_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed weight_return kernel")
    rows, proofs, *_ = json.loads(raw)
    # The aggregate calls bwy_result directly. Compare every inherited
    # declaration and proof except the previous two returns and model wrapper,
    # which only occur in the pinned supplier's own kernel.
    pinned = {row[0]: row for row in rows}
    statements = {row[0]: row for row in proofs}
    wrappers = {supplier.ENTRY, supplier.MODEL, supplier.CORE_ENTRY}
    for table, previous in ((data, pinned), (records, statements)):
        require(previous.keys() - table.keys() == wrappers, "Changed inherited closure")
        for name in previous.keys() - wrappers:
            require(table[name] == previous[name], "Changed inherited declaration " + name)
    # Run the predecessor's direct-use checks on its actual entry, never
    # inserting pinned declarations into the fresh kernel's proof graph.
    # Each pinned JSON tree is acyclic and remains live until the nested
    # comparisons return. Avoid repeatedly tracing all previous trees.
    enabled = gc.isenabled()
    try:
        gc.disable()
        supplier.check_predecessors(pinned, statements)
    finally:
        if enabled:
            gc.enable()


if __name__ == "__main__":
    points.main(BRANCH)
