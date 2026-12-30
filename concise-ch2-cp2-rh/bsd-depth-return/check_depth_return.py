"""Audit the differences of the original signed totals.

--build [BDvModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-column-rank"))
import check_column_rank as supplier
from check_column_rank import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-depth-return"
PREFIX = "BDv"
ENTRY, MODEL, RESULT = (NS + n for n in ("bdv_return", "bdv_model", "BDvResult"))
CORE_ENTRY = NS + "bdv_direct"
LEDGER_KEY = "column_rank_summary_sha256"
BSD_LEDGER = "60deff5c9e5f6dbea47d982271d642cb47ad6040465e9a5b3c889aa89d786d2e"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
DIRECT = {
    "bdv_signed": ("bcr_cross", "be_neg"),
    "bdv_cross": ("bdv_signed", "bcr_descend", "bex_descend", "bex_signed",
                  "bq_box_diff", "bpg_total_add", "be_drop"),
    "bdv_small": ("bpg_scan_add", "bb_middle_half", "bq_box_diff"),
    "bdv_back": ("bdv_small", "bfs_sum", "bsp_split", "bdv_cross", "bex_back"),
    "bdv_mass": ("count_mul", "count_add"),
    "bdv_negative": ("bex_at", "bex_follow", "bk_search", "bdv_mass"),
    "bdv_layers": ("bdv_back", "bsp_split"),
    "bdv_live": ("bo_prime", "read_no_back"),
    "bdv_reverse": ("bge_sub", "bdv_layers", "bdv_live", "bdv_negative",
                    "bpg_div_add", "bpg_total_add"),
    "bdv_two": ("bu_mask", "bu_at", "bo_second"),
    "bdv_order": ("bdv_two", "bdv_reverse", "bu_reading"),
    "bdv_flat": ("bpg_total_add", "bp_grid", "bb_middle_half", "bq_box_diff"),
    "bdv_local": ("bwn_chord", "bwn_shift", "bwn_thin", "bwn_same", "bwn_flat"),
    "bdv_runs": ("bdv_layers", "bdv_local", "bdv_flat", "bwn_runs", "bge_sub"),
    "bdv_prime": ("bpg_balance", "bpg_unit", "bpg_test", "bo_exists"),
    "bdv_excess": ("bdv_prime", "bdv_reverse", "bsp_join"),
    "bdv_mixed": ("bsp_layer", "bsp_split", "bdv_back", "bcr_run", "bcd_rest", "bcd_parts"),
    "bdv_cost": ("bp_swap", "bds_harmonic_add", "bmo_loss_cancel"),
    "bdv_drop": ("bdv_mixed", "bdv_cost", "bsp_join"),
    "bdv_core": ("bdv_two", "bdv_order", "bdv_runs", "bdv_prime", "bdv_reverse", "bdv_excess"),
    "bdv_direct": ("polar_select", "bdv_core"),
    "bdv_return": ("bdv_direct", "bdv_drop", "bkr_bounds", "bkr_across", "bkr_identity",
                   "bkr_only", "bkr_result", "bcd_result", "bcd_drift", "bwy_result",
                   "bwy_bound", "blj_result", "blj_prime", "bdr_result", "blo_result"),
}
ROUTES = {
    **DIRECT,
    "bdv_direct": ("polar_select", "bdv_reverse", "bdv_order", "bdv_runs", "bdv_excess",
                   "bex_back", "bex_follow", "bcr_cross", "bwn_runs", "bpg_balance"),
    "bdv_return": (*DIRECT["bdv_return"], "bcd_parts", "bdv_mixed", "bkr_bound", "bpg_growth"),
    "bdv_model": ("bdv_return", "polar_closed", "polar_recover"),
}
BOTH = ("BORepeat", "BOFades", "Smaller", "BOTotal")
CURVE = ("BUMask", "BUCoeff", "BORepeat")
STATEMENTS = {
    "bdv_cross": ("BGeAdd", "BOFades", "BOThin", "BExRecur"),
    "bdv_back": ("BGeAdd", "BOFades", "Within", "BCrSmall", "BExRecur"),
    "bdv_negative": ("BExRecur", "BODiv", "BKDown"),
    "bdv_layers": ("BGeAdd", "BORepeat", "BOFades", "Within", "BExRecur"),
    "bdv_reverse": BOTH,
    "bdv_two": CURVE + ("BOTotal", "Smaller", SUM),
    "bdv_order": CURVE + BOTH + (ROW, "Within"),
    "BDvRuns": ("BWnRoot", "Smaller", "Within", "BOTotal", "Box", MUL, SUM),
    "bdv_runs": CURVE + ("BOFades", "Within", "BDvRuns"),
    "BDvPrime": ("BPgRest", "BPgUnit", "BOTotal", "BODiv", MUL, SUM),
    "bdv_prime": ("BORepeat", "BODiv", "BOTotal", "BDvPrime", SUM),
    "bdv_excess": BOTH + ("BODiv", "BDvPrime", SUM),
    "BDvCore": CURVE + BOTH + ("BDvRuns", "BDvPrime", "Within", ROW, SUM),
    "bdv_mixed": CURVE + BOTH + ("BSpRough", "BNpOnly", "BCdRest", "Box", MUL, SUM),
    "BDvDrop": CURVE + ("BCdRest", "CountDvd", "Smaller", "Within", "BOFades", "BODiv", MUL, SUM),
    "bdv_direct": ("BDvCore",),
    "BDvResult": ("BKrResult", "BDvCore", "BDvDrop"),
    "bdv_return": ("BDvResult",),
    "bdv_model": ("BDvResult",),
}
NO_RANK = ("BUBSD", "BUClaim", "BUIndependent", "BUFree", "BUChain", "BWsRun", "BHwCut", "BHwLoss")
NO_MASK = NO_RANK + ("BSpRough", "BNpOnly", "BCdRest", "BKrBand")
INDEPENDENT = {
    "bdv_back": NO_MASK + ("BUCoeff", "BUMask"),
    "bdv_reverse": NO_MASK + ("BUCoeff", "BUMask"),
    "bdv_two": NO_MASK + ("BOThin", "BOFades"),
    "bdv_prime": NO_MASK + ("BOThin", "BOFades"),
    "bdv_order": NO_MASK,
    "bdv_excess": NO_MASK,
    "bdv_direct": NO_RANK + ("BCdRest", "BKrBand", "BKrTogether"),
    "bdv_mixed": NO_RANK + ("BKrBand", "BKrTogether"),
    "bdv_drop": NO_RANK + ("BKrTogether",),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed column_rank reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed column_rank files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bdv_core without the bdv_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed column_rank kernel")
    rows, proofs, *_ = json.loads(raw)
    # The aggregate calls bkr_result directly. Compare every inherited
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
