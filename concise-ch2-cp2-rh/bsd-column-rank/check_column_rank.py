"""Audit signed prime columns and point deletions.

--build [BKrModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-column-drift"))
import check_column_drift as supplier
from check_column_drift import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-column-rank"
PREFIX = "BKr"
ENTRY, MODEL, RESULT = (NS + n for n in ("bkr_return", "bkr_model", "BKrResult"))
CORE_ENTRY = NS + "bkr_direct"
LEDGER_KEY = "column_drift_summary_sha256"
BSD_LEDGER = "eea2a1b42920e10b005f8fa743cda9a10bf50fadb13dc3a16a9e580d75759643"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bkr_same": ("bnp_power_prime", "bu_count", "bkr_grid"),
    "bkr_credit": ("bkr_same", "bkr_omit", "bkr_pay", "bu_count"),
    "bkr_read": ("bkr_same", "bkr_omit", "bkr_pay"),
    "bkr_edge": ("bkr_balance", "bcd_order"),
    "bkr_advance": ("bkr_edge", "bkr_read", "bpy_full", "bpy_column", "bv_power", "bu_prime"),
    "bkr_at_prime": ("bkr_read", "bkr_first", "bo_prime", "bkr_local_first"),
    "bkr_at_power": ("bkr_at_prime", "bkr_advance", "bkr_local_higher", "bcd_spacing"),
    "bkr_map": ("bkr_at_power", "bk_at_data"),
    "bkr_pack": ("ba_fold", "bkr_map", "bws_inj", "bws_pack", "bwy_scan", "be_skip"),
    "bkr_bound": ("bcd_cover", "bkr_pack", "bcd_order"),
    "bkr_bounds": ("bcd_drift", "bcd_save", "bwy_transfer_cut", "bkr_bound"),
    "bkr_extend": ("bkr_increase", "bds_harmonic_add", "be_mono"),
    "bkr_across": ("bkr_extend", "bo_more", "bsp_join"),
    "bkr_agree": ("bo_total_iff", "bo_div_iff", "bcd_unused"),
    "bkr_identical": ("bkr_agree", "bo_exists"),
    "bkr_separate": ("bkr_agree", "bq_box_diff", "be_skip"),
    "bkr_ordered": ("bkr_identical", "bkr_separate", "bsp_join", "bo_supply", "bo_layers"),
    "bkr_identity": ("bkr_ordered", "bkr_swap"),
    "bkr_direct": ("bkr_bounds", "bkr_across", "bkr_identity", "polar_select"),
    "bkr_loss_split": ("bhw_rows", "bkr_restrict", "bpg_div_add", "bpg_total_add"),
    "bkr_take": ("bkr_loss_split", "bhw_take", "bhw_first"),
    "bkr_loss_growth": ("bhw_many", "bhw_unit", "bhw_pass"),
    "bkr_loss": ("bkr_loss_growth", "bkr_loss_split"),
    "bkr_gap": ("bkr_loss", "bpg_growth", "bzk_gather"),
    "bkr_increase": ("bcd_order", "bpg_pos", "bsz_div_scan"),
    "bkr_rank": ("bkr_take", "bkr_increase", "bkr_supply", "bkr_gap"),
    "bkr_sign": ("bkr_rank", "bkr_loss_split", "bkr_loss_count", "bkr_take"),
    "bkr_escape": ("bhw_box", "bhw_absorb", "bkr_sign", "bkr_take"),
    "bkr_small": ("bfr_small", "bmag_small", "bsm_size", "bcr_up"),
    "bkr_often": ("bkr_small", "bcr_cross", "bex_descend", "bsp_layer", "bsp_split"),
    "bkr_only": ("bkr_agree", "bkr_often", "bcd_rest", "bcd_parts", "bo_layers"),
    "bkr_mixed": ("bkr_escape", "bcd_parts", "bcd_rest", "bkr_often", "bq_box_diff"),
    "bkr_result": ("bkr_rank", "bkr_sign", "bkr_escape", "bkr_mixed"),
    "bkr_return": ("bkr_direct", "bkr_result", "bkr_only", "bcd_result", "bcd_drift", "polar_select",
                   "bkr_bound", "bkr_mixed", "bkr_sign", "bwy_split", "bwy_claim"),
    "bkr_model": ("bkr_return", "polar_closed", "polar_recover"),
}
COLUMNS = ("BOTotal", "BODiv", "BNpOnly", "BSpRough")
MATCH = COLUMNS + ("BORepeat", "BUCoeff", "BUMask", "BHwCut", "BKrBand", MUL, SUM)
STATEMENTS = {
    "BKrGood": ("CountDvd", "CountPrime", NS.removesuffix("RH.") + "rpow_at", "Within", SUM, MUL),
    "BKrPay": (SUM, MUL),
    "BKrCredit": ("BKrPay", "BUCount", "BSpAvoid", "BNpPower", "BODiv"),
    "bkr_advance": ("BKrCredit", "BUCoeff", "BUCount", "BODiv", SUM),
    "bkr_pack": COLUMNS + ("BUCoeff", "BKrGood", "BPgUnit", MUL),
    "BKrBand": COLUMNS + ("BPgUnit", "Within", SUM, MUL),
    "BKrBounds": COLUMNS + ("BUCoeff", "BUMask", "BORepeat", "BKrBand", "CountDvd", SUM, MUL),
    "BKrRange": COLUMNS + ("BKrBand", "CountDvd", SUM, MUL),
    "BKrAcross": ("BORepeat", "BUMask", "BUCoeff", "BKrRange"),
    "BKrTogether": COLUMNS + ("Within", "Box", SUM, MUL),
    "BKrIdentity": ("BUCoeff", "BUMask", "BORepeat", "CountDvd", "BKrTogether", ROW),
    "bkr_direct": ("BKrAcross", "BKrIdentity"),
    "bkr_loss_split": COLUMNS + ("BHwCut", "BHwLoss", "BORepeat", "BUCoeff", SUM),
    "bkr_gap": MATCH + ("BUIndependent", "Smaller"),
    "bkr_rank": MATCH + ("BUIndependent", "Smaller"),
    "bkr_sign": MATCH + ("BUIndependent", "Smaller"),
    "bkr_often": ("BOFades", "BORepeat", "BSpRough", "BOTotal", "BUCoeff", "BODiv", MUL, SUM),
    "bkr_escape": MATCH + ("Box",),
    "bkr_mixed": MATCH + ("Box", "BOFades", "BCdRest"),
    "BKrCore": MATCH + ("CountDvd", "CountPrime", "BOFades", "BUIndependent", "BCdRest", "Smaller"),
    "BKrOnly": COLUMNS + ("BUCoeff", "BUMask", "BORepeat", "CountDvd", "BCdRest", "BOFades", "Box", ROW, SUM, MUL),
    "BKrResult": ("BCdResult", "BKrIdentity", "BKrOnly", "BKrCore"),
    "bkr_return": ("BKrResult",),
    "bkr_model": ("BKrResult",),
}
NO_CLAIM = ("BUBSD", "BUClaim", "BWsRun", "BLoChain")
NO_FADE = NO_CLAIM + ("BOThin", "BOFades")
NO_RANK = NO_FADE + ("BUChain", "BUIndependent", "BUFree", "BHwCut", "BHwLoss")
INDEPENDENT = {
    **{n: NO_RANK for n in ("bkr_credit", "bkr_advance", "bkr_bound", "bkr_bounds", "bkr_extend", "bkr_across", "bkr_identity", "bkr_direct", "bkr_increase", "bkr_small")},
    **{n: NO_FADE for n in ("bkr_take", "bkr_gap", "bkr_rank", "bkr_sign", "bkr_escape")},
    "bkr_often": NO_CLAIM + ("BUIndependent", "BUFree", "BHwCut", "BHwLoss"),
    "bkr_only": NO_CLAIM + ("BUIndependent", "BUFree", "BHwCut", "BHwLoss"),
    "bkr_mixed": NO_CLAIM,
    "bkr_result": NO_CLAIM + ("BCdResult",),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed column_drift reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed column_drift files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bkr_return", "bkr_model")}
DIRECT["bkr_return"] = ("bkr_direct", "bkr_result", "bkr_only", "bcd_result", "bcd_drift", "bwy_result", "bwy_bound", "blj_result", "blj_prime", "bdr_result", "blo_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bkr_result without the bkr_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed column_drift kernel")
    rows, proofs, *_ = json.loads(raw)
    # The aggregate calls bcd_result directly. Compare every inherited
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
