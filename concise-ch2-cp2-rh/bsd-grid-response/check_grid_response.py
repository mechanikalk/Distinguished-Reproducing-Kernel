"""Check signed growth on prime powers and the common grid response.

--build [BYpModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-cell-loss"))
import check_cell_loss as supplier
from check_cell_loss import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-grid-response"
PREFIX = "BYp"
ENTRY, MODEL, RESULT = (NS + n for n in ("byp_return", "byp_model", "BYpResult"))
CORE_ENTRY = NS + "byp_direct"
LEDGER_KEY = "cell_loss_summary_sha256"
BSD_LEDGER = "feaa8783fe1b0f8478c7e8cb43434f78171cf1513ed2e8efb80b52e407a41052"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
MEMBER = NS.removesuffix("RH.") + "hs_member_rule"


def qualified(name):
    return name if "." in name else NS + name


STATE = NS.removesuffix("RH.")
POWER = STATE + "rpow_at"
DIRECT = {
    "byp_step": (STATE + "ad_right", "packet_commute"),
    "byp_det": ("byp_step", "be_column_pair", "bu_data", STATE + "rpow_induct"),
    "byp_large": ("byp_det", "bq_box_diff", "bq_box_mul"),
    "byp_cover": ("bgr_scale", STATE + "rpow_add"),
    "byp_band": ("byp_large", "byp_cover", "be_order"),
    "byp_lift": ("bv_power", "bq_box_diff", "bo_repeat_data"),
    "byp_peak": ("bk_next", "bo_signed", "bq_box_diff"),
    "byp_growth": ("byp_peak", "be_mono"),
    "byp_all": ("byp_band", "byp_lift", "byp_growth", "bu_data", "bu_law"),
    "byp_core": ("byp_all", "bu_mask", "bv_witness", "bv_keep", "bce_after"),
    "byp_direct": ("byp_core", "polar_select", MEMBER),
    "byp_room": ("bpy_steps", "bcv_saving", "bcv_room", "bmv_trace", "bt_pick", "bq_grid"),
    "byp_effect": ("byd_skip", "byd_take", "byd_supply", "bu_decide", "bq_grid"),
    "byp_read": ("byo_at", "byd_supply", "byd_take"),
    "byp_quiet": ("byp_read", "byp_effect", "bsl_endpoint", "be_read"),
    "byp_fades": ("byp_quiet", "byp_room", "bo_replace", "be_after", "byo_less"),
    "byp_sub": ("bsq_base", "bcu_points", "bce_hit", "byd_skip", "byd_supply"),
    "byp_hit": ("byp_sub", "bsq_delete", "byd_loss", "bsg_cases"),
    "byp_across": ("byp_read", "byp_room", "byp_hit", "bzk_extend", "be_drop", "bce_wide"),
    "byp_cutoff": ("byp_room", "byp_read", "be_both", "be_drop"),
    "byp_span": ("byp_sub", "bzk_extend", "bce_candidates", "bv_witness"),
    "byp_rank": ("byp_span", "bzk_lift", "bzk_restore", "bzk_step", "byd_seeds", "byd_span"),
    "byp_joint": ("byp_across", "byp_cutoff", "byp_rank", "byp_fades"),
    "byp_empty": ("bo_supply",),
    "byp_return": ("byp_direct", "byp_joint", "byp_empty", "byo_core", "byo_joint", MEMBER),
}
ROUTES = {
    "byp_direct": ("BYpGrowth", "byp_det", "byp_peak", "bv_power", "be_column_pair",
                   "BUCoeff", "BORepeat", "BOTotal", "BUHit"),
    "byp_rank": ("BUFree", "BUIndependent", "BYpHit", "BYpRead", "BYpSpan", "BVPick", "BZkRead"),
    "byp_fades": ("BOFades", "BYpHit", "BYpRead", "BYpQuiet", "bsl_endpoint", "byd_loss"),
    "byp_joint": ("BYpCutoff", "BYpAcross", "byd_take", "byp_read", "byp_effect", "byd_skip",
                  "byp_sub", "byp_quiet", "byp_room", "BYpSpan", "BYpQuiet"),
    "byp_return": ("BYoResult", "BYpEmpty", "BYpJoint", "BYpCore", "BUIndependent", "BUBSD", "BOFades"),
}
CLAIMS = ("BUBSD", "BUClaim", "BUStep", "BOThin", "BOFades")
RANK = ("BUIndependent", "BUFree", "BUAdvance", "BUChain", "BVPick")
INDEPENDENT = {
    **{n: CLAIMS + RANK for n in ("BYpCore", "byp_direct", "BYpGrowth", "byp_all", "byp_det",
                                  "BYpHit", "BYpRead", "BYpQuiet", "BYpSpan", "BYpCutoff",
                                  "BYpAcross", "byp_read", "byp_effect", "byp_quiet", "byp_hit")},
    **{n: ("BUBSD", "BUClaim", "BUStep", "BOFades", "BOThin", "BUIndependent")
       for n in ("byp_room", "byp_across", "byp_cutoff", "byp_span")},
    "byp_rank": CLAIMS,
    "byp_fades": ("BUBSD", "BUClaim", "BUStep", "BUIndependent", "BUAdvance", "BYpSpan"),
    "byp_joint": ("BUBSD", "BUClaim", "BUStep"),
}
STATEMENTS = {
    "byp_det": ("BUCoeff", POWER, "CountPrime", "CountDvd", SUM, MUL),
    "BYpBand": (POWER, "Within", "Box", MUL, COUNT),
    "BYpGrowth": (POWER, "BOTotal", "Box", "Within", SUM, MUL, ROW, COUNT),
    "BYpCore": ("BUMask", "BUCoeff", "BORepeat", "BYpGrowth", "CountPrime", "CountDvd"),
    "byp_direct": ("BYpCore",),
    "BYpHit": ("BVCell", "BMvRead", "BVInsert", SUM, "Box"),
    "BYpRead": ("BMvRead", "Within", SUM, MUL, COUNT, ROW),
    "BYpQuiet": ("BYpRead", "BYpHit", "Within", COUNT, ROW),
    "byp_quiet": ("BYpQuiet", "BEAfter", "BVLeft", "BVCell", "BQSeen"),
    "byp_fades": ("BOFades", "BUCoeff", "BVPick", "BORepeat", "BVOutside", "BYpQuiet"),
    "BYpCutoff": ("BVOutside", "BYpRead", "BYpHit", "Within", MUL, COUNT),
    "BYpAcross": ("BYpRead", "BYpHit", "BUPoint", "BZkRead", "BVOutside", "Within", MUL),
    "BYpSpan": ("BYpHit", "BYpRead", "BVOutside", "BZkRead", "Box", "Within"),
    "byp_rank": ("BUIndependent", "BUFree", "BYpAcross", "BYpSpan", "BZkStep", "BZkChain"),
    "BYpJoint": ("BYpGrowth", "BYpAcross", "BYpCutoff", "BVPick", "BORepeat", "BUCoeff",
                 "BUIndependent", "BOFades", "BYpSpan", "BYpQuiet", "BUFree", "BZkStep", "BZkChain"),
    "BYpEmpty": ("BORepeat", "BUCoeff", "BUIndependent", "BYpSpan", "BZkChain", "BOFades",
                 "BVOutside", "BYpQuiet"),
    "BYpResult": ("BYoResult", "BYpCore", "BYpJoint", "BYpEmpty"),
    "byp_return": ("BYpResult",),
    "byp_model": ("BYpResult",),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed cell loss reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed cell loss files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byp_core without the byp_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed cell loss kernel")
    rows, proofs, *_ = json.loads(raw)
    # Retain the predecessor's proof content and replace its three wrappers.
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
