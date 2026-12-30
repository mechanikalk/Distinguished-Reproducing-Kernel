"""Check the signed total lost at an intersection.

--build [BYyModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gc
import gzip
import json
from pathlib import Path
import sys

# Each preceding package checks its immediate predecessor, including the old evidence.
sys.setrecursionlimit(max(sys.getrecursionlimit(), 3000))
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-exchange"))
import check_exchange as supplier
from check_exchange import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-cross-difference"
PREFIX = "BYy"
ENTRY, MODEL, RESULT = (NS + n for n in ("byy_return", "byy_model", "BYyResult"))
CORE_ENTRY = NS + "byy_direct"
LEDGER_KEY = "exchange_summary_sha256"
BSD_LEDGER = "b6b4f556217d13331568391865861560f78908ca55be8b268a2a9110d9c0a068"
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
DIRECT = {
    "byy_local": ("bk_single", "ba_single", "bo_sum_data"),
    "byy_short_cell": ("byy_short_reduce",),
    "byy_short_marks": ("byy_short_cell",),
    "byy_short_change": ("byy_short_cell", "byy_short_marks"),
    "byy_short": ("byy_short_change",),
    "byy_replace_miss": ("byx_restrict", "bu_replace", "bu_nested"),
    "byy_apart": ("byy_replace_miss", "bv_forget"),
    "byy_pair": ("byy_zero", "byy_grid"),
    "byy_match": ("byy_local", "byy_pair", "byy_short", "byy_move", "bcu_loss", "bk_unit"),
    "byy_checks": ("byy_apart", "byy_match", "bsg_marks"),
    "byy_rank": ("byx_split", "byx_add", "byy_checks", "bv_pick", "bv_forget"),
    "byy_core": ("byy_match", "byy_checks", "byy_rank"),
    "byy_direct": ("polar_select", "byy_core", MEMBER),
    "byy_actual": ("bmv_filter", "be_total", "byd_supply", "bu_prime"),
    "byy_omit": ("byy_actual", "bcu_loss", "bv_keep"),
    "byy_copies": ("bk_at_data", "bmv_filter", "bo_sum_data"),
    "byy_list": ("byy_copies", "byy_omit"),
    "byy_growth": ("byd_late", "bsl_cancel", "bsl_stride", "be_forward_stride"),
    "byy_same": ("be_omit", "bmv_filter", "bk_at_data"),
    "byy_at": ("bk_single", "bk_unit"),
    "byy_empty": ("byy_actual", "byy_copies"),
    "byy_probe": ("byy_hit", "byy_empty", "byy_at", "byy_growth", "byy_same"),
    "byy_extra": ("byy_actual", "byy_copies", "byy_congr", "byy_short"),
    "byy_test": ("byy_pair", "byy_extra", "byy_probe", "byy_at"),
    "byy_spectrum": ("byy_pair", "byy_four", "byy_list", "byy_empty", "byy_congr", "byy_at", "byy_probe"),
    "byy_peak": ("byy_off", "byd_peak", "byd_pair", "byd_read"),
    "byy_range": ("byd_both", "be_read"),
    "byy_separate": ("byy_spectrum", "byy_range", "byy_zero", "byy_peak"),
    "byy_value": ("byy_test", "bo_supply"),
    "byy_together": ("byy_rank", "byy_value", "bsg_marks"),
    "byy_joint": ("byy_spectrum", "byy_peak", "byy_range", "byy_separate", "byy_together", "byy_test"),
    "byy_return": ("byy_direct", "byy_joint", "byx_core", "byx_joint", MEMBER),
}
ROUTES = {
    "byy_direct": ("polar_select", "byy_local", "byy_match", "byy_rank", "byy_short_reduce",
                   "byy_grid", "byx_add", "byx_split", "byx_restrict", "BUFree", "BYyHit"),
    "byy_together": ("byy_rank", "byy_probe", "byy_same", "byy_local", "byy_test", "be_omit"),
    "byy_joint": ("byy_four", "byy_range", "byd_peak", "byy_separate", "byy_together"),
    "byy_return": ("byy_direct", "byy_joint", "byx_joint", "BUBSD", "BUClaim", "bu_step"),
    "byy_model": ("byy_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BYyHit": ("BMvRead", SUM),
    "BYyFit": ("BYyHit", "CountPrime", "CountDvd"),
    "BYySub": ("BVPick", "BVInsert"),
    "BYyChecks": ("BYySub", "BYyFit"),
    "byy_local": ("BARead", "BYyHit", "BOData", SUM),
    "byy_match": ("BYyFit", "BCuList", "BUCoeff", "BORepeat", SUM),
    "byy_rank": ("BUIndependent", "BYyChecks", "BUCoeff", "BORepeat", "BVPick", SUM),
    "BYyCore": ("BUIndependent", "BYyChecks", "BVPick", "BYyFit", "BORepeat", "BUCoeff"),
    "byy_direct": ("BYyCore",),
    "BYyChange": ("BMvRead", "BOTotal", SUM),
    "BYyCopies": ("BYyChange", "BKAt", COUNT, MUL),
    "BYyFour": ("BYyChange", "BKAt", SUM, MUL, ROW),
    "byy_growth": ("BYyBounded", "BYySmall", "BYyChange", "BORepeat", "BOFades", "BUCoeff"),
    "byy_spectrum": ("BYyCopies", "BYyFour", "BYyHit", "BYyChange", "BCuList", "BVOutside"),
    "byy_peak": ("BYyBounded", "BARead", "BMvRead", "BUCoeff", "BORepeat"),
    "byy_separate": ("BYyHit", "BYySmall", "BMvRead", "BYyBounded", "BVOutside"),
    "byy_together": ("BYyHit", "BYySub", "BUIndependent", "BOFades", "BUCoeff", "BYySmall", "BMvRead"),
    "BYyJoint": ("BYyHit", "BYyCopies", "BYyFour", "BYyChange", "BYySub", "BYySmall", "BYyBounded",
                 "BUIndependent", "BOFades", "BORepeat", "BUCoeff", "BMvRead", "BOTotal"),
    "BYyResult": ("BYxResult", "BYyCore", "BYyJoint"),
    "byy_return": ("BYyResult",),
    "byy_model": ("BYyResult",),
}
INDEPENDENT = {
    "BYyHit": ("BUFree", "BUIndependent", "BUCoeff", "BOFades", "BOThin", "BYyChange", "BYySmall"),
    "byy_local": ("BEFilter", "BYyChange", "BYyCopies", "BUIndependent", "BOFades", "BUCoeff"),
    "byy_direct": ("BYyChange", "BYyBounded", "BYySmall", "BYyJoint", "BOFades", "BOThin", "BEFilter",
                   "byy_probe", "byy_test", "byy_spectrum", "BUBSD"),
    "byy_peak": ("BYyHit", "BUIndependent", "BUFree", "BOFades", "BUBSD"),
    "byy_separate": ("BUIndependent", "BUFree", "BYyChecks", "BUBSD"),
    "byy_together": ("BUBSD", "BUClaim", "BUStep", "byy_separate", "byy_range"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed exchange reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed exchange files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byy_core without the byy_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed exchange kernel")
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
