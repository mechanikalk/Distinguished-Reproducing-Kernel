"""Audit the twists using the same checker as the point results.

--build [BYModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-product"))
import check_product as supplier
from check_product import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-twists"
SAVED = ROOT / "verification/bsd-twists"
PREFIX = "BY"
ENTRY, MODEL, RESULT = (NS + n for n in ("by_return", "by_model", "BYResult"))
LEDGER_KEY = "product_summary_sha256"
BSD_LEDGER = "eb9625680a94055b9c47a2796af471c21ebbdd0afb31232da0f37edd7cd6dd24"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM, AXIS = PROFILE + "IntrinsicSum", PROFILE + "OrbitPlane.Aligned"
MUL = NS.removesuffix("RH.") + "am_mul"

CUBE = NS.removesuffix("RH.") + "hs_cube"
POWER = NS.removesuffix("RH.") + "rpow_at"

COUNT = NS.removesuffix("RH.") + "rc_count"

ROUTES = {
    "by_return": ("polar_select", "by_result", "bx_result", "bh_one", "bq_exchange", "bx_second"),
    "by_model": ("by_return", "polar_closed", "polar_recover"),
    "by_result": ("by_family", "by_example", "by_cover", "by_counts", "bm_zero"),
    "by_family": ("by_counts", "by_coord", "by_scale", "by_turn", "by_fit"),
    "by_counts": ("by_two", "by_critical", "by_prime", "by_box", "by_exists", "by_unique",
                  "by_rule", "by_least", "bx_multiply", "bx_blank"),
    "by_anchor": ("residue_exists", "bp_square_gap", "residue_mul_right", "cd_trans"),
    "by_bound": ("by_anchor", "bq_live", "by_fibre", "bq_pack", "by_blank", "bq_roots"),
    "by_critical": ("by_anchor", "by_idempotent", "count_euclid", "bhc_square"),
    "by_two": ("by_digit", "by_idempotent", "bq_reduce", "bq_hit", "count_read_next"),
    "by_prime": ("by_decide", "by_bound", "bq_count", "bq_grid", "bq_terms", "bq_order", "bq_area"),
    "by_unique": ("bx_strip", "bx_block_same", "by_local_unique", "bx_repeat_unique"),
    "by_box": ("by_local_box", "bq_box_mul"),
    "by_rule": ("by_unique", "bx_extend", "bx_scale", "bx_separate"),
    "by_least": ("row_count_descent", "by_unique", "by_exists"),
    "by_scale": ("hj_trace", "bsd_factor", "bsd_pullback", NS.removesuffix("RH.") + "hs_cube_product"),
    "by_meet": ("by_scale", NS.removesuffix("RH.") + "aq_quad"),
    "by_slope": ("by_scale", NS.removesuffix("RH.") + "aq_quad"),
    "by_fit": ("by_slope", "bm_cancel", "bm_zero", "bm_shift", "bj_change"),
    "by_partner": ("bp_anchor_column", "bp_root", "bp_rotate", "bp_separate"),
    "by_turn": ("by_partner", "by_slope", "by_meet", "by_fit"),
    "by_cover": ("by_meet", "bp_read", "bsd_factor"),
    "by_finite": ("by_finite_third", "bp_contact_live", "bp_slope_contact", "bsd_eight"),
    "by_example": ("by_finite", "by_fit"),
}
STATEMENTS = {
    "by_return": ("BYResult",),
    "by_model": ("BYResult",),
    "BYResult": ("BXResult", "BHOne", "BYFamily", "BYExample", "BYChord", "BSDCubic", CUBE,
                 "HVSequence", "BSDOrderOne", "BQExchange", "BQCount", "BXSecond"),
    "BYFamily": ("FibreSingular", "BYCounts", "BYChord", "BJPoint", "BPTrace", "FibrePoint",
                 "BMFit", "BSDOrderOne", "HVSequence", "ZRational", CUBE, MUL, SUM),
    "BYExample": ("BJPoint", "BHClosed", "BYChord", "BMFit", "BSDOrderOne", "HVSequence"),
    "BYChord": ("ZRational", "BJPoint", SUM, MUL),
    "BYCounts": ("BQCount", "BXCoefficients", "CountPrime", "CountDvd", "BQCritical", "BYPrime", "BXProduct"),
    "BYPrime": ("BQCritical", "BQCount", "BQGrid", "BQTerms", "BQArea", "CountRead", "BQHit",
                "Smaller", "BIShift", "HVAt", "HVSequence", "BSDOrderOne"),
    "by_anchor": ("BQPoint", "CountDvd", "Smaller", CUBE),
    "by_two": ("BQCount", COUNT),
    "by_critical": ("BQCritical", "CountDvd", CUBE),
    "by_fit": ("BYChord", "BMFit", "BSDOrderOne", MUL),
    "by_finite": ("BJPoint", "BHClosed"),
    "by_partner": ("BPTrace", "ZRational", MUL),
    "by_meet": ("BPTrace", "BYChord", MUL),
}
READINGS = ("BSDOrderOne", "BPTrace", "BMFit", "BQArea", "BQExchange", "BIShift", "BQTerms")
SCAN = ("BQCritical", "BQPoint", "BQCount", "BYCounts", "BXProduct", "BYPrime")
INDEPENDENT = {
    "BYChord": SCAN + READINGS + ("BHClosed", "BHReach"),
    "BYCounts": ("BYChord", "BMFit", "BHClosed", "BHReach"),
    "by_anchor": READINGS + ("BQCritical", "BQCount", "BYChord"),
    "by_critical": READINGS + ("BQCount", "by_two", "BYChord"),
    "by_two": READINGS + ("BQCritical", "by_critical", "BYChord"),
    "by_bound": READINGS + ("BYChord", "by_two", "by_critical"),
    "by_finite": READINGS + SCAN + ("BYChord", "by_fit"),
    "by_partner": SCAN + ("BYChord", "FibrePoint", "BJPoint", "BMFit", "BSDOrderOne"),
    "by_fit": SCAN + ("BHReach", "by_finite", "by_example", "by_turn"),
    "by_meet": SCAN + ("by_fit", "by_slope", "by_turn", "BMFit", "BSDOrderOne"),
    "by_scale": SCAN + ("BYChord", "BMFit", "BSDOrderOne"),
    "by_cover": SCAN + ("by_fit", "by_turn", "BMFit", "BSDOrderOne"),
    "by_rule": ("by_least", "bx_rule"),
    "by_least": ("by_rule", "bx_least"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed product reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed product files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed product kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
