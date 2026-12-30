"""Audit the growth of successive divisor totals using the same checker as the point results.

--build [BKModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-removal"))
import check_removal as supplier
from check_removal import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-growth"
SAVED = ROOT / "verification/bsd-growth"
PREFIX = "BK"
ENTRY, MODEL, RESULT = (NS + n for n in ("bk_return", "bk_model", "BKResult"))
LEDGER_KEY = "removal_summary_sha256"
BSD_LEDGER = "3da2f598e85125d24d3044768faebc91214f54bb598e65c5b315c6cb0e24ee7f"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

ROUTES = {
    "bk_return": ("polar_select", "bk_result", "bv_result", "bk_joint", "bk_universal"),
    "bk_model": ("bk_return", "polar_closed", "polar_recover"),
    "bk_joint": ("bk_question", "bk_marks", "bk_margin", "bk_more", "bk_growth", "bk_earlier",
                 "bo_replace", "bu_advance"),
    "bk_universal": ("bk_question",),
    "bk_question": ("bu_step", "bk_balance", "bk_more", "bk_unit", "bu_reading"),
    "bk_growth": ("bk_balance", "bk_split", "bk_cancel", "bk_sign", "bk_earlier", "bk_pass"),
    "bk_balance": ("bk_halves", "bk_split", "bk_at_data"),
    "bk_cancel": ("bk_force", "bo_exists"),
    "bk_force": ("bk_scale", "bk_upper", "bk_split"),
    "bk_sign": ("bk_search", "bk_positive"),
    "bk_earlier": ("bk_search", "bk_pass", "bk_disjoint"),
    "bk_pass": ("bk_positive", "bk_transfer"),
    "bk_positive": ("bk_up", "bk_interpolate", "bk_interp_step"),
    "bk_split": ("bk_tail", "bk_single", "residue_unique", "bk_transfer"),
    "bk_transfer": ("bk_fold", "bk_total_prefix", "bk_div"),
    "bk_fold": ("bk_swap", "bk_sum", "bk_scan_data"),
    "bk_div": ("bk_swap", "bk_div_cells", "bk_div_spot", "bk_div_row", "bk_div_column"),
    "bk_more": ("bk_room", "bu_interval"),
    "bk_room": ("bk_supply", "bk_marked", "bu_replace", "bu_span"),
    "bk_margin": ("bv_loss", "bv_balance", "bu_reading", "count_read_counts"),
}
STATEMENTS = {
    "bk_return": ("BKResult",), "bk_model": ("BKResult",),
    "BKResult": ("BVResult", "BOData", "BKGrowth", "BKJoint", "BUBSD", "BKQuestion",
                 "BUMask", "Whole"),
    "BKJoint": ("BUClaim", "BKQuestion", "BORepeat", "BUCoeff", "BKGrowth", "BUIndependent",
                "BKMore", "BOFades", "BKBalance", "BKMarks", "BVOutside", "Within",
                "BKCancel", "BKDown"),
    "BKGrowth": ("BKAt", "BKInterp", "BOScan", "BOTotal", "BODiv", "BKUp", "BKDown",
                 "BORepeat", "BOThin", "BKBalance", "BKCancel"),
    "BKStride": ("CountDvd", MUL), "BKAt": ("BKStride", "BOTotal"),
    "BKDivCell": (MUL,), "BKInterp": ("CountDivision", "BOTotal", "BOScan", "BKStride", SUM, MUL),
    "BKUp": ("Within", "BOTotal"), "BKDown": ("Within", "BOTotal", SUM),
    "BKBalance": ("Within", "Box", "BOScan", "BKAt", MUL, SUM),
    "BKCancel": ("Within", "Smaller", "BOScan", "BKAt", MUL, SUM),
    "BKMarks": ("BUChain", "BUFree", "BULive", "BVList", "BUSpan"),
    "BKRoom": ("BUSpan", "BUClosed", "BVList"),
    "BKMore": ("BUChain", "BULive", "BKRoom"),
    "BKQuestion": ("BOThin", "BUCoeff", "BORepeat", "BKMore", "BKBalance"),
    "bk_div": ("BODiv", "BOScan", "BKStride"),
    "bk_transfer": ("BOTotal", "BODiv", "BOScan", "BKAt"),
    "bk_balance": ("BOThin", "BODiv", "BKBalance"),
    "bk_cancel": ("BOThin", "BODiv", "BKCancel"),
    "bk_sign": ("BKCancel", "BKDown"),
    "bk_pass": ("BKUp", "BODiv"), "bk_earlier": ("BORepeat", "BKDown"),
    "bk_room": ("BUFree", "BKRoom"), "bk_more": ("BUAdvance", "BKMore"),
    "bk_question": ("BUClaim", "BKQuestion"), "bk_universal": ("BUBSD", "BKQuestion"),
}
POINTS = ("BUPoint", "BUFree", "BUChain", "BUIndependent", "BUAdvance", "BVList",
          "BKMarks", "BKRoom", "BKMore")
READINGS = ("BUCoeff", "BORepeat", "BODiv", "BOTotal", "BOThin", "BOFades", "BKBalance", "BKCancel")
CLAIMS = ("BUClaim", "BUBSD", "BUStep", "BVClaim", "BKQuestion", "BKJoint")
INDEPENDENT = {
    "BKRoom": READINGS + CLAIMS + ("BUFree", "BUInterval", "BUIndependent", "BUChain", "BUCount"),
    "BKMore": READINGS + CLAIMS + ("BUAdvance", "BUIndependent", "BUCount"),
    "bk_room": READINGS + CLAIMS + ("BUCount",),
    "bk_marks": READINGS + CLAIMS + ("BUCount",),
    "bk_margin": CLAIMS + ("BOThin", "BOFades", "BKBalance", "BKCancel"),
    "BKBalance": POINTS + CLAIMS + ("BOFades", "BOThin", "BORepeat", "BODiv", "BKCancel", "BKDown"),
    "BKCancel": POINTS + CLAIMS + ("BOFades", "BOThin", "BORepeat", "BODiv", "BKBalance", "BKDown"),
    "bk_growth": POINTS + CLAIMS + ("BUCoeff", "BUCount", "BOFades"),
    "bk_transfer": POINTS + CLAIMS + ("BUCoeff", "BOThin", "BKUp", "BKBalance", "BKCancel"),
    "bk_interpolate": POINTS + CLAIMS + ("BOThin", "BOFades", "BKBalance", "BODiv"),
    "bk_earlier": POINTS + CLAIMS + ("BKBalance", "BOThin", "BOFades"),
    "bk_sign": POINTS + CLAIMS + ("BKBalance", "BOThin", "BOFades"),
    "BKQuestion": ("BUIndependent", "BUAdvance", "BOFades", "BUClaim", "BUBSD", "BUStep"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed removal reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed removal files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed removal kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
