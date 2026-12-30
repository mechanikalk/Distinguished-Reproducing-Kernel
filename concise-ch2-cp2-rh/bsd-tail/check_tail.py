"""Audit cancellation beyond each cutoff and the two original grid outputs.

--build [BAModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-omission"))
import check_omission as supplier
from check_omission import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-tail"
SAVED = ROOT / "verification/bsd-tail"
PREFIX = "BA"
ENTRY, MODEL, RESULT = (NS + n for n in ("ba_return", "ba_model", "BAResult"))
LEDGER_KEY = "omission_summary_sha256"
BSD_LEDGER = "0c57da1274ac0d10503f097ea6e27c0a5d22fff00267359940369ffce837b473"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

ROUTES = {
    "ba_return": ("polar_select", "ba_result", "be_result", "ba_curve"),
    "ba_model": ("ba_return", "polar_closed", "polar_recover"),
    "ba_curve": ("ba_tail", "ba_comparison", "ba_identify"),
    "ba_comparison": ("ba_shared", "ba_alternative", "ba_two"),
    "ba_alternative": ("ba_inside", "bv_insert"),
    "ba_inside": ("bu_span", "bv_forget", "bu_seed"),
    "ba_shared": ("bv_loss", "be_omit", "be_prime", "ba_tail", "bv_single"),
    "ba_identify": ("ba_two", "bv_witness", "ba_single"),
    "ba_single": ("count_read_unique",),
    "ba_two": ("ba_remove", "ba_cells", "bv_loss", "bu_count"),
    "ba_cells": ("bv_pair", "bv_cell_same"),
    "ba_remove": ("bv_seen", "bv_avoid", "ba_take", "bv_cut"),
    "ba_take": ("count_read_next", "read_no_back"),
    "ba_tail": ("be_one", "be_finite", "count_common_multiple", "ba_filter", "ba_blank",
                "ba_small", "ba_interval", "ba_unbounded"),
    "ba_unbounded": ("ba_stack", "ba_supply", "ba_count", "ba_prefix", "be_order"),
    "ba_interval": ("ba_compare", "ba_beyond", "ba_extract", "ba_fold", "ba_unit_at"),
    "ba_compare": ("ba_column", "ba_extend", "ba_first", "ba_rename"),
    "ba_column": ("ba_triangle", "be_mono"),
    "ba_triangle": ("ba_triangle_stride", "bk_interpolate"),
    "ba_extract": ("ba_lower", "be_order"),
    "ba_lower": ("ba_triangle_double",),
    "ba_fold": ("ba_fold_column", "bl_fold", "bk_total_prefix"),
    "ba_small": ("bo_last", "bk_sign", "bk_cancel", "bk_earlier"),
    "ba_blank": ("count_prime_factor", "bu_strip"),
    "ba_filter": ("bu_unique", "bu_push"),
}
STATEMENTS = {
    "ba_return": ("BAResult",), "ba_model": ("BAResult",),
    "BAResult": ("BEResult", "BACurve", "BUMask", "Whole"),
    "BACurve": ("BUCoeff", "BOFades", "BATail", "BASums", "BUPoint", "BVList",
                "BVFresh", "BAComparison", MUL),
    "BAComparison": ("BVPick", "BUFree", "BUSpan", "BVInsert", "BVList",
                     "BUPoint", "BVFresh", "BAShared", SUM),
    "BAShared": ("BOFades", "BUCoeff", "BOThin", "BATail", "BORepeat",
                 "BEFit", "CountPrime", "CountDvd", "BARead", MUL),
    "BASums": ("BVOutside", "BARead"),
    "BARead": ("CountRead", "BVLeft", MUL),
    "ba_identify": ("BASums", "BVInsert", "BVList", "BUPoint", "BVFresh"),
    "ba_take": ("CountRead", "BQSeen", SUM),
    "ba_inside": ("BVPick", "BUPoint", "BVFresh"),
    "ba_tail": ("BUMask", "BOFades", "BUCoeff", "BATail", MUL),
    "BATail": ("BAInterval", "BAUnbounded", SUM, MUL),
    "BAInterval": ("Smaller", "Within", "BOScan", "BACharge", SUM, MUL),
    "BAUnbounded": ("Within", "BACovers", "BACharge", "BOScan", MUL),
    "BACharge": (SUM, MUL),
    "BACovers": ("CountDvd", "Within"),
    "BASmall": ("BOTotal", "BODiv", "Within", MUL),
    "ba_small": ("BOData", "BOFades", "BASmall"),
    "ba_compare": ("BACharge", "BOScan", "BKAt", "BLAt", "BAOnes", "BUCoeff", "Within"),
    "ba_fold": ("BOTotal", "BODiv", "BLAt", "BAOnes", "BOScan"),
    "ba_column": ("BACharge", "BLAt", "BAOnes", SUM, MUL),
}
POINTS = supplier.POINTS + ("BARead", "BASums", "BAComparison", "BAShared")
CLAIMS = supplier.CLAIMS + ("BACurve",)
GROWTH = supplier.GROWTH + ("BASmall", "BATail", "BAUnbounded", "BAInterval")
INDEPENDENT = {
    "BACharge": POINTS + CLAIMS + GROWTH + supplier.CURVES + ("BODiv", "BOScan", "BOTotal"),
    "BAInterval": POINTS + CLAIMS + supplier.GROWTH + supplier.CURVES + ("BASmall", "BAUnbounded"),
    "BAUnbounded": POINTS + CLAIMS + supplier.GROWTH + supplier.CURVES + ("BASmall", "BAInterval"),
    "ba_small": POINTS + CLAIMS + supplier.CURVES + ("BACharge", "BAUnbounded"),
    "ba_fold": POINTS + CLAIMS + supplier.CURVES + GROWTH,
    "ba_compare": CLAIMS + GROWTH + ("BVPick", "BUIndependent"),
    "ba_stack": CLAIMS + supplier.GROWTH + ("BUIndependent", "BVPick", "BAUnbounded"),
    "ba_tail": CLAIMS + ("BUIndependent", "BVPick", "BEWitness", "BASums", "BARead"),
    "BARead": CLAIMS + GROWTH + ("BUFree", "BVPick", "BVTally", "BUCoeff"),
    "BASums": CLAIMS + GROWTH + ("BUFree", "BVPick", "BVTally", "BUCoeff"),
    "ba_identify": CLAIMS + GROWTH + ("BUFree", "BVPick", "BUCoeff", "BORepeat"),
    "ba_alternative": CLAIMS + GROWTH + ("BUCoeff", "BVTally", "BASums", "BEFit"),
    "BAShared": CLAIMS + ("BUIndependent", "BVPick", "BUFree", "BASums"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed omission reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed omission files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed omission kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
