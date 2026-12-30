"""Audit the rank and order readings for general short cubics using the same checker as the point results.

--build [BUModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-order"))
import check_order as supplier
from check_order import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-general"
SAVED = ROOT / "verification/bsd-general"
PREFIX = "BU"
ENTRY, MODEL, RESULT = (NS + n for n in ("bu_return", "bu_model", "BUResult"))
LEDGER_KEY = "order_summary_sha256"
BSD_LEDGER = "d39493ead9aee95b5d10bb95124c827897565b74c896ae864b59e11d62d42291"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

CUBE = NS.removesuffix("RH.") + "hs_cube"


ROUTES = {
    "bu_return": ("polar_select", "bu_result", "bo_result", "bu_general", "bu_comparison",
                  "bu_universal", "bu_example"),
    "bu_model": ("bu_return", "polar_closed", "polar_recover"),
    "bu_comparison": ("bu_cell", "bu_detect", "bu_error_unique", "bq_cell_unique"),
    "bu_detect": ("bt_supply", "bu_clear", "zr_sub"),
    "bu_general": ("bu_mask", "bu_reading", "bu_fixed", "bu_step"),
    "bu_step": ("bu_advance", "bo_replace", "bo_more", "bo_layer"),
    "bu_advance": ("bu_closed", "bu_interval", "bu_index"),
    "bu_interval": ("bu_span", "bu_seed", "bu_nested", "bu_old"),
    "bu_fixed": ("bu_drops", "bu_replace", "bu_live_closed"),
    "bu_example": ("bu_mask", "bu_regular", "bu_origin", "bu_stop", "bu_torsion"),
    "bu_reading": ("bu_prime", "bu_law", "bu_data", "bu_omit", "bo_recover", "bo_prime"),
    "bu_prime": ("continuant_first", "norm_step_total", "bu_push"),
    "bu_law": ("bu_count", "bu_signed", "bq_repeat", "bx_repeat_unique"),
    "bu_count": ("bu_decide", "bu_error", "bu_hit_move", "count_read_unique", "count_read_exists"),
    "bu_data": ("bu_exists", "bu_unique", "bu_strip", "bx_block_same", "row_count_descent"),
}
STATEMENTS = {
    "bu_return": ("BUResult",), "bu_model": ("BUResult",),
    "BUResult": ("BOResult", "BUGeneral", "BUComparison", "BUExample", "BUBSD", "BUStep",
                 "BUMask", "Whole"),
    "BUGeneral": ("BUMask", "BUReading", "BUClaim", "BUStep", "BUIndependent", "BUAdvance",
                  "BUChain", "BUClosed", "BUFree", "BUInterval", "BUSpan", "BUDrops"),
    "BUComparison": ("BUPoint", "BUProbe", "BUHit", "BQCell", "BTSpin", "CountPrime"),
    "BUExample": ("BUMask", "BUPoint", "BUSpan", "BUFree"),
    "BUPoint": ("ZRational", "BUError"), "BUError": (CUBE, SUM, MUL),
    "BUProbe": ("BUError", "CountDvd", "Whole", MUL),
    "BUHit": ("BQCell", "BUError", "CountDvd", MUL),
    "BUCount": ("BUHit", "CountRead", SUM, MUL), "BUMask": (SUM, MUL, CUBE),
    "BULine": ("BUOn", "ZRational", SUM, MUL), "BUOn": ("BUPoint", SUM, MUL),
    "BUClosed": ("BULive", "BULine"), "BUSpan": ("BUClosed",),
    "BUFree": ("BUSpan",), "BUInterval": ("BUProper", "BUClosed"),
    "BUChain": ("BULive", "BUSpan", "BUFree", SUM), "BUIndependent": ("BUChain",),
    "BUAdvance": ("BUChain", "BUSpan", "BUInterval", "BULive"),
    "BUDrops": ("BUSpan", SUM),
    "BULocal": ("BUCount", "BQRepeat", "CountDvd", SUM),
    "BUCoeff": ("BUProduct", "BULocal"), "BUProduct": ("BXBlock", MUL),
    "BUReading": ("BUCoeff", "BUCount", "BORepeat", "BOAgree", "BOData", "BOTotal"),
    "BUClaim": ("BUIndependent", "BOFades", "BUCoeff"),
    "BUBSD": ("BUClaim", "BUMask", "Whole"),
    "BUStep": ("BOThin", "BODiv", "BORepeat", "BUCoeff", "BUAdvance"),
    "bu_step": ("BUClaim", "BUStep"), "bu_universal": ("BUBSD", "BUStep"),
}
POINTS = ("BUPoint", "BULive", "BULine", "BUSpan", "BUFree", "BUIndependent", "BUAdvance")
COUNTS = ("BUHit", "BUCount", "BULocal", "BUCoeff", "BUProduct")
ORDER = ("BOFades", "BOThin", "BORepeat", "BOScan", "BOTotal")
CLAIMS = ("BUClaim", "BUBSD", "BUStep", "BOClaim")
INDEPENDENT = {
    "BUIndependent": COUNTS + ORDER + CLAIMS + ("BUInterval", "BUProbe", "BOIndependent"),
    "BUInterval": COUNTS + ORDER + CLAIMS + ("BUSpan", "BUFree", "BUChain"),
    "BUProbe": POINTS + COUNTS + ORDER + CLAIMS,
    "BUCoeff": POINTS + ORDER + CLAIMS + ("BUProbe", "BXProduct"),
    "BUClaim": ("BUInterval", "BUAdvance", "BUProbe", "BOClaim", "BUStep"),
    "BUStep": ("BUClaim", "BUIndependent", "BOFades", "BUBSD"),
    "bu_detect": COUNTS + ORDER + CLAIMS + ("BUFree", "BUSpan"),
    "bu_reading": POINTS + CLAIMS + ("BUProbe",),
    "bu_interval": COUNTS + ORDER + CLAIMS,
    "bu_fixed": COUNTS + ORDER + CLAIMS,
    "bu_example": COUNTS + ORDER + CLAIMS,
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed order reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed order files")
    return sources


def check_predecessors(data, records):
    # The shared route checker builds scopes only for this package.
    # Audit the inherited order predicate in its own proof closure too.
    order = points.lock.closure(data, NS + "BOFades")
    require(order.isdisjoint(NS + n for n in POINTS + COUNTS + CLAIMS),
            "Dependent measurements in BOFades")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed order kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
