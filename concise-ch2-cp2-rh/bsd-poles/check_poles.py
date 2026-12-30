"""Audit a first free direction from the original incidence rule.

--build [BPoModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-center"))
import check_center as supplier
from check_center import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-poles"
SAVED = ROOT / "verification/bsd-poles"
PREFIX = "BPo"
ENTRY, MODEL, RESULT = (NS + n for n in ("bpo_return", "bpo_model", "BPoResult"))
LEDGER_KEY = "center_summary_sha256"
BSD_LEDGER = "e26c7ea34e459be78105aace6d18f3b58c2a2de951d6b1d077c99dd7bedd5a48"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
CUBE = NS.removesuffix("RH.") + "hs_cube"
ROUTES = {
    "bpo_return": ("polar_select", "bpo_result", "bcn_result"),
    "bpo_model": ("bpo_return", "polar_closed", "polar_recover"),
    "bpo_result": ("bpo_exact", "bpo_column", "bpo_eight", "bpo_first", "bpo_relative", "bpo_closed", "bpo_sample"),
    "bpo_vieta": ("bpo_vieta_middle", "bpo_vieta_constant"),
    "bpo_line": ("bpo_parity", "bpo_vieta", "bpo_weights", "bpo_cross", "bpo_no_unit", "bpo_square"),
    "bpo_tangent": ("bpo_tangent_scale", "bpo_tangent_line", "bpo_tangent_lead", "bpo_tangent_clear"),
    "bpo_free": ("bpo_drop", "bpo_closed", "bpo_line", "bpo_tangent"),
    "bpo_crowd": ("bpo_crowd_label", "bpo_crowd_scan", "bt_take"),
    "bpo_pair": ("bpo_pair_test", "bpo_pair_slope", "bpo_pair_ordinate", "bpo_mask",
                 "bpo_mask_balance", "bpo_mask_shift", "bpo_mask_cube", "bpo_mask_square"),
    "bpo_extract": ("bpo_choose", "bpo_crowd", "bpo_pair", "bpo_miss"),
    "bpo_order": ("bpo_insert", "bu_replace"),
    "bpo_span": ("bpo_back", "bpo_order", "bpo_extract", "bu_replace"),
    "bpo_relative": ("bpo_span", "bpo_witness", "bu_interval"),
    "bpo_first": ("bpo_one", "bpo_free", "bk_marks", "bpo_extract"),
    "bpo_ratio": ("bpo_power", "bpo_tangent"),
    "bpo_positive": ("bpo_positive_pass", "bv_power", "bu_reading"),
    "bpo_window": ("bpo_rough", "bpo_rough_avoid", "bpo_positive", "bsl_read"),
    "bpo_even_power": ("bpo_alternate", "bpo_odd_square", "bp_square_distance"),
    "bpo_ratio_square": ("bpo_denominator", "bpo_tangent_scale", "bp_square_distance"),
    "bpo_exact": ("bpo_ratio_square", "bpo_even_power", "bpo_split", "bx_block_exists",
                  "bpo_ratio_grow", "bpo_ratio"),
    "bpo_column": ("bpo_ratio_square", "bpo_even_power", "bpo_ratio"),
    "bpo_moving": ("bpo_column", "bpo_ratio", "bpo_window", "bpo_sample", "bgr_recover"),
    "bpo_eight": ("bpo_moving", "bpo_one", "bpo_regular", "bpo_free", "bpo_sample", "bcn_sample"),
}
STATEMENTS = {
    "bpo_return": ("BPoResult",), "bpo_model": ("BPoResult",),
    "BPoResult": (POWER, "Whole", "CountPrime", "BOFades", "BPoMoving", "BPoRatio", "BCnResult", "BPoEight", "BPoFamily", "BPoWitness", "BPoPoint", "BPoFound",
                  "BUIndependent", "BUAdvance", "BUChain", "BUClosed", "BUFree", "BUSpan",
                  "BUMask", "BUCoeff", "BORepeat", "BCnSample", "BVList", "BPEven", MUL, SUM),
    "BPoRatio": ("Whole", "BUSpan", "BPEven", MUL),
    "BPoWindow": ("BSlSlice", "BOTotal", "Box", MUL, SUM, COUNT),
    "BPoMoving": (POWER, "BPoWindow", "BPoRatio", "Within", "CountDvd", COUNT, MUL),
    "bpo_ratio": ("BPoFamily", "BPoRatio", MUL),
    "bpo_ratio_square": ("BPSquare", "BULive", "BPoRatio", "Whole", "BPEven", MUL),
    "bpo_even_power": (POWER, "BPSquare", "BPEven", MUL),
    "bpo_exact": (POWER, "BPoFamily", "BPoRatio", "BPEven", MUL, COUNT),
    "bpo_column": (POWER, "BPoFamily", "BPoRatio", MUL),
    "bpo_positive": ("BUCoeff", "BORepeat", COUNT),
    "bpo_window": ("BORepeat", "BPoWindow", "BSlSlice", "BGrTest"),
    "bpo_moving": ("BUCoeff", "BORepeat", "BOFades", "BPoMoving", "BPoFamily"),
    "BPoEight": (POWER, CUBE, "CountPrime", "BOFades", "BPoMoving", "BPoRatio", "PrimeEquation", "NormAt", "BSDCubic", "BUPoint", "BPoAt", "BUFree", "BUIndependent",
                 "BUMask", "BUCoeff", "BORepeat", "BCnSample", MUL, SUM),
    "BPoClear": ("Whole", "BPEven", MUL),
    "BPoAt": ("Whole", "BPEven", MUL),
    "BPoMultiple": ("BPoClear", MUL),
    "BPoFamily": ("BPoAt", "BULive"),
    "BPoPoint": ("BPoFamily",),
    "BPoFound": ("BULine", "BPoAt"),
    "BPoOrder": ("BUSpan",),
    "BPoWitness": ("BPoAt", "BUSpan"),
    "bpo_closed": ("BUClosed", "BPoFamily", "BPEven"),
    "bpo_tangent": ("BUPoint", "BULine", "BPEven", MUL),
    "bpo_drop": ("BULine", "BPoFamily", "BPoAt", "BPEven"),
    "bpo_free": ("BUFree", "BPoFamily"),
    "bpo_crowd": ("BVList", "BPEven", SUM, MUL),
    "bpo_pair": ("BPoMultiple", "BUPoint", "BUMask", "BULine", "BPoAt"),
    "bpo_extract": ("BUMask", "BVList", "BPoFound", SUM, MUL),
    "bpo_first": ("BUIndependent", "BUMask", "BVList", "BPoPoint", SUM, MUL),
    "bpo_span": ("BUFree", "BPoFamily", "BUClosed", "BUSpan"),
    "bpo_relative": ("BUAdvance", "BUChain", "BPoFamily", "BPoWitness"),
    "bpo_sample": ("BUCoeff", "BORepeat", "BPoPoint", "BCnSample"),
}
RANK = supplier.RANK
TEST = supplier.TEST
CURVE = supplier.CURVE
CLAIMS = supplier.CLAIMS
GROWTH = supplier.GROWTH
INDEPENDENT = {
    **{n: CURVE + TEST + ("BUFree", "BULine", "BUPoint") for n in
       ("BPoAt", "BPoClear", "BPoMultiple", "bpo_parity", "bpo_even_power", "bpo_split", "bpo_square", "bpo_cross")},
    **{n: CURVE + TEST + ("BUFree",) for n in
       ("BPoPoint", "BPoFamily", "BPoFound", "BPoOrder", "BPoWitness",
        "bpo_closed", "bpo_tangent", "bpo_drop", "bpo_crowd")},
    **{n: CURVE + TEST + ("BUFree",) for n in
       ("BPoRatio", "bpo_ratio", "bpo_exact", "bpo_column", "bpo_ratio_square", "BPoWindow", "BPoMoving", "bpo_rough")},
    **{n: RANK + TEST + ("BPoRatio", "BPoAt") for n in ("bpo_window", "bpo_positive")},
    "bpo_free": CURVE + TEST,
    "bpo_extract": RANK + TEST + ("BUCoeff", "BUFree"),
    "bpo_span": RANK + TEST + ("BUCoeff",),
    "bpo_first": TEST + ("BUCoeff", "BORepeat", "BCnSample"),
    "bpo_relative": TEST + ("BUCoeff", "BORepeat", "BCnSample"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed center reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed center files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed center kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
