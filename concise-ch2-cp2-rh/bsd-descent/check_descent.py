"""Audit the dilation of the signed double totals.

--build [BDsModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-cube"))
import check_cube as supplier
from check_cube import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-descent"
SAVED = ROOT / "verification/bsd-descent"
PREFIX = "BDs"
ENTRY, MODEL, RESULT = (NS + n for n in ("bds_return", "bds_model", "BDsResult"))
LEDGER_KEY = "cube_summary_sha256"
BSD_LEDGER = "c93a9a7c8a2502792907326560376e3928c6489f2c33dd4ca7ccc9f06a9653ba"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROUTES = {
    "bds_return": ("polar_select", "bds_result", "bcu_result"),
    "bds_model": ("bds_return", "polar_closed", "polar_recover"),
    "bds_result": ("bds_sparse", "bds_filter", "bds_down", "bds_far", "bds_layer"),
    "bds_layer": ("bu_advance", "be_finite", "be_one", "bo_replace", "bds_swing",
                  "bds_down", "bds_far"),
    "bds_far": ("bds_finite", "bq_box_mul", "bh_then"),
    "bds_down": ("bds_side", "bds_box", "read_no_back"),
    "bds_swing": ("bds_reverse", "bds_orient", "bds_cost", "bds_filter", "bds_sparse",
                  "bds_budget", "bds_split", "be_order"),
    "bds_split": ("bds_unit", "bds_fold", "bk_sum"),
    "bds_fold": ("bl_fold", "bds_pad", "bk_total_prefix"),
    "bds_cost": ("bds_charge", "bds_at", "bds_endpoint", "bds_beyond", "bk_interpolate"),
    "bds_filter": ("count_prime_induction", "bsp_rough_dup", "bds_cut", "bds_change",
                   "bds_flip", "bds_diff", "bsp_diff_forward"),
    "bds_flip": ("bk_swap", "bl_pair_same"),
    "bds_diff": ("be_scan_hit", "bds_pad", "bsp_diff_scan"),
    "bds_sparse": ("bds_density", "count_common_multiple", "bds_mono", "bds_period"),
    "bds_density": ("bds_pack", "bds_stride", "bds_period", "bds_harmonic", "bds_shift"),
    "bds_pack": ("bk_swap", "count_gcd", "count_greatest", "bf_count_cancel"),
    "bds_harmonic": ("bds_harmonic_block", "be_order"),
}
STATEMENTS = {
    "bds_return": ("BDsResult",), "bds_model": ("BDsResult",),
    "BDsResult": ("BCuResult", "BDsLayer", "BDsFar", "BDsSide", "BDsPass", "BOThin",
                  "BODiv", "BOData", "BAOnes", "BSpRough", "BACovers", "BOScan",
                  "Within", "Whole", "BUMask", COUNT, SUM, MUL),
    "BDsLayer": ("BORepeat", "BUCoeff", "BUClaim", "BOFades", "BUIndependent",
                 "BDsFar", "BDsSide", MUL),
    "BDsHigh": ("BOTotal", "Within", "Smaller", COUNT, MUL),
    "BDsSwing": ("BDsHigh", "Within", "Smaller", "BOTotal", COUNT, SUM, MUL),
    "BDsFar": ("Within", "Smaller", "BOTotal", COUNT, SUM, MUL),
    "BDsSide": ("Within", "BOTotal", COUNT, SUM, MUL),
    "BDsPass": ("BOScan", "BLTerm"),
    "bds_cost": ("BDsHigh", "BLRest", "BOScan", "BSpRough", "BAOnes", "BACovers", MUL),
    "bds_filter": ("BOThin", "BODiv", "BDsPass", "BSpRough", "BAOnes"),
    "bds_sparse": ("BOScan", "BACovers", "BSpRough", "BAOnes", "Within", MUL),
    "bds_swing": ("BOThin", "BODiv", "BDsSwing", "BOData"),
    "bds_down": ("BDsSide", "BDsSwing", "BOThin", "BOData"),
}
CLAIMS = supplier.CLAIMS + ("BDsLayer",)
GROWTH = supplier.GROWTH + ("BDsSide", "BDsSwing", "BDsFar")
CURVE = ("BUCoeff", "BUIndependent", "BUAdvance", "BUClaim", "BUBSD", "BCuResult")
ORDER = CURVE + ("BOThin", "BOFades", "BORepeat")
INDEPENDENT = {
    "BDsPass": ORDER + ("BDsHigh", "BDsSide"),
    "BDsSide": ORDER + ("BDsHigh", "BDsSwing", "BDsFar", "BDsPass"),
    "BDsHigh": ORDER + ("BDsSide", "BDsPass"),
    "BDsSwing": ORDER + ("BDsSide", "BDsPass"),
    "BDsFar": ORDER + ("BDsSide", "BDsPass", "BDsSwing"),
    "bds_far": ORDER + ("BDsSide",),
    "bds_sparse": ORDER + ("BDsPass", "BDsHigh", "BDsSwing", "BDsSide"),
    "bds_cost": ORDER + ("BDsSide", "BDsSwing"),
    "bds_filter": CURVE + ("BDsSwing", "BDsHigh", "BDsSide"),
    "bds_swing": CURVE + ("BDsSide", "BDsFar"),
    "bds_down": CURVE + ("BDsPass", "BDsFar", "BOFades"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed cube reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed cube files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed cube kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
