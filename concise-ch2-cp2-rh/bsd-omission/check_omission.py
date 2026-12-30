"""Audit the invariance of growth under finite prime omissions using the same checker as the point results.

--build [BEModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-affine"))
import check_affine as supplier
from check_affine import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-omission"
SAVED = ROOT / "verification/bsd-omission"
PREFIX = "BE"
ENTRY, MODEL, RESULT = (NS + n for n in ("be_return", "be_model", "BEResult"))
LEDGER_KEY = "affine_summary_sha256"
BSD_LEDGER = "152373af05c6af06a4d75d45b80c3698161f779a980f315e85b8da355e82610f"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "be_return": ("polar_select", "be_result", "bl_result", "be_theory", "be_curve", "be_universal"),
    "be_model": ("be_return", "polar_closed", "polar_recover"),
    "be_universal": ("be_question",),
    "be_question": ("be_witness", "be_omit", "be_length"),
    "be_witness": ("bv_pick", "bv_forget", "be_clean", "be_length", "bu_index"),
    "be_clean": ("bv_loss", "be_prime", "bv_balance", "be_omit"),
    "be_length": ("bv_loss", "bv_witness", "bv_balance", "be_prime"),
    "be_prime": ("bu_prime", "bo_prime"),
    "be_omit": ("be_one", "be_finite", "bo_replace"),
    "be_outside": ("be_finite", "be_finite_fades", "be_finite_compare"),
    "be_finite": ("be_finite_mask", "count_prime_factor"),
    "be_one": ("be_fades", "be_column"),
    "be_column": ("be_column_box", "bl_bound", "be_keep", "be_column_multiple", "continuant", "bu_omit"),
    "be_curve": ("be_outside", "be_one", "be_clean", "be_witness", "be_question"),
    "be_theory": ("be_invert", "be_pass", "be_total", "be_fades"),
    "be_fades": ("be_walk", "be_invert", "bo_replace"),
    "be_walk": ("be_pass",),
    "be_pass": ("be_scan_stride", "be_scan", "bk_div"),
    "be_total": ("be_scan_sum", "be_scan"),
    "be_invert": ("be_forward", "be_trace", "be_reverse"),
    "be_trace": ("be_trace_box", "be_trace_radius", "be_square"),
    "be_square": ("be_square_supply", "be_square_lift", "be_square_eq", "be_square_pair"),
    "be_forward": ("be_forward_stride", "be_times", "be_reduce"),
    "be_forward_stride": ("be_later", "be_shrink"),
    "be_reverse": ("be_start", "be_improve", "be_reduce"),
    "be_improve": ("be_later", "be_tight", "be_total"),
    "be_start": ("be_prefix", "be_short", "be_tight", "be_total"),
    "be_short": ("be_earlier", "be_stride"),
    "be_later": ("be_skip", "be_order", "be_stride"),
    "be_stride": ("bk_interpolate", "be_mix", "be_stretch"),
    "be_tight": ("be_cost", "be_times", "be_factor", "be_add", "be_diff", "be_reduce"),
}
STATEMENTS = {
    "be_return": ("BEResult",), "be_model": ("BEResult",),
    "BEResult": ("BLResult", "BETheory", "BECurve", "BUBSD", "BEQuestion", "BUMask", "Whole"),
    "BETheory": ("CountPrime", "BOData", "Box", "BEFilter", "BOThin", "BODiv",
                 "BOTotal", "BKAt", "BKStride", "BEEq", "BOFades"),
    "BECurve": ("BUCoeff", "BOFades", "BECommon", "BUMask", "BVList", "BEClean",
                "BUIndependent", "BEWitness", "BUClaim", "BEQuestion", MUL),
    "BEEq": (MUL, SUM), "BEFilter": ("BEEq", "BKStride"),
    "BEBox": ("Box", MUL), "BENear": (MUL, SUM, "Within"),
    "BEAfter": ("BOTotal", "Within", "BEBox"),
    "BEOne": ("CountDvd", "CountPrime", "BOFades", "BUCoeff", SUM, MUL),
    "BECommon": ("BVOutside", "BUCount"),
    "BEFit": ("CountPrime", "CountDvd", "BVTally", SUM),
    "BEClean": ("BUCoeff", "BORepeat", "BOFades", "BOThin", "CountDvd", "CountPrime", "BVTally", SUM, MUL),
    "BEWitness": ("BUCoeff", "BORepeat", "BVPick", "BEFit", MUL),
    "BEQuestion": ("BUCoeff", "BORepeat", "BVPick", "BEFit", "BOThin", "BEWitness", MUL),
    "be_column": ("BEFilter", "BUCoeff", "CountPrime", "CountDvd", "Box", MUL),
    "be_pass": ("BEFilter", "BODiv"), "be_total": ("BEFilter", "BEEq", "BOTotal", "BKAt"),
    "be_stride": ("BKAt", "BENear", "BEBox", MUL), "be_later": ("BEAfter", "BKStride", MUL),
    "be_reverse": ("BEFilter", "BOThin", "Box", SUM),
    "be_invert": ("CountPrime", "Box", "BEFilter", "BOThin", SUM),
    "be_fades": ("CountPrime", "Box", "BEFilter", "BOFades", SUM),
    "be_omit": ("BUMask", "BUCoeff", "BORepeat", "BOFades", "BOThin", MUL),
    "be_outside": ("BECommon", "BUCoeff", "BOFades"),
    "be_witness": ("BUIndependent", "BEWitness"),
    "be_question": ("BUClaim", "BEQuestion"), "be_universal": ("BUBSD", "BEQuestion"),
}
POINTS = supplier.POINTS + ("BEFit", "BEWitness", "BEClean")
CLAIMS = supplier.CLAIMS + ("BEQuestion", "BECurve")
GROWTH = ("BOThin", "BOFades", "BEAfter", "BLClose")
CURVES = ("BUCoeff", "BUCount", "BUMask", "BECommon")
INDEPENDENT = {
    "BEFilter": POINTS + CLAIMS + GROWTH + CURVES + ("BORepeat", "BODiv", "BOTotal"),
    "BEAfter": POINTS + CLAIMS + CURVES + ("BOThin", "BOFades", "BEFilter", "BODiv"),
    "be_stride": POINTS + CLAIMS + GROWTH + CURVES + ("BEFilter",),
    "be_pass": POINTS + CLAIMS + GROWTH + CURVES,
    "be_total": POINTS + CLAIMS + GROWTH + CURVES,
    "be_trace": POINTS + CLAIMS + GROWTH + CURVES,
    "be_invert": POINTS + CLAIMS + CURVES + ("BOFades", "BORepeat"),
    "be_fades": POINTS + CLAIMS + CURVES,
    "be_column": CLAIMS + GROWTH + ("BUIndependent", "BEWitness"),
    "BECommon": CLAIMS + GROWTH + ("BUIndependent", "BUCoeff", "BUMask"),
    "be_omit": CLAIMS + ("BUIndependent", "BVPick", "BEFit", "BEWitness"),
    "BEFit": CLAIMS + GROWTH + ("BUIndependent", "BUCoeff", "BVOutside", "BORepeat", "BVPick"),
    "BEWitness": CLAIMS + GROWTH + ("BUIndependent", "BECommon", "BVOutside"),
    "be_length": CLAIMS + GROWTH + ("BUIndependent", "BVPick"),
    "BEQuestion": ("BUIndependent", "BOFades", "BUBSD", "BUClaim", "BECommon"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed affine reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed affine files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed affine kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
