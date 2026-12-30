"""Audit the affine counts and the weighted sums using the same checker as the point results.

--build [BLModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-growth"))
import check_growth as supplier
from check_growth import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-affine"
SAVED = ROOT / "verification/bsd-affine"
PREFIX = "BL"
ENTRY, MODEL, RESULT = (NS + n for n in ("bl_return", "bl_model", "BLResult"))
LEDGER_KEY = "growth_summary_sha256"
BSD_LEDGER = "c6ceb05b6debfee79db20e41503bae1a4069e946613ddf794cc85235d4cb70e1"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bl_return": ("polar_select", "bl_result", "bk_result", "bl_theory", "bl_curve", "bl_universal"),
    "bl_model": ("bl_return", "polar_closed", "polar_recover"),
    "bl_universal": ("bl_question",),
    "bl_question": ("bl_compare", "bo_layer"),
    "bl_compare": ("bl_layer", "bl_layer_return", "bl_close", "bl_realize",
                   "bv_realize", "bv_fit", "bu_reading", "bo_replace"),
    "bl_realize": ("bl_affine", "bl_prime", "bl_one"),
    "bl_layer_return": ("bl_forced", "bl_match", "bl_reproduce"),
    "bl_forced": ("bo_layers", "bl_layer", "bl_climb"),
    "bl_climb": ("bl_pass", "bl_unique", "bo_last"),
    "bl_pass": ("bl_flip", "bl_pass_flip", "bl_pass_cells", "bl_pass_turn",
                "bl_pass_row", "bl_pass_scan", "bl_pass_tail", "bk_swap"),
    "bl_flip": ("bl_pair_row", "bl_pair_same", "bk_swap", "bk_div_column"),
    "bl_twice": ("bl_unique", "bl_flip", "bl_reproduce"),
    "bl_reproduce": ("bl_data", "bl_last", "bl_end"),
    "bl_data": ("bl_supply", "bl_single", "bl_match"),
    "bl_independent": ("bv_pick", "bv_forget", "bl_marks"),
    "bl_marks": ("bv_fit", "bl_affine", "bl_small", "bl_cells", "bl_cut", "bk_single", "bl_drop"),
    "bl_small": ("bl_bound", "bq_few", "bl_bound_roots"),
    "bl_curve": ("bl_independent", "bl_grid_square", "bl_compare", "bl_question"),
    "bl_grid_square": ("bl_square", "bl_prime", "bv_power", "continuant", "bu_push"),
    "bl_power": ("bl_shift", "bv_power"),
    "bl_shift": ("bl_unique", "bl_pass", "bl_reproduce"),
    "bl_theory": ("bl_twice", "bl_power", "bl_forced", "bl_close"),
    "bl_close": ("bl_difference", "bl_rest_data", "bo_exists"),
    "bl_difference": ("bl_drop", "bl_unique", "bl_flip", "bo_total_iff"),
    "bl_drop": ("bl_rest_unit", "bl_total", "bk_sum"),
    "bl_total": ("bl_total_pad", "bl_fold", "bk_total_prefix", "bl_index"),
    "bl_fold": ("bl_fold_scale", "bk_swap"),
}
STATEMENTS = {
    "bl_return": ("BLResult",), "bl_model": ("BLResult",),
    "BLResult": ("BKResult", "BLTheory", "BLCurve", "BUBSD", "BLQuestion", "BUMask", "Whole"),
    "BLTheory": ("BLWeight", "BOData", "BLReturn", "BOAgree", "BODiv", "BLLayer",
                 "BORepeat", "BLAt", "BLRest", "BLIndex", "BOTotal", "BOScan",
                 "BOThin", "BLClose", "CountPrime", POWER, SUM, MUL),
    "BLMarks": ("BVOutside", "BVLeft", "CountRead", "Box", "Within", "BLRest", "BLWeight",
                "BOTotal", "BOScan", "BLIndex", SUM, MUL),
    "bl_independent": ("BORepeat", "BUCoeff", "BUIndependent", "BVPick", "BLMarks"),
    "bl_small": ("CountRead", "BVLeft", "Within", "Box", SUM, MUL),
    "bl_bound": ("CountRead", "BVLeft", "Within", SUM, MUL),
    "BLCurve": ("BLMarks", "BVPick", "BUIndependent", "BVList", "BLCompare", "BUClaim", "BLQuestion", "CountPrime", "CountDvd",
                "BUCount", "BLWeight", "BUCoeff", MUL),
    "BLCompare": ("BLLayer", "BUCoeff", "BUIndependent", "BOFades", "BLRealize",
                  "BLClose", "BVList", "BLAffine"),
    "BLQuestion": ("BLRealize", "BLClose", "BLLayer", "BUCoeff"),
    "BLTerm": ("BKStride", MUL), "BLAt": ("BKAt", MUL),
    "BLReturn": ("BOScan", "BLTerm"), "BLWeight": ("BOScan", "BLTerm", SUM),
    "BLPassCell": ("CountDvd", MUL), "BLPair": ("BKDivCell", MUL),
    "BLLayer": ("BOData", "BORepeat", "BOAgree", "BLWeight"),
    "BLRealize": ("BVPick", "BLAffine"),
    "BLAffine": ("BVOutside", "CountRead", "BVLeft", MUL),
    "BLRest": ("BLAt",),
    "BLClose": ("BOScan", "BLRest", "BLWeight", "BOTotal", "BLIndex", "Within", "Box", MUL, SUM),
    "bl_reproduce": ("BLReturn", "BLWeight"),
    "bl_unique": ("BLReturn", "BOAgree", "BLWeight"),
    "bl_prime": ("BLReturn", "CountPrime", SUM),
    "bl_grid_square": ("BUCount", "BUCoeff", "BLReturn", "CountPrime", "CountDvd", MUL),
    "bl_shift": ("BOAgree", "BODiv", "BLWeight"),
    "bl_climb": ("BOAgree", "BORepeat", "BLWeight"),
    "bl_power": ("BLWeight", "BODiv", POWER, SUM, MUL),
    "bl_drop": ("BLReturn", "BLRest", "BOScan", "BOTotal", SUM),
    "bl_affine": ("BLReturn", "BLAffine", "BVFit"),
    "bl_close": ("BLReturn", "BOThin", "BLClose"),
    "bl_question": ("BUClaim", "BLQuestion"), "bl_universal": ("BUBSD", "BLQuestion"),
}
POINTS = supplier.POINTS + ("BVPick", "BVLeft", "BLAffine", "BLRealize")
SIZE = ("BOFades", "BOThin", "BKBalance", "BKCancel", "BLClose")
CLAIMS = supplier.CLAIMS + ("BLQuestion", "BLCompare", "BLCurve")
INDEPENDENT = {
    "BLWeight": POINTS + SIZE + CLAIMS + ("BLReturn", "BUCoeff", "BORepeat", "BODiv", "BOTotal"),
    "BLReturn": POINTS + SIZE + CLAIMS + ("BLWeight", "BUCoeff", "BORepeat", "BODiv", "BOTotal"),
    "BLLayer": POINTS + SIZE + CLAIMS + ("BUCoeff", "BUCount", "BLReturn"),
    "bl_reproduce": POINTS + SIZE + CLAIMS + ("BUCoeff", "BUCount", "BORepeat"),
    "bl_climb": POINTS + SIZE + CLAIMS + ("BUCoeff", "BUCount"),
    "bl_power": POINTS + SIZE + CLAIMS + ("BUCoeff", "BUCount"),
    "bl_grid_square": POINTS + SIZE + CLAIMS,
    "bl_marks": SIZE + CLAIMS + ("BVPick", "BUIndependent", "BUFree"),
    "BLMarks": SIZE + CLAIMS + ("BVPick", "BUIndependent", "BUFree", "BVFit", "BORepeat"),
    "bl_small": SIZE + CLAIMS + ("BVPick", "BUIndependent", "BUFree", "BUCoeff", "BLWeight"),
    "bl_drop": POINTS + SIZE + CLAIMS + ("BUCoeff", "BUCount", "BLWeight"),
    "BLClose": POINTS + CLAIMS + ("BOThin", "BOFades", "BODiv", "BORepeat", "BUCoeff", "BLLayer"),
    "bl_close": POINTS + CLAIMS + ("BUCoeff", "BUCount", "BOFades", "BLLayer"),
    "BLRealize": SIZE + CLAIMS + ("BVFit", "BUIndependent", "BUCoeff", "BLWeight", "BLLayer",
                                  "BORepeat", "BODiv", "BOTotal"),
    "bl_realize": SIZE + CLAIMS + ("BUCoeff", "BLWeight", "BLLayer", "BORepeat", "BODiv", "BOTotal"),
    "BLQuestion": ("BUIndependent", "BOFades", "BOThin", "BUBSD", "BUClaim"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed growth reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed growth files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed growth kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
