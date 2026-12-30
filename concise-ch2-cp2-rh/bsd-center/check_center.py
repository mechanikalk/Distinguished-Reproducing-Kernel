"""Audit central sums from adjacent passes.

--build [BCnModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-bounds"))
import check_bounds as supplier
from check_bounds import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-center"
SAVED = ROOT / "verification/bsd-center"
PREFIX = "BCn"
ENTRY, MODEL, RESULT = (NS + n for n in ("bcn_return", "bcn_model", "BCnResult"))
LEDGER_KEY = "bounds_summary_sha256"
BSD_LEDGER = "ea31b5a97088c7885afb13c239f2219c10ba0577230884ea883c2dece9440ee5"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROUTES = {
    "bcn_return": ("polar_select", "bcn_result", "bgr_result"),
    "bcn_model": ("bcn_return", "polar_closed", "polar_recover"),
    "bcn_result": ("bcn_layer", "bcn_sample", "bcn_marks", "bcn_pick", "bcn_descent"),
    "bcn_abel": ("bcn_abel_once", "bcn_abel_fold", "bcn_abel_row", "bk_swap", "bk_fold", "bl_fold_scale"),
    "bcn_shift": ("bcn_l_shift", "bsp_shift", "bk_next"),
    "bcn_v": ("bcn_v_short", "bcn_v_rise", "bcn_v_quotient", "bcn_v_triangle", "row_count_descent"),
    "bcn_kernel": ("bcn_first", "bcn_step", "bcn_shift", "bcn_rectangle", "bcn_v",
                   "bcn_shift_first", "bcn_shift_early", "row_count_descent"),
    "bcn_term": ("bcn_clear", "bcn_transfer", "bcn_kernel"),
    "bcn_mix": ("bcn_term", "bcn_abel", "bcn_collect", "bcn_collect_step"),
    "bcn_adjacent": ("bcn_mix", "bcn_sum", "bcn_cube", "bcn_volume_exact", "bcn_normalize"),
    "bcn_forward": ("bcn_mean", "bcn_mean_change", "bcn_mean_part", "bcn_mean_step",
                    "bcn_mass", "bcn_enlarge", "bcn_lead", "bcn_end"),
    "bcn_backward": ("bcn_backward_run", "bcn_backward_edge", "bcn_backward_bound", "count_common_multiple"),
    "bcn_descent": ("bcn_adjacent", "bcn_forward", "bcn_backward"),
    "bcn_layer": ("bcn_read", "bcn_descent", "bsp_split", "bsl_test"),
    "bcn_sample": ("bcn_cut", "bgr_linear", "bgr_marked", "bgr_recover", "bsl_active"),
    "bcn_residue": ("count_euclid", "bcn_residue_scan"),
    "bcn_decide": ("bcn_residue", "bp_even_product", "bp_even_times"),
    "bcn_small": ("bk_marks", "bk_margin", "be_column_box", "bo_prime"),
    "bcn_marks": ("bcn_small", "bcn_decide", "bsl_marks", "bcn_residue_cover", "bcn_average_read"),
    "bcn_pick": ("bu_advance", "bv_pick", "bcn_marks"),
}
STATEMENTS = {
    "bcn_return": ("BCnResult",), "bcn_model": ("BCnResult",),
    "BCnResult": ("BGrResult", "BUIndependent", "BUAdvance", "BUCoeff", "BUMask", "BORepeat",
                  "BOData", "BODiv", "BOFades", "BOThin", "BCnAverage", "BCnZero", "BCnMark",
                  "BVPick", "BVList", "BVOutside", "BCnLayer", "BCnSample"),
    "BCnJ": ("BCnL", SUM),
    "BCnPart": ("BOTotal", MUL, SUM, COUNT),
    "BCnCovers": ("CountDvd", MUL, SUM, COUNT, "Within"),
    "BCnAverage": ("BACovers", "BOTotal", "BSpSlice", MUL, COUNT, "Within", "Box"),
    "BCnZero": ("BCnCovers", "BOScan", "BCnPart", MUL, COUNT, "Within", "Box"),
    "BCnAt": ("BOFades", "BCnAverage", "BCnZero"),
    "BCnLayer": ("BCnAt", "BSlSlice", "CountDvd"),
    "BCnSample": ("BOFades", "BGrMesh", "BSlSlice", "CountDvd"),
    "BCnMark": ("BVLeft", "CountRead", "BSlFork", "BACovers", "BOTotal", "BSpSlice", "BPEven",
                "CountDvd", "Smaller", MUL, SUM),
    "bcn_abel": ("BOData", "BOScan", "BCnTerms", "BODiv", "BOTotal"),
    "bcn_kernel": ("BCnJ", "BCnC", "BCnGap", MUL, SUM),
    "bcn_mix": ("BOData", "BOThin", "BCnGap", "BCnC", "BCnPart", "BODiv", "BOTotal", "BOScan"),
    "bcn_mean": ("BCnPart", "BOScan", "BOTotal", "BSpSlice", MUL, SUM),
    "bcn_adjacent": ("BOThin", "BODiv", "BCnZero"),
    "bcn_backward": ("BOData", "BCnAverage", "BOThin"),
    "bcn_descent": ("BOData", "BOThin", "BODiv", "BCnAverage"),
    "bcn_layer": ("BOFades", "BUCoeff", "BORepeat", "BCnLayer"),
    "bcn_sample": ("BORepeat", "BUIndependent", "BUAdvance", "BCnSample"),
    "bcn_residue": ("BPEven", "BSpSlice", "BOTotal", "CountPrime", MUL, SUM),
    "bcn_decide": ("BPEven", "BSpSlice", "BOTotal", "CountPrime", "CountDvd", MUL, SUM),
    "bcn_small": ("BUCoeff", "BUAdvance", "BORepeat", "BVOutside", "BPEven"),
    "bcn_pick": ("BUCoeff", "BUIndependent", "BORepeat", "BVOutside", "BCnMark", "BVPick"),
}
RANK = supplier.RANK
TEST = supplier.TEST
CURVE = supplier.CURVE
CLAIMS = supplier.CLAIMS
GROWTH = supplier.GROWTH
INDEPENDENT = {
    **{n: CURVE + TEST + ("BGrMesh",) for n in
       ("BCnJ", "BCnPart", "BCnCovers", "BCnAverage", "BCnZero", "bcn_abel", "bcn_kernel",
        "bcn_mean", "bcn_mass", "bcn_residue", "bcn_decide", "bcn_cut")},
    **{n: CURVE + ("BOFades", "BGrMesh") for n in
       ("bcn_mix", "bcn_adjacent", "bcn_forward", "bcn_descent")},
    "bcn_backward": CURVE + ("BCnZero", "BODiv", "BOFades", "BGrMesh"),
    "bcn_layer": RANK + ("BGrMesh",),
    "bcn_sample": ("BCnAverage", "BCnZero"),
    "bcn_small": TEST + ("BCnAverage", "BCnZero", "BUIndependent"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed bounds reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed bounds files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed bounds kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
