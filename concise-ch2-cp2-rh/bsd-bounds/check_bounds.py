"""Audit coefficient bounds and growth on intervals.

--build [BGrModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-slices"))
import check_slices as supplier
from check_slices import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-bounds"
SAVED = ROOT / "verification/bsd-bounds"
PREFIX = "BGr"
ENTRY, MODEL, RESULT = (NS + n for n in ("bgr_return", "bgr_model", "BGrResult"))
LEDGER_KEY = "slices_summary_sha256"
BSD_LEDGER = "6b4a47dcdc6df40485fd98c4ea93e2328390c84811a1f1a20c59e230d15fc35b"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bgr_return": ("polar_select", "bgr_result", "bsl_result"),
    "bgr_model": ("bgr_return", "polar_closed", "polar_recover"),
    "bgr_result": ("bgr_initial", "bgr_marked", "bgr_linear", "bo_replace", "bgr_restrict", "bgr_recover"),
    "bgr_initial": ("bgr_pair", "row_count_descent", "be_column_box", "be_column_pair",
                    "be_column_multiple", "bu_omit"),
    "bgr_pair": ("be_trace_box", "whole_square", "bq_box_mul", "bq_box_diff"),
    "bgr_local": ("bgr_local_pass", "bgr_initial"),
    "bgr_global": ("bx_block_exists", "row_count_descent", "count_euclid", "bq_box_mul"),
    "bgr_rough": ("bx_block_exists", "row_count_descent", "bq_box_mul"),
    "bgr_primes": ("bk_margin", "count_common_multiple", "bgr_size", "bgr_cases", "bgr_middle",
                   "bgr_negative", "bgr_alternate", "be_column_box"),
    "bgr_negative": ("be_column_pair", "multiplicity_power"),
    "bgr_alternate": ("bgr_alternate_pass", "bgr_alternate_pair", "bgr_alternate_clip"),
    "bgr_middle": ("bgr_middle_start", "bgr_middle_pass", "bgr_middle_unit"),
    "bgr_marked": ("bgr_global", "bgr_local", "bgr_primes", "bgr_rough", "bk_marks", "bsp_factor"),
    "bgr_linear": ("bu_advance", "bo_layers", "bgr_marked", "bgr_initial"),
    "bgr_window": ("bk_next", "bo_prefix"),
    "bgr_chord": ("bgr_window", "bo_sum_data"),
    "bgr_hold": ("bgr_low", "bgr_chord", "bgr_budget", "bgr_endpoint", "bgr_half"),
    "bgr_center": ("bgr_hold", "bds_box", "be_both"),
    "bgr_between": ("bgr_bracket_size", "bgr_brackets", "count_remainder", "bgr_center"),
    "bgr_recover": ("bgr_scale", "bgr_between", "bb_middle_after"),
}
STATEMENTS = {
    "bgr_return": ("BGrResult",), "bgr_model": ("BGrResult",),
    "BGrResult": ("BSlResult", "BUIndependent", "BUAdvance", "BUCoeff", "BOFades", "BORepeat",
                  "BGrMesh", "BGrLinear", "BSpAvoid", "Box", "Whole", "BUMask", COUNT),
    "BGrLinear": ("Box", COUNT, MUL),
    "BGrTest": ("BOTotal", "Box", MUL),
    "BGrMesh": ("BGrTest", "CountDvd", "Within", COUNT, MUL, POWER),
    "BGrPower": ("Box", POWER),
    "BGrAlt": ("Within", COUNT, POWER, MUL, SUM),
    "BGrLocal": ("CountPrime", "Box", POWER, MUL),
    "bgr_initial": ("BUCoeff", "Whole", "Box", COUNT),
    "bgr_linear": ("BUIndependent", "BORepeat", "BUCoeff", "BGrLinear"),
    "bgr_marked": ("BUAdvance", "BORepeat", "BUCoeff", "BGrLinear", "BSpAvoid"),
    "bgr_global": ("BBFactors", "BGrLocal", "BVOutside", "BGrPower", "Box"),
    "bgr_primes": ("BUCoeff", "BKMarks", "BVOutside", "BGrPower"),
    "bgr_hold": ("BOScan", "BOTotal", "BGrLinear", "BGrTest", SUM, MUL),
    "bgr_center": ("BGrLinear", "BGrTest", "Within", MUL, SUM),
    "bgr_between": ("BGrLinear", "BGrTest", "CountDvd"),
    "bgr_restrict": ("BGrMesh", "BOThin"),
    "bgr_recover": ("BOThin", "BGrMesh", "BGrLinear", "BOData"),
}
CLAIMS = supplier.CLAIMS
GROWTH = supplier.GROWTH
RANK = supplier.RANK
TEST = supplier.TEST
CURVE = supplier.CURVE
INDEPENDENT = {
    **{n: CURVE + TEST + ("BGrMesh",) for n in
       ("BGrAlt", "BGrPower", "BGrLinear", "BGrLocal", "BGrTest", "bgr_global", "bgr_rough",
        "bgr_scale", "bgr_window", "bgr_chord", "bgr_hold", "bgr_center", "bgr_between")},
    **{n: RANK + TEST + ("BGrMesh", "BKMarks") for n in
       ("bgr_initial", "bgr_negative", "bgr_middle", "bgr_local")},
    "bgr_primes": TEST + ("BGrMesh", "BUAdvance", "BUIndependent"),
    "bgr_marked": TEST + ("BGrMesh",),
    "bgr_linear": TEST + ("BGrMesh",),
    "BGrMesh": CURVE + TEST + ("BGrLinear", "BORepeat", "BSpRough"),
    "bgr_recover": CURVE + ("BOFades", "BSpRough"),
    "bgr_restrict": CURVE + ("BGrLinear", "BOFades"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed slices reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed slices files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed slices kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
