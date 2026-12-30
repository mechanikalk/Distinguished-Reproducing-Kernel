"""Audit growth on fixed prime-power slices.

--build [BSlModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-descent"))
import check_descent as supplier
from check_descent import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-slices"
SAVED = ROOT / "verification/bsd-slices"
PREFIX = "BSl"
ENTRY, MODEL, RESULT = (NS + n for n in ("bsl_return", "bsl_model", "BSlResult"))
LEDGER_KEY = "descent_summary_sha256"
BSD_LEDGER = "1ef638b68e5ca7be25248ff393066c330596275f605b7549a30afe4372caacb4"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bsl_return": ("polar_select", "bsl_result", "bds_result"),
    "bsl_model": ("bsl_return", "polar_closed", "polar_recover"),
    "bsl_control": ("bcu_control", "bv_insert", "bsl_marks"),
    "bsl_extend": ("bv_witness", "bsl_fresh"),
    "bsl_result": ("bsl_control", "bsl_extend", "bsl_layer", "bsl_fresh", "bsl_joint", "bsl_red", "bv_pick"),
    "bsl_joint": ("bcu_joint", "bsp_marked", "bsl_mark", "bsl_fresh", "bv_join"),
    "bsl_fresh": ("bsl_first", "bsl_fork"),
    "bsl_first": ("count_common_multiple", "bsl_nonzero", "bsl_live"),
    "bsl_nonzero": ("bsl_square_le", "be_column_pair", "bo_prime", "bs_neg_sq", "bv_power"),
    "bsl_fork": ("bsl_seed", "bsl_separate", "bsl_prime", "bsl_product", "bsl_active"),
    "bsl_separate": ("count_euclid", "bhc_assoc"),
    "bsl_red": ("bsp_witness", "bsl_active"),
    "bsl_active": ("bsl_test", "bsl_read", "bsp_split", "bds_swing", "bds_far", "bds_down"),
    "bsl_read": ("bsl_endpoint", "bsl_value", "bsl_total", "bk_interpolate"),
    "bsl_value": ("bsl_product", "bsl_column", "bb_pass_data"),
    "bsl_product": ("bx_block_exists", "count_euclid", "bsp_factor_unit", "row_count_descent"),
    "bsl_test": ("bsp_factor", "bsl_value", "bsl_copy", "bsl_layer"),
    "bsl_copy": ("bsl_pass", "be_scan_stride", "bsl_scale", "bsl_stride", "be_forward_stride"),
    "bsl_pass": ("bl_fold_scale", "bk_div", "bsl_column"),
    "bsl_scale": ("bsl_cancel", "bsl_total", "be_reduce"),
    "bsl_stride": ("bsl_at", "bsl_endpoint", "be_both", "be_drop", "bsl_cancel"),
    "bsl_layer": ("bsp_layer", "bsl_lift", "bsl_initial", "be_finite", "bsp_split"),
    "bsl_lift": ("bsl_diff_fades", "bsp_diff_fades", "bsp_cut_div", "bsp_rough_dup", "bsp_lift_diff"),
    "bsl_diff_fades": ("bsp_diff_pass", "bsl_reverse"),
    "bsl_reverse": ("bsl_bound", "bds_box", "bds_finite", "be_drop"),
    "bsl_bound": ("bsp_diff_total", "bds_at", "row_count_descent", "bk_interpolate"),
}
STATEMENTS = {
    "bsl_return": ("BSlResult",), "bsl_model": ("BSlResult",),
    "BSlControl": ("BUPoint", "BUFree", "BORepeat", "BUCoeff", "BVOutside", "BSlMark", "BVInsert"),
    "BSlResult": ("BSlControl", "BDsResult", "BSlActive", "BSlFork", "BSlJoint", "BSlRed", "BORepeat",
                  "BOFades", "BUCoeff", "BUMask", "Whole", "BUIndependent", "BVPick",
                  "BVOutside", "CountPrime", "CountDvd", "BSpRough", COUNT),
    "BSlSlice": ("BKStride", "BSpRough", MUL),
    "BSlActive": ("BOData", "BOFades", "BSlSlice", "BSpRough", "BDsSide", "BDsFar",
                  "BOTotal", "CountDvd", COUNT, SUM, MUL),
    "BSlSeparate": ("CountDvd", "BSlSlice", COUNT),
    "BSlFirst": ("Smaller", MUL),
    "BSlFork": ("BSlSlice", "BSlSeparate", "BSlFirst", "BSlActive", "CountDvd", COUNT, MUL),
    "BSlMark": ("BSlFork", "BUCoeff", "CountDvd", "CountRead", "BVLeft", "Smaller", SUM, MUL),
    "BSlJoint": ("BSlMark", "BCuGrid", "BCuCorners", "BCuList", "BCuMember", "BVOutside", POWER),
    "BSlRed": ("BSlActive", "BORepeat", "Smaller", "Within", POWER),
    "bsl_reverse": ("BOThin", "BSpDiff", "CountPrime", "BOData"),
    "bsl_layer": ("BOFades", "BSpRough", "BORepeat", "BUCoeff", "BUMask"),
    "bsl_copy": ("BOFades", "BKStride", "BOData", "Whole", MUL),
    "bsl_test": ("BOFades", "BSlSlice", "BORepeat", "BUCoeff", "BUMask", "CountDvd"),
    "bsl_nonzero": ("BORepeat", "BUCoeff", "CountPrime", "CountDvd", "Smaller", MUL),
}
CLAIMS = supplier.CLAIMS + ("BSlJoint",)
GROWTH = supplier.GROWTH + ("BSlActive", "BSlRed")
RANK = ("BUIndependent", "BUAdvance", "BUClaim", "BUBSD", "BUChain", "BVPick", "BCuCorners")
TEST = ("BOFades", "BOThin", "BDsSide", "BDsFar", "BDsSwing")
CURVE = RANK + ("BUCoeff", "BUCount", "BUMask")
INDEPENDENT = {
    "BSlSlice": CURVE + TEST + ("BORepeat", "BSlActive", "BSlFirst"),
    "BSlSeparate": CURVE + TEST + ("BSlFirst", "BSlActive"),
    "BSlFirst": CURVE + TEST + ("BSlActive", "BSlFork", "BSlSlice"),
    "bsl_separate": CURVE + TEST + ("BSlActive",),
    "bsl_product": CURVE + TEST + ("BSlActive",),
    "bsl_reverse": CURVE + ("BOFades", "BDsSide", "BSlSlice"),
    "bsl_lift": CURVE + ("BSlSlice", "BDsSide"),
    "bsl_copy": CURVE + ("BSlFirst", "BSlSlice", "BSpRough", "BDsSide"),
    "bsl_first": RANK + TEST + ("BSlActive", "BSlFork", "BSlSlice"),
    "bsl_nonzero": RANK + TEST + ("BSlSlice", "BSlFirst"),
    "bsl_test": RANK + ("BSlFirst", "BDsSide"),
    "bsl_fresh": RANK + ("BSlMark", "BSlJoint", "BSlRed"),
    "bsl_marks": RANK + ("BSlJoint", "BSlControl", "BSlRed"),
    "bsl_red": RANK + ("BSlJoint", "BSlMark", "BSlFirst"),
    "bsl_joint": ("BUClaim", "BUBSD", "BSlRed"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed descent reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed descent files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed descent kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
