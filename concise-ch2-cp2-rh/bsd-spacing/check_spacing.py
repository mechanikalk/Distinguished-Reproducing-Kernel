"""Audit the signed reciprocal prefixes and the divisor layers.

--build [BSpModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-block"))
import check_block as supplier
from check_block import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-spacing"
SAVED = ROOT / "verification/bsd-spacing"
PREFIX = "BSp"
ENTRY, MODEL, RESULT = (NS + n for n in ("bsp_return", "bsp_model", "BSpResult"))
LEDGER_KEY = "block_summary_sha256"
BSD_LEDGER = "4fcddf6d5ddfc35a59b35fee5bdc9a0b27496a8571a5bddf745fc62e57ff6dc8"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

POWER = NS.removesuffix("RH.") + "rpow_at"
JOINT = NS.removesuffix("RH.")
ROUTES = {
    "bsp_return": ("polar_select", "bsp_result", "bb_result"),
    "bsp_model": ("bsp_return", "polar_closed", "polar_recover"),
    "bsp_result": ("bsp_test", "bsp_span", "bb_projection"),
    "bsp_test": ("bsp_abel", "bsp_sufficient", "bsp_pick", "bsp_split", "bsp_layer",
                 "bsp_tail", "bsp_low", "bsp_deeper", "bsp_witness", "bsp_factor"),
    "bsp_layer": ("bsp_initial", "bsp_split", "bsp_lift", "be_finite", "bsp_base"),
    "bsp_split": ("bsp_join", "bo_replace"),
    "bsp_lift": ("bsp_diff_fades", "bsp_cut_div", "bsp_rough_dup", "bsp_lift_diff"),
    "bsp_cut_div": ("bsp_cut_same", "bsp_cut_data"),
    "bsp_diff_fades": ("bsp_diff_pass", "bsp_diff_total", "be_forward_stride"),
    "bsp_abel": ("bsp_accumulate", "bsp_slope", "bsp_scale", "bsp_past", "ba_fold"),
    "bsp_slope": ("bsp_shift", "bsp_advance"),
    "bsp_sufficient": ("bsp_abel", "bsp_cost", "bsp_early", "bsp_prefix_bound",
                       "count_common_multiple", "ba_triangle", "be_drop", "bb_middle_half"),
    "bsp_low": ("ba_small", "bsp_short", "bsp_below", "ba_triangle_double"),
    "bsp_deeper": ("bk_earlier", "bk_sign", "bk_cancel", "bsp_negative", "bsp_below"),
    "bsp_below": ("bsp_abel", "bsp_floor"),
    "bsp_tail": ("bsp_tail_unbounded", "bsp_tail_interval", "bsp_tail_stack",
                 "bsp_layer", "ba_small", "ba_extract", "count_common_multiple"),
    "bsp_factor": ("bsp_factor_base", "bsp_factor_pass", "bb_pass", "bv_power"),
    "bsp_witness": ("bsp_layer", "bsp_low", "bsp_entry", "bsp_prime_factor",
                    "bsp_factor", "bsp_same"),
    "bsp_same": ("bo_layers", "bsp_join", "bsp_earlier", "bv_power"),
    "bsp_marked": ("bv_fit", "bo_prime", "be_walk", "be_column"),
    "bsp_list": ("bsp_marked", "bsp_witness", "bv_join"),
    "bsp_pick": ("bv_pick", "bv_forget", "bsp_list"),
    "bsp_span": ("bk_marks", "bsp_list"),
}
STATEMENTS = {
    "bsp_return": ("BSpResult",), "bsp_model": ("BSpResult",),
    "BSpResult": ("BBResult", "BUMask", "Whole", "BUCoeff", "BORepeat", "BSpTest",
                  "BUAdvance", "BUChain", "BUFree", "BUSpan", "BVList", "BSpMarked"),
    "BSpTest": ("BBFactors", "BACovers", "BKAt", "BOTotal", "BODiv", "BSpMix", MUL,
                "BSpSmall", "BUCoeff", "BUIndependent", "BVPick", "BSpMarked", SUM,
                "BOFades", "BSpRough", "BATail", "BSpLow", "BSpNegative", "BSpSame",
                "CountPrime", "CountDvd"),
    "BSpRed": (POWER, "Smaller"),
    "BSpSame": ("BORepeat", "Within", "BSpRed"),
    "BSpColumn": ("CountDvd", "CountRead", "BVLeft", "BUCoeff", "BORepeat",
                  "BEFilter", MUL, SUM),
    "BSpMarked": ("BVOutside", "BSpColumn", "BOFades", "CountPrime", "BSpSame"),
    "BSpGap": ("BKAt", "BAOnes", SUM, MUL),
    "BSpMix": ("BSpGap", "BSpSlice", "BOScan", "Whole", "Within", SUM, MUL),
    "BSpSlice": (MUL,),
    "BSpLow": ("BACovers", "BSpSlice", "BOScan", MUL, "Smaller"),
    "BSpNegative": ("BACovers", "BSpSlice", "BOScan", "Smaller"),
    "BSpSmall": ("BACovers", "BSpSlice", "BOScan", "Within", MUL, "Box"),
    "BSpDiff": ("BKStride", SUM),
    "BSpCut": ("CountDvd",),
    "BSpAvoid": ("CountPrime", "CountDvd"),
    "BSpRough": ("BSpAvoid",),
    "bsp_abel": ("BOTotal", "BODiv", "BSpMix", "BKAt", "BACovers"),
    "bsp_sufficient": ("BSpSmall", "BOThin", "BODiv"),
    "bsp_layer": ("BUMask", "BUCoeff", "BORepeat", "BOFades", "BSpRough"),
    "bsp_tail": ("BUCoeff", "BORepeat", "BOFades", "BATail", "BSpRough"),
    "bsp_pick": ("BUIndependent", "BVPick", "BSpMarked"),
    "bsp_list": ("BVList", "BSpMarked"),
}
CLAIMS = supplier.CLAIMS + ("BSpTest",)
GROWTH = supplier.GROWTH + ("BSpSmall", "BSpLow", "BSpNegative")
READS = supplier.READS + ("BVPick",)
GENERIC = supplier.GENERIC + ("BSpTest", "BSpMarked", "BSpColumn")
INDEPENDENT = {
    "BSpSlice": GENERIC, "BSpGap": GENERIC, "BSpMix": GENERIC,
    "BSpLow": GENERIC, "BSpNegative": GENERIC, "BSpSmall": GENERIC,
    "BSpDiff": GENERIC, "BSpCut": GENERIC, "BSpRough": GENERIC,
    "BSpRed": GENERIC, "BSpSame": GENERIC,
    "BSpColumn": READS + GROWTH + CLAIMS,
    "bsp_marked": READS + GROWTH + CLAIMS,
    "bsp_factor": READS + GROWTH + CLAIMS,
    "bsp_abel": GENERIC + ("BSpSmall", "BSpLow", "BSpNegative"),
    "bsp_sufficient": READS + CLAIMS + ("BSpLow", "BSpNegative", "BUCoeff", "BOFades"),
    "bsp_layer": READS + CLAIMS + ("BSpLow", "BSpSmall", "BSpNegative", "BSpMix"),
    "bsp_witness": READS + CLAIMS + ("BSpSmall", "BSpColumn"),
    "bsp_tail": READS + CLAIMS + ("BSpSmall", "BSpColumn"),
    "bsp_list": READS + CLAIMS + ("BSpSmall",),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed block reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed block files")
    return sources


def check_predecessors(data, records):
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed block kernel")
    rows, proofs, *_ = json.loads(raw)
    for table, previous in ((data, rows), (records, proofs)):
        for row in previous:
            if row[0] in table:
                require(table[row[0]] == row, "Changed inherited declaration " + row[0])
    supplier.check_predecessors(data, records)


if __name__ == "__main__":
    points.main(BRANCH)
