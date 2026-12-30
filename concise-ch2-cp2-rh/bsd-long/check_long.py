"""Audit the two orders of the signed divisor scan at square endpoints.

--build [BLongModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-magnitude"))
import check_magnitude as supplier
from check_magnitude import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-long"
SAVED = ROOT / "verification/bsd-long"
PREFIX = "BLong"
ENTRY, MODEL, RESULT = (NS + n for n in ("blong_return", "blong_model", "BLongResult"))
LEDGER_KEY = "magnitude_summary_sha256"
BSD_LEDGER = "2d2b99b6ec6caee33da18c2d164bdda87734b29c13dd172797bf4d2870dd38c4"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "blong_test": ("bsp_compare", "read_no_back"),
    "blong_after": ("blong_test", "bsp_compare", "count_move", "read_no_back"),
    "blong_balance": ("blong_cell", "blong_join", "blong_mean", "blong_ramp"),
    "blong_cell": ("bl_at_data", "blong_after", "blong_scale", "blong_weight"),
    "blong_restore": ("bhc_assoc",),
    "blong_common": ("blong_enlarge", "blong_unique"),
    "blong_successor": ("bhc_signed", "bp_even_diff", "bp_odd_one"),
    "blong_cover": ("bcn_residue_cover", "bhc_assoc", "bhc_signed", "blong_successor", "bqh_back",
                    "cd_trans", "count_euclid"),
    "blong_coprime": ("blong_successor", "bp_odd_product"),
    "blong_value": ("bcn_residue", "bhc_signed", "bl_at_data", "blong_after", "bo_signed",
                    "bo_sum_data", "bp_even_add", "bp_even_diff", "bp_even_times", "whole_mul"),
    "blong_delta": ("blong_value", "bo_layer", "bo_prime", "bp_even_diff", "bp_swap"),
    "blong_error": ("bcn_average_read", "bl_at_data", "blong_after", "bo_exists", "bo_sum_data"),
    "blong_fit": ("bb_middle_half", "bcn_gap_scale", "be_drop", "be_extent", "be_mono", "be_plus",
                  "be_self", "bk_upper", "bq_box_diff", "bq_box_mul", "whole_mul"),
    "blong_peel": ("bo_cases",),
    "blong_join": ("bcn_gap_add", "bk_empty", "blong_null", "blong_peel", "bp_grid"),
    "blong_joint": ("bb_middle_after", "blong_cover", "blong_error", "blong_jump", "blong_small",
                    "bo_layer", "bo_more", "bo_repeat_data", "bu_reading", "bu_start"),
    "blong_jump": ("blong_coprime", "blong_delta", "bo_more", "bp_even_count", "bp_even_diff",
                   "bp_odd_product"),
    "blong_gap": ("bcu_loss", "blong_cover", "blong_error", "blong_residue", "bo_layer", "bpo_diff",
                  "bsg_balance", "bsg_length", "bu_mask", "bu_reading", "bv_join", "bv_keep",
                  "bv_map", "bv_single"),
    "blong_model": ("blong_return", "polar_closed", "polar_recover"),
    "blong_pair": ("bcn_backward", "bcn_descent", "blong_square", "blong_tail", "bmag_small",
                   "bo_layer", "bo_more", "bo_repeat_data", "bo_replace", "bu_reading", "bwn_chord",
                   "bwn_shift", "bwn_square"),
    "blong_price": ("blong_balance", "bo_box"),
    "blong_raise": ("bk_empty", "bo_cases", "bo_next", "bo_start", "bp_grid"),
    "blong_ramp_local": ("blong_raise", "bo_cases", "bo_next", "bo_start"),
    "blong_ramp": ("blong_ramp_local",),
    "blong_mean": ("bhc_assoc", "blong_ramp_local"),
    "blong_length": ("blong_gap", "bo_layer", "bpo_diff", "bsg_length", "bsg_zero", "bu_reading",
                     "bv_join", "bv_map"),
    "blong_rank": ("blong_length", "bsg_marks", "bu_index", "bv_forget", "bv_pick"),
    "blong_remainder": ("bds_harmonic_add", "be_mono", "be_skip", "blong_after",
                        "blong_empty_prefix", "blong_excess"),
    "blong_increment": ("bcn_gap_add", "be_pos", "blong_below"),
    "blong_residue": ("bhc_signed", "bl_at_data", "blong_after", "blong_coprime", "bo_signed",
                      "bo_sum_data", "bp_even_add", "bp_even_diff", "bp_even_product",
                      "bp_even_times", "bsg_residue", "bsg_test", "whole_add", "whole_mul"),
    "blong_result": ("blong_common", "blong_joint", "blong_pair", "blong_rank", "blong_small",
                     "blong_tail", "bmag_result", "bmag_small", "bo_layer", "bu_reading"),
    "blong_return": ("blong_result", "polar_select", "bmag_result"),
    "blong_scale": ("bcn_gap_scale", "bhc_assoc", "blong_double", "blong_restore", "bq_box_mul",
                    "whole_mul"),
    "blong_small": ("be_extent", "be_mono", "bhc_assoc", "biv_seen", "bk_upper", "blong_price",
                    "bmag_size_data", "bmag_small", "bo_exists", "bo_layer", "bq_box_mul",
                    "bu_reading"),
    "blong_square": ("bb_middle_after", "bb_middle_half", "be_plus", "bk_at_data", "blong_transpose",
                     "bo_exists", "bo_repeat_data", "bo_signed", "bo_sum_data", "bq_box_diff"),
    "blong_tail": ("bb_middle_after", "bcn_average_read", "bcn_backward", "be_extent", "be_mono",
                   "be_skip", "bl_at_data", "blong_after", "blong_balance", "blong_fit",
                   "bmag_size_data", "bo_exists", "bo_signed", "bo_sum_data",
                   "count_common_multiple"),
    "blong_empty_at": ("be_order", "blong_empty_prefix", "read_no_back"),
    "blong_excess": ("bk_next", "blong_after", "blong_empty_prefix", "bo_exists"),
    "blong_trim": ("ba_fold_move", "bo_exists", "bo_next", "bo_prefix", "bo_start", "bqh_back",
                   "count_bound_antisymm"),
    "blong_blank": ("bk_zero", "bqr_scan", "bqr_small", "read_no_back"),
    "blong_transpose": ("bds_data", "bds_flip", "bds_fold", "bfs_keep", "bk_at_data", "bk_same",
                        "bk_sum", "bk_transfer", "bl_at_data", "blong_after", "blong_blank",
                        "blong_test", "blong_trim", "bo_exists", "bo_sum_data", "bo_total_iff",
                        "bqr_scan", "count_square_bound", "read_no_back"),
    "blong_unique": ("bcn_mean_equal", "bk_same", "bl_at_data", "blong_after", "bo_prefix",
                     "bo_sum_data"),
    "blong_enlarge": ("bcn_enlarge",),
    "blong_tail_square": ("bcn_gap_add", "bk_interpolate", "bk_next", "bk_stride", "blong_after",
                          "blong_empty_at", "blong_increment", "blong_remainder", "bo_exists",
                          "bo_sum_data", "bp_grid", "count_move"),
    "blong_weight": ("blong_tail_square",),
}
STATEMENTS = {
    "BLongAfter": (ROW, "Smaller", "Within"),
    "blong_test": ("BFsTest", "Within", COUNT),
    "blong_after": ("BLongAfter", "BOData", COUNT),
    "blong_balance": ("BACovers", "BCnGap", "BLAt", "BLongAfter", "BOData", "BOScan", "BOTotal",
                      "BSmSize", "BSpSlice", SUM, MUL, COUNT),
    "blong_cell": ("BCnGap", "BLAt", "BLongAfter", "BLongRamp", "BOData", "BSmSize", "BSpSlice", SUM,
                   ROW, MUL, COUNT),
    "blong_double": (SUM, MUL, COUNT),
    "blong_restore": (SUM, MUL, COUNT),
    "blong_common": ("BLongError", "BOData", ROW, MUL, COUNT),
    "blong_successor": ("BPEven", "CountPrime", SUM),
    "blong_cover": ("BACovers", "CountDvd", "CountPrime", SUM, ROW, MUL, COUNT),
    "blong_coprime": ("BPEven", "CountPrime", SUM, MUL),
    "blong_value": ("BLongError", "BOData", "BPEven", "CountPrime", SUM, MUL, COUNT),
    "blong_delta": ("BLongError", "BOData", "BORepeat", "BPEven", "CountPrime", SUM, MUL, COUNT),
    "BLongError": ("BLAt", "BLongAfter", "BOScan", "BOTotal", "BSpSlice", SUM, MUL),
    "blong_error": ("BACovers", "BLongError", "BOData", SUM, MUL, COUNT),
    "blong_fit": ("BCnGap", "Box", SUM, ROW, "Whole", MUL, COUNT),
    "blong_peel": ("BOScan", SUM, ROW, COUNT),
    "blong_null": ("BCnGap", SUM, ROW, MUL),
    "blong_join": ("BCnGap", "BOScan", SUM, ROW, MUL, COUNT),
    "blong_joint": ("BACovers", "BLongError", "BODiv", "BORepeat", "BPEven", "BUCoeff", "BUMask",
                    "Box", "CountDvd", "CountPrime", SUM, ROW, "Whole", "Within", MUL, COUNT),
    "blong_jump": ("BLongError", "BOData", "BODiv", "BORepeat", "BPEven", "CountDvd", "CountPrime",
                   SUM, MUL, COUNT),
    "BLongAt": ("BACovers", "BLongError", "BPEven", "BVTally", "CountDvd", SUM, ROW, MUL, COUNT),
    "blong_gap": ("BCuList", "BLongAt", "BORepeat", "BPEven", "BUCoeff", "BUMask", "BVOutside", SUM,
                  ROW, "Whole"),
    "blong_model": ("BLongResult",),
    "blong_pair": ("BCnAverage", "BLongShort", "BOFades", "BORepeat", "BUCoeff", "BUMask", SUM, ROW,
                   "Whole"),
    "blong_price": ("BACovers", "BLongError", "BOData", "BOScan", "BSmSize", "Box", SUM, MUL, COUNT),
    "BLongRamp": (SUM, MUL, COUNT),
    "blong_raise": ("BLongRamp", "BOScan", SUM, ROW, COUNT),
    "blong_ramp_local": ("BLongRamp", "BOScan", "BOTotal", SUM, ROW, COUNT),
    "blong_ramp": ("BLongRamp", "BOData", "BOScan", "BOTotal", SUM, COUNT),
    "blong_mean": ("BACovers", "BLongRamp", "BOData", "BOScan", "BOTotal", "BSpSlice", SUM, COUNT),
    "blong_length": ("BCuList", "BLongAt", "BORepeat", "BUCoeff", "BUMask", "BVOutside", ROW,
                     "Whole"),
    "blong_rank": ("BLongAt", "BORepeat", "BUCoeff", "BUIndependent", "BUMask", "BVOutside",
                   "BVPick", ROW, "Whole"),
    "blong_remainder": ("BLongAfter", "BOScan", "CountDivision", SUM, "Within", MUL, COUNT),
    "blong_below": ("BCnGap", SUM, "Within", COUNT),
    "blong_increment": ("BCnGap", SUM, ROW, "Within", COUNT),
    "blong_residue": ("BLongError", "BOData", "BPEven", "CountDvd", "CountPrime", SUM, "Whole", MUL,
                      COUNT),
    "BLongResult": ("BACovers", "BCnAverage", "BLongAt", "BLongError", "BLongShort", "BLongTail",
                    "BMagResult", "BODiv", "BOFades", "BORepeat", "BPEven", "BUCoeff",
                    "BUIndependent", "BUMask", "BVOutside", "BVPick", "Box", "CountDvd",
                    "CountPrime", SUM, ROW, "Whole", "Within", MUL, COUNT),
    "blong_result": ("BLongResult",),
    "blong_return": ("BLongResult",),
    "blong_scale": ("BCnGap", SUM, ROW, "Whole", MUL, COUNT),
    "blong_small": ("BACovers", "BLongError", "BORepeat", "BUCoeff", "BUMask", "Box", SUM, ROW,
                    "Whole", "Within", MUL, COUNT),
    "BLongShort": ("BKAt", "BOScan", "Box", ROW, "Within", MUL, COUNT),
    "BLongTail": ("BLAt", "BLongAfter", "BOScan", "Box", ROW, "Within", MUL, COUNT),
    "blong_square": ("BLongShort", "BLongTail", "BOData", "BODiv", "BWnSquare"),
    "blong_tail": ("BCnAverage", "BCrSmall", "BLongTail", "BOData", "BSmSize"),
    "blong_empty_prefix": ("BOScan", ROW, "Within", COUNT),
    "blong_empty_at": ("BKAt", "BLongAfter", ROW, "Within", MUL, COUNT),
    "blong_excess": ("BLongAfter", "BOScan", SUM, COUNT),
    "blong_trim": ("BOData", "BOScan", ROW, "Within", COUNT),
    "blong_blank": ("BKAt", "BLongAfter", ROW, "Within", MUL, COUNT),
    "blong_transpose": ("BKAt", "BLAt", "BLongAfter", "BOData", "BODiv", "BOScan", "BOTotal", SUM,
                        ROW, MUL, COUNT),
    "blong_unique": ("BLongError", "BOData", ROW, COUNT),
    "blong_enlarge": ("BLongError", "BOData", MUL, COUNT),
    "blong_tail_square": ("BCnGap", "BKAt", "BLongAfter", SUM, ROW, MUL, COUNT),
    "blong_weight": ("BCnGap", "BKAt", "BLongAfter", SUM, ROW, MUL, COUNT),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BOThin", "BOFades")
       for n in ("blong_balance", "blong_value", "blong_jump", "blong_small", "blong_residue",
                 "blong_joint", "blong_length", "blong_gap", "blong_transpose", "blong_price",
                 "blong_error", "blong_common", "blong_delta", "blong_weight")},
    **{n: CLAIMS + ("BUFree", "BUIndependent")
       for n in ("blong_tail", "blong_pair", "blong_square")},
    "blong_rank": CLAIMS + ("BOThin", "BOFades"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed magnitude reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed magnitude files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("blong_return", "blong_model")}
DIRECT["blong_return"] = ("polar_select", "blong_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse blong_result without the blong_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed magnitude kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bmag_result directly. Compare every inherited
    # declaration and proof except the previous return and model wrappers,
    # which only occur in the pinned supplier's own kernel.
    pinned = {row[0]: row for row in rows}
    statements = {row[0]: row for row in proofs}
    wrappers = {supplier.ENTRY, supplier.MODEL}
    for table, previous in ((data, pinned), (records, statements)):
        require(previous.keys() - table.keys() == wrappers, "Changed inherited closure")
        for name in previous.keys() - wrappers:
            require(table[name] == previous[name], "Changed inherited declaration " + name)
    # Run the predecessor's direct-use checks on its actual entry, never
    # inserting pinned declarations into the fresh kernel's proof graph.
    supplier.check_predecessors(pinned, statements)


if __name__ == "__main__":
    points.main(BRANCH)
