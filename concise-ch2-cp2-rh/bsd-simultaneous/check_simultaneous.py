"""Audit simultaneous poles and actual signed observations from a free span.

--build [BSimModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-amplification"))
import check_amplification as supplier
from check_amplification import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-simultaneous"
SAVED = ROOT / "verification/bsd-simultaneous"
PREFIX = "BSim"
ENTRY, MODEL, RESULT = (NS + n for n in ("bsim_return", "bsim_model", "BSimResult"))
LEDGER_KEY = "amplification_summary_sha256"
BSD_LEDGER = "c1dd40780f53e53d79c613b339eecc4bcd3b00d8c33c925dec4f90348dd8c085"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bsim_at": ("bb_pass_data", "be_mono", "bk_stride", "bo_sum_data", "bsim_prefix",
                "divisor_within", "read_no_back"),
    "bsim_away": ("bb_middle_after", "bcu_reverse", "bor_past", "bv_all", "bv_at_move", "bv_equal",
                  "bv_join", "bv_map", "bv_separate", "zr_whole"),
    "bsim_window": ("bds_bound", "bqh_back", "bsim_away", "bv_all", "bv_at_move", "bv_join",
                    "bv_map", "read_no_back"),
    "bsim_multiple_square": ("bin_unit_at", "bp_odd_product", "bpo_convert", "bpo_parity",
                             "whole_mul", "zr_mul"),
    "bsim_cross": ("bhc_assoc", "bpo_add", "bpo_mul", "bpo_multiple_add", "bpo_multiple_mul",
                   "bpo_rational", "bpo_whole", "bsim_multiple_square", "zr_mul"),
    "bsim_pair": ("bcu_quot", "bpo_pair_ordinate", "bpo_pair_test", "bsim_mask"),
    "bsim_extract": ("bpo_choose", "bpo_convert", "bpo_crowd", "bpo_member", "bpo_miss", "bsim_pair",
                     "bu_mask"),
    "bsim_fraction": ("bcu_reverse", "bf_count_reduce", "zr_real"),
    "bsim_factor": ("bam_gap", "bhc_signed", "bp_even_count", "bp_even_neg", "bp_odd_product",
                    "bp_sum", "bsim_pole", "bsim_regular", "bv_add", "bv_equal", "bv_mul",
                    "bv_reduce", "cd_diff", "cd_trans", "whole_mul", "whole_square"),
    "bsim_line": ("bhc_assoc", "bpo_convert", "bpo_multiple_add", "bpo_multiple_mul",
                  "bpo_multiple_sub", "bpo_no_unit", "bpo_parity", "bpo_rational", "bpo_vieta",
                  "bpo_weights", "bpo_whole", "bsim_cross", "zr_mul", "zr_whole"),
    "bsim_closed": ("bpo_move", "bsim_line", "bu_live_closed", "bu_live_move"),
    "bsim_mask": ("bp_square_gap", "bp_whole_cube", "bpo_add", "bpo_mask_cube", "bpo_mul",
                  "bpo_multiple_mul", "bpo_whole", "bsim_mask_balance", "bsim_mask_shift",
                  "whole_add", "whole_mul"),
    "bsim_mask_shift": ("bp_swap", "bpo_multiple_mul", "bpo_multiple_sub", "bpo_whole"),
    "bsim_mask_balance": ("bp_sum", "bpo_multiple_add", "bpo_multiple_mul", "bpo_whole"),
    "bsim_add": ("bpo_back", "bsim_extract", "bsim_order", "bu_mask", "bu_replace", "bu_span"),
    "bsim_meet": ("bpo_move", "bsim_add", "bsim_closed", "bu_live_closed", "bu_live_move",
                  "count_euclid", "count_prime_induction", "factor_one"),
    "bsim_model": ("bsim_return", "polar_closed", "polar_recover"),
    "bsim_pole": ("bp_even_times", "bp_odd_product", "bpo_mul", "bpo_tangent_scale", "whole_mul"),
    "bsim_regular": ("bpo_either", "bsim_pole"),
    "bsim_order": ("bpo_insert", "bu_nested", "bu_replace", "bu_span", "bv_empty", "bv_insert"),
    "bsim_ordered": ("bsim_forget", "bsim_run"),
    "bsim_independent": ("bsim_ordered", "bv_forget", "bv_pick"),
    "bsim_cells": ("bds_bound", "bds_harmonic_add", "bhc_signed", "bor_loss", "bp_odd_one",
                   "bq_cell_unique", "bq_grid", "bv_at_move", "bv_blank", "bv_diff", "bv_equal",
                   "bv_hit", "bv_null_diff", "read_no_back"),
    "bsim_prefix": ("bk_empty", "bk_next", "bo_exists"),
    "bsim_scale": ("bb_pass_data", "bo_sum_data", "bsim_prefix", "divisor_within", "read_no_back"),
    "bsim_range": ("bds_bound", "bds_harmonic_add", "be_mono", "bsim_cells", "bsim_factor",
                   "bsim_fraction", "bv_unique", "count_prime_factor", "divisor_within"),
    "bsim_result": ("bam_result", "bsim_independent", "bsim_meet", "bsim_ordered", "bsim_supply",
                    "bsim_test", "bsim_total", "bu_closed", "bv_forget"),
    "bsim_return": ("bsim_result", "polar_select", "bam_result"),
    "bsim_run": ("bb_middle_after", "bo_begin", "bo_more", "bsim_rise", "bsim_size", "bsim_supply",
                 "bu_closed", "bv_forget"),
    "bsim_rise": ("bds_bound",),
    "bsim_size": ("bam_gain", "bcv_first", "bds_bound", "be_mono", "bo_layer", "bo_more",
                  "bu_reading"),
    "bsim_supply": ("bb_middle_after", "bk_unit", "bo_layer", "bsim_meet", "bsim_range",
                    "bsim_window", "bsp_marked", "bu_nested", "bu_reading", "bu_replace", "bu_span",
                    "bu_start", "bv_join", "bv_keep", "cd_decide", "count_common_multiple"),
    "bsim_test": ("bb_middle_after", "bk_at_data", "bo_layer", "bo_more", "bor_criterion",
                  "bsim_supply", "bu_reading"),
    "bsim_total": ("bb_pass_data", "bds_bound", "bgd_jump", "bk_at_data", "bk_unit", "bo_exists",
                   "bo_initial", "bo_layer", "bo_prime", "bo_repeat_data", "bo_sum_data", "bsim_at",
                   "bsim_scale", "bsp_factor", "bsp_factor_pass", "bu_mask", "bu_reading",
                   "bu_start", "read_no_back"),
}
STATEMENTS = {
    "bsim_at": ("BBFactors", "BKAt", "BOData", "BOrLoss", MUL),
    "bsim_away": ("BVAt", "BVList", "BVOutside", SUM, ROW, "Within", COUNT),
    "bsim_window": ("BVAt", "BVList", "BVOutside", SUM, ROW, "Within", COUNT),
    "bsim_multiple_square": ("BPoMultiple", "CountPrime", "ZRational", MUL),
    "bsim_cross": ("BPoClear", "BPoMultiple", "CountPrime", SUM, "Whole", "ZRational", MUL),
    "bsim_pair": ("BPoAt", "BPoClear", "BPoMultiple", "BULine", "BUMask", "BUPoint", "CountPrime",
                  SUM, ROW, "Whole", COUNT),
    "bsim_extract": ("BPoFound", "BUMask", "BVList", "CountPrime", SUM, ROW, "Whole", MUL),
    "bsim_fraction": ("BULive", "BUPoint", "CountCoprime", SUM, ROW, MUL, COUNT),
    "bsim_factor": ("BPoAt", "BUPoint", "BVAt", "CountCoprime", "CountDvd", "CountPrime", SUM,
                    "Smaller", "Whole", MUL, COUNT),
    "bsim_line": ("BPEven", "BPoAt", "BULine", "CountPrime", ROW, "Whole", "ZRational"),
    "bsim_closed": ("BPEven", "BPoFamily", "BUClosed", "CountPrime", "Whole"),
    "bsim_mask": ("BPoClear", "BPoMultiple", "BUMask", "BUPoint", "CountPrime", SUM, "Whole", MUL,
                  COUNT),
    "bsim_mask_shift": ("BPoClear", "BPoMultiple", "CountPrime", SUM, MUL, COUNT),
    "bsim_mask_balance": ("BPoMultiple", "CountPrime", SUM, "Whole", MUL, COUNT),
    "bsim_add": ("BPoAt", "BUClosed", "BUFree", "BULive", "BUMask", "BUSpan", "CountPrime", ROW,
                 "Whole"),
    "bsim_meet": ("BPoAt", "BUClosed", "BUFree", "BULive", "BUMask", "BUSpan", "CountDvd",
                  "CountPrime", ROW, "Whole", COUNT),
    "bsim_model": ("BSimResult",),
    "bsim_pole": ("BPoAt", "BPoClear", "BUPoint", "CountPrime", "Whole"),
    "bsim_regular": ("BPoClear", "BUPoint", "CountPrime", "Whole"),
    "bsim_order": ("BPoOrder", "BUClosed", "BUFree", "BULive", "BUSpan", "BVList", COUNT),
    "bsim_forget": ("BSimRun", "BVPick"),
    "bsim_ordered": ("BORepeat", "BSimRun", "BUCoeff", "BUMask", "BVPick", ROW, "Whole", "Within",
                     COUNT),
    "bsim_independent": ("BORepeat", "BSimRun", "BUCoeff", "BUIndependent", "BUMask", ROW, "Whole",
                         "Within", COUNT),
    "bsim_cells": ("BOData", "BOrLoss", "BSpColumn", "BUPoint", "BVAt", "BVCell", "CountPrime", SUM,
                   ROW, "Smaller", "Whole", "Within", COUNT),
    "bsim_prefix": ("BOData", "BOScan", ROW, "Within", MUL, COUNT),
    "bsim_scale": ("BBFactors", "BOData", "BOTotal", "CountPrime", "Smaller", MUL),
    "BSimRange": ("BOrLoss", "BPoAt", "BUPoint", "BVAt", "BVCell", "CountCoprime", "CountDvd",
                  "CountPrime", SUM, ROW, "Smaller", "Within", MUL, COUNT),
    "bsim_range": ("BOData", "BPoAt", "BSimRange", "BSpColumn", "BULive", "BVAt", "CountDvd",
                   "CountPrime", SUM, ROW, "Whole", "Within", COUNT),
    "BSimResult": ("BAmResult", "BGdJump", "BKAt", "BODiv", "BOFades", "BORepeat", "BOTotal",
                   "BOrLoss", "BPoAt", "BSimRange", "BSimRun", "BUClosed", "BUCoeff", "BUFree",
                   "BUIndependent", "BULive", "BUMask", "BUSpan", "BVAt", "BVCell", "BVPick", "Box",
                   "CountDvd", "CountPrime", SUM, ROW, "Whole", "Within", MUL, COUNT),
    "bsim_result": ("BSimResult",),
    "bsim_return": ("BSimResult",),
    "BSimRun": ("BKAt", "BODiv", "BOrLoss", "BSimRange", "BUCoeff", "BUFree", "BUPoint", "BUSpan",
                "BVAt", "BVInsert", "Box", "CountPrime", SUM, ROW, "Within", MUL, COUNT),
    "bsim_run": ("BORepeat", "BSimRun", "BUCoeff", "BUMask", "BVPick", ROW, "Whole", "Within", COUNT),
    "bsim_rise": ("BSimRange", ROW, "Within", COUNT),
    "bsim_size": ("BKAt", "BODiv", "BORepeat", "BOrLoss", "BSimRange", "BUCoeff", "BUMask", "BVAt",
                  "Box", "CountPrime", ROW, "Whole", "Within", MUL, COUNT),
    "bsim_supply": ("BORepeat", "BSimRange", "BUClosed", "BUCoeff", "BUFree", "BULive", "BUMask",
                    "BUSpan", "BVList", ROW, "Whole", "Within", COUNT),
    "bsim_test": ("BKAt", "BODiv", "BOFades", "BORepeat", "BOrLoss", "BSimRange", "BUClosed",
                  "BUCoeff", "BUFree", "BULive", "BUMask", "BUSpan", "BVAt", "BVCell", "BVList",
                  "Box", "CountPrime", SUM, ROW, "Whole", "Within", MUL, COUNT),
    "bsim_total": ("BGdJump", "BKAt", "BORepeat", "BOTotal", "BOrLoss", "BSimRange", "BUCoeff",
                   "BUMask", "BVAt", "CountPrime", SUM, ROW, "Whole", "Within", MUL, COUNT),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BOThin", "BOFades")
       for n in ("bsim_at", "bsim_away", "bsim_window", "bsim_multiple_square",
                 "bsim_cross", "bsim_pair", "bsim_extract", "bsim_fraction",
                 "bsim_factor", "bsim_line", "bsim_closed", "bsim_mask",
                 "bsim_mask_shift", "bsim_mask_balance", "bsim_pole", "bsim_regular",
                 "bsim_cells", "bsim_prefix", "bsim_scale", "BSimRange",
                 "bsim_range", "bsim_rise", "bsim_size", "bsim_total")},
    **{n: CLAIMS + ("BUIndependent", "BOThin", "BOFades")
       for n in ("bsim_order", "bsim_meet", "bsim_add", "bsim_run",
                 "bsim_supply", "bsim_forget", "bsim_ordered", "BSimRun")},
    "bsim_independent": CLAIMS + ("BOThin", "BOFades"),
    "bsim_test": CLAIMS + ("BUIndependent",),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed amplification reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed amplification files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bsim_return", "bsim_model")}
DIRECT["bsim_return"] = ("polar_select", "bsim_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bsim_result without the bsim_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed amplification kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bam_result directly. Compare every inherited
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
