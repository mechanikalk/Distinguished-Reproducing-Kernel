"""Audit negative prime-power contributions at the tested depth.

--build [BWsModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-depth-mass"))
import check_depth_mass as supplier
from check_depth_mass import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-depth-signs"
PREFIX = "BWs"
ENTRY, MODEL, RESULT = (NS + n for n in ("bws_return", "bws_model", "BWsResult"))
LEDGER_KEY = "depth_mass_summary_sha256"
BSD_LEDGER = "bed31a5855dfc075727cc11d81226324a8b9482044c76f15e5f97cff51344f5f"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bws_filter": ("bnp_power_prime", "bsp_compare", "cd_trans", "divisor_within"),
    "bws_across": ("ba_supply", "bk_unit", "bnp_only", "bo_layer", "bo_layers", "bo_supply",
                   "bsp_join", "bsp_rough_data", "bws_equal", "bws_filter", "bws_pass", "cd_trans"),
    "bws_cancel": ("be_mono", "be_order", "bhc_assoc"),
    "bws_charge": ("ba_fold_move", "bnp_block_term", "bnp_charge", "bnp_flip", "bnp_part",
                   "bo_exists", "bo_prefix", "count_bound_antisymm", "count_move"),
    "bws_choose": ("ba_ones", "bds_harmonic", "be_order", "bmag_ones", "bnp_count", "bnp_part",
                   "bo_exists", "bsz_flat_mono"),
    "bws_live": ("ba_ones", "be_pos", "bnp_count", "bnp_part", "bnp_sum_hit"),
    "bws_clear": ("bcn_enlarge_cover", "bcn_mass_cover", "bmag_clears", "cd_trans",
                  "count_common_multiple"),
    "bws_scale": ("ba_ones", "biv_clear", "biv_seen", "bmag_clears", "bmag_ones", "bnp_count",
                  "bnp_part"),
    "bws_detect": ("bnp_live", "bnp_only", "bnp_support", "bo_layer", "bsp_rough_data", "bu_clear",
                   "bu_reading", "bu_start", "bws_window", "whole_square"),
    "bws_entry": ("bnp_count", "count_move"),
    "bws_inj": ("bnp_power_prime", "multiplicity_power", "multiplicity_support"),
    "bws_equal": ("bnp_block_term", "bo_prefix", "count_bound_antisymm", "count_move"),
    "bws_gap": ("ba_ones", "bds_harmonic_add", "be_mono", "bhc_assoc", "bnp_part", "bo_exists",
                "bws_harmonic", "bws_scale", "read_no_back"),
    "bws_harmonic": ("ba_ones", "bds_harmonic_add", "be_mono", "be_pos", "biv_seen", "bmag_ones",
                     "bnp_count", "bnp_part", "bo_exists", "bsz_flat_mono", "bws_harmonic_stack",
                     "count_square_bound", "divisor_within"),
    "bws_harmonic_block": ("bds_harmonic_add", "be_mono", "bk_next", "bo_exists", "bo_prefix"),
    "bws_harmonic_next": ("be_mono", "be_order", "be_pos", "bws_harmonic_block", "divisor_within"),
    "bws_harmonic_stack": ("bds_harmonic_add", "bk_empty", "bk_next", "bo_exists", "bo_prefix",
                           "bws_harmonic_next"),
    "bws_hit": ("ba_ones", "bcn_average_read", "biv_seen", "bmag_bounds", "bmag_size_data",
                "bnp_count", "bnp_part", "bo_exists", "bsp_rough_data", "bws_cancel", "bws_choose",
                "bws_clear", "bws_gap", "bws_live", "bws_lower", "bws_upper"),
    "bws_iterate": ("be_mono", "be_order", "bhc_assoc"),
    "bws_keep_factors": ("bhc_prime", "bws_seen_cases", "bws_seen_move", "cd_move", "cd_trans",
                         "count_euclid", "count_prime_induction", "factor_one"),
    "bws_keep": ("bws_keep_factors", "count_common_multiple"),
    "bws_seen_cases": ("bnp_only", "bnp_power_prime", "bqh_back", "bsp_compare", "cd_decide",
                       "cd_move", "multiplicity_power", "multiplicity_support", "read_no_back",
                       "tally_input"),
    "bws_lower": ("bds_harmonic_add", "be_mono", "be_skip", "bmag_size_data", "bnp_count",
                  "bnp_part", "bo_exists", "bsp_compare", "bsp_rough_data", "bsz_flat_mono",
                  "bws_prefix"),
    "bws_map": ("be_pos", "bnp_count", "bnp_only", "bo_initial", "bo_repeat_data", "bsp_rough_data",
                "bv_power", "bws_entry", "bws_live_entry", "bws_pay", "cd_trans", "count_move",
                "divisor_within", "multiplicity_power", "tally_input"),
    "bws_model": ("bws_return", "polar_closed", "polar_recover"),
    "bws_pack": ("bds_harmonic_add", "be_mono", "biv_seen", "bk_empty", "bk_next", "bo_exists",
                 "bp_grid", "bp_swap", "bws_pack_drop", "read_no_back"),
    "bws_pack_drop": ("bfs_add", "bfs_keep", "bfs_neg", "bk_sum", "bo_exists", "bqr_single"),
    "bws_pass": ("ba_count", "ba_supply", "bnp_flip", "bnp_only", "bnp_part", "bo_initial",
                 "bo_prefix", "bo_repeat_data", "bsp_rough_data", "bws_charge", "bws_iterate",
                 "bws_step"),
    "bws_pay": ("bds_harmonic_add", "be_mono", "be_order", "bws_pay_prime"),
    "bws_pay_balance": ("bhc_assoc", "count_move"),
    "bws_pay_prime": ("be_order", "be_skip", "bhc_assoc", "bp_grid", "bws_pay_balance"),
    "bws_prefix_low": ("bds_harmonic_add", "be_mono", "be_order"),
    "bws_prefix": ("ba_count", "bds_harmonic_add", "biv_seen", "bnp_balance", "bnp_count",
                   "bpo_diff", "bsp_compare", "bsp_rough_data", "bws_prefix_low", "bws_prefix_sum",
                   "whole_mul"),
    "bws_prefix_term": ("bmag_size_data", "bnp_part", "bsp_compare"),
    "bws_prefix_sum": ("bk_empty", "bk_next", "bmag_size_data", "bnp_part", "bo_exists", "bp_grid",
                       "bws_prefix_term"),
    "bws_chain": ("bnp_live", "bnp_only", "bo_layer", "bpy_rank", "bsp_rough_data", "bu_mask",
                  "bu_reading"),
    "bws_rank": ("bnp_support", "bo_replace", "bpy_steps", "bu_reading", "bu_start", "bv_pick",
                 "bws_chain", "bws_restrict"),
    "bws_restrict": ("bo_layer", "bsp_compare", "bu_mask", "bu_reading", "bu_start", "bv_join",
                     "bv_keep", "bws_tail", "bws_together", "count_common_multiple"),
    "bws_result": ("bmd_result", "bu_reading", "bu_start", "bws_across", "bws_chain", "bws_detect",
                   "bws_rank", "bws_restrict", "bws_tail", "bws_window"),
    "bws_return": ("bws_result", "polar_select", "bmd_result"),
    "bws_step": ("ba_count", "be_skip", "bnp_count", "bnp_flip", "bnp_only", "bnp_part",
                 "bo_repeat_data", "bsp_rough_data", "bws_charge", "bws_inj", "bws_map", "bws_pack"),
    "bws_tail": ("bk_unit", "bmd_family", "bnp_interval", "bnp_only", "bo_begin", "bo_layer",
                 "bo_replace", "bsl_layer", "bsp_factor", "bsp_rough_data", "bsp_tail_unbounded",
                 "bu_mask", "bu_reading", "bu_start", "bws_hit", "cd_trans", "count_common_multiple",
                 "multiplicity_power", "multiplicity_support"),
    "bws_together": ("ba_count", "ba_supply", "be_mono", "be_order", "be_pos", "bnp_only",
                     "bo_layer", "bsp_rough_data", "bws_across", "bws_keep"),
    "bws_upper": ("bcn_mass_read", "bk_upper", "bws_upper_mass", "bws_upper_mean"),
    "bws_upper_early": ("be_mono", "be_pos", "be_self", "bq_box_mul"),
    "bws_upper_late": ("be_extent", "be_order", "be_self", "bhc_assoc", "bmo_mul", "bq_box_mul"),
    "bws_upper_scan": ("ba_ones", "bds_bound", "bds_harmonic_add", "be_extent", "be_plus",
                       "bk_empty", "bk_next", "bmag_ones", "bnp_part", "bo_exists", "bp_grid"),
    "bws_upper_end": ("bb_middle_half", "be_drop", "be_extent", "be_mono", "be_plus", "be_self",
                      "bq_box_mul", "whole_mul"),
    "bws_upper_mean": ("bcn_enlarge", "bcn_lead", "bcn_mean", "bcn_whole", "bo_exists",
                       "bo_sum_data", "bws_upper_end"),
    "bws_upper_mass": ("bds_finite", "bds_harmonic_add", "be_extent", "be_mono", "bhc_assoc",
                       "biv_seen", "bnp_count", "bo_sum_data", "bws_upper_early", "bws_upper_late",
                       "bws_upper_scan"),
    "bws_probe": ("bu_error_unique", "whole_square"),
    "bws_window": ("bv_keep", "bws_probe", "bws_restrict", "cd_trans", "count_common_multiple"),
}
STATEMENTS = {
    "bws_filter": ("BNpOnly", "BOAgree", "BOData", "BSpRough", "BWsSeen", "CountDvd", "CountPrime",
                   ROW, "Within", COUNT),
    "bws_across": ("BACharge", "BACovers", "BNpOnly", "BOData", "BORepeat", "BOScan", "BSpRough",
                   "BWsSeen", "CountDvd", "CountPrime", SUM, ROW, "Within", MUL, COUNT),
    "bws_cancel": (SUM, ROW, "Within", MUL, COUNT),
    "bws_charge": ("BACharge", "BACovers", "BNpFlip", "BNpPart", "BOAgree", "BOData", "BOScan", ROW,
                   COUNT),
    "bws_choose": ("BACovers", "BAOnes", "BNpPart", "BOScan", ROW, "Within", MUL, COUNT),
    "bws_live": ("BAOnes", "BNpPart", "BOScan", ROW, COUNT),
    "bws_clear": ("BACovers", "BCnCovers", ROW, MUL, COUNT),
    "bws_scale": ("BACovers", "BAOnes", "BNpPart", "BOScan", ROW, MUL, COUNT),
    "bws_detect": ("BORepeat", "BOThin", "BSpSame", "BUCoeff", "BUMask", "BUPoint", "BUProbe",
                   "CountDvd", "CountPrime", ROW, "Whole", "ZRational", COUNT),
    "bws_entry": ("BNpFlip", "BNpPart", "BOData", "CountDvd", SUM, ROW, MUL, COUNT),
    "bws_live_entry": ("BNpFlip", "BNpOnly", "BNpPart", "BNpPower", "BSpAvoid", "BSpRough",
                       "CountPrime", ROW, MUL, POWER),
    "BWsNext": ("CountPrime", ROW, MUL, POWER),
    "bws_inj": ("BWsNext", ROW),
    "bws_equal": ("BACharge", "BACovers", "BOData", "BOScan", ROW, "Within", COUNT),
    "bws_gap": ("BACovers", "BAOnes", "BNpPart", "BOScan", SUM, ROW, "Within", MUL, COUNT),
    "bws_harmonic": ("BACovers", "BAOnes", "BNpPart", "BOScan", SUM, ROW, "Within", MUL, COUNT),
    "bws_harmonic_block": ("BOData", "BOScan", SUM, ROW, "Within", MUL, COUNT),
    "bws_harmonic_next": ("BOData", "BOScan", SUM, ROW, "Within", MUL, COUNT),
    "bws_harmonic_stack": ("BOData", "BOScan", SUM, ROW, "Within", MUL, COUNT),
    "bws_hit": ("BBFactors", "BMagCover", "BOData", "BOThin", "BSmSize", "BSpRough", "BWsHit", SUM,
                ROW, COUNT),
    "bws_iterate": (SUM, ROW, "Within", MUL, COUNT),
    "bws_keep_factors": ("BOData", "BWsSeen", "CountDvd", "CountPrime", ROW, COUNT),
    "bws_keep": ("BOData", "BWsSeen", "CountDvd", "CountPrime", ROW, "Within", COUNT),
    "BWsSeen": (ROW, "Smaller", "Within", POWER),
    "bws_seen_move": ("BWsSeen", ROW),
    "bws_seen_cases": ("BOData", "BWsSeen", "CountPrime", COUNT),
    "BWsHit": ("BACharge", "BACovers", "BNpOnly", "BOScan", ROW, "Within", MUL, COUNT),
    "bws_lower": ("BACovers", "BBFactors", "BNpPart", "BOData", "BOScan", "BOTotal", "BSmSize",
                  "BSpRough", "BSpSlice", "BWsHit", SUM, ROW, "Within", MUL, COUNT),
    "bws_map": ("BACovers", "BNpFlip", "BNpOnly", "BNpPart", "BOData", "BODiv", "BSpRough",
                "BWsNext", "CountDvd", "CountPrime", SUM, ROW, "Within", MUL, COUNT),
    "bws_model": ("BWsResult",),
    "bws_pack": ("BOData", "BOScan", SUM, ROW, "Within", MUL, COUNT),
    "bws_pack_drop": ("BOData", "BOScan", SUM, ROW, "Within", COUNT),
    "bws_pass": ("BACharge", "BACovers", "BNpOnly", "BOData", "BORepeat", "BOScan", "BSpRough",
                 "CountDvd", "CountPrime", SUM, ROW, "Within", MUL, COUNT),
    "bws_pay": (SUM, ROW, "Whole", "Within", MUL, COUNT),
    "bws_pay_balance": (SUM, ROW, MUL, COUNT),
    "bws_pay_prime": (SUM, ROW, "Whole", "Within", MUL, COUNT),
    "bws_prefix_low": (SUM, ROW, "Within", MUL, COUNT),
    "bws_prefix": ("BACharge", "BACovers", "BBFactors", "BNpOnly", "BNpPart", "BOData", "BOScan",
                   "BSmSize", "BSpRough", "BSpSlice", SUM, ROW, "Within", MUL, COUNT),
    "bws_prefix_term": ("BNpPart", "BOData", "BSmSize", "BSpSlice", SUM, ROW, COUNT),
    "bws_prefix_sum": ("BNpPart", "BOData", "BOScan", "BSmSize", "BSpSlice", SUM, COUNT),
    "BWsRun": ("BAUnbounded", "BNpOnly", "BORepeat", "BPySteps", "BSpRough", "BSpSame", "BUCoeff",
               "BWsTogether", "CountDvd", "CountPrime", ROW, "Smaller", COUNT, POWER),
    "bws_chain": ("BUIndependent", "BUMask", "BWsRun", ROW, "Whole"),
    "bws_rank": ("BOFades", "BUCoeff", "BUIndependent", "BUMask", "BWsRun", ROW, "Whole"),
    "bws_restrict": ("BAUnbounded", "BNpOnly", "BORepeat", "BOThin", "BSpRough", "BUCoeff", "BUMask",
                     "BVOutside", "BWsTogether", "CountDvd", "CountPrime", ROW, "Whole", COUNT),
    "BWsResult": ("BACharge", "BACovers", "BAInterval", "BAUnbounded", "BMdResult", "BNpOnly",
                  "BOFades", "BORepeat", "BOScan", "BOThin", "BSpRough", "BSpSame", "BUCoeff",
                  "BUError", "BUIndependent", "BUMask", "BUPoint", "BUProbe", "BVOutside", "BWsRun",
                  "BWsSeen", "BWsTogether", "CountDvd", "CountPrime", SUM, ROW, "Whole", "Within",
                  "ZRational", MUL, COUNT),
    "bws_result": ("BWsResult",),
    "bws_return": ("BWsResult",),
    "bws_step": ("BACharge", "BACovers", "BNpOnly", "BOData", "BODiv", "BOScan", "BSpRough",
                 "CountDvd", "CountPrime", SUM, ROW, "Within", MUL, COUNT),
    "bws_tail": ("BAInterval", "BAUnbounded", "BNpOnly", "BORepeat", "BOThin", "BSpRough", "BUCoeff",
                 "BUMask", SUM, ROW, "Whole", COUNT),
    "BWsTogether": ("BACharge", "BACovers", "BNpOnly", "BORepeat", "BOScan", "BSpRough", "BWsSeen",
                    "CountDvd", "CountPrime", ROW, "Within", MUL, COUNT),
    "bws_together": ("BAUnbounded", "BNpOnly", "BOData", "BORepeat", "BSpRough", "BWsTogether",
                     "CountDvd", "CountPrime", SUM, ROW, "Within", COUNT),
    "bws_upper": ("BACovers", "BAOnes", "BCnCovers", "BNpPart", "BOData", "BOScan", "BOThin",
                  "BOTotal", "BSpSlice", SUM, ROW, "Within", MUL, COUNT),
    "bws_upper_early": ("BCnPart", "BOTotal", "Box", ROW, MUL, COUNT),
    "bws_upper_late": ("BCnPart", "BOTotal", "Box", ROW, MUL, COUNT),
    "bws_upper_scan": ("BACovers", "BAOnes", "BCnPart", "BNpPart", "BOScan", "Box", SUM, ROW,
                       "Within", MUL, COUNT),
    "bws_upper_end": ("Box", SUM, "Whole", "Within", MUL, COUNT),
    "bws_upper_mean": ("BCnPart", "BOData", "BOScan", "BOTotal", "BSpSlice", "Box", SUM, ROW,
                       "Within", MUL, COUNT),
    "bws_upper_mass": ("BACovers", "BAOnes", "BCnPart", "BNpPart", "BOData", "BOScan", "BOThin",
                       "Box", SUM, ROW, "Within", MUL, COUNT),
    "bws_probe": ("BUError", "BUPoint", "BUProbe", "CountDvd", "CountPrime", ROW, "Whole", "Within",
                  "ZRational", MUL, COUNT),
    "bws_window": ("BAUnbounded", "BNpOnly", "BORepeat", "BOThin", "BSpRough", "BUCoeff", "BUError",
                   "BUMask", "BUPoint", "BUProbe", "BWsTogether", "CountDvd", "CountPrime", ROW,
                   "Whole", "Within", "ZRational", MUL, COUNT),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BUAdvance", "BOThin", "BOFades")
       for n in ("BWsSeen", "BWsNext", "BWsHit", "BWsTogether", "BWsRun", "bws_prefix",
                 "bws_probe", "bws_lower", "bws_harmonic", "bws_pay", "bws_entry", "bws_pack", "bws_charge",
                 "bws_step", "bws_pass", "bws_filter", "bws_keep", "bws_across", "bws_together")},
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BUAdvance")
       for n in ("bws_upper", "bws_hit", "bws_tail", "bws_restrict", "bws_window", "bws_detect")},
    "bws_chain": CLAIMS + ("BOThin", "BOFades", "BGdPath", "BGdTest"),
    "bws_rank": CLAIMS + ("BGdPath", "BGdTest"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed depth mass reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed depth mass files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bws_return", "bws_model")}
DIRECT["bws_return"] = ("polar_select", "bws_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bws_result without the bws_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed depth mass kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bmd_result directly. Compare every inherited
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
