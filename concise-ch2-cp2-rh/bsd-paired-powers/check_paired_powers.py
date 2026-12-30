"""Audit paired prime powers in the actual coefficient rows.

--build [BPyModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-cancellation"))
import check_cancellation as supplier
from check_cancellation import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-paired-powers"
PREFIX = "BPy"
ENTRY, MODEL, RESULT = (NS + n for n in ("bpy_return", "bpy_model", "BPyResult"))
LEDGER_KEY = "cancellation_summary_sha256"
BSD_LEDGER = "96b43bf006b9ff0632f690dcc1f6a2467f43331f9f5fabc10b9802b6a01e0e9f"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bpy_balance_pass": ("bmo_count", "bmo_live", "bmo_pow", "bo_initial", "bo_repeat_data",
                         "bv_power"),
    "bpy_balance_read": ("be_column", "be_pass", "bmo_count", "bmo_pow", "bo_begin", "bo_initial",
                         "bo_more", "bo_repeat_data", "bpy_balance_pass", "bu_data", "bu_law",
                         "bu_mask", "bu_omit", "bu_reading", "bu_start"),
    "bpy_full": ("be_scan_move", "bhc_assoc", "bmo_count", "bmo_live", "bpy_balance_read", "bu_mask"),
    "bpy_balance": ("bmo_count", "bmo_live", "bo_layer", "bpy_full", "bu_reading"),
    "bpy_band": ("bcl_exact", "bcl_fraction", "bmo_live", "bmo_pow", "bo_layer", "bpy_every",
                 "bpy_flip", "bpy_rate", "bpy_stack", "bu_reading", "count_square_bound"),
    "bpy_column": ("bds_harmonic_add", "be_mono", "bo_initial", "bo_repeat_data", "bu_reading",
                   "bu_start", "bv_power", "count_move", "multiplicity_power", "tally_input"),
    "bpy_dense": ("ba_fold_move", "ba_ones", "ba_triangle_scan", "bds_harmonic_add", "be_mono",
                  "be_order", "bhc_signed", "bmag_flat", "bmag_pack", "bo_exists", "bp_odd_one",
                  "bsp_rough_data", "bsz_flat_mono", "cd_diff", "cd_trans", "divisor_within",
                  "read_no_back"),
    "bpy_rate": ("bds_harmonic_add", "be_mono", "be_pos", "bmo_count", "bmo_live"),
    "bpy_every": ("bmag_size_data", "bmo_count", "bmo_live", "bo_layer", "bpy_flip", "bpy_loss",
                  "bpy_stack", "bu_reading"),
    "bpy_flip": ("bcl_dilate", "bo_layer", "bpy_floor", "bpy_turn", "bsp_factor", "bu_mask",
                 "bu_reading", "bx_block_exists", "cd_decide", "multiplicity_power", "tally_input"),
    "bpy_floor": ("bk_unit", "bo_layer", "bo_prime", "bpy_turn", "bu_reading", "bu_start",
                  "count_move", "multiplicity_power", "tally_input"),
    "bpy_gain": ("be_extent", "be_mono", "be_neg", "be_order", "be_self", "bk_upper", "bo_box",
                 "bpy_signs", "bq_box_diff"),
    "bpy_joint": ("bgd_pick", "bo_layer", "bpy_chain", "bpy_select", "bpy_steps", "bu_mask",
                  "bu_reading", "bv_join", "bv_map", "bv_witness"),
    "bpy_large_next": ("bds_harmonic_add", "be_mono", "be_order", "be_skip"),
    "bpy_large": ("be_mono", "be_order", "bhc_assoc", "bk_unit", "bmo_count", "bmo_live", "bmo_pow",
                  "bo_layer", "bo_prime", "bpy_column", "bpy_full", "bpy_large_next", "bu_reading",
                  "bu_start", "count_move"),
    "bpy_lift": ("bmo_live", "bmo_pow", "bo_layer", "bpy_floor", "bpy_turn", "bu_reading"),
    "bpy_stack": ("be_mono", "bhc_assoc", "bk_unit", "bmag_size_data", "bmo_count", "bmo_live",
                  "bmo_pow", "bo_layer", "bpy_lift", "bu_reading", "bu_start"),
    "bpy_loss": ("bcl_pair", "bcl_parts", "bds_harmonic_add", "bmag_part", "bmag_part_data",
                 "bnp_count", "bnp_flip", "bo_exists", "bo_sum_data", "bpy_weight", "count_move",
                 "divisor_within"),
    "bpy_model": ("bpy_return", "polar_closed", "polar_recover"),
    "bpy_omit": ("be_omit", "bo_layer", "bpy_balance_read", "bpy_column", "bu_mask", "bu_reading",
                 "count_move"),
    "bpy_positive": ("bds_harmonic_add", "be_mono", "bhc_assoc", "bk_unit", "bmo_count", "bmo_live",
                     "bo_layer", "bpy_column", "bpy_full", "bpy_small", "bu_reading", "bu_start"),
    "bpy_product": ("bx_block_exists", "bx_block_info", "cd_trans", "count_move",
                    "count_prime_factor", "row_count_descent"),
    "bpy_rank": ("bpy_chain", "bpy_steps", "bu_mask", "bv_forget", "bv_join", "bv_keep", "bv_pick",
                 "bv_witness"),
    "bpy_result": ("bcl_result", "bpy_active", "bpy_band", "bpy_full", "bpy_joint", "bpy_omit",
                   "bpy_rank", "bpy_select", "bpy_tail"),
    "bpy_return": ("bpy_result", "polar_select", "bcl_result"),
    "bpy_select": ("bcl_select", "bds_bound", "bpy_band", "bu_mask", "bv_join", "bv_keep",
                   "count_common_multiple"),
    "bpy_signs": ("bds_harmonic_add", "be_mono", "be_skip"),
    "bpy_small": ("bds_harmonic_add", "be_mono", "be_order", "be_skip", "bhc_assoc"),
    "bpy_step": ("ba_remove", "bgd_jump", "bk_unit", "bo_layer", "bo_prime_step", "bo_repeat_data",
                 "bp_swap", "bu_reading", "bu_start", "bv_fit", "bv_join", "bv_map"),
    "bpy_reach": ("bin_reach", "factor_two"),
    "bpy_steps": ("bo_begin", "bo_layer", "bo_more", "bpy_reach", "bpy_step", "bsg_meet",
                  "bu_closed", "bu_reading", "bv_all", "bv_avoid", "bv_forget", "bv_join", "bv_map"),
    "bpy_chain": ("bin_reach", "bo_begin", "bo_layer", "bo_more", "bsg_meet", "bu_mask",
                  "bu_reading", "bv_forget"),
    "bpy_tail": ("bds_bound", "bds_harmonic_add", "bo_layer", "bpy_large", "bpy_positive", "bu_mask",
                 "bu_reading", "bv_join", "bv_keep", "bv_map", "count_common_multiple", "whole_mul"),
    "bpy_active": ("bk_unit", "bo_begin", "bo_layer", "bo_replace", "bpy_dense", "bpy_product",
                   "bpy_tail", "bsl_layer", "bsp_factor", "bsp_rough_data", "bu_mask", "bu_reading",
                   "bu_start", "bv_join"),
    "bpy_turn": ("be_mono", "be_pos", "bhc_assoc", "bo_layer", "bpy_balance", "bpy_column",
                 "bpy_gain", "bpy_signs", "bu_reading", "multiplicity_power", "tally_input"),
    "bpy_weight": ("bcn_range", "bds_harmonic_add", "be_mono", "biv_seen", "bnp_sum_hit",
                   "bo_exists", "bo_sum_data", "bsz_flat_mono"),
}
STATEMENTS = {
    "bpy_balance_pass": ("BOData", "BODiv", "CountPrime", ROW, POWER),
    "bpy_balance_read": ("BEFilter", "BOData", "BORepeat", "BUCoeff", "BUMask", "CountDvd",
                         "CountPrime", ROW, "Whole", MUL, POWER),
    "bpy_full": ("BEEq", "BORepeat", "BUCoeff", "BUMask", "CountDvd", "CountPrime", "Whole", MUL,
                 POWER),
    "bpy_balance": ("BORepeat", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, "Whole", MUL,
                    POWER),
    "BPyBand": ("BClFlip", "BClFraction", "BClLoss", "BORepeat", "BSmSize", SUM, ROW, "Within", MUL,
                COUNT, POWER),
    "bpy_band": ("BPyBand", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW, "Whole",
                 "Within", MUL, COUNT),
    "bpy_column": ("BORepeat", "BUCoeff", "BUMask", "CountDvd", "CountPrime", ROW, "Whole", "Within",
                   MUL, COUNT, POWER),
    "bpy_dense": ("BOData", "BOThin", "BSpAvoid", "BSpRough", ROW, COUNT),
    "bpy_rate": (SUM, ROW, "Within", COUNT, POWER),
    "bpy_every": ("BClLoss", "BORepeat", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW,
                  "Whole", "Within", MUL, COUNT, POWER),
    "bpy_flip": ("BClFlip", "BORepeat", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW,
                 "Whole", "Within", MUL, COUNT),
    "bpy_floor": ("BORepeat", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW, "Whole",
                  "Within", MUL, COUNT, POWER),
    "bpy_gain": (SUM, ROW, "Within", MUL, COUNT),
    "bpy_joint": ("BGdPins", "BGdTest", "BORepeat", "BOTotal", "BPyBand", "BPySteps", "BUCoeff",
                  "BUMask", "BVOutside", "BVPick", "CountDvd", "CountPrime", SUM, ROW, "Whole",
                  COUNT),
    "bpy_large_next": ("BEEq", SUM, ROW, "Within", MUL, COUNT),
    "bpy_large": ("BORepeat", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW, "Whole",
                  "Within", MUL, COUNT, POWER),
    "bpy_lift": ("BORepeat", "BSmSize", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW,
                 "Whole", "Within", MUL, COUNT, POWER),
    "bpy_stack": ("BORepeat", "BSmSize", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW,
                  "Whole", "Within", MUL, COUNT, POWER),
    "bpy_loss": ("BClFlip", "BClLoss", "BOData", "BSmSize", SUM, ROW, "Within", MUL, COUNT),
    "bpy_model": ("BPyResult",),
    "bpy_omit": ("BClFlip", "BOFades", "BORepeat", "BOThin", "BUCoeff", "BUMask", "CountDvd",
                 "CountPrime", "Whole", MUL),
    "bpy_positive": ("BORepeat", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW, "Whole",
                     "Within", MUL, COUNT, POWER),
    "bpy_product": ("BBFactors", "BOData", "BSpAvoid", "CountDvd", "CountPrime", ROW, COUNT, POWER),
    "bpy_rank": ("BPySteps", "BUIndependent", "BUMask", "CountDvd", "CountPrime", ROW, "Whole"),
    "BPyResult": ("BClFlip", "BClResult", "BEEq", "BGdPins", "BGdTest", "BOFades", "BORepeat",
                  "BOThin", "BOTotal", "BPyBand", "BPySteps", "BUCoeff", "BUIndependent", "BUMask",
                  "BVOutside", "BVPick", "CountDvd", "CountPrime", SUM, ROW, "Whole", "Within", MUL,
                  COUNT, POWER),
    "bpy_result": ("BPyResult",),
    "bpy_return": ("BPyResult",),
    "bpy_select": ("BPyBand", "BUCoeff", "BUMask", "BVOutside", "CountDvd", "CountPrime", SUM, ROW,
                   "Whole", "Within", COUNT),
    "bpy_signs": (SUM, "Within", MUL, COUNT),
    "bpy_small": ("BEEq", SUM, ROW, "Within", MUL, COUNT),
    "BPyStep": ("BARead", "BGdJump", "BODiv", "BOTotal", "BVCell", "BVInsert", SUM),
    "bpy_step": ("BORepeat", "BPyStep", "BUCoeff", "BUMask", "BUPoint", "BVFresh", "BVList",
                 "BVOutside", ROW, "Whole"),
    "bpy_reach": ("BInReach", "BUMask", SUM, ROW, "Whole", MUL, POWER),
    "BPySteps": ("BODiv", "BPyStep", "BSgMeet", "BUCoeff", "BUPoint", "BUSpan", "BVCell", "BVInsert",
                 "BVMarked", SUM, ROW, MUL, POWER),
    "bpy_steps": ("BORepeat", "BPySteps", "BUCoeff", "BUMask", "BVOutside", "BVPick", ROW, "Whole"),
    "bpy_chain": ("BORepeat", "BPySteps", "BUCoeff", "BUMask", "BVPick", ROW, "Whole"),
    "bpy_tail": ("BORepeat", "BUCoeff", "BUMask", "BVOutside", ROW, "Whole", COUNT, POWER),
    "bpy_active": ("BORepeat", "BOThin", "BUCoeff", "BUMask", "BVOutside", ROW, "Whole", COUNT,
                   POWER),
    "bpy_turn": ("BORepeat", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW, "Whole",
                 "Within", MUL, COUNT, POWER),
    "bpy_weight": ("BOData", "BOTotal", SUM, ROW, "Within", MUL, COUNT),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BUAdvance", "BOThin", "BOFades")
       for n in ("BPyStep", "BPySteps", "BPyBand", "bpy_full", "bpy_column", "bpy_balance", "bpy_stack", "bpy_every",
                 "bpy_band", "bpy_flip", "bpy_select", "bpy_step", "bpy_gain", "bpy_loss",
                 "bpy_tail", "bpy_product", "bpy_large", "bpy_positive", "bpy_small")},
    **{n: CLAIMS + ("BOThin", "BOFades") for n in ("bpy_steps", "bpy_rank", "bpy_chain", "bpy_joint")},
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BUAdvance")
       for n in ("bpy_omit", "bpy_active", "bpy_dense")},
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed cancellation reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed cancellation files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bpy_return", "bpy_model")}
DIRECT["bpy_return"] = ("polar_select", "bpy_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bpy_result without the bpy_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed cancellation kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bcl_result directly. Compare every inherited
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
