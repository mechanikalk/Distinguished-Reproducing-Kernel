"""Audit cancellation forced by a negative entry of the actual layer.

--build [BNgModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-moving-prime"))
import check_moving_prime as supplier
from check_moving_prime import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-negative"
PREFIX = "BNg"
ENTRY, MODEL, RESULT = (NS + n for n in ("bng_return", "bng_model", "BNgResult"))
LEDGER_KEY = "moving_prime_summary_sha256"
BSD_LEDGER = "9c95a68675b5e0fb42c3d1ef4e9db5ef94da2da2870af60e4e9d1aee6ae29e0c"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bng_signs": ("bmag_parts", "bng_signed", "bnp_count"),
    "bng_save": ("be_mono", "biv_seen", "bmag_part_data", "bmag_size_data", "bng_lesser", "bng_pack",
                 "bng_signs", "bnp_count", "bnp_flip", "bo_layer", "bu_reading"),
    "bng_base": ("bng_ladder", "bng_save", "bo_begin", "bu_reading", "divisor_within",
                 "multiplicity_power", "tally_input"),
    "bng_fraction": ("bmag_small", "bmd_uniform", "bng_base", "bng_first", "bng_often", "bo_begin",
                     "bu_reading", "multiplicity_power", "tally_input"),
    "bng_cell": ("ba_single", "bds_harmonic_add", "be_mono", "be_skip", "bmv_trace", "bng_square",
                 "bo_layer", "bo_prime", "bpy_chain", "bu_reading", "bu_start"),
    "bng_cut": ("bcl_parts", "be_pos", "biv_seen", "bmag_part_data", "bmd_extract_cut", "bnp_count",
                "bnp_flip", "bnp_sum_hit", "bo_sum_data"),
    "bng_first": ("bnp_power_pick", "bsp_factor_base", "bu_law", "bu_mask", "bu_reading", "bu_start",
                  "bx_block_info", "multiplicity_power", "read_no_back", "tally_input"),
    "bng_growth": ("bcl_exact", "bk_unit", "bng_cut", "bng_linear", "bng_peak", "bo_layer",
                   "bu_reading", "bu_start"),
    "bng_zero": ("bng_fraction", "bng_growth", "bo_begin"),
    "bng_joint": ("bk_unit", "bng_cell", "bng_cut", "bng_growth", "bo_layer", "bpy_chain",
                  "bu_reading", "bu_start", "bv_forget", "divisor_within"),
    "bng_next": ("bp_swap",),
    "bng_ladder": ("be_column_pair", "bng_next", "bu_law", "bu_mask", "bu_reading", "bu_start",
                   "multiplicity_power", "tally_input", "whole_mul"),
    "bng_often": ("bcl_bounds", "bcl_ceiling", "bcl_exact", "bcl_floor", "bcl_stop", "bhc_assoc",
                  "biv_seen", "bmag_size_data", "bo_exists", "bo_sum_data", "divisor_within"),
    "bng_sign_rate": ("bcl_ceiling", "bcn_range", "bds_harmonic_add", "be_mono", "be_order",
                      "biv_seen", "bo_exists", "bo_sum_data", "bp_grid", "bsz_flat_mono"),
    "bng_lesser": ("bcl_forced", "bmag_part_data", "bnp_flip", "bo_layer", "bo_sum_data",
                   "bu_reading"),
    "bng_rate": ("bmag_part_data", "bng_lesser", "bng_sign_rate", "bnp_count", "bnp_flip",
                 "bo_layer", "bu_reading"),
    "bng_linear": ("be_mono", "be_order", "bhc_assoc", "bng_rate"),
    "bng_model": ("bng_return", "polar_closed", "polar_recover"),
    "bng_pack_scan": ("bds_harmonic_add", "bk_empty", "bk_next", "bo_exists", "bp_grid"),
    "bng_pack": ("bb_pass_data", "bcl_double", "bds_harmonic_add", "be_mono", "biv_seen",
                 "bng_pack_scan", "bo_sum_data", "bsz_flat_mono", "divisor_within"),
    "bng_peak": ("bcl_exact", "be_mono", "bmag_size_data", "bmd_double", "bmd_uniform", "bng_rough",
                 "bo_layer", "bo_sum_data", "bsp_rough_data", "bu_reading", "divisor_within"),
    "bng_result": ("bk_unit", "bmv_result", "bng_base", "bng_cut", "bng_growth", "bng_joint",
                   "bng_rate", "bng_rough", "bng_zero", "bo_layer", "bu_reading", "bu_start"),
    "bng_return": ("bng_result", "polar_select", "bmv_result"),
    "bng_keep": ("biv_seen", "bmag_part", "bmag_part_data", "bnp_count", "bo_exists", "bo_sum_data",
                 "bsz_flat_mono", "bsz_scan_le"),
    "bng_opposite": ("bcl_dilate", "be_pos", "bmag_part", "bnp_count", "bnp_flip", "bsl_product",
                     "bsp_rough_data"),
    "bng_rough": ("bcl_double", "bcl_forced", "bcl_parts", "bds_harmonic_add", "bk_unit",
                  "bmag_part_data", "bng_keep", "bng_opposite", "bnp_count", "bnp_flip", "bo_layer",
                  "bo_sum_data", "bsp_factor", "bsp_rough_data", "bu_mask", "bu_reading", "bu_start",
                  "divisor_within"),
    "bng_signed": ("be_mono", "be_pos", "bp_grid"),
    "bng_square": ("bds_harmonic_add", "be_mono", "bk_unit", "bo_layer", "bo_prime", "bpy_column",
                   "bpy_full", "bu_mask", "bu_reading", "bu_start"),
}
STATEMENTS = {
    "bng_signs": ("BNpFlip", "BNpPart", "BOData", "BSmSize", SUM, ROW, "Within", MUL, COUNT),
    "bng_save": ("BClLoss", "BORepeat", "BOTotal", "BSmSize", "BUCoeff", "BUMask", SUM, ROW, "Whole",
                 "Within", MUL, COUNT),
    "bng_base": ("BClLoss", "BOTotal", "BSmSize", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM,
                 ROW, "Whole", "Within", MUL, COUNT, POWER),
    "bng_fraction": ("BClOften", "BUCoeff", "BUMask", ROW, "Smaller", "Whole", COUNT),
    "bng_cell": ("BARead", "BORepeat", "BPySteps", "BUCoeff", "BUMask", "CountDvd", "CountPrime",
                 SUM, ROW, "Smaller", "Whole", "Within", MUL, COUNT),
    "bng_cut": ("BClLoss", "BOData", ROW, "Smaller", "Within", COUNT),
    "bng_first": ("BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW, "Smaller", "Whole", MUL,
                  COUNT, POWER),
    "bng_growth": ("BClLoss", "BORepeat", "BUCoeff", "BUMask", ROW, "Smaller", "Whole", "Within",
                   MUL, COUNT),
    "bng_zero": ("BClOften", "BUCoeff", "BUMask", ROW, "Smaller", "Whole", COUNT),
    "bng_joint": ("BARead", "BClLoss", "BORepeat", "BPySteps", "BUCoeff", "BUIndependent", "BUMask",
                  "CountDvd", "CountPrime", SUM, ROW, "Smaller", "Whole", "Within", MUL, COUNT),
    "bng_next": (SUM, "Whole", MUL),
    "bng_ladder": ("BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW, "Whole", MUL, COUNT,
                   POWER),
    "bng_often": ("BClLoss", "BClOften", "BCrSmall", "BMdPeaks", "BOData", "BOTotal", "BSmSize", ROW,
                  "Within", MUL, COUNT),
    "bng_sign_rate": ("BOData", "BOTotal", SUM, ROW, "Within", MUL, COUNT),
    "bng_lesser": ("BClLoss", "BNpFlip", "BNpPart", "BORepeat", "BOTotal", "BUCoeff", "BUMask", SUM,
                   ROW, "Whole", "Within", COUNT),
    "bng_rate": ("BClLoss", "BORepeat", "BUCoeff", "BUMask", ROW, "Whole", "Within", MUL, COUNT),
    "bng_linear": ("BClLoss", "BORepeat", "BUCoeff", "BUMask", ROW, "Whole", "Within", MUL, COUNT),
    "bng_model": ("BNgResult",),
    "bng_pack_scan": ("BOData", "BOScan", SUM, ROW, "Within", MUL, COUNT),
    "bng_pack": ("BOData", "BOTotal", SUM, ROW, "Within", MUL, COUNT),
    "bng_peak": ("BClLoss", "BORepeat", "BUCoeff", "BUMask", ROW, "Smaller", "Whole", "Within", MUL,
                 COUNT),
    "BNgResult": ("BARead", "BClLoss", "BClOften", "BMvResult", "BORepeat", "BOTotal", "BPySteps",
                  "BSmSize", "BSpRough", "BUCoeff", "BUIndependent", "BUMask", "CountDvd",
                  "CountPrime", SUM, ROW, "Smaller", "Whole", "Within", MUL, COUNT, POWER),
    "bng_result": ("BNgResult",),
    "bng_return": ("BNgResult",),
    "bng_keep": ("BNpPart", "BOData", "BOTotal", ROW, "Within", COUNT),
    "bng_opposite": ("BBFactors", "BNpFlip", "BNpPart", "BOData", "BSpRough", ROW, "Smaller",
                     "Within", MUL, COUNT),
    "bng_rough": ("BClLoss", "BORepeat", "BOTotal", "BSmSize", "BSpRough", "BUCoeff", "BUMask", ROW,
                  "Smaller", "Whole", "Within", MUL, COUNT),
    "bng_signed": (SUM, ROW, "Within", MUL, COUNT),
    "bng_square": ("BORepeat", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, "Smaller",
                   "Whole", "Within", MUL, COUNT),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CLAIMS + ("BUFree", "BUChain", "BUIndependent", "BUAdvance", "BVPick",
                     "BOThin", "BOFades", "BUCoeff", "BUMask", "BUPoint")
       for n in ("bng_cut", "bng_sign_rate", "bng_pack_scan", "bng_pack", "bng_signed",
                 "bng_signs", "bng_next", "bng_keep", "bng_opposite")},
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BUAdvance", "BVPick", "BOThin", "BOFades")
       for n in ("bng_save", "bng_ladder", "bng_base", "bng_lesser", "bng_first", "bng_rate",
                 "bng_linear", "bng_rough", "bng_square")},
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BUAdvance", "BVPick", "BOFades")
       for n in ("bng_often", "bng_fraction", "bng_peak", "bng_growth", "bng_zero")},
    "bng_cell": CLAIMS + ("BUIndependent", "BOFades", "BOThin"),
    "bng_joint": CLAIMS + ("BOFades",),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed moving_prime reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed moving_prime files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bng_return", "bng_model")}
DIRECT["bng_return"] = ("polar_select", "bng_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bng_result without the bng_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed moving_prime kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bmv_result directly. Compare every inherited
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
