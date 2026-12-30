"""Audit the mass of each signed divisor layer.

--build [BMdModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-paired-powers"))
import check_paired_powers as supplier
from check_paired_powers import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-depth-mass"
PREFIX = "BMd"
ENTRY, MODEL, RESULT = (NS + n for n in ("bmd_return", "bmd_model", "BMdResult"))
LEDGER_KEY = "paired_powers_summary_sha256"
BSD_LEDGER = "93f34043e7f9c712166527bd90be009fef5ecbd0ce04135655d8d72077f3fff8"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bmd_algebra": ("bmd_algebra_cancel", "bmd_algebra_join", "bmd_algebra_price"),
    "bmd_algebra_loss": ("bds_harmonic_add", "be_mono", "bhc_assoc"),
    "bmd_algebra_transfer": ("bds_harmonic_add", "be_mono"),
    "bmd_algebra_price": ("bds_harmonic_add", "be_mono", "bhc_assoc"),
    "bmd_algebra_cancel": ("be_mono", "be_order", "be_skip", "bhc_assoc"),
    "bmd_algebra_join": ("bds_harmonic_add", "be_order", "bhc_assoc", "bmd_algebra_loss",
                         "bmd_algebra_transfer"),
    "bmd_band": ("bcl_late", "bcl_witness", "bmag_size_data", "bmag_small", "bmd_family", "bo_layer",
                 "bu_mask", "bu_reading"),
    "bmd_base": ("ba_ones", "be_mono", "biv_seen", "bmag_pack", "bmag_rule", "bmag_size_data",
                 "bnp_count", "bnp_part", "bsp_rough_data", "bsp_rough_one", "count_move",
                 "count_prime_factor", "count_square_bound", "divisor_within"),
    "bmd_cover": ("ba_ones", "be_mono", "be_order", "be_pos", "bhc_assoc", "biv_seen", "bmag_clears",
                  "bmag_size_data", "bmd_down", "bmd_lower", "bmd_upper", "bnp_count", "bnp_part",
                  "bo_exists", "bo_layer", "bsp_rough_data", "bu_reading", "count_square_bound"),
    "bmd_double": ("bcn_range", "be_mono", "biv_seen", "bmag_size_data", "bo_exists", "bo_sum_data",
                   "bsz_flat_mono"),
    "bmd_down": ("bk_unit", "bmd_base", "bmd_next", "bmd_skip", "bmd_step", "bo_layer", "bp_swap",
                 "bu_reading", "bu_start", "cd_decide", "cd_trans", "count_split"),
    "bmd_extract_cut": ("biv_seen", "bmag_size_data", "bo_prefix", "bo_sum_data", "bqh_back",
                        "bsp_compare", "count_move"),
    "bmd_extract_bound": ("bk_unit", "bmd_extract_cut", "bnp_power_pick", "bo_layer", "bsp_factor",
                          "bsp_rough_data", "bu_mask", "bu_reading", "bu_start", "bx_block_info",
                          "cd_trans", "divisor_within", "read_no_back"),
    "bmd_family": ("bds_harmonic_add", "be_both", "bmd_cover", "bo_layer", "bsp_rough_data",
                   "bu_mask", "bu_reading", "cd_trans", "count_common_multiple"),
    "bmd_lower": ("ba_ones", "bds_harmonic_add", "be_mono", "be_order", "be_pos", "bhc_signed",
                  "bmag_clears", "bmag_ones", "bmag_pack", "bmag_rule", "bnp_count", "bnp_part",
                  "bp_odd_one", "bsp_rough_data", "cd_diff", "cd_trans", "count_move"),
    "bmd_model": ("bmd_return", "polar_closed", "polar_recover"),
    "bmd_negative": ("bmd_common", "bmd_extract_bound", "bo_layer", "bu_mask", "bu_reading",
                     "bv_join", "bv_keep"),
    "bmd_ones": ("ba_ones", "bds_harmonic_add", "be_order", "bmd_ones_floor", "bnp_count",
                 "bnp_part", "bo_exists", "bsp_rough_data", "bsz_flat_mono"),
    "bmd_ones_at": ("ba_ones", "bmag_rule", "bsp_rough_data", "bsz_cover_rough"),
    "bmd_ones_term": ("bhc_assoc", "bmd_ones_at", "bsp_avoid_cases", "bsp_avoid_more",
                      "bsp_avoid_mul", "divisor_within"),
    "bmd_ones_add": ("bo_next", "bo_prefix", "bo_start", "bp_grid"),
    "bmd_ones_floor": ("ba_ones", "be_mono", "be_pos", "bk_interpolate", "bk_stride", "bmd_ones_add",
                       "bmd_ones_term", "bnp_count", "bnp_part", "bo_exists", "bo_sum_data",
                       "bsp_rough_data", "bsz_flat_mono"),
    "bmd_pay": ("bds_harmonic_add", "be_mono", "be_neg", "be_order", "be_skip", "bk_upper", "bo_box"),
    "bmd_thin": ("bb_middle_after", "bcl_exact", "bmd_double", "bmd_pay"),
    "bmd_peaks": ("bcl_witness", "bmag_flat", "bmag_obstruction", "bmag_size_data"),
    "bmd_square": ("bk_unit", "bo_layer", "bo_prime", "bpy_column", "bpy_full", "bu_mask",
                   "bu_reading", "bu_start"),
    "bmd_prime": ("be_mono", "bmag_lower", "bmag_size_data", "bmd_square", "bo_layer", "bu_reading",
                  "count_square_bound"),
    "bmd_chain": ("bpy_rank", "bu_mask"),
    "bmd_rank": ("bmd_chain", "bmd_negative", "bo_replace", "bpy_steps", "bu_reading", "bv_pick"),
    "bmd_result": ("bmd_band", "bmd_chain", "bmd_common", "bmd_negative", "bmd_rank", "bpy_result"),
    "bmd_return": ("bmd_result", "polar_select", "bpy_result"),
    "bmd_skip": ("bds_harmonic_add", "be_mono", "be_order", "biv_seen", "bnp_count"),
    "bmd_next": ("cd_move", "count_move"),
    "bmd_slice": ("bds_harmonic_add", "be_mono", "bfs_keep", "bk_sum", "bmag_pack", "bmag_size_data",
                  "bmd_slice_data", "bmd_slice_pay", "bmd_slice_scan", "bmd_slice_split",
                  "bmo_count", "bmo_live", "bnp_count", "bnp_part", "bo_exists", "bsp_rough_data",
                  "cd_decide", "cd_move", "cd_trans"),
    "bmd_slice_data": ("whole_mul",),
    "bmd_slice_scan": ("bo_next", "bo_start"),
    "bmd_slice_split": ("bnp_part", "bsp_avoid_more", "bsp_rough_data"),
    "bmd_slice_size": ("bmo_count", "bmo_live"),
    "bmd_slice_pay": ("be_mono", "bhc_assoc", "bmag_size_data", "bmd_slice_size", "bmo_count",
                      "bmo_live", "bnp_count", "bnp_part", "bsp_avoid_cases", "bsp_avoid_more",
                      "bsp_rough_data", "cd_move", "count_euclid", "multiplicity_power",
                      "multiplicity_support"),
    "bmd_step": ("ba_ones", "be_both", "biv_seen", "bmag_size_data", "bmd_algebra", "bmd_ones",
                 "bmd_prime", "bmd_slice", "bnp_count", "bnp_part", "bo_exists", "bo_layer",
                 "bsp_factor", "bsp_rough_data", "bu_mask", "bu_reading", "count_square_bound"),
    "bmd_uniform": ("bmd_family", "bmd_peaks", "bo_layer", "bsp_rough_data", "bu_reading"),
    "bmd_common": ("bmd_thin", "bmd_uniform", "bo_begin", "bo_layer", "bo_replace", "bsl_layer",
                   "bsp_rough_data", "bu_reading"),
    "bmd_upper": ("be_mono", "be_order", "bmag_clears", "bmag_pack", "bmag_rule", "bmag_size_data",
                  "bmd_slice_data", "bmd_slice_scan", "bnp_count", "bnp_part", "bsp_rough_data"),
}
STATEMENTS = {
    "bmd_algebra": (SUM, "Within", MUL, COUNT),
    "bmd_algebra_loss": (SUM, "Within", MUL, COUNT),
    "bmd_algebra_transfer": (SUM, "Within", MUL, COUNT),
    "bmd_algebra_price": (SUM, "Within", MUL, COUNT),
    "bmd_algebra_cancel": (SUM, ROW, "Within", MUL, COUNT),
    "bmd_algebra_join": (SUM, ROW, "Within", MUL, COUNT),
    "bmd_band": ("BClOften", "BORepeat", "BPyBand", "BUCoeff", "BUMask", "CountPrime", ROW, "Whole",
                 "Within", COUNT),
    "BMdAt": ("BACovers", "BAOnes", "BNpPart", "BOScan", "BSmSize", "BSpRough", SUM, "Within", MUL,
              COUNT),
    "bmd_base": ("BMdAt", "BOData", "CountDvd", "CountPrime", ROW, "Within", COUNT),
    "bmd_cover": ("BMagCover", "BOData", "BORepeat", "BSmSize", "BSpAvoid", "BUCoeff", "BUMask",
                  "CountDvd", "CountPrime", SUM, ROW, "Whole", "Within", MUL, COUNT),
    "bmd_double": ("BOData", "BOScan", "BOTotal", "BSmSize", SUM, "Within", MUL, COUNT),
    "bmd_down": ("BMdAt", "BORepeat", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW,
                 "Whole", "Within", MUL, COUNT),
    "bmd_extract_cut": ("BClLoss", "BOData", ROW, "Smaller", "Within", COUNT),
    "bmd_extract_bound": ("BClLoss", "BORepeat", "BSpRough", "BUCoeff", "BUMask", "CountDvd",
                          "CountPrime", ROW, "Smaller", "Whole", "Within", COUNT, POWER),
    "bmd_family": ("BMagCover", "BORepeat", "BSmSize", "BSpRough", "BUCoeff", "BUMask", ROW, "Whole",
                   "Within", COUNT),
    "bmd_lower": ("BACovers", "BAOnes", "BNpPart", "BOScan", "BSpRough", SUM, ROW, "Within", MUL,
                  COUNT),
    "bmd_model": ("BMdResult",),
    "bmd_negative": ("BORepeat", "BOThin", "BUCoeff", "BUMask", "BVOutside", "CountDvd",
                     "CountPrime", ROW, "Smaller", "Whole", COUNT, POWER),
    "bmd_ones": ("BACovers", "BAOnes", "BNpPart", "BOScan", "BSpRough", "CountDvd", "CountPrime",
                 SUM, ROW, "Within", MUL, COUNT),
    "bmd_ones_at": ("BACovers", "BAOnes", "BNpPart", "BSpAvoid", "BSpRough", ROW, "Within", MUL,
                    COUNT),
    "bmd_ones_term": ("BACovers", "BAOnes", "BKStride", "BNpPart", "BSpRough", "CountDvd",
                      "CountPrime", SUM, ROW, "Within", MUL, COUNT),
    "bmd_ones_add": ("BOData", "BOScan", SUM, ROW, "Within", MUL, COUNT),
    "bmd_ones_floor": ("BACovers", "BAOnes", "BNpPart", "BOScan", "BSpRough", "CountDvd",
                       "CountPrime", SUM, ROW, "Within", MUL, COUNT),
    "bmd_pay": ("BClLoss", "BOTotal", "Box", SUM, ROW, "Within", MUL, COUNT),
    "bmd_thin": ("BClOften", "BMdPeaks", "BOData", "BOThin", SUM, ROW, MUL, COUNT),
    "BMdPeaks": ("BOScan", "BSmSize", ROW, "Within", MUL, COUNT),
    "bmd_peaks": ("BMagCover", "BMdPeaks", "BOData", "BOThin", "BSmSize", "BSzFlat", SUM, ROW, MUL,
                  COUNT),
    "bmd_square": ("BORepeat", "BSmSize", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW,
                   "Whole", "Within", MUL, COUNT),
    "bmd_prime": ("BORepeat", "BSmSize", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, "Whole",
                  "Within", MUL, COUNT, POWER),
    "BMdRun": ("BORepeat", "BPySteps", "BUCoeff", "CountDvd", "CountPrime", ROW, "Smaller", COUNT,
               POWER),
    "bmd_chain": ("BMdRun", "BUIndependent", "BUMask", ROW, "Whole"),
    "bmd_rank": ("BMdRun", "BOFades", "BUCoeff", "BUIndependent", "BUMask", ROW, "Whole"),
    "BMdResult": ("BClOften", "BMdGrowth", "BMdRun", "BOFades", "BORepeat", "BOThin", "BPyBand",
                  "BPyResult", "BSpRough", "BUCoeff", "BUIndependent", "BUMask", "BVOutside",
                  "CountDvd", "CountPrime", SUM, ROW, "Smaller", "Whole", "Within", COUNT, POWER),
    "bmd_result": ("BMdResult",),
    "bmd_return": ("BMdResult",),
    "bmd_skip": ("BMdAt", SUM, COUNT),
    "bmd_next": ("CountDvd", "CountPrime", SUM, "Within"),
    "bmd_slice": ("BACovers", "BBFactors", "BNpPart", "BOData", "BOScan", "BSmSize", "BSpRough",
                  "CountDvd", "CountPrime", SUM, ROW, "Within", MUL, COUNT, POWER),
    "bmd_slice_data": ("BOData", MUL, COUNT),
    "bmd_slice_scan": ("BOScan", MUL, COUNT),
    "bmd_slice_split": ("BFsKeep", "BNpPart", "BOData", "BSpRough", "CountDvd", "CountPrime", SUM,
                        ROW, MUL, COUNT),
    "bmd_slice_size": ("BBFactors", "BOData", "BSmSize", "CountDvd", "CountPrime", ROW, MUL, COUNT,
                       POWER),
    "bmd_slice_pay": ("BBFactors", "BNpPart", "BOData", "BSmSize", "BSpRough", "CountDvd",
                      "CountPrime", ROW, "Within", MUL, COUNT, POWER),
    "bmd_step": ("BMdAt", "BORepeat", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW,
                 "Whole", "Within", MUL, COUNT),
    "BMdGrowth": ("BMdPeaks", "BOThin", "BSmSize", "BSzFlat"),
    "bmd_uniform": ("BMdGrowth", "BORepeat", "BSpRough", "BUCoeff", "BUMask", ROW, "Whole", "Within",
                    COUNT),
    "bmd_common": ("BClOften", "BMdGrowth", "BORepeat", "BOThin", "BSpRough", "BUCoeff", "BUMask",
                   SUM, ROW, "Whole", "Within", COUNT),
    "bmd_upper": ("BACovers", "BNpPart", "BOData", "BOScan", "BSmSize", "BSpAvoid", "BSpRough", SUM,
                  ROW, "Within", MUL, COUNT),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BUAdvance", "BOThin", "BOFades")
       for n in ("BMdAt", "BMdPeaks", "BMdRun", "bmd_base", "bmd_square", "bmd_prime", "bmd_step",
                 "bmd_skip", "bmd_down", "bmd_cover", "bmd_family", "bmd_band", "bmd_double",
                 "bmd_pay", "bmd_extract_cut", "bmd_extract_bound")},
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BUAdvance")
       for n in ("BMdGrowth", "bmd_peaks", "bmd_uniform", "bmd_common", "bmd_thin", "bmd_negative")},
    "bmd_chain": CLAIMS + ("BOThin", "BOFades", "BGdPath", "BGdTest"),
    "bmd_rank": CLAIMS + ("BGdPath", "BGdTest"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed paired powers reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed paired powers files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bmd_return", "bmd_model")}
DIRECT["bmd_return"] = ("polar_select", "bmd_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bmd_result without the bmd_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed paired powers kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bpy_result directly. Compare every inherited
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
