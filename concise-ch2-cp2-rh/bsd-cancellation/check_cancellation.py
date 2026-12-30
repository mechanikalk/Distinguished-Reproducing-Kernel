"""Audit signed cancellation on the actual coefficient rows.

--build [BClModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-oblong"))
import check_oblong as supplier
from check_oblong import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-cancellation"
PREFIX = "BCl"
ENTRY, MODEL, RESULT = (NS + n for n in ("bcl_return", "bcl_model", "BClResult"))
LEDGER_KEY = "oblong_summary_sha256"
BSD_LEDGER = "245789a0d06909c5c3a5cb86be8ef9b899e435853334175255aa6f06f744ea45"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bcl_at": ("bcl_base", "bcl_flip", "bcl_fraction", "bcl_often", "bcl_one"),
    "bcl_select": ("bcl_at", "bcl_axis", "bcl_blank", "bv_join", "bv_keep"),
    "bcl_axis_conic": ("bam_gap", "bcl_axis_ordinate", "bcv_conic_cell", "bcv_conic_pack", "bq_grid"),
    "bcl_axis_trace": ("bcl_axis_conic", "bcv_null", "bcv_read", "bcv_signs", "bcv_total",
                       "bcv_trace", "be_extent", "be_mono", "bgd_blank", "count_prime_three",
                       "count_read_counts", "whole_mul"),
    "bcl_axis": ("bcl_axis_prime", "bcl_axis_trace", "bu_mask", "bu_move", "bu_reading"),
    "bcl_axis_factor": ("cd_decide", "cd_trans", "count_prime_induction", "residue_add_multiple",
                        "residue_mul", "residue_of_row", "residue_symm"),
    "bcl_axis_prime": ("bcl_axis_factor", "cd_diff", "cd_trans", "factor_one",
                       "residue_add_multiple", "residue_small_eq", "residue_trans"),
    "bcl_axis_root": ("bt_length", "cd_move", "cd_trans", "residue_add", "residue_add_multiple",
                      "residue_add_right", "residue_dvd_transport", "residue_mul", "residue_symm",
                      "residue_trans"),
    "bcl_axis_ordinate": ("bam_coprime", "bcl_axis_root", "cd_trans", "count_inverse",
                          "fixed_small_nonmultiple", "residue_add", "residue_add_right",
                          "residue_dvd_transport", "residue_mul", "residue_refl"),
    "bcl_floor": ("bcn_range", "biv_seen", "bo_exists", "bo_sum_data", "bsz_flat_mono"),
    "bcl_ceiling": ("bcn_range", "biv_seen", "bo_start", "bo_sum_data", "bsz_flat_mono"),
    "bcl_bounds": ("be_mono",),
    "bcl_sample": ("bcn_cut", "bcv_linear", "bgr_recover", "bgr_restrict", "bo_begin", "bo_replace",
                   "bsl_active"),
    "bcl_small": ("bcv_powers", "bmag_lower", "bo_layer", "bu_reading", "bv_map", "read_no_back"),
    "bcl_marks": ("bcl_small", "bcn_average_read", "bcn_decide", "bcn_residue_cover", "bo_layer",
                  "bsl_marks", "bu_reading", "bv_join", "bv_map"),
    "bcl_one": ("bcl_compare", "bcl_dilate", "bcl_power", "be_pos", "bo_begin", "bo_layers",
                "bo_more", "bo_repeat_data", "bsp_factor", "bu_mask", "bu_reading",
                "bx_block_exists", "cd_decide", "multiplicity_power", "tally_input"),
    "bcl_flip": ("be_column_pair", "bhc_assoc", "bu_data", "bu_law", "bu_mask"),
    "bcl_compare": ("be_mono", "be_pos", "count_move"),
    "bcl_base": ("bcl_compare", "bcl_flip", "bu_reading"),
    "bcl_power": ("bcl_flip", "bo_initial", "bo_prime_step", "bo_repeat_data", "bp_grid",
                  "bp_odd_one", "bu_reading", "bu_start", "bv_power", "multiplicity_power",
                  "tally_input"),
    "bcl_dilate_pos": ("be_mono",),
    "bcl_dilate": ("bcl_dilate_pos", "count_move"),
    "bcl_magnitudes": ("bmag_size_data",),
    "bcl_exact": ("bcl_parts", "biv_seen", "bmag_part_data", "bmag_size_data", "bnp_count",
                  "bnp_flip", "bo_sum_data"),
    "bcl_forced": ("bcl_exact", "bcl_magnitudes", "bcl_parts", "bgd_coeff", "bmag_size_data",
                   "bo_layer", "bo_layers", "bo_sum_data", "bo_total_iff", "bu_reading"),
    "bcl_late": ("bcl_bounds", "bcl_ceiling", "bcl_floor", "bcl_save", "bcl_stop", "bhc_assoc",
                 "biv_seen", "bmag_size_data", "bo_exists", "bo_sum_data", "divisor_within"),
    "bcl_map": ("be_mono", "bmag_pack"),
    "bcl_double": ("bcl_map", "biv_seen", "bo_sum_data"),
    "bcl_pair": ("bmag_part", "bnp_count", "bnp_flip"),
    "bcl_model": ("bcl_return", "polar_closed", "polar_recover"),
    "bcl_often": ("bcl_late", "bcl_witness", "bmag_cover", "bmag_size_data", "bmag_small",
                  "bo_begin", "bu_reading"),
    "bcl_fraction": ("bcl_late", "be_mono", "be_pos", "biv_seen", "bk_unit", "bmag_size_data",
                     "bmag_small", "bnp_sum_hit", "bo_exists", "bo_layer", "bu_reading", "bu_start"),
    "bcl_check": ("bcl_marks", "broot_one", "bv_empty", "bv_insert", "bv_join"),
    "bcl_both": ("bcl_check", "bcl_sample", "bcl_select", "bp_whole_cube", "bv_join"),
    "bcl_result": ("bcl_at", "bcl_both", "bcl_forced", "bcl_marks", "bcl_sample", "bcl_save",
                   "bcl_select", "bob_result"),
    "bcl_return": ("bcl_result", "polar_select", "bob_result"),
    "bcl_parts": ("bk_sum", "bmag_part_data", "bmag_parts", "bmag_size_data", "bnp_flip",
                  "bo_sum_data"),
    "bcl_save": ("bcl_double", "bcl_pair", "bcl_parts", "bds_harmonic_add", "biv_seen",
                 "bmag_part_data", "bnp_count", "bnp_flip", "bo_sum_data", "bsz_flat_mono",
                 "divisor_within"),
    "bcl_rise": ("be_mono",),
    "bcl_stop": ("bcl_rise", "bds_harmonic_add", "be_mono", "be_pos", "bhc_assoc", "biv_seen",
                 "bk_upper", "bo_exists", "count_square_bound", "read_no_back"),
    "bcl_witness": ("ba_ones", "biv_seen", "bmag_bounds", "bmag_clears", "bmag_double", "bmag_grow",
                    "bmag_ones", "bmag_rule", "bmag_start", "bmag_step", "bmag_stop", "bnp_count",
                    "bnp_part", "bo_exists", "count_common_multiple", "divisor_within"),
    "bcl_short": ("be_mono", "be_neg", "bk_upper", "divisor_within", "read_no_back"),
    "bcl_zero": ("bcl_circle", "bcl_short", "bcv_circle_read", "bcv_mirror_signs", "bcv_shared",
                 "bcv_trace", "be_extent", "be_mono", "count_read_counts", "whole_add"),
    "bcl_blank": ("bcl_inert", "bcl_zero", "bu_mask", "bu_move", "bu_reading", "cd_trans"),
    "bcl_ordinate": ("bam_coprime", "cd_trans", "count_inverse", "divisor_within", "read_no_back",
                     "residue_add_right", "residue_dvd_transport", "residue_mul"),
    "bcl_circle": ("bam_gap", "bcl_ordinate", "bcv_conic_pack", "bcv_limits", "bq_grid", "bv_blank"),
    "bcl_factor": ("cd_drop", "cd_trans", "count_prime_factor", "row_count_descent",
                   "signed_squares_mul", "signed_squares_not_three", "signed_squares_square",
                   "turn_exists"),
    "bcl_inert": ("bcl_factor", "bhc_signed", "bp_odd_one", "cd_diff", "cd_trans", "read_no_back",
                  "residue_add_multiple", "residue_symm", "signed_squares_not_three"),
}
STATEMENTS = {
    "BClAt": ("BClFlip", "BClFraction", "BClOften", "BORepeat", SUM, ROW, MUL, COUNT),
    "bcl_at": ("BClAt", "BUCoeff", "BUMask", "CountDvd", "CountPrime", ROW, "Whole"),
    "bcl_select": ("BClAt", "BUCoeff", "BUMask", "BVOutside", "CountDvd", "CountPrime", ROW, "Whole",
                   COUNT),
    "bcl_axis_conic": ("BCvHit", "CountDvd", "CountPrime", "CountRead", SUM, ROW, "Within", MUL),
    "bcl_axis_trace": ("BUCoeff", "CountDvd", "CountPrime", SUM, ROW, "Whole", COUNT),
    "bcl_axis": ("BUCoeff", "BUMask", "CountDvd", "CountPrime", ROW, "Whole", COUNT),
    "bcl_axis_factor": ("CongruentCount", "CountDvd", "CountPrime", SUM, ROW, COUNT),
    "bcl_axis_prime": ("CountDvd", "CountPrime", SUM, ROW, COUNT),
    "bcl_axis_root": ("CountDvd", "CountPrime", SUM, MUL, COUNT),
    "bcl_axis_ordinate": ("CountDvd", "CountPrime", SUM, ROW, "Smaller", MUL, COUNT),
    "bcl_floor": ("BOData", "BOScan", "BOTotal", SUM, ROW, "Within", MUL, COUNT),
    "bcl_ceiling": ("BOData", "BOScan", "BOTotal", ROW, "Within", MUL, COUNT),
    "bcl_bounds": ("Within", MUL, COUNT),
    "bcl_sample": ("BCnSample", "BORepeat", "BUCoeff", "BUMask", ROW, "Whole"),
    "bcl_small": ("BORepeat", "BPEven", "BUCoeff", "BUMask", "BVOutside", ROW, "Whole"),
    "bcl_marks": ("BCnMark", "BORepeat", "BUCoeff", "BUMask", "BVList", "BVOutside", ROW, "Whole"),
    "bcl_one": ("BClFlip", "BORepeat", "BUCoeff", "BUMask", "CountDvd", "CountPrime", "Whole", MUL),
    "BClFlip": (SUM, ROW, "Within", MUL, COUNT),
    "bcl_flip": ("BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW, "Whole", MUL, COUNT),
    "bcl_compare": ("CountPrime", SUM, "Whole", "Within", MUL, COUNT),
    "bcl_base": ("BClFlip", "BUCoeff", "BUMask", "CountDvd", "CountPrime", "Whole", MUL),
    "bcl_power": ("BODiv", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW, "Whole", MUL),
    "bcl_dilate_pos": (SUM, "Within", MUL, COUNT),
    "bcl_dilate": (SUM, "Whole", "Within", MUL, COUNT),
    "bcl_magnitudes": ("BOAgree", "BOData", "BSmSize"),
    "bcl_exact": ("BClLoss", "BOData", ROW, COUNT),
    "bcl_forced": ("BClLoss", "BNpFlip", "BNpPart", "BORepeat", "BOTotal", "BUCoeff", "BUMask", SUM,
                   ROW, "Whole", "Within", COUNT),
    "BClLoss": ("BOTotal", "BSmSize", SUM, COUNT),
    "BClOften": ("BClLoss", ROW, "Within", MUL, COUNT),
    "bcl_late": ("BClFlip", "BClLoss", "BCrSmall", "BOData", "BOScan", "BSmSize", SUM, ROW, "Within",
                 MUL, COUNT),
    "bcl_map": ("BOData", "BOScan", ROW, "Within", MUL, COUNT),
    "bcl_double": ("BOData", "BOTotal", ROW, "Within", MUL, COUNT),
    "bcl_pair": ("BClFlip", "BNpFlip", "BNpPart", "BOData", ROW, "Within", MUL, COUNT),
    "bcl_model": ("BClResult",),
    "bcl_often": ("BClFlip", "BClOften", "BUCoeff", "BUMask", SUM, ROW, "Whole", MUL, COUNT),
    "BClFraction": ("BClLoss", ROW, "Within", MUL, COUNT),
    "bcl_fraction": ("BClFlip", "BClFraction", "BORepeat", "BUCoeff", "BUMask", SUM, ROW, "Whole",
                     MUL, COUNT),
    "BClCheck": ("BCnMark", "BLongAt", "BVInsert"),
    "bcl_check": ("BClCheck", "BORepeat", "BUCoeff", "BUMask", "BUPoint", "BVOutside", ROW, "Whole"),
    "BClPair": ("BARead", "BClAt", "BClCheck", "BCnSample", "BORepeat", "BUCoeff", "BUFree",
                "BUIndependent", "BUMask", "BUPoint", "BVInsert", "CountDvd", "CountPrime", SUM, ROW,
                "Whole", COUNT),
    "bcl_both": ("BClPair", "BRootResult"),
    "BClResult": ("BClAt", "BClFlip", "BClLoss", "BClPair", "BCnMark", "BCnSample", "BNpFlip",
                  "BNpPart", "BOData", "BORepeat", "BOTotal", "BObResult", "BSmSize", "BUCoeff",
                  "BUMask", "BVList", "BVOutside", "CountDvd", "CountPrime", SUM, ROW, "Whole",
                  "Within", MUL, COUNT),
    "bcl_result": ("BClResult",),
    "bcl_return": ("BClResult",),
    "bcl_parts": ("BNpFlip", "BNpPart", "BOData", "BOTotal", "BSmSize", SUM),
    "bcl_save": ("BClFlip", "BOData", "BOTotal", "BSmSize", SUM, ROW, "Within", MUL, COUNT),
    "bcl_rise": ("Within", MUL, COUNT),
    "bcl_stop": ("BCrSmall", "BOData", "BOScan", SUM, ROW, "Within", MUL, COUNT),
    "bcl_witness": ("BMagCover", "BOData", "BOScan", SUM, ROW, "Within", MUL, COUNT),
    "bcl_short": ("Box", ROW, "Smaller", "Whole", MUL, COUNT),
    "bcl_zero": ("BUCoeff", "CountDvd", "CountPrime", SUM, ROW, "TurnRoot", "Whole", COUNT),
    "bcl_blank": ("BUCoeff", "BUMask", "CountDvd", "CountPrime", ROW, "Whole", COUNT),
    "bcl_ordinate": ("CountDvd", "CountPrime", SUM, ROW, "Smaller", "TurnRoot", MUL, COUNT),
    "bcl_circle": ("BCvRing", "CountPrime", "CountRead", "TurnRoot", "Within", MUL),
    "bcl_factor": ("CountDvd", "CountPrime", SUM, ROW, "SignedSquares", "TurnRoot", COUNT),
    "bcl_inert": ("CountDvd", "CountPrime", SUM, ROW, "TurnRoot", COUNT),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BOThin", "BOFades")
       for n in ("BClAt", "BClFlip", "BClLoss", "BClOften", "BClFraction", "bcl_at",
                 "bcl_select", "bcl_axis", "bcl_blank", "bcl_one", "bcl_base", "bcl_flip",
                 "bcl_save", "bcl_stop", "bcl_bounds", "bcl_late", "bcl_often", "bcl_fraction",
                 "bcl_witness", "bcl_small", "bcl_forced", "bcl_exact", "bcl_magnitudes")},
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BUAdvance")
       for n in ("bcl_sample", "bcl_marks", "bcl_check")},
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed oblong reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed oblong files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bcl_return", "bcl_model")}
DIRECT["bcl_return"] = ("polar_select", "bcl_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bcl_result without the bcl_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed oblong kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bob_result directly. Compare every inherited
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
