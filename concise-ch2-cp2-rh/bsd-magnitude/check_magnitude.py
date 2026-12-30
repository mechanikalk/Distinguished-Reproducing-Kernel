"""Audit the magnitude of the original prime coefficients and the cost of cancellation.

--build [BMagModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-lifts"))
import check_lifts as supplier
from check_lifts import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-magnitude"
SAVED = ROOT / "verification/bsd-magnitude"
PREFIX = "BMag"
ENTRY, MODEL, RESULT = (NS + n for n in ("bmag_return", "bmag_model", "BMagResult"))
LEDGER_KEY = "lifts_summary_sha256"
BSD_LEDGER = "2ef5aaa3ad1cd8ba81b2bb17f78b612eb5d2dec4954afd600c4abca86f4d9f56"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bmag_bounds": ("divisor_within",),
    "bmag_clears": ("cd_trans",),
    "bmag_cover": ("ba_ones", "bds_harmonic_add", "be_mono", "be_order", "bhc_assoc", "bhc_signed",
                   "bmag_bounds", "bmag_clears", "bmag_lower", "bmag_ones", "bmag_pack", "bmag_pair",
                   "bmag_primes", "bmag_rule", "bmag_size_data", "bmag_unique", "bnp_count",
                   "bnp_part", "bp_odd_one", "bu_reading", "cd_diff", "cd_trans", "divisor_within"),
    "bmag_double": ("bhc_assoc",),
    "bmag_rise": ("be_mono", "be_order", "bhc_assoc"),
    "bmag_first": ("bds_harmonic_add", "be_mono", "be_pos", "bk_empty", "bk_next", "bo_exists"),
    "bmag_flat": ("bcn_range", "be_mono", "be_order", "biv_seen", "bk_upper", "bo_exists",
                  "bo_sum_data", "bsz_flat_mono"),
    "bmag_grow": ("bds_harmonic_add", "bp_grid"),
    "bmag_stop": ("bds_harmonic_add", "be_mono", "be_order", "be_skip", "read_no_back"),
    "bmag_residue": ("be_column_multiple", "bk_stride", "bp_even_add", "bp_odd_one",
                     "bp_odd_product", "bu_data", "bu_start", "count_move"),
    "bmag_alternate": ("be_column_pair", "bhc_assoc", "bu_data", "bu_start", "count_move"),
    "bmag_local": ("bmag_alternate", "bmag_residue", "bu_law", "bu_mask"),
    "bmag_model": ("bmag_return", "polar_closed", "polar_recover"),
    "bmag_obstruction": ("ba_ones", "biv_seen", "bmag_bounds", "bmag_clears", "bmag_double",
                         "bmag_grow", "bmag_ones", "bmag_rule", "bmag_start", "bmag_step",
                         "bmag_stop", "bnp_count", "bnp_part", "bo_exists", "count_common_multiple",
                         "divisor_within"),
    "bmag_large": ("bmag_cover", "bmag_obstruction", "bmag_size_data", "bu_reading"),
    "bmag_pack": ("bds_harmonic_add", "bfs_add", "bfs_keep", "bfs_neg", "biv_seen", "bk_empty",
                  "bk_next", "bk_sum", "bo_exists", "bqr_single", "read_no_back"),
    "bmag_pair": ("bhc_signed", "bmag_local", "bnp_power_prime", "bo_begin", "bp_even_neg",
                  "bp_odd_one", "bsp_factor", "bu_mask", "bu_reading", "bu_start", "bx_block_exists",
                  "bx_block_info", "cd_move", "cd_trans", "count_euclid", "count_prime_factor",
                  "row_count_descent", "whole_mul"),
    "bmag_lower": ("bp_even_neg", "divisor_within"),
    "bmag_primes": ("bcv_room", "bcv_saving", "bmag_lower", "bu_mask", "bu_reading", "bv_join",
                    "bv_keep", "bv_map", "read_no_back"),
    "bmag_result": ("blf_result", "bmag_flat", "bmag_large", "bmag_shift", "bmag_signs",
                    "bmag_size_data", "bmag_small", "bmag_together", "bu_reading"),
    "bmag_return": ("bmag_result", "polar_select", "blf_result"),
    "bmag_rule": ("bhc_assoc", "bnp_count", "bnp_part"),
    "bmag_ones": ("ba_ones", "bmag_rule", "count_move"),
    "bmag_shift": ("bb_middle_after", "bb_middle_half", "bcv_linear", "bds_harmonic_add",
                   "be_extent", "be_mono", "bhc_assoc", "bmag_size_data", "bo_exists", "bo_layer",
                   "bo_signed", "bpo_diff", "bsm_charge", "bu_data", "bu_law", "bu_mask",
                   "bwn_shift_price", "bwn_shift_rare", "bwn_shift_scan", "bwn_shift_term", "cd_add",
                   "cd_trans", "residue_exists"),
    "bmag_small": ("bmag_shift", "bo_start"),
    "bmag_part_data": ("bnp_count", "bnp_part", "count_move"),
    "bmag_part": ("bnp_part",),
    "bmag_parts": ("bmag_part", "bmag_size_data", "bnp_flip"),
    "bmag_signs": ("bin_thin", "bmag_flat", "bmag_part_data", "bmag_parts", "bnp_count", "bnp_flip",
                   "bsz_flat_add", "bsz_flat_thin"),
    "bmag_start": ("be_mono", "bhc_assoc", "biv_seen", "bmag_bounds", "bmag_clears", "bmag_first",
                   "bmag_rule", "bnp_count", "bnp_part", "bo_exists"),
    "bmag_step": ("bds_harmonic_block", "be_order", "bhc_assoc", "biv_seen", "bmag_rise",
                  "bmag_upper", "divisor_within"),
    "bmag_together": ("bb_middle_after", "bb_middle_half", "be_extent", "be_plus", "bk_sum",
                      "bmag_flat", "bmag_part_data", "bmag_parts", "bmag_signs", "bnp_count",
                      "bnp_flip", "bo_signed", "bo_sum_data"),
    "bmag_common": ("bf_count_cancel", "cd_trans", "count_prime_factor"),
    "bmag_unique": ("bb_square_root", "bhc_assoc", "bk_upper", "bmag_common", "cd_antisymm",
                    "cd_move", "count_bound_antisymm"),
    "bmag_upper": ("bds_harmonic_add", "be_mono", "be_order", "biv_seen", "bk_next", "bo_exists",
                   "bo_prefix"),
}
STATEMENTS = {
    "bmag_bounds": (ROW, "Within", MUL, COUNT),
    "bmag_clears": ("BACovers", "Within", MUL, COUNT),
    "BMagCover": ("BACovers", "BAOnes", "BNpPart", "BOScan", ROW, "Within", MUL, COUNT),
    "bmag_cover": ("BMagCover", "BSmSize", "BUCoeff", "BUMask", ROW, "Whole", COUNT),
    "bmag_double": (SUM, MUL, COUNT),
    "bmag_rise": (SUM, ROW, "Within", MUL, COUNT),
    "bmag_first": ("BOData", "BOScan", ROW, "Within", MUL, COUNT),
    "bmag_flat": ("BOData", "BOThin", "BSzFlat", ROW, COUNT),
    "BMagLead": (SUM, "Within", MUL),
    "bmag_grow": ("BMagLead", SUM, "Within", MUL, COUNT),
    "bmag_stop": ("BMagLead", SUM, ROW, "Within", COUNT),
    "bmag_residue": ("BPEven", "BUCoeff", "BULaw", "BULocal", "CountDvd", "CountPrime", POWER),
    "bmag_alternate": ("BUCoeff", "BULaw", "BULocal", "CountDvd", "CountPrime", SUM, ROW, MUL, POWER),
    "bmag_local": ("BPEven", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, ROW, "Whole", MUL,
                   POWER),
    "bmag_model": ("BMagResult",),
    "bmag_obstruction": ("BMagCover", "BOData", "BOScan", SUM, ROW, "Within", MUL, COUNT),
    "bmag_large": ("BSmSize", "BSzFlat", "BUCoeff", "BUMask", ROW, "Whole"),
    "bmag_pack": ("BOData", "BOScan", ROW, "Within", COUNT),
    "bmag_pair": ("BMagPair", "BPEven", "BUCoeff", "BUMask", "CountDvd", "CountPrime", ROW, "Whole",
                  COUNT),
    "bmag_lower": ("BOData", "BPEven", "BSmSize", ROW, "Within", COUNT),
    "bmag_primes": ("BPEven", "BUCoeff", "BUMask", "BVOutside", "CountDvd", ROW, "Whole"),
    "BMagResult": ("BCrSmall", "BLfResult", "BNpFlip", "BNpPart", "BORepeat", "BOThin", "BOTotal",
                   "BSmSize", "BSzFlat", "BUCoeff", "BUMask", "BWnShift", "Box", ROW, "Whole",
                   "Within", MUL, COUNT),
    "bmag_result": ("BMagResult",),
    "bmag_return": ("BMagResult",),
    "bmag_rule": ("BACovers", "BNpPart", "BOData", ROW, "Within", MUL, COUNT),
    "bmag_ones": ("BACovers", "BAOnes", "BNpPart", ROW, "Within", MUL, COUNT),
    "bmag_size_data": ("BOData", "BSmSize"),
    "bmag_shift": ("BORepeat", "BSmSize", "BUCoeff", "BUMask", "BWnShift", ROW, "Whole"),
    "bmag_small": ("BCrSmall", "BORepeat", "BSmSize", "BUCoeff", "BUMask", ROW, "Whole"),
    "bmag_part_data": ("BNpPart", "BOData"),
    "bmag_part": ("BNpPart", "BOData", SUM, ROW, COUNT),
    "bmag_parts": ("BNpFlip", "BNpPart", "BOData", "BSmSize", SUM, ROW, COUNT),
    "bmag_signs": ("BNpFlip", "BNpPart", "BOData", "BOThin", "BSmSize", "BSzFlat"),
    "BMagStage": ("BACovers", "BAOnes", "BMagLead", "BNpPart", "BOScan", ROW, "Within", MUL, COUNT),
    "bmag_start": ("BMagStage", "BOData", ROW, MUL, COUNT),
    "bmag_step": ("BOData", "BOScan", SUM, ROW, "Within", MUL, COUNT),
    "bmag_together": ("BNpFlip", "BNpPart", "BOData", "BOThin", "BOTotal", "BSmSize", "BSzFlat",
                      "Box", ROW, "Within", MUL, COUNT),
    "BMagPair": ("CountDvd", "CountPrime", ROW, MUL, COUNT),
    "bmag_common": ("BOData", "CountDvd", "CountPrime", ROW, MUL, COUNT),
    "bmag_unique": ("BMagPair", "BOData", ROW),
    "bmag_upper": ("BOData", "BOScan", SUM, ROW, "Within", MUL, COUNT),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BOThin", "BOFades")
       for n in ("bmag_shift", "bmag_small", "bmag_local", "bmag_unique", "bmag_primes",
                 "bmag_pair", "bmag_cover", "bmag_step", "bmag_obstruction", "bmag_large",
                 "bmag_parts")},
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BOFades")
       for n in ("bmag_flat", "bmag_signs", "bmag_together")},
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed lifts reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed lifts files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bmag_return", "bmag_model")}
DIRECT["bmag_return"] = ("polar_select", "bmag_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bmag_result without the bmag_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed lifts kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls blf_result directly. Compare every inherited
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
