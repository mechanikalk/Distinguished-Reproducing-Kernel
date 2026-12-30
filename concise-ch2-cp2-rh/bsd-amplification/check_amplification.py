"""Audit the quotient bound and the prime weight in the actual signed readings.

--build [BAmModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-ordinates"))
import check_ordinates as supplier
from check_ordinates import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-amplification"
SAVED = ROOT / "verification/bsd-amplification"
PREFIX = "BAm"
ENTRY, MODEL, RESULT = (NS + n for n in ("bam_return", "bam_model", "BAmResult"))
LEDGER_KEY = "ordinates_summary_sha256"
BSD_LEDGER = "98c5183d3f4478058face43ec7ea0e838c65091b82ea977db6a51c9294a61eb4"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bam_return": ("polar_select", "bam_result", "bor_result"),
    "bam_model": ("bam_return", "polar_closed", "polar_recover"),
    "bam_result": ("bor_result", "bam_gain", "bam_cross", "bam_access", "bam_list",
                   "bam_reading", "bam_test", "bam_joint", "bcv_first", "bu_mask", "bv_empty"),
    "bam_joint": ("bor_direction", "bam_pair", "bv_forget", "bv_insert", "bam_list", "bam_test", "bo_more", "bu_more"),
    "bam_cap": ("bor_first_bound", "bor_stride_read", "ba_triangle_scan", "bwn_budget_floor", "be_plus"),
    "bam_gain": ("bam_cap", "ba_triangle", "bq_box_mul", "bhc_assoc"),
    "bam_cross": ("bor_error", "bq_box_diff", "bq_box_mul", "bwn_budget_pair", "bb_middle_half"),
    "bam_access": ("bam_gain", "bor_access", "bcv_first", "bo_more", "bds_bound"),
    "bam_fixed": ("bor_proportion", "be_order"),
    "bam_cell": ("bv_at_move", "residue_unique"),
    "bam_pair": ("bam_cell", "bam_fixed", "bv_join", "whole_neg"),
    "bam_coprime": ("cd_move",),
    "bam_gap": ("bv_null_diff", "bcv_null", "bp_even_count"),
    "bam_gap_two": ("bam_gap", "bam_coprime", "crt_product_dvd", "bq_box_diff", "divisor_within"),
    "bam_lift": ("bcv_null", "bv_null_diff", "residue_gap_dvd"),
    "bam_refine": ("bam_gap_two", "bam_lift", "count_crt", "bv_reduce", "bor_past", "bqr_room"),
    "bam_list": ("bam_refine", "bcu_reverse", "bv_at_move", "cd_trans", "cd_move"),
    "bam_column": ("be_column_pair", "bu_omit", "bv_power", "bu_start", "ba_triangle_scan"),
    "bam_square": ("bin_jump_iff", "factor_one"),
    "bam_reading": ("bam_column", "bam_square", "bgd_jump", "bk_same"),
    "bam_adjust": ("bor_bare", "bhc_assoc"),
    "bam_along": ("bcv_class", "bor_error", "bor_scale", "be_drop", "bb_middle_half"),
    "bam_test": ("bor_criterion", "bam_adjust", "bam_reading", "bam_along", "bcv_first", "bb_middle_half"),
}
STATEMENTS = {
    "BAmResult": ("BOrResult", "BAmReading", "BUCoeff", "BUMask", "BUFree", "BUIndependent",
                  "BVPick", "BVList", "BVInsert", "BVAt", "BVCell", "BVOutside", "BOrLoss",
                  "BORepeat", "BODiv", "BOFades", "BOTotal", "BAOnes", "BKAt", "Box",
                  "CongruentCount", "CountPrime", "CountDvd", "CountDivision", COUNT, ROW, MUL, SUM),
    "BAmReading": ("BGdJump", "BOTotal", SUM, MUL),
    "bam_cap": ("BOData", "BCrSmall", "CountDivision", "BAOnes", "BKAt", "Box", MUL),
    "bam_gain": ("BCrSmall", "CountDivision", "BKAt", "Box", "Within", MUL),
    "bam_cross": ("BCrSmall", "CountDivision", "BKAt", "Box", "Within", MUL, SUM),
    "bam_access": ("BUCoeff", "BORepeat", "BODiv", "BVList", "BOrLoss", "BKAt", "Box", "Within", MUL),
    "bam_fixed": ("Whole", "BVOutside", "BVAt", "Within", MUL, SUM),
    "bam_cell": ("CountPrime", "BVCell", "BVAt", "CountDivision", SUM),
    "bam_pair": ("BUPoint", "Whole", "BVOutside", "BVCell", "BOrLoss", "Within", MUL, SUM),
    "bam_coprime": ("CountCoprime", "CountPrime", "CountDvd"),
    "bam_gap": ("CountDvd", "BVNull", "CountPrime", SUM),
    "bam_gap_two": ("BVAt", "CountPrime", "Box", "Smaller", "Within", MUL, SUM),
    "bam_lift": ("CongruentCount", "CountPrime", "BVAt", "Smaller", "Within"),
    "bam_refine": ("CongruentCount", "CountPrime", "BVAt", "ZRational", "Smaller", "Within", "CountDvd", MUL),
    "bam_list": ("BVList", "CongruentCount", "CountPrime", "BVAt", "Smaller", "Within", "CountDvd", SUM, MUL),
    "bam_column": ("BULaw", "BULocal", "BUCoeff", "BORepeat", "CountPrime", "CountDvd", "BOTotal", "BAOnes", SUM, MUL),
    "bam_square": ("CountPrime", "BOData", "BGdJump", "BOTotal", ROW, MUL),
    "bam_reading": ("BULaw", "BUCoeff", "BORepeat", "CountPrime", "CountDvd", "BAmReading", "BOTotal", "BAOnes", SUM),
    "bam_adjust": ("BCrSmall", "BKAt", "BOrLoss", "Box", SUM, MUL),
    "bam_along": ("BCrSmall", "CongruentCount", "BKAt", "BOrLoss", "BOThin", "Box", MUL),
    "bam_test": ("BUCoeff", "BORepeat", "BVList", "CongruentCount", "BOFades", "BKAt", "BOrLoss", "BAmReading", "Box", MUL),
    "bam_joint": ("BUIndependent", "BUFree", "BVPick", "BVInsert", "BUPoint", "BVCell", "BVAt", "BVOutside",
                  "BOrLoss", "BUCoeff", "BORepeat", "CongruentCount", "BODiv", "BOFades", "BAmReading", "BKAt", "Box", MUL, SUM),
    "bam_result": ("BAmResult",),
    "bam_return": ("BAmResult",),
    "bam_model": ("BAmResult",),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BGdPath", "BOThin", "BOFades")
       for n in ("BAmReading", "bam_cap", "bam_gain", "bam_cross", "bam_access",
                 "bam_fixed", "bam_cell", "bam_pair", "bam_coprime", "bam_gap",
                 "bam_gap_two", "bam_lift", "bam_refine", "bam_list", "bam_column",
                 "bam_square", "bam_reading", "bam_adjust")},
    **{n: CLAIMS + ("BUFree", "BUIndependent", "bor_direction")
       for n in ("bam_along", "bam_test")},
    "bam_joint": CLAIMS,
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed ordinates reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed ordinates files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bam_return", "bam_model")}
DIRECT["bam_return"] = ("polar_select", "bam_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bam_result without the bam_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed ordinates kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bor_result directly. Compare every inherited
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
