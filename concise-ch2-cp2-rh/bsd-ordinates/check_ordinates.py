"""Audit both grid readings against the signed totals on the same equation.

--build [BOrModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-remainders"))
import check_remainders as supplier
from check_remainders import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-ordinates"
SAVED = ROOT / "verification/bsd-ordinates"
PREFIX = "BOr"
ENTRY, MODEL, RESULT = (NS + n for n in ("bor_return", "bor_model", "BOrResult"))
LEDGER_KEY = "remainders_summary_sha256"
BSD_LEDGER = "8aec53868f04e838cd510215f97c5d8eb0bd64cb400b64cba55976d28e524c01"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bor_return": ("polar_select", "bor_result", "brm_result"),
    "bor_model": ("bor_return", "polar_closed", "polar_recover"),
    "bor_result": ("brm_result", "bor_criterion", "bor_access", "bor_direction", "bor_bare", "bcv_first", "bo_more", "bv_empty"),
    "bor_rise": ("bp_swap",),
    "bor_factor": ("whole_square", "divisor_within", "bhc_assoc"),
    "bor_prime": ("count_prime_factor", "bp_odd_one", "cd_diff"),
    "bor_offset": ("bor_prime", "bor_factor", "bpo_diff"),
    "bor_hit": ("bu_error", "bv_mul", "bv_null_diff"),
    "bor_supply": ("bu_mask", "count_common_multiple", "bor_rise", "bor_offset", "bv_reduce", "bq_grid", "bor_hit"),
    "bor_past": ("bor_rise",),
    "bor_avoid": ("bor_past", "bv_separate"),
    "bor_loss": ("bq_grid", "ba_take", "bo_prime_step", "bgd_jump"),
    "bor_access": ("bor_avoid", "bor_supply", "bor_loss", "bsp_marked"),
    "bor_balance": ("bk_interpolate", "residue_unique", "bp_swap"),
    "bor_error": ("bor_balance", "bq_box_mul"),
    "bor_window": ("bds_harmonic_add", "be_both"),
    "bor_scale": ("bor_window", "be_drop", "bq_box_mul"),
    "bor_forward": ("bor_error", "bor_scale", "bq_box_diff", "bb_middle_half"),
    "bor_backward": ("bor_error", "bor_scale", "be_plus", "be_drop", "bb_middle_half"),
    "bor_criterion": ("bo_replace", "bcv_first", "bor_forward", "bor_backward", "bor_access"),
    "bor_first_bound": ("bds_finite", "be_mono"),
    "bor_stride_read": ("bk_interpolate", "bk_stride", "ba_fold_move"),
    "bor_late": ("bor_first_bound", "bor_stride_read", "ba_triangle_scan", "be_order", "be_plus"),
    "bor_bare": ("bor_late", "ba_triangle"),
    "bor_cells": ("bv_diff", "bv_unique", "bv_cell_same"),
    "bor_signs": ("bor_cells", "ba_remove", "bv_loss", "ba_cells", "bcu_reverse"),
    "bor_proportion": ("bgd_range", "bgd_equal", "bv_mul"),
    "bor_range": ("bor_proportion", "count_common_multiple"),
    "bor_pair": ("bor_range", "bor_signs", "bor_loss", "bsp_marked", "bv_avoid", "bv_hit"),
    "bor_direction": ("bpo_relative", "bu_advance", "bpo_witness", "bv_pick", "bv_forget", "bpo_tangent_scale", "bor_pair", "bu_more"),
}
STATEMENTS = {
    "BOrResult": ("BRmResult", "BUCoeff", "BUMask", "BUIndependent", "BUFree", "BORepeat", "BODiv", "BOFades", "BVList", "BVPick", "BVCell", "BVOutside", "BUPoint", "BOrLoss", "BKAt", "Within", "Box", COUNT, ROW, SUM, MUL),
    "BOrLoss": ("BQSeen", "BVLeft", "BGdJump", "BODiv", "BOTotal", "CountRead", "CountDivision", "CountPrime", "CountDvd", "Smaller", ROW, SUM, MUL),
    "bor_rise": ("Whole", "Within", COUNT, SUM),
    "bor_factor": ("Whole", "Within", COUNT, SUM, MUL),
    "bor_prime": ("CountPrime", "CountDvd", MUL),
    "bor_offset": ("Whole", "CountPrime", "CountDvd", "BUError", "BVNull"),
    "bor_hit": ("BUError", "BVNull", "BVCell", "BUHit"),
    "bor_supply": ("BUMask", "BUHit", "BQCell", "CountDivision", "CountPrime", "Within"),
    "bor_past": ("ZRational", "Within", ROW),
    "bor_avoid": ("BVList", "BVOutside", "BQCell", "BVMarked"),
    "bor_loss": ("BSpColumn", "BVLeft", "BOrLoss"),
    "bor_access": ("BORepeat", "BUCoeff", "BVList", "BOrLoss", "Within"),
    "bor_balance": ("BOData", "BOScan", "BOTotal", "CountDivision", "BKAt", SUM, MUL),
    "bor_error": ("BCrSmall", "BKAt", "BOTotal", "Box", "Within", SUM, MUL),
    "bor_window": ("CountDivision", "Within", MUL),
    "bor_scale": ("CountDivision", "Box", MUL),
    "bor_forward": ("BOThin", "BCrSmall", "CountDivision", "BKAt", "Box", MUL),
    "bor_backward": ("BOThin", "BCrSmall", "BOrLoss", "BKAt", "Box", MUL),
    "bor_criterion": ("BUCoeff", "BORepeat", "BVList", "BOFades", "BOrLoss", "BKAt", "CountDivision", "Within", "Box", MUL),
    "bor_first_bound": ("BCrSmall", "BOScan", "Within", "Box"),
    "bor_stride_read": ("BKStride", "BOScan", "CountDivision"),
    "bor_late": ("BCrSmall", "BKAt", "BAOnes", "Within", "Box"),
    "bor_bare": ("BCrSmall", "BOrLoss", "BKAt", "Within", "Box"),
    "bor_cells": ("BVCell", "CountDivision", "BVAt", SUM),
    "bor_signs": ("BVList", "BUPoint", "BVCell", "BVOutside", "BARead", "BVInsert", "CountDivision", SUM),
    "bor_proportion": ("BVOutside", "BVAt", "Whole", "Within", MUL, SUM),
    "bor_range": ("BVOutside", "BVAt", "Whole", "Within"),
    "bor_pair": ("BUCoeff", "BORepeat", "BVList", "BVFresh", "BVOutside", "BVCell", "BOrLoss", "Within"),
    "bor_direction": ("BUIndependent", "BUCoeff", "BORepeat", "BVPick", "BUFree", "BUPoint", "BVOutside", "BVCell", "BOrLoss", "Within", SUM),
    "bor_result": ("BOrResult",),
    "bor_return": ("BOrResult",),
    "bor_model": ("BOrResult",),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BGdPath", "BOThin", "BOFades")
       for n in ("BOrLoss", "bor_rise", "bor_factor", "bor_prime", "bor_offset", "bor_hit",
                 "bor_supply", "bor_past", "bor_avoid", "bor_loss", "bor_access", "bor_balance",
                 "bor_error", "bor_window", "bor_scale", "bor_first_bound", "bor_stride_read",
                 "bor_late", "bor_bare", "bor_cells", "bor_signs", "bor_proportion", "bor_range",
                 "bor_pair")},
    **{n: CLAIMS + ("BUFree", "BUIndependent", "bor_direction")
       for n in ("bor_criterion", "bor_forward", "bor_backward")},
    "bor_direction": CLAIMS + ("BOThin", "BOFades", "bor_criterion"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed remainders reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed remainders files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bor_return", "bor_model")}
DIRECT["bor_return"] = ("polar_select", "bor_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bor_result without the bor_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed remainders kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls brm_result directly. Compare every inherited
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
