"""Audit signed growth through adjacent divisor cuts.

--build [BObModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-long/selection"))
import check_root as supplier
from check_root import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-oblong"
PREFIX = "BOb"
ENTRY, MODEL, RESULT = (NS + n for n in ("bob_return", "bob_model", "BObResult"))
LEDGER_KEY = "root_summary_sha256"
BSD_LEDGER = "5b5f8e457e1149e92182066b9a767451503e9fc4ed9c3fe865de1b154372da41"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bob_sum": ("blong_join", "bob_cell", "bob_ramp", "bob_read", "bob_shorten"),
    "bob_balance": ("bob_sum", "bob_valid"),
    "bob_small": ("bmag_small", "bo_layer", "bob_balance", "bob_limit", "bob_supply", "bob_valid",
                  "bu_reading"),
    "bob_bound": ("be_extent", "be_mono", "be_self", "bhc_assoc"),
    "bob_cancel": ("bhc_assoc",),
    "bob_cell": ("bcn_gap_scale", "bk_at_data", "blong_after", "bob_step"),
    "bob_fades": ("bo_replace", "bob_small", "bu_reading"),
    "bob_claim": ("bo_layer", "bob_fades", "bob_rank", "bob_supply", "bu_reading"),
    "bob_exact": ("bob_lower", "bob_prefix", "bob_preserve", "bob_recover"),
    "bob_depth": ("biv_prime", "bo_layer", "bo_layers", "bob_exact", "bob_preserve", "bu_reading",
                  "bu_start"),
    "bob_half": ("bb_middle_half", "be_drop", "bpo_diff", "bq_box_diff"),
    "bob_head": ("bmag_size_data", "bo_exists", "bo_layer", "bo_sum_data", "bob_sum", "bob_two",
                 "bob_valid", "bu_reading"),
    "bob_rank": ("bo_layer", "bob_head", "bob_valid", "bu_index", "bu_reading"),
    "bob_origin": ("bo_cases", "bob_read", "bob_shorten"),
    "bob_prefix": ("bob_origin", "bob_read_data", "bob_supply"),
    "bob_limit": ("bb_middle_after", "bb_middle_half", "bcn_gap_scale", "be_drop", "be_extent",
                  "be_plus", "be_self", "bhc_assoc", "bk_upper", "bmag_size_data", "bo_exists",
                  "bo_signed", "bo_sum_data", "bq_box_diff", "bq_box_mul", "whole_mul"),
    "bob_model": ("bob_return", "polar_closed", "polar_recover"),
    "bob_pivot": ("bob_weight",),
    "bob_cut": ("blong_after", "bo_prefix", "bob_read", "bob_shorten", "bob_spacing"),
    "bob_preserve": ("bob_cut", "bob_read_data", "bob_unique"),
    "bob_ramp": ("bk_next", "blong_raise", "blong_ramp", "bo_exists", "bo_sum_data", "bqr_scan"),
    "bob_shorten": ("ba_fold_move", "bds_harmonic_add", "be_mono", "be_pos", "bk_next", "bl_at_data",
                    "blong_after", "blong_empty_prefix", "bo_exists", "read_no_back"),
    "bob_read_data": ("bk_at_data", "bk_stride", "bo_exists", "bo_prefix", "bo_repeat_data",
                      "bo_signed", "bo_sum_data", "bpo_diff"),
    "bob_read": ("ba_fold_move", "bob_transpose"),
    "bob_supply": ("bob_read_data",),
    "bob_valid": ("bob_read_data", "bpo_diff", "whole_mul"),
    "bob_unique": ("bob_read_data",),
    "bob_spacing": ("bk_at_data", "bk_stride", "bo_prefix", "bo_sum_data"),
    "bob_recover": ("bk_at_data", "bl_before", "blong_after", "blong_peel", "bo_prefix", "bob_pivot",
                    "bob_read", "bob_read_data", "bob_shorten", "bob_spacing"),
    "bob_result": ("bob_balance", "bob_claim", "bob_depth", "bob_exact", "bob_fades", "bob_head",
                   "bob_rank", "bob_supply", "bob_unique", "bob_valid", "broot_result", "bu_mask"),
    "bob_return": ("bob_result", "polar_select", "broot_result"),
    "bob_step": ("be_self", "bk_at_data", "blong_after", "bo_box", "bob_bound", "bob_cancel",
                 "bob_divides", "bob_half", "bob_weight_exact", "whole_add", "whole_mul"),
    "bob_blank": ("bds_harmonic_add", "be_mono", "be_pos", "blong_empty_at", "bsp_compare"),
    "bob_transpose": ("bds_data", "bds_flip", "bds_fold", "be_mono", "be_pos", "be_skip", "bfs_keep",
                      "bk_at_data", "bk_same", "bk_sum", "bk_transfer", "bl_at_data", "blong_after",
                      "blong_test", "blong_trim", "bo_exists", "bo_sum_data", "bo_total_iff",
                      "bob_blank", "bqr_scan", "read_no_back"),
    "bob_two": ("bk_same", "bo_layer", "bo_second", "bo_sum_data", "bu_at", "bu_reading", "bu_start"),
    "bob_divides": ("bh_two", "cd_trans", "count_bound_antisymm"),
    "bob_weight_exact": ("be_mono", "bk_interpolate", "blong_after", "blong_excess",
                         "bob_weight_mix", "bob_weight_product", "bob_weight_quotient",
                         "bob_weight_split", "bob_weight_triangle", "cd_diff",
                         "count_bound_antisymm", "divisor_within"),
    "bob_weight": ("bob_weight_exact",),
    "bob_weight_mix": ("ba_triangle_double", "bob_weight_lower", "bp_grid", "bp_swap"),
    "bob_weight_quotient": ("bds_harmonic_add", "be_mono", "be_order", "be_skip"),
    "bob_weight_triangle": ("ba_ones", "ba_triangle_scan", "bk_next", "blong_after",
                            "blong_empty_prefix", "blong_excess", "bo_exists", "bo_next", "bo_start",
                            "bo_sum_data"),
    "bob_weight_lower": ("bp_grid",),
}
STATEMENTS = {
    "bob_sum": ("BCnGap", "BOData", "BOScan", "BOTotal", "BObEdge", "BSmSize", SUM, ROW, MUL, COUNT),
    "bob_balance": ("BCnGap", "BOData", "BOScan", "BOTotal", "BObEdge", "BSmSize", SUM, ROW, MUL,
                    COUNT),
    "bob_small": ("BORepeat", "BOThin", "BObSmall", "BUCoeff", "BUMask", ROW, "Whole"),
    "BObRead": ("BKAt", "BODiv", "BOScan", "BOTotal", SUM, MUL, COUNT),
    "BObEdge": ("BObRead", SUM, MUL),
    "BObSmall": ("BObEdge", "Box", ROW, "Within", MUL, COUNT),
    "bob_bound": ("Box", SUM, "Within", MUL, COUNT),
    "bob_cancel": (SUM, MUL, COUNT),
    "bob_cell": ("BCnGap", "BLAt", "BLongAfter", "BLongRamp", "BOData", "BSmSize", SUM, ROW,
                 "Within", MUL, COUNT),
    "bob_fades": ("BOFades", "BORepeat", "BObSmall", "BUCoeff", "BUMask", ROW, "Whole"),
    "bob_claim": ("BORepeat", "BObEdge", "BObSmall", "BUChain", "BUClaim", "BUCoeff", "BUMask",
                  "CountDvd", "CountPrime", SUM, ROW, "Whole", MUL),
    "bob_lower": (SUM, "Smaller", "Within"),
    "bob_exact": ("BOData", "BObMatch", ROW, "Within", COUNT),
    "bob_depth": ("BORepeat", "BObMatch", "BUCoeff", "BUMask", "CountPrime", ROW, "Whole"),
    "bob_half": ("BCnGap", "Box", SUM, ROW, "Whole", MUL, COUNT),
    "bob_head": ("BORepeat", "BObEdge", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, "Whole",
                 MUL),
    "bob_rank": ("BORepeat", "BObEdge", "BUChain", "BUCoeff", "BUIndependent", "BUMask", "CountDvd",
                 "CountPrime", SUM, "Whole", MUL),
    "bob_origin": ("BOData", "BObRead", SUM, ROW),
    "bob_prefix": ("BOData", "BObEdge", "BObRead", SUM, ROW, "Within", COUNT),
    "bob_limit": ("BCnGap", "BCrSmall", "BOData", "BOScan", "BOThin", "BOTotal", "BObEdge",
                  "BObSmall", "BSmSize", SUM, ROW, "Whole", MUL, COUNT),
    "bob_model": ("BObResult",),
    "bob_pivot": ("BKAt", "BLongAfter", SUM, ROW, MUL, COUNT),
    "BObMatch": ("BObEdge", ROW, "Within", COUNT),
    "bob_cut": ("BOData", "BObRead", SUM, ROW, "Within", COUNT),
    "bob_preserve": ("BOData", "BObMatch", ROW, "Within", COUNT),
    "bob_ramp": ("BLongRamp", "BOData", "BOScan", "BOTotal", SUM, ROW, "Within", COUNT),
    "bob_shorten": ("BLAt", "BLongAfter", "BOData", "BOScan", SUM, MUL, COUNT),
    "bob_read_data": ("BOData", "BObRead"),
    "bob_read": ("BLAt", "BLongAfter", "BOData", "BOScan", "BObRead", SUM, ROW, MUL, COUNT),
    "bob_supply": ("BOData", "BObEdge", ROW, COUNT),
    "bob_valid": ("BOData", "BObEdge", ROW, "Whole", COUNT),
    "bob_unique": ("BOData", "BObEdge", ROW, COUNT),
    "bob_spacing": ("BKAt", "BOData", ROW, COUNT),
    "bob_recover": ("BOData", "BObRead", SUM, ROW, MUL, COUNT),
    "BObResult": ("BCnGap", "BOData", "BOFades", "BORepeat", "BOScan", "BOTotal", "BObEdge",
                  "BObMatch", "BObSmall", "BRootResult", "BSmSize", "BUChain", "BUClaim", "BUCoeff",
                  "BUIndependent", "BUMask", "CountDvd", "CountPrime", SUM, ROW, "Whole", "Within",
                  MUL, COUNT),
    "bob_result": ("BObResult",),
    "bob_return": ("BObResult",),
    "bob_step": ("BCnGap", "BKAt", "BLongAfter", SUM, ROW, MUL, COUNT),
    "bob_blank": ("BKAt", "BLongAfter", SUM, ROW, "Within", MUL, COUNT),
    "bob_transpose": ("BKAt", "BLAt", "BLongAfter", "BOData", "BODiv", "BOScan", "BOTotal", SUM, ROW,
                      MUL, COUNT),
    "bob_two": ("BORepeat", "BOTotal", "BUCoeff", "BUMask", "CountDvd", "CountPrime", SUM, "Whole"),
    "bob_divides": ("CountDvd", SUM, ROW, "Within", MUL, COUNT),
    "bob_weight_exact": ("BKAt", "BLongAfter", "CountDvd", SUM, ROW, "Within", MUL, COUNT),
    "bob_weight": ("BKAt", "BLongAfter", SUM, ROW, "Within", MUL, COUNT),
    "bob_weight_mix": ("BCnT", SUM, MUL, COUNT),
    "bob_weight_product": (SUM, MUL, COUNT),
    "bob_weight_quotient": (SUM, ROW, "Within", MUL, COUNT),
    "bob_weight_split": (SUM, MUL, COUNT),
    "bob_weight_triangle": ("BCnT", "BLongAfter", "BOTotal", SUM, COUNT),
    "bob_weight_lower": (SUM,),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BOThin", "BOFades")
       for n in ("bob_weight_exact", "bob_cancel", "bob_step", "bob_transpose", "bob_balance",
                 "bob_exact", "bob_prefix", "bob_depth", "bob_head", "bob_unique",
                 "BObEdge", "BObMatch", "BObSmall")},
    **{n: CLAIMS + ("BUFree", "BUIndependent")
       for n in ("bob_limit", "bob_small", "bob_fades")},
    "bob_rank": CLAIMS + ("BOThin", "BOFades"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed root reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed root files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bob_return", "bob_model")}
DIRECT["bob_return"] = ("polar_select", "bob_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bob_result without the bob_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed root kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls broot_result directly. Compare every inherited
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
