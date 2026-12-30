"""Audit exact lifts of paired observations and the signed terminal contributions.

--build [BLfModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-simultaneous"))
import check_simultaneous as supplier
from check_simultaneous import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-lifts"
SAVED = ROOT / "verification/bsd-lifts"
PREFIX = "BLf"
ENTRY, MODEL, RESULT = (NS + n for n in ("blf_return", "blf_model", "BLfResult"))
LEDGER_KEY = "simultaneous_summary_sha256"
BSD_LEDGER = "82bf4366e1decd380bc0bb4a80180d150f102438ddd979b52209e30e3f64f39d"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "blf_cell": ("blf_chord", "blf_clear", "blf_trans", "bv_diff", "bv_equal"),
    "blf_cells": ("blf_cell", "blf_swap"),
    "blf_chord": ("bcu_quot", "bcu_quot_test", "blf_divide", "blf_slope", "bp_line_gap", "bpo_add",
                  "bpo_mul", "bpo_pair_ordinate", "bpo_sub", "bpo_whole"),
    "blf_trans": ("bv_add",),
    "blf_weight": ("bhc_assoc",),
    "blf_cut": ("bb_middle_half", "be_plus", "be_pos", "bk_at_data", "blf_edges", "blf_weight",
                "blf_whole", "bpo_diff", "whole_add", "whole_mul"),
    "blf_edges": ("bb_middle_after", "blf_head", "blf_tail"),
    "blf_unmarked": ("bv_cell_move",),
    "blf_escape": ("blf_unmarked", "bu_mask", "bv_avoid", "bv_join", "bv_keep", "bv_miss", "bv_seen",
                   "bv_witness", "count_common_multiple"),
    "blf_head": ("blf_head_window", "blf_tail_scale", "bo_exists", "bo_signed", "bo_sum_data",
                 "bpo_diff", "whole_add", "whole_mul"),
    "blf_head_window": ("be_both", "be_extent", "be_mono", "be_plus", "be_self", "bo_start",
                        "bq_box_mul", "bwn_chord"),
    "blf_last": ("bu_begin", "bu_closed", "bu_more"),
    "blf_inside": ("blf_last", "bsim_supply", "bv_forget"),
    "blf_joint": ("blf_escape", "blf_inside", "blf_lift", "bu_closed", "bv_forget"),
    "blf_lift": ("bcu_exchange", "bcu_reverse", "bcu_secant", "blf_cells", "blf_read", "bsim_meet",
                 "bu_nested", "bu_replace", "bu_span", "bv_apart", "count_common_multiple"),
    "blf_whole": ("bo_signed", "bo_sum_data", "bpo_diff", "whole_add", "whole_mul"),
    "blf_one": ("bo_forward", "bo_sum_data"),
    "blf_same": ("blf_one",),
    "blf_model": ("blf_return", "polar_closed", "polar_recover"),
    "blf_null": ("bhc_signed", "bp_odd_product", "whole_mul", "whole_square"),
    "blf_clear": ("bp_even_count", "bpo_add", "bpo_whole", "whole_mul"),
    "blf_mark": ("bv_cell_move",),
    "blf_read": ("blf_mark", "bv_scan"),
    "blf_result": ("blf_cut", "blf_joint", "blf_lift", "blf_trim", "bo_layer", "bsim_result",
                   "bu_reading", "bwn_shift"),
    "blf_return": ("blf_result", "polar_select", "bsim_result"),
    "blf_divide": ("blf_null", "bpo_invert", "bpo_multiple_mul"),
    "blf_slope": ("bcu_lines", "bpo_back", "bpo_either", "bpo_mul", "bpo_pair_ordinate", "bpo_sub",
                  "bsim_closed", "bsim_pole"),
    "blf_tail": ("bk_at_data", "blf_tail_scale", "blf_tail_window", "bo_exists", "bo_signed",
                 "bo_sum_data", "bor_balance", "bpo_diff", "whole_add", "whole_mul"),
    "blf_tail_scale": ("bb_middle_half", "be_both", "be_extent", "be_self", "bq_box_diff",
                       "bq_box_mul"),
    "blf_tail_window": ("be_extent", "be_mono", "bhc_assoc", "bwn_chord"),
    "blf_test": ("bb_middle_after", "bk_at_data", "blf_inside", "bo_layer", "bor_criterion",
                 "bu_reading", "bv_forget"),
    "blf_trim": ("bb_middle_after", "bb_middle_half", "be_plus", "bk_at_data", "blf_cut", "blf_same",
                 "blf_test", "bo_layer", "bq_box_diff", "bu_reading", "bwn_root", "bwn_root_le",
                 "bwn_shift", "whole_mul"),
}
STATEMENTS = {
    "blf_swap": ("BCuChord",),
    "blf_cell": ("BCuChord", "BPoAt", "BVCell", "CountPrime", SUM, ROW, "Whole"),
    "blf_cells": ("BCuChord", "BPoAt", "BVCell", "CountPrime", SUM, ROW, "Whole"),
    "blf_chord": ("BCuChord", "BPoAt", "BPoClear", "BVAt", "CountPrime", SUM, ROW, "Whole"),
    "blf_trans": ("BVAt", "CountPrime"),
    "blf_weight": (MUL, COUNT),
    "blf_cut": ("BKAt", "BLfMiddle", "BOData", "BWnRoot", "BWnShift", "Box", "CountDivision", SUM,
                ROW, "Whole", "Within", MUL, COUNT),
    "blf_edges": ("BKAt", "BLfPart", "BOData", "BWnShift", "Box", "CountDivision", SUM, ROW,
                  "Within", MUL, COUNT),
    "blf_unmarked": ("BOrLoss", "BVCell", SUM),
    "blf_escape": ("BQSeen", "BSimRange", "BUClosed", "BUMask", "BVCell", "BVLeft", "BVList",
                   "BVMarked", "CountDvd", "CountPrime", ROW, "Whole", "Within", MUL, COUNT),
    "BLfPart": ("BOScan", "BOTotal", SUM, MUL),
    "blf_head": ("BLfPart", "BOData", "BWnShift", "Box", "CountDivision", SUM, ROW, "Within", MUL,
                 COUNT),
    "blf_head_window": ("BOData", "BOScan", "BOTotal", "BWnShift", "Box", SUM, ROW, "Within", MUL,
                        COUNT),
    "blf_last": ("BUChain", "BUClosed", "BUFree", "BULive", "BUSpan", ROW),
    "blf_inside": ("BORepeat", "BSimRange", "BUCoeff", "BUMask", "BVPick", ROW, "Whole", "Within",
                   COUNT),
    "blf_joint": ("BORepeat", "BQSeen", "BSimRange", "BUCoeff", "BUFree", "BULive", "BUMask",
                  "BUPoint", "BUSpan", "BVCell", "BVInsert", "BVLeft", "BVList", "BVMarked",
                  "BVOutside", "BVPick", "CountDvd", "CountPrime", "CountRead", SUM, ROW, "Whole",
                  "Within", MUL, COUNT),
    "blf_lift": ("BUClosed", "BUFree", "BULive", "BUMask", "BUPoint", "BUSpan", "BVCell", "BVInsert",
                 "BVLeft", "BVOutside", "CountPrime", "CountRead", SUM, ROW, "Whole", "Within",
                 COUNT),
    "BLfMiddle": ("BLfPart", SUM, COUNT),
    "blf_whole": ("BLfPart", "BOData", "Whole", COUNT),
    "blf_one": ("BLfPart", "BOData", ROW),
    "blf_same": ("BLfMiddle", "BOData", ROW),
    "blf_model": ("BLfResult",),
    "blf_null": ("BPoMultiple", "BVNull", "CountPrime"),
    "blf_clear": ("BPoClear", "BVAt", "CountPrime", COUNT),
    "blf_mark": ("BVCell", "BVInsert", "BVMarked"),
    "blf_read": ("BVCell", "BVInsert", "BVLeft", "CountRead"),
    "BLfResult": ("BKAt", "BLfMiddle", "BOFades", "BORepeat", "BOrLoss", "BQSeen", "BSimRange",
                  "BSimResult", "BUClosed", "BUCoeff", "BUFree", "BULive", "BUMask", "BUPoint",
                  "BUSpan", "BVAt", "BVCell", "BVInsert", "BVLeft", "BVList", "BVMarked",
                  "BVOutside", "BVPick", "BWnRoot", "Box", "CountDivision", "CountDvd", "CountPrime",
                  "CountRead", SUM, ROW, "Whole", "Within", MUL, COUNT),
    "blf_result": ("BLfResult",),
    "blf_return": ("BLfResult",),
    "blf_divide": ("BPoAt", "BPoClear", "BVNull", "CountPrime", "ZRational", MUL),
    "blf_slope": ("BCuChord", "BPoAt", "BPoClear", "CountPrime", "Whole"),
    "blf_tail": ("BKAt", "BOData", "BOScan", "BOTotal", "BWnShift", "Box", "CountDivision", SUM, ROW,
                 "Within", MUL, COUNT),
    "blf_tail_scale": ("Box", "CountDivision", SUM, "Whole", "Within", MUL, COUNT),
    "blf_tail_window": ("BOData", "BOScan", "BOTotal", "BWnShift", "Box", SUM, ROW, "Within", MUL,
                        COUNT),
    "blf_test": ("BKAt", "BOFades", "BORepeat", "BOrLoss", "BSimRange", "BUCoeff", "BUMask", "BVAt",
                 "BVCell", "BVPick", "Box", "CountPrime", SUM, ROW, "Whole", "Within", MUL, COUNT),
    "blf_trim": ("BLfMiddle", "BOFades", "BORepeat", "BOrLoss", "BSimRange", "BUCoeff", "BUMask",
                 "BVAt", "BVCell", "BVPick", "BWnRoot", "Box", "CountPrime", SUM, ROW, "Whole",
                 "Within", MUL, COUNT),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BOThin", "BOFades")
       for n in ("blf_swap", "blf_cell", "blf_cells", "blf_chord", "blf_trans",
                 "blf_weight", "blf_cut", "blf_edges", "blf_unmarked", "blf_escape",
                 "BLfPart", "blf_head", "blf_head_window", "BLfMiddle", "blf_whole",
                 "blf_one", "blf_same", "blf_null", "blf_clear", "blf_mark", "blf_read",
                 "blf_divide", "blf_slope", "blf_tail", "blf_tail_scale", "blf_tail_window")},
    **{n: CLAIMS + ("BUIndependent", "BOThin", "BOFades")
       for n in ("blf_inside", "blf_last", "blf_joint", "blf_lift")},
    "blf_test": CLAIMS + ("BUIndependent",),
    "blf_trim": CLAIMS + ("BUIndependent",),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed simultaneous reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed simultaneous files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("blf_return", "blf_model")}
DIRECT["blf_return"] = ("polar_select", "blf_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse blf_result without the blf_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed simultaneous kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bsim_result directly. Compare every inherited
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
