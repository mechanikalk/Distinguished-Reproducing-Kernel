"""Audit the prime contribution to the signed totals across divisor passes.

--build [BPgModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-shallow"))
import check_shallow as supplier
from check_shallow import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-prime-growth"
PREFIX = "BPg"
ENTRY, MODEL, RESULT = (NS + n for n in ("bpg_return", "bpg_model", "BPgResult"))
LEDGER_KEY = "shallow_summary_sha256"
BSD_LEDGER = "b70e022df4c5a68602a5410541648ddba66812f0dfc67acae5bff8f4049d32e2"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROUTES = {
    "bpg_div_add": ("bsp_diff_scan",),
    "bpg_scan_add": ("bk_sum",),
    "bpg_total_add": ("bo_sum_data", "bpg_scan_add"),
    "bpg_parts": ("bfs_add", "bfs_keep", "bfs_neg", "bo_exists", "bo_repeat_data", "bo_sum_data",
                  "bpg_div_add", "bpg_test", "bpg_total_add"),
    "bpg_balance": ("bo_layer", "bp_swap", "bpg_change", "bpg_parts"),
    "bpg_block": ("bfs_keep", "bfs_neg", "bpg_test", "bpg_unit"),
    "bpg_block_pos": ("bpg_pos",),
    "bpg_split": ("bfs_add", "bpg_test", "bpg_unit", "cd_trans"),
    "bpg_hit": ("be_pos", "bpg_block", "bpg_block_pos", "bsz_div_scan", "bsz_scan_zero", "cd_trans",
                "count_move", "divisor_within"),
    "bpg_bound_shift": ("bds_harmonic_add", "bk_upper", "bq_box_diff"),
    "bpg_cancel_bound": ("be_mono", "be_pos", "bpg_bound_shift"),
    "bpg_pass_change": ("bfs_keep", "bo_begin", "bo_more", "bo_prime", "bo_repeat_data",
                        "bpg_div_add", "bpg_test", "bpg_total_add", "bpg_unit"),
    "bpg_change": ("bfs_keep", "bk_same", "bk_unit", "bo_begin", "bo_exists", "bo_layer", "bo_more",
                   "bo_repeat_data", "bo_sum_data", "bpg_pass_change", "bpg_test"),
    "bpg_cancel": ("be_skip",),
    "bpg_cover_sum": ("bds_harmonic_add", "bk_empty", "bk_next", "bo_exists", "bp_grid"),
    "bpg_cover": ("bds_harmonic_add", "bp_grid", "bpg_cancel", "bpg_cover_sum"),
    "bpg_forced": ("bo_exists", "bo_layer", "bo_repeat_data", "bo_sum_data", "bpg_balance",
                   "bpg_cancel_bound", "bpg_growth", "bpg_unit"),
    "bpg_growth": ("be_order", "bo_repeat_data", "bpg_lift", "bpg_pos", "bpg_prefix", "bpg_unit",
                   "bsz_div_scan"),
    "bpg_lift_square": ("bds_harmonic_add", "be_both", "be_mono", "bp_square_gap", "bp_swap",
                        "bsz_flat_mono"),
    "bpg_lift": ("bds_harmonic_add", "be_mono", "be_skip", "bpg_lift_square"),
    "bpg_marks": ("bgd_jump", "bk_unit", "bo_layer", "bo_prime", "bsp_join", "bu_reading",
                  "bu_start", "bv_fit", "bv_join"),
    "bpg_model": ("bpg_return", "polar_closed", "polar_recover"),
    "bpg_prefix": ("ba_ones", "bds_harmonic_add", "bo_exists", "bo_repeat_data", "bp_grid",
                   "bpg_block", "bpg_cover", "bpg_div_add", "bpg_hit", "bpg_pos", "bpg_scan_add",
                   "bpg_sparse", "bpg_split", "bpg_unit", "bsp_rough_data", "bsz_div_scan"),
    "bpg_move": ("count_move",),
    "bpg_prime": ("bpg_move", "count_split"),
    "bpg_test": ("bpg_move", "bpg_prime", "cd_decide", "cd_move"),
    "bpg_unit": ("ba_ones", "bfs_keep", "bpg_test"),
    "bpg_pos": ("count_move",),
    "bpg_agree": ("bo_layer", "bpg_composite", "bpg_rest", "bpg_test", "bpg_witness", "bsp_factor",
                  "bu_mask", "bu_reading", "cd_antisymm", "cd_move"),
    "bpg_recover": ("bo_layer", "bo_recover", "bo_total_iff", "bpg_agree", "bu_at", "bu_mask",
                    "bu_reading", "bu_start", "cd_move"),
    "bpg_rest": ("bfs_keep", "bfs_neg", "bo_div_iff", "bo_repeat_data", "bo_total_iff", "bpg_test"),
    "bpg_composite": ("bpg_rest",),
    "bpg_result": ("bhq_result", "bk_unit", "bo_layer", "bo_more", "bo_replace", "bp_swap",
                   "bpg_balance", "bpg_forced", "bpg_growth", "bpg_marks", "bpg_recover", "bsp_join",
                   "bu_reading", "bu_start"),
    "bpg_return": ("bpg_result", "polar_select", "bhq_result"),
    "bpg_sparse_period": ("ba_ones", "bds_harmonic_add", "bds_mono", "bds_period", "be_mono",
                          "be_order", "bo_exists", "bsp_rough_data", "residue_exists"),
    "bpg_sparse": ("ba_ones", "bds_density", "bds_mono", "bk_same", "bk_upper", "bo_exists",
                   "bop_shrink", "bpg_sparse_period", "bpg_sparse_pick", "bsp_rough_data",
                   "cd_trans", "count_common_multiple"),
    "bpg_sparse_pick": ("ba_ones", "bds_mono", "be_extent", "be_pos", "be_self", "bhc_assoc",
                        "bhc_prime", "bo_box", "bo_exists", "bo_initial", "bop_density", "bop_grid",
                        "bq_box_mul", "bsp_avoid_unit", "bsp_rough_data", "bsp_rough_one",
                        "cd_decide", "cd_move", "cd_trans", "count_euclid", "count_move",
                        "count_prime_induction"),
    "bpg_pick": ("bsl_first", "bsl_prime", "bsp_avoid_unit", "bv_join", "bv_keep", "bv_witness",
                 "cd_move"),
    "bpg_witness": ("bk_unit", "bo_layer", "bpg_pick", "bsl_product", "bsp_factor", "bu_mask",
                    "bu_reading", "bu_start", "cd_trans", "count_euclid"),
}
STATEMENTS = {
    "bpg_div_add": ("BOData", "BODiv", SUM, ROW, COUNT),
    "bpg_scan_add": ("BOData", "BOScan", SUM, ROW, COUNT),
    "bpg_total_add": ("BOData", "BOTotal", SUM, ROW, COUNT),
    "BPgRest": ("BFsKeep", "BODiv", "BOTotal", "BPgPrime"),
    "bpg_parts": ("BFsKeep", "BOData", "BODiv", "BOTotal", "BPgPrime", "BPgRest", SUM, COUNT),
    "bpg_balance": ("BOData", "BODiv", "BORepeat", "BOTotal", "BPgRest", "BPgUnit", SUM, MUL, COUNT),
    "BPgBlock": ("BFsKeep", "BPgPrime", "BPgUnit"),
    "bpg_block": ("BOData", "BPgBlock", COUNT),
    "bpg_block_pos": ("BPgBlock", ROW, COUNT),
    "bpg_split": ("BPgBlock", "BPgUnit", "CountDvd", SUM, ROW, COUNT),
    "bpg_hit": ("BAOnes", "BODiv", "BPgBlock", "BSpRough", "CountDvd", "CountPrime", SUM, ROW,
                "Within", COUNT),
    "bpg_bound_shift": ("Box", SUM, "Within"),
    "bpg_cancel_bound": ("BOThin", "BOTotal", SUM, ROW, "Within", MUL, COUNT),
    "bpg_pass_change": ("BFsKeep", "BOData", "BODiv", "BOTotal", "BPgPrime", "BPgUnit", SUM, COUNT),
    "bpg_change": ("BFsKeep", "BOData", "BODiv", "BORepeat", "BOTotal", "BPgPrime", "BPgUnit", SUM,
                   MUL, COUNT),
    "bpg_cancel": (SUM, "Within"),
    "bpg_cover_sum": ("BOData", "BOScan", SUM, ROW, "Within", COUNT),
    "bpg_cover": ("BOData", "BOScan", SUM, ROW, "Within", MUL, COUNT),
    "bpg_forced": ("BOData", "BODiv", "BORepeat", "BOThin", "BPgRest", SUM, ROW, "Within", MUL,
                   COUNT),
    "bpg_growth": ("BODiv", "BOTotal", "BPgUnit", ROW, "Within", MUL, COUNT),
    "bpg_lift_square": ("BOData", "BOScan", "BOTotal", SUM, ROW, "Within", MUL, COUNT),
    "bpg_lift": ("BOData", "BOScan", "BOTotal", ROW, "Within", MUL, COUNT),
    "bpg_marks": ("BGdJump", "BORepeat", "BOTotal", "BPgPrime", "BUCoeff", "BUMask", "BVList",
                  "BVTally", SUM, ROW, "Whole", COUNT),
    "bpg_model": ("BPgResult",),
    "bpg_prefix": ("BODiv", "BOScan", "BPgUnit", SUM, ROW, "Within", MUL, COUNT),
    "BPgPrime": ("CountDvd", "CountPrime"),
    "BPgUnit": ("BAOnes", "BFsKeep", "BPgPrime"),
    "bpg_move": ("CountPrime", ROW),
    "bpg_prime": ("BFsTest", "CountPrime"),
    "bpg_test": ("BFsTest", "BPgPrime", COUNT),
    "bpg_unit": ("BOData", "BPgUnit", COUNT),
    "bpg_pos": ("BAOnes", "BFsKeep", ROW, COUNT),
    "bpg_agree": ("BOAgree", "BORepeat", "BPgRest", "BUCoeff", "BUMask", ROW, "Whole", COUNT),
    "bpg_recover": ("BOAgree", "BORepeat", "BPgRest", "BUCoeff", "BUMask", ROW, "Whole", COUNT),
    "bpg_rest": ("BOAgree", "BOData", "BPgPrime", "BPgRest", ROW, COUNT),
    "bpg_composite": ("BOAgree", "BOData", "BPgRest", ROW, MUL, COUNT),
    "BPgResult": ("BGdJump", "BHqResult", "BOAgree", "BODiv", "BOFades", "BORepeat", "BOTotal",
                  "BPgPrime", "BPgRest", "BPgUnit", "BUCoeff", "BUMask", "BVList", "BVTally", SUM,
                  ROW, "Whole", "Within", MUL, COUNT),
    "bpg_result": ("BPgResult",),
    "bpg_return": ("BPgResult",),
    "bpg_sparse_period": ("BAOnes", "BOScan", "BSpRough", SUM, ROW, "Within", MUL, COUNT),
    "bpg_sparse": ("BAOnes", "BOScan", "BSpRough", "CountDvd", "CountPrime", SUM, ROW, "Within", MUL,
                   COUNT),
    "bpg_sparse_pick": ("BAOnes", "BOScan", "BSpAvoid", "BSpRough", "Box", "CountDvd", "CountPrime",
                        ROW, MUL, COUNT),
    "bpg_pick": ("BORepeat", "BSpAvoid", "BUCoeff", "BUMask", ROW, "Whole", COUNT),
    "bpg_witness": ("BORepeat", "BUCoeff", "BUMask", "CountDvd", "CountPrime", ROW, "Whole", MUL,
                    COUNT),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: CLAIMS + ("BUFree", "BUChain", "BUIndependent", "BUAdvance", "BVList",
                     "BVPick", "BOThin", "BOFades", "BUCoeff", "BUMask", "BUPoint")
       for n in ("BPgPrime", "BPgUnit", "BPgRest", "BPgBlock", "bpg_prefix", "bpg_growth",
                 "bpg_pass_change", "bpg_change", "bpg_balance")},
    **{n: CLAIMS + ("BUFree", "BUIndependent", "BUAdvance", "BVPick", "BOThin", "BOFades")
       for n in ("bpg_rest", "bpg_witness", "bpg_agree", "bpg_recover")},
    "bpg_marks": CLAIMS + ("BUFree", "BUIndependent", "BUAdvance", "BVPick", "BOThin", "BOFades"),
    "bpg_forced": CLAIMS + ("BUFree", "BUChain", "BUIndependent", "BUAdvance", "BUPoint",
                            "BVList", "BVPick", "BUCoeff", "BUMask", "BOFades"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed shallow reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed shallow files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bpg_return", "bpg_model")}
DIRECT["bpg_return"] = ("polar_select", "bpg_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bpg_result without the bpg_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed shallow kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bhq_result directly. Compare every inherited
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
