"""Audit the signed totals and prime grids through a returned square.

--build [BQrModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-finite-support"))
import check_support as supplier
from check_support import points
from check_points import NS, fingerprints, require, sha

CACHE = ROOT / ".build/bsd-square-grids"
SAVED = ROOT / "verification/bsd-square-grids"
PREFIX = "BQr"
ENTRY, MODEL, RESULT = (NS + n for n in ("bqr_return", "bqr_model", "BQrResult"))
LEDGER_KEY = "support_summary_sha256"
BSD_LEDGER = "7d8a5224baef308dbfd85c5d00c11d051891ae94378b5f92211b21cd9e3ce8e4"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
POWER = NS.removesuffix("RH.") + "rpow_at"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bqr_return": ("polar_select", "bqr_result", "bfs_result"),
    "bqr_model": ("bqr_return", "polar_closed", "polar_recover"),
    "bqr_result": ("bfs_result", "bu_reading", "bu_mask", "bo_layer", "bsp_factor",
                   "bqr_marks", "bqr_collect", "bqr_cover", "rr_sign_square", "bqr_inside",
                   "bqr_weight", "bqr_rest",
                   "bqr_fold", "bqr_increment", "bqr_balance", "bqr_pass", "bfs_thin",
                   "bqr_bound", "bo_more", "bwn_shift", "bwn_chord", "bwn_square", "bqr_next"),
    "bqr_test": ("bsp_avoid_cases", "bsp_avoid_move"),
    "bqr_test_prime": ("bqr_fresh",),
    "bqr_cover": ("count_euclid",),
    "bqr_factor": ("bfs_inside_mul", "count_prime_induction"),
    "bqr_small": ("be_mono", "be_order"),
    "bqr_prime": ("count_prime_factor", "bqr_small"),
    "bqr_inner": ("bqr_small",),
    "bqr_unique": ("bqr_inner", "count_euclid", "bhc_prime"),
    "bqr_room": ("bb_middle_after", "count_common_multiple", "bv_witness", "bv_keep"),
    "bqr_scan": ("bo_next", "bo_start"),
    "bqr_inside": ("bqr_scan", "bqr_keep"),
    "bqr_outside": ("bqr_prime", "bqr_test_prime"),
    "bqr_weight": ("bqr_scan", "bqr_keep", "bqr_outside"),
    "bqr_rest": ("bqr_scan", "bqr_keep", "bqr_outside"),
    "bqr_collect": ("bqr_marks", "bqr_scan", "bqr_cover", "bqr_weight", "bqr_first", "bl_data"),
    "bqr_first": ("bk_zero", "bqr_scan", "bk_single", "bo_cases"),
    "bqr_marks": ("bqr_rank", "bqr_cover", "bqr_test_prime", "bqr_prime"),
    "bqr_rank": ("bqr_room", "bqr_cover", "bqr_test_prime", "bqr_prime", "bqr_miss",
                 "bgd_all", "bgd_one", "bgd_jump", "bv_pick", "bv_forget", "bl_reproduce",
                 "bl_prime", "bvi_view", "rr_sign_square"),
    "bqr_live": ("bqr_prime",),
    "bqr_single": ("bqh_back", "read_no_back"),
    "bqr_term": ("bqr_factor", "bqr_fresh", "bqr_inner", "bqr_unique", "bqr_live",
                 "bqr_single", "bl_cols", "bk_zero"),
    "bqr_fold": ("bqr_term", "bds_fold", "bfs_totals", "bfs_add", "bk_total_prefix"),
    "bqr_sum": ("bk_empty", "bk_next", "bp_grid"),
    "bqr_entry": ("bqr_prime", "bo_prime"),
    "bqr_increment": ("bqr_entry", "bqr_sum"),
    "bqr_balance_entry": ("bqr_prime", "bl_prime", "bl_reproduce"),
    "bqr_balance": ("bqr_balance_entry", "bqr_sum"),
    "bqr_at_point": ("bds_finite", "ba_lower", "ba_triangle_scan"),
    "bqr_at": ("bqr_at_point", "bk_interpolate", "residue_unique", "bq_box_mul", "be_plus"),
    "bqr_cost": ("bk_next", "be_plus", "bp_grid"),
    "bqr_budget": ("bqr_fold", "bsg_late_total", "bds_unit", "ba_triangle"),
    "bqr_sparse": ("bds_sparse", "bsp_rough_data", "bo_next"),
    "bqr_bound": ("bqr_at", "bqr_budget", "bqr_charge", "bqr_cost", "bqr_sparse", "be_drop"),
    "bqr_pass": ("bk_sum", "bk_transfer", "bfs_add", "bqr_test"),
    "bqr_next": ("bqr_rest", "bqr_bound", "bqr_cover", "bqr_pass", "bb_middle_half", "bq_box_diff", "be_plus"),
}
STATEMENTS = {
    "BQrResult": ("BFsResult", "BUCoeff", "BUMask", "BORepeat", "BUIndependent", "BGdPath",
                  "BVLeft", "CountRead", "BLWeight", "BLIndex", "RRReads",
                  "CountPrime", "CountDvd", "Within", "BFsKeep",
                  "BOTotal", "BOScan", "BLAt", "BAOnes", "BKAt", "BODiv", "BOFades",
                  "Box", COUNT, ROW, SUM, MUL),
    "BQrOuter": ("BSpAvoid", ROW),
    "bqr_first": ("CountPrime", "BLAt", "BFsKeep", "BOScan", "Within", SUM, ROW),
    "bqr_collect": ("BUIndependent", "BUCoeff", "BORepeat", "CountPrime", "Within",
                    "CountRead", "BLAt", "BVLeft", "BGdPath", "BLWeight", "BFsKeep", "BOScan", MUL),
    "bqr_marks": ("BUIndependent", "BORepeat", "BUCoeff", "BUMask", "BGdPath",
                  "CountRead", "BLWeight", "BVLeft", "Within", "CountPrime", "CountDvd", ROW, MUL),
    "bqr_inside": ("CountPrime", "Within", "CountDvd", "BFsInside", "BOTotal"),
    "bqr_weight": ("BQrOuter", "CountPrime", "Within", "BLAt", "BFsKeep"),
    "bqr_rest": ("BQrOuter", "CountPrime", "Within", "BFsKeep", "BOScan"),
    "bqr_cover": ("BACovers", "CountPrime", "CountDvd", "Within"),
    "bqr_prime": ("BQrOuter", "BACovers", "CountPrime", "Within", MUL),
    "bqr_rank": ("BUIndependent", "BORepeat", "BUCoeff", "BUMask", "BGdPath", "BQrOuter",
                 "CountRead", "BLWeight", "BVLeft", "BACovers", "Within", "CountDvd", ROW, MUL),
    "bqr_fold": ("BOTotal", "BFsInside", "BFsKeep", "BQrOuter", "BLAt", "BBFactors", SUM, MUL),
    "bqr_increment": ("BORepeat", "BLAt", "BQrOuter", "BAOnes", "BOScan", MUL, SUM),
    "bqr_balance": ("BLAt", "BQrOuter", "BLWeight", "BLIndex", SUM),
    "bqr_at": ("BKAt", "BAOnes", "BOThin", "Box", SUM, MUL),
    "bqr_budget": ("BAOnes", "BQrOuter", "BLAt", "Within", MUL),
    "bqr_sparse": ("BAOnes", "BQrOuter", "BACovers", "Within", MUL),
    "bqr_bound": ("BOThin", "BLAt", "BAOnes", "BQrOuter", "BACovers", "Within", "Box", MUL),
    "bqr_pass": ("BLAt", "BAOnes", "BQrOuter", "BKAt", "BOTotal", "BODiv", SUM),
    "bqr_next": ("BOThin", "BWnSquare", "BODiv", "BKAt", "BFsKeep",
                 "CountPrime", "Within", "Box", MUL),
}
RANK, TEST = supplier.RANK, supplier.TEST
CURVE, CLAIMS, GROWTH = supplier.CURVE, supplier.CLAIMS, supplier.GROWTH
INDEPENDENT = {
    **{n: RANK + GROWTH + ("BUCoeff", "BUBSD", "BGdTest", "BGdRank", "BViRead")
       for n in ("BQrOuter", "bqr_cover", "bqr_factor", "bqr_prime", "bqr_unique",
                 "bqr_term", "bqr_increment", "bqr_balance", "bqr_sparse", "bqr_pass",
                 "bqr_inside", "bqr_rest", "bqr_weight", "bqr_first")},
    **{n: RANK + ("BUCoeff", "BUBSD", "BUClaim", "BGdTest", "BGdRank", "BViRead")
       for n in ("bqr_fold", "bqr_budget", "bqr_at", "bqr_bound", "bqr_next")},
    "bqr_collect": CLAIMS + ("BOThin", "BOFades", "BViRead", "BGdRank"),
    "bqr_marks": CLAIMS + ("BOThin", "BOFades", "BViRead", "BGdRank"),
    "bqr_rank": CLAIMS + ("BOThin", "BOFades", "BViRead", "BGdRank"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed finite support reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed finite support files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bqr_return", "bqr_model")}
DIRECT["bqr_return"] = ("polar_select", "bqr_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bqr_result without the bqr_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed finite support kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bfs_result directly. Compare every inherited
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
