"""Check the original signed totals on polynomially bounded prime supports.

--build [BZcModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gc
import gzip
import json
from pathlib import Path
import sys

# Each preceding package checks its immediate predecessor, including the old evidence.
sys.setrecursionlimit(max(sys.getrecursionlimit(), 3000))
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-moving-support"))
import check_moving_support as supplier
from check_moving_support import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-polynomial-support"
PREFIX = "BZc"
ENTRY, MODEL, RESULT = (NS + n for n in ("bzc_return", "bzc_model", "BZcResult"))
CORE_ENTRY = NS + "bzc_direct"
LEDGER_KEY = "moving_support_summary_sha256"
BSD_LEDGER = "2298285564b6da95d9932540fecf7bc83fc5244b803cb81d546b4271d0afd395"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
MEMBER = NS.removesuffix("RH.") + "hs_member_rule"


def qualified(name):
    return name if "." in name else NS + name


STATE = NS.removesuffix("RH.")
POWER = STATE + "rpow_at"
DIRECT = {
    "bzc_delay": ("bmo_mono", "bmo_mul", STATE + "rpow_product", "bq_box_mul"),
    "bzc_stride": ("bzc_delay", "bzc_empty", "bcr_quot"),
    "bzc_filter": ("row_count_descent", "bzc_three", "bzc_stride", "be_square_pair", "be_scan"),
    "bzc_diff": ("row_count_descent", "bzc_three", "bzc_stride", "bsp_diff_scan"),
    "bzc_walk_start": ("bzc_filter", "bfs_filter", "be_walk", "bzc_move"),
    "bzc_walk": ("bzc_walk_start", "bzc_diff", "bge_walk", "bsp_cut_div", "bfs_column"),
    "bzc_primes": ("bza_quartic", "bzc_prime_read", "count_common_multiple"),
    "bzc_collect": ("bzc_walk", "bzc_primes", "count_prime_induction", "count_common_multiple",
                    "bzc_unit", "bfs_dup", "bfs_stable", "bfs_step", STATE + "rpow_product"),
    "bzc_end": ("bzc_end_row", "bmo_order", "be_plus"),
    "bzc_rough": ("bzc_strip",),
    "bzc_uniform": ("bzc_collect", "bzc_end", "bzc_rough", "bzc_move"),
    "bzc_local": ("bl_last", "bl_take", "row_count_descent", "bqr_scan"),
    "bzc_shared": ("bzc_local",),
    "bzc_cut": ("bl_cut", "bl_reproduce"),
    "bzc_middle": ("bzc_cut", "bzb_split"),
    "bzc_compare": ("bzc_middle", "bzc_shared", "bzc_local"),
    "bzc_moment": ("bzb_jump_low", "bzb_jump", "bzb_nonunit", "bzb_avoid", "bb_middle_after"),
    "bzc_test": ("bzc_identify", "bzc_moment", "bzc_power", "bzb_split", "bcv_class"),
    "bzc_tests": ("bzc_test", "bzc_compare", "bzb_nonunit", "bkr_small", "bcr_down", "bsl_layer"),
    "bzc_least": ("bzc_rough", "bzb_same_scan"),
    "bzc_failure": ("bzb_least", "bzc_least", "bzb_loss", "bzc_loss", "bzc_clean"),
    "bzc_core": ("bzc_uniform", "bzc_tests", "bzc_failure", "bzc_moment", "bzc_compare"),
    "bzc_direct": ("polar_select", "bzc_core", MEMBER),
    "bzc_edge": ("bk_single", "bzc_side"),
    "bzc_joint": ("bzb_together", "bzc_core", "bzc_edge", "byy_rank", "bzb_cells", "bv_witness"),
    "bzc_return": ("bzc_direct", "bzc_joint", "bzb_core", "bzb_joint", MEMBER),
}
ROUTES = {
    "bzc_direct": ("polar_select", "bza_quartic", "bzc_collect", "bzc_end", "bzc_shared", "bzc_loss",
                   "bzc_identify", "bzc_moment", "bzc_test", "bcv_class", "bzc_strip"),
    "bzc_uniform": ("bzc_filter", "bzc_diff", "bzc_delay", "bzc_primes", "bzc_unit", "bzc_end_row"),
    "bzc_tests": ("bl_cut", "bzc_local", "bzc_middle", "bzb_jump_low", "bzb_nonunit", "bsl_layer"),
    "bzc_joint": ("bzc_positive", "bzc_side", "bzc_edge", "byy_match", "byy_rank", "bzc_failure"),
}
STATEMENTS = {
    "BZcSize": ("Box", POWER, MUL, "Within"),
    "BZcBand": ("BOScan", "BZcSize"),
    "BZcPrime": ("Box", "BZcSafe", MUL),
    "BZcCost": ("BZcBand", "BFsInside", "BFsKeep", POWER, "Within"),
    "BZcUniform": ("BFsInside", "BFsKeep", "BSpAvoid", "BSpRough", POWER, "BOTotal", "BEBox"),
    "BZcMoment": (ROW, "BSpAvoid", "BLWeight", "BODiv", "BInPass", "CountPrime", MUL, SUM, "Within"),
    "BZcMiddle": ("BLWeight", "BFsKeep", "BFsInside", "BOTotal", "BZcChange"),
    "BZcChange": ("BOScan", "BLWeight", "BLRest", "BFsInside", "BFsKeep", SUM),
    "BZcTest": ("BZcMoment", "BZcChange", "BSpAvoid", "BFsInside", POWER, "Within", "BEBox"),
    "BZcFailure": ("BZbLeast", "BSpRough", "BSpAvoid", "BZbLoss", "BOTotal", POWER, "Smaller", "BEBox"),
    "BZcLate": ("BSpRough", "BOTotal", "BZcFailure", "BEBox"),
    "BZcEdge": ("BZbLoss", "BKAt", "BARead", "BOTotal", "CountPrime", SUM, MUL, "Smaller"),
    "BZcCore": ("BUCoeff", "BORepeat", "BZcUniform", "BZcLate", "BZcMoment", "BZcMiddle", "BOFades", "BZcTest"),
    "BZcJoint": ("BUCoeff", "BORepeat", "BVPick", "BYySub", "BUIndependent", "BOFades", "BZbMarks",
                 "BZcEdge", "BZcUniform", "BZcLate", "BZcTest"),
    "BZcResult": ("BZbResult", "BZcCore", "BZcJoint"),
    "bzc_return": ("BZcResult",),
    "bzc_model": ("BZcResult",),
}
NO_RANK = ("BUIndependent", "BUAdvance", "BUFree", "BUClaim", "BUStep", "BUBSD")
NO_TEST = NO_RANK + ("BOFades", "BOThin")
INDEPENDENT = {
    **{key: NO_TEST for key in ("BZcCost", "BZcUniform", "BZcMoment", "BZcChange", "BZcTest",
                               "BZcFailure", "BZcEdge", "bzc_collect", "bzc_uniform", "bzc_local", "bzc_moment", "bzc_edge")},
    # bzb_delete and bzb_split use the paired bfs_totals declaration,
    # whose second component mentions BOThin. Neither proof assumes it.
    "bzc_compare": NO_RANK + ("BOFades",),
    "bzc_failure": NO_RANK + ("BOFades",),
    "bzc_direct": NO_RANK,
    "bzc_tests": NO_RANK + ("bb_layer", "bb_growth"),
    "bzc_joint": ("BUBSD", "BUClaim", "BUStep", "bza_locked"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed moving_support reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed moving_support files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bzc_core without the bzc_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed moving_support kernel")
    rows, proofs, *_ = json.loads(raw)
    # Retain the predecessor's proof content and replace its three wrappers.
    pinned = {row[0]: row for row in rows}
    statements = {row[0]: row for row in proofs}
    wrappers = {supplier.ENTRY, supplier.MODEL, supplier.CORE_ENTRY}
    for table, previous in ((data, pinned), (records, statements)):
        require(previous.keys() - table.keys() == wrappers, "Changed inherited closure")
        for name in previous.keys() - wrappers:
            require(table[name] == previous[name], "Changed inherited declaration " + name)
    # Run the predecessor's direct-use checks on its actual entry, never
    # inserting pinned declarations into the fresh kernel's proof graph.
    # Each pinned JSON tree is acyclic and remains live until the nested
    # comparisons return. Avoid repeatedly tracing all previous trees.
    enabled = gc.isenabled()
    try:
        gc.disable()
        supplier.check_predecessors(pinned, statements)
    finally:
        if enabled:
            gc.enable()


if __name__ == "__main__":
    points.main(BRANCH)
