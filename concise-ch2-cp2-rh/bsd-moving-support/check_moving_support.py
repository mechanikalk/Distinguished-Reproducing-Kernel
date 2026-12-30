"""Check the original signed totals on moving prime supports.

--build [BZbModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-four-columns"))
import check_four_columns as supplier
from check_four_columns import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-moving-support"
PREFIX = "BZb"
ENTRY, MODEL, RESULT = (NS + n for n in ("bzb_return", "bzb_model", "BZbResult"))
CORE_ENTRY = NS + "bzb_direct"
LEDGER_KEY = "four_columns_summary_sha256"
BSD_LEDGER = "80bc56080323702901df76892109a4a2c0634ff2a7dfd45906e8597324bd1429"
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
DIRECT = {
    "bzb_filter": ("bzb_restore", "byz_shift"),
    "bzb_diff": ("bzb_restore", "bsp_diff_total", "be_stride"),
    "bzb_walk_start": ("bzb_filter", "bfs_filter", "be_walk"),
    "bzb_walk": ("bzb_walk_start", "bzb_diff", "bfs_diff", "bge_walk"),
    "bzb_base": ("bfs_order", "be_prefix", "bzb_length_zero", "bzb_support"),
    "bzb_peel": ("count_prime_factor", "tally_strip"),
    "bzb_small": ("bzb_finite", "bzb_relax"),
    "bzb_large": ("bzb_walk", "bfs_step", "bfs_dup"),
    "bzb_above": ("bza_save", "bzb_large", "bzb_scale", "bzb_relax"),
    "bzb_fixed": ("bzb_base", "bzb_above", "bzb_small", "bzb_peel"),
    "bzb_uniform": ("bzb_fixed", "bzb_base", "bzb_relax"),
    "bzb_search": ("bhw_box", "bzb_same_scan"),
    "bzb_least": ("bzb_search", "count_common_multiple", "bfs_prefix"),
    "bzb_needed": ("bfs_inside_more", "bqr_scan"),
    "bzb_delete": ("bfs_inside_more", "bfs_totals", "bfs_add"),
    "bzb_sign": ("byn_orient", "byn_bound", "byn_sub"),
    "bzb_loss": ("bzb_sign", "bzb_needed", "bzb_delete"),
    "bzb_failure": ("bzb_least", "bzb_loss", "tally_exists"),
    "bzb_split": ("bfs_totals", "bfs_add", "byj_compare"),
    "bzb_outer": ("bsim_prefix", "bfs_stable"),
    "bzb_core": ("bzb_failure", "bzb_uniform", "bzb_split", "bzb_outer", "bsp_factor"),
    "bzb_direct": ("bzb_core", "polar_select", MEMBER),
    "bzb_outside": ("bzb_split", "be_after"),
    "bzb_cells": ("byy_local", "bo_prime", "bu_prime", "bv_first"),
    "bzb_together": ("bzb_core", "bzb_cells", "byy_rank", "byy_match", "byy_spectrum", "bv_witness"),
    "bzb_pole_pick": ("bsim_meet", "bsim_pole", "blf_clear"),
    "bzb_pole": ("bzb_pole_pick", "bzb_pole_read", "byy_short", "byy_local", "bzb_cells"),
    "bzb_no_common": ("bzb_pole", "bv_witness"),
    "bzb_same": ("bl_prime", "bl_cells", "bl_reproduce"),
    "bzb_rate": ("bcv_room", "bcv_saving", "bb_base_rate", "bb_rate"),
    "bzb_growth": ("bzb_rate", "bb_lower", "bb_lower_step", "bl_cut", "bb_factor"),
    "bzb_nonunit": ("bzb_growth", "bb_negligible", "bb_global", "bcv_first"),
    "bzb_window": ("bzb_nonunit", "bb_middle", "bzb_avoid", "bcv_class", "bl_cut", "bb_middle_half"),
    "bzb_jump_read": ("bl_cut", "bl_reproduce"),
    "bzb_jump": ("bzb_jump_read", "bl_shift", "bin_add"),
    "bzb_jump_low": ("bzb_growth", "bzb_jump_term", "bin_add", "bo_prime"),
    "bzb_joint": ("bzb_nonunit", "bzb_jump", "bzb_jump_low", "bzb_window", "bzb_uniform",
                  "bzb_unique", "bzb_same", "bzb_outside", "bzb_together", "bzb_no_common"),
    "bzb_return": ("bzb_direct", "bzb_joint", "bza_core", "bza_joint", MEMBER),
}
ROUTES = {
    "bzb_direct": ("polar_select", "bza_quartic", "bza_save", "bzb_restore", "bzb_walk", "bzb_fixed",
                   "bzb_uniform", "bzb_failure", "bzb_delete", "bzb_loss", "bzb_split", "bzb_outer"),
    "bzb_nonunit": ("bcv_saving", "bcv_room", "bb_lower_step", "bb_base_rate", "bl_cut",
                    "bb_global", "bb_negligible", "bcv_first"),
    "bzb_jump_low": ("bzb_rate", "bzb_jump_term", "bb_lower", "bo_prime"),
    "bzb_window": ("bb_middle", "bzb_rate", "bb_middle_after", "bzb_avoid", "bcv_gaps", "bcv_class"),
    "bzb_together": ("byy_rank", "byy_match", "byy_spectrum", "byy_local", "bzb_outer", "bzb_failure"),
    "bzb_no_common": ("bzb_pole_pick", "bsim_meet", "bzb_cells", "byy_short"),
}
STATEMENTS = {
    "BZbBand": ("BOTotal", "BEBox", "Within"),
    "BZbAt": ("BZbBand", "CountLength", MUL, "BFsKeep", "BFsInside"),
    "BZbUniform": ("BZbAt", "Within"),
    "BZbSplit": ("BOTotal", "BFsKeep", "BFsInside", SUM, "BEBox"),
    "BZbLeast": ("BOTotal", "BFsKeep", "BFsInside", "BEBox", "Smaller", MUL),
    "BZbLoss": ("CountPrime", "CountDvd", "BOTotal", "Smaller", SUM, MUL, "BEBox"),
    "BZbFailure": ("BZbLeast", "CountLength", "BZbLoss", "Smaller", "BEBox", "BOTotal"),
    "BZbStride": ("CountDvd", "BKAt", "BOTotal", "BFsKeep", "BFsInside", "Smaller", MUL),
    "BZbCore": ("BUCoeff", "BORepeat", "BZbUniform", "BZbLate", "BZbStride", "BZbSplit"),
    "BZbEvery": ("BOTotal", "BFsInside", "BFsKeep", "CountLength", "BEBox"),
    "BZbSome": ("BOTotal", "BFsInside", "BFsKeep", "CountLength", "BEBox"),
    "BZbMarks": ("BARead", "CountPrime", "CountDvd", "BKAt", "BOTotal", SUM, MUL),
    "bzb_cells": ("BUCoeff", "BORepeat", "BYyHit", "BARead", SUM),
    "bzb_together": ("BUIndependent", "BUCoeff", "BORepeat", "BVPick", "BYySub", "BZbMarks", "BZbLate"),
    "bzb_no_common": ("BUCoeff", "BORepeat", "BVPick", "BYySub", "BZbMarks"),
    "bzb_nonunit": ("BBGrowth", "BBNegligible", "BCrSmall", "BUCoeff", "BORepeat"),
    "BZbWindow": ("CountDvd", "BLWeight", "BLRest", "BLIndex", "Box", "BOTotal", "Within"),
    "bzb_window": ("BOFades", "BUCoeff", "BORepeat", "BZbWindow"),
    "bzb_jump": ("BUCoeff", "BORepeat", "BLWeight", "BLRest", "BInPass", "BODiv", "BOTotal"),
    "bzb_jump_low": ("BSpAvoid", "BInPass", "BODiv", "BLWeight", "CountPrime"),
    "BZbJoint": ("BBGrowth", "BBNegligible", "BCrSmall", "BZbWindow", "BInPass",
                 "BUIndependent", "BOFades", "BUCoeff", "BORepeat", "BZbSome", "BZbEvery", "BZbMarks"),
    "BZbResult": ("BZaResult", "BZbCore", "BZbJoint"),
    "bzb_return": ("BZbResult",),
    "bzb_model": ("BZbResult",),
}
NO_RANK = ("BUIndependent", "BUAdvance", "BUFree", "BUClaim", "BUStep", "BUBSD")
NO_TEST = NO_RANK + ("BOThin", "BOFades")
INDEPENDENT = {
    "BZbUniform": NO_TEST,
    "BZbSome": NO_TEST,
    "BZbEvery": NO_TEST,
    "BZbFailure": NO_TEST,
    "BZbMarks": NO_TEST + ("BYyHit",),
    "BZbWindow": NO_TEST,
    "bzb_direct": NO_RANK,
    "bzb_least": NO_TEST,
    "bzb_outer": NO_TEST,
    "bzb_cells": NO_TEST,
    "bzb_nonunit": NO_TEST + ("bb_growth", "bb_marks", "bb_layer", "BBMiddle"),
    "bzb_jump": NO_TEST,
    "bzb_jump_low": NO_TEST + ("bb_growth", "bb_marks", "bb_layer"),
    "bzb_window": NO_RANK + ("bb_layer", "bb_growth"),
    "bzb_together": ("BUBSD", "BUClaim", "BUStep", "bza_locked", "bzb_window"),
    "bzb_no_common": ("BUBSD", "BUClaim", "BUStep", "bzb_together"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed four_columns reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed four_columns files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bzb_core without the bzb_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed four_columns kernel")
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
