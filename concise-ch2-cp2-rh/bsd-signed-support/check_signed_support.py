"""Check oriented total comparisons at a common nonunit endpoint.

--build [BZdModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-polynomial-support"))
import check_polynomial_support as supplier
from check_polynomial_support import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-signed-support"
PREFIX = "BZd"
ENTRY, MODEL, RESULT = (NS + n for n in ("bzd_return", "bzd_model", "BZdResult"))
CORE_ENTRY = NS + "bzd_direct"
LEDGER_KEY = "polynomial_support_summary_sha256"
BSD_LEDGER = "7df00af40d1c764885871e6a3630f700be929ea78c064714b14454d42a6c90ee"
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
    "bzd_search": ("bsp_compare", STATE + "rc_induct", "bzb_same_scan"),
    "bzd_first": ("count_common_multiple", "bzd_search", "bfs_prefix"),
    "bzd_change": ("bzc_local", "bzc_middle", "bzb_split"),
    "bzd_middle": ("bzd_change", "byn_sub", "bpg_cancel"),
    "bzd_needed": ("bfs_inside_more", "bqr_scan", "cd_drop"),
    "bzd_clean": ("bzd_needed", "cd_decide", "bfs_inside_more"),
    "bzd_exchange": ("bzd_less", "bzb_delete", "byn_sub"),
    "bzd_loss": ("bzd_needed", "bzb_delete", "bpg_cancel", "bzd_exchange"),
    "bzd_cross": ("bzb_sign", "bzd_first", "bzd_middle", "bzd_loss", "byn_bound"),
    "bzd_large": ("bzd_clean", "bmo_pow", STATE + "rpow_succ", "byn_bound"),
    "bzd_cap": ("bzb_peel", "bzb_length_zero", STATE + "rc_induct", "be_mono"),
    "bzd_length": ("bzd_cap", "tally_exists", "bzd_needed", STATE + "rpow_add"),
    "bzd_test": ("bcv_class", "bsl_layer", "bzc_moment", "bzc_shared", "bzd_length",
                 "bzd_cross", "bfs_thin", "bkr_small", "bcr_down"),
    "bzd_once": ("bfs_stable", "bfs_inside_more", "bhc_unscale", "bsim_prefix"),
    "bzd_square": ("bzd_once", "bfs_totals", "blong_empty_prefix", "bk_single"),
    "bzd_cells": ("bzd_square", "bzc_clean"),
    "bzd_pair": ("bzd_clean", "bzd_cells"),
    "bzd_core": ("bzd_cross", "bzd_test", "bzd_large", "bzd_square", "bzc_uniform"),
    "bzd_direct": ("polar_select", "bzd_core", MEMBER),
    "bzd_joint": ("bzb_together", "bzd_core", "bzd_pair", "bzd_cells",
                  "byy_rank", "bzb_cells", "bv_witness"),
    "bzd_return": ("bzd_direct", "bzd_joint", "bzc_core", "bzc_joint", MEMBER),
}
ROUTES = {
    "bzd_direct": ("polar_select", "bzd_once", "bzd_exchange", "bzd_search", "bzc_moment",
                   "bzc_uniform", "bzd_length", "bzd_change", "bzd_clean", "bcv_class"),
    "bzd_cross": ("bzd_search", "bzd_exchange", "bzd_less", "bzb_sign", "bl_cut", "bzc_local"),
    "bzd_pair": ("bzd_once", "bzd_square", "bzd_clean", "bzc_clean", "bk_single"),
    "bzd_joint": ("byy_match", "byy_rank", "bzd_once", "bzd_pair", "bzd_test"),
}
STATEMENTS = {
    "BZdFirst": ("BOTotal", "BFsKeep", "BFsInside", "Within", MUL, "Smaller"),
    "BZdMiddle": ("BZcChange", "BZcMiddle", "BOTotal", "Within", "Smaller", MUL, SUM),
    "BZdLoss": ("BZcChange", "BOTotal", "BFsInside", "CountDvd", "Smaller", "Within", MUL, SUM),
    "BZdCross": ("BOTotal", "BZdFirst", "BZdMiddle", "BZdLoss", "Smaller", ROW, MUL, SUM),
    "BZdLarge": ("BZdCross", "BSpRough", "BSpAvoid", POWER, "Smaller"),
    "BZdQuiet": ("BZcMoment", "BZdCross", "BLWeight", "BSpRough", "CountLength", POWER, "Smaller"),
    "BZdSquare": ("BOTotal", "CountDvd", "BKAt", "BFsInside", ROW, MUL, SUM),
    "BZdCells": ("BOTotal", "BARead", "BZdSquare", SUM),
    "BZdPair": ("BZdCross", "BZcChange", "BZdCells", "BSpRough", "Smaller", "Within", MUL),
    "BZdCore": ("BUCoeff", "BORepeat", "BZdCross", "BZdSquare", "BZdLarge", "BOFades", "BZdQuiet"),
    "BZdJoint": ("BUCoeff", "BORepeat", "BUIndependent", "BVPick", "BYySub", "BZdCells", "BZdPair",
                 "BZdLarge", "BOFades", "BZdQuiet"),
    "BZdResult": ("BZcResult", "BZdCore", "BZdJoint"),
    "bzd_return": ("BZdResult",),
    "bzd_model": ("BZdResult",),
}
NO_RANK = ("BUIndependent", "BUAdvance", "BUFree", "BUClaim", "BUStep", "BUBSD")
NO_TEST = NO_RANK + ("BOFades", "BOThin")
INDEPENDENT = {
    **{key: NO_TEST for key in ("BZdFirst", "BZdCross", "BZdSquare", "BZdCells", "BZdPair",
                               "BZdQuiet", "bzd_search", "bzd_large", "bzd_length", "bzd_once")},
    # Earlier bfs_totals also mentions BOThin in an unused second component.
    **{key: NO_RANK + ("BOFades",) for key in ("bzd_cross", "bzd_pair", "bzd_square")},
    "bzd_direct": NO_RANK,
    "bzd_joint": ("BUBSD", "BUClaim", "BUStep"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed polynomial_support reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed polynomial_support files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bzd_core without the bzd_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed polynomial_support kernel")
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
