"""Audit the same chosen centers on all earlier lists.

--build [BXwModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gc
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-proper-return"))
import check_proper_return as supplier
from check_proper_return import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-uniform-span"
PREFIX = "BXw"
ENTRY, MODEL, RESULT = (NS + n for n in ("bxw_return", "bxw_model", "BXwResult"))
CORE_ENTRY = NS + "bxw_direct"
LEDGER_KEY = "proper_return_summary_sha256"
BSD_LEDGER = "e0702e7a4e8bacda3bda44b7ac40369b5a0526ecd429ff8a5a51e9ed679e2c06"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
DIRECT = {
    "bxw_extract": ("bce_hit", "bcu_insert", "bv_cell_same", "bce_same", "bce_seen"),
    "bxw_cell": ("bce_same", "bce_hit", "bcu_secant", "bcu_third"),
    "bxw_finite": ("bxw_cell", "bce_seen", "bce_hit"),
    "bxw_center": ("bxw_finite", "bcu_reverse", "bcu_at_move"),
    "bxw_bound": ("bxw_center", "bce_common", "bce_prime"),
    "bxw_copy": ("bsr_copy", "bsr_join", "bsr_partition", "bsr_exclude", "bcu_points"),
    "bxw_tally": ("bce_tally", "bce_read_move"),
    "bxw_read": ("bce_fit", "bce_marks", "bcu_points"),
    "bxw_old": ("bxw_tally", "bxw_extract", "bcu_move", "bpo_move"),
    "bxw_gain": ("bce_full", "bce_transfer", "bxw_read", "bu_nested"),
    "bxw_grid": ("bxw_bound", "bxw_old", "bxw_copy", "bxw_gain", "bhw_max", "bce_common"),
    "bxw_below": ("bxw_grid", "bpo_closed", "bpo_span", "bsr_grow", "bu_replace"),
    "bxw_base": ("bsg_many", "bpo_span", "bce_cover", "bxw_read"),
    "bxw_one": ("bv_witness", "bxw_read"),
    "bxw_drop": ("bxw_tally", "bt_pick", "bce_hit"),
    "bxw_free": ("bxw_below", "bxw_one", "bxw_drop"),
    "bxw_rank": ("bxw_free", "bu_advance", "bu_interval", "bu_more", "bxw_drop"),
    "bxw_core": ("bu_mask", "bxw_free", "bxw_base", "bxw_rank"),
    "bxw_direct": ("polar_select", "bxw_core"),
    "bxw_return": ("bxw_direct", "bvu_core", "bvu_joint", "bdv_core", "bdv_drop", "bkr_bounds",
                   "bkr_across", "bkr_identity", "bkr_only", "bkr_result", "bcd_result", "bcd_drift",
                   "bwy_result", "bwy_bound", "blj_result", "blj_prime", "bdr_result", "blo_result"),
}
ROUTES = {
    **DIRECT,
    "bxw_direct": ("polar_select", "bxw_grid", "bxw_extract", "bxw_cell", "bsr_copy",
                   "bxw_base", "bce_tally", "bgd_jump", "bxw_drop", "bu_advance"),
    "bxw_return": (*DIRECT["bxw_return"], "bxw_rank", "bvu_growth", "bsz_grid", "bvu_slope"),
    "bxw_model": ("bxw_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BXwRead": ("BVMarked", "BCeFit", "BOTotal"),
    "bxw_tally": ("BORepeat", "BUCoeff", "BXwRead", "BCeTally"),
    "bxw_extract": ("BCeTally", "BCeIn", "BCuList", "BUPoint", ROW),
    "bxw_copy": ("BCeGate", "BCuSide", "BSrBlocks", "BVList", "BPoOrder", MUL, SUM),
    "bxw_bound": ("BVList", "BCeGate", "BCuSide", "BCeIn", "Within"),
    "BXwGain": ("BCeGate", "BUPoint", "BUSpan", "BORepeat", "BUCoeff", "BXwRead"),
    "BXwGrid": ("BHwMax", "BHwLoss", "BXwGain", "BXwRead", "BCeFit", "BSrBlocks",
                "Within", "BCuSide", "BORepeat", "BUCoeff", MUL, SUM),
    "bxw_grid": ("BPoOrder", "BPoAt", "BUSpan", "BVOutside", "BXwGrid"),
    "BXwRoom": ("BVOutside", "BXwGrid", "BVList", "BPoOrder", "BUSpan"),
    "BXwOne": ("BUSpan", "BUPoint", "BXwRead", "BCeGate", "BHwMax", ROW),
    "bxw_base": ("BUChain", "BCuList", "BCeGate", "BVOutside", "BORepeat", "BXwRead"),
    "bxw_drop": ("BORepeat", "BUCoeff", "BXwOne", "BUFree"),
    "bxw_free": ("BORepeat", "BUCoeff", "BUFree", "BXwRoom", "BXwOne"),
    "bxw_rank": ("BORepeat", "BUCoeff", "BUIndependent", "BUChain", "BXwOne"),
    "BXwCore": ("BUMask", "BUCoeff", "BORepeat", "BUIndependent", "BUChain", "BUFree",
                "BXwRoom", "BXwOne", "BXwRead"),
    "bxw_direct": ("BXwCore",),
    "BXwResult": ("BVuResult", "BXwCore"),
    "bxw_return": ("BXwResult",),
    "bxw_model": ("BXwResult",),
}
NO_FADE = ("BUBSD", "BUClaim", "BOFades", "BOThin", "BWsRun", "BHwCut")
NO_CHAIN = NO_FADE + ("BUIndependent", "BUChain", "BUFree")
INDEPENDENT = {
    "bxw_extract": NO_CHAIN + ("BHwLoss", "BORepeat", "BUCoeff"),
    "bxw_bound": NO_CHAIN + ("BHwLoss", "BUSpan"),
    "bxw_copy": NO_CHAIN + ("BHwLoss", "BORepeat"),
    "BXwGrid": NO_CHAIN,
    "BXwRoom": NO_CHAIN,
    "BXwOne": NO_CHAIN + ("BXwRoom", "BCuList", "BSrBlocks", "BPoOrder", "BVList"),
    "bxw_drop": NO_FADE + ("BUIndependent", "BXwRoom", "bxw_grid", "bxw_base"),
    "bxw_direct": NO_FADE,
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed proper_return reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed proper_return files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bxw_core without the bxw_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed proper_return kernel")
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
