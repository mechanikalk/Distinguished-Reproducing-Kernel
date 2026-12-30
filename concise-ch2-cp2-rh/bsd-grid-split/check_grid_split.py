"""Check both components of the grid scan against the same signed divisor total.

--build [BYjModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-spacing-sum"))
import check_spacing_sum as supplier
from check_spacing_sum import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-grid-split"
PREFIX = "BYj"
ENTRY, MODEL, RESULT = (NS + n for n in ("byj_return", "byj_model", "BYjResult"))
CORE_ENTRY = NS + "byj_direct"
LEDGER_KEY = "spacing_sum_summary_sha256"
BSD_LEDGER = "01556e562bcffcb4a75bee8246574b97046c34a7aedebac409f8f852afda3f12"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
MEMBER = NS.removesuffix("RH.") + "hs_member_rule"


def qualified(name):
    return name if "." in name else NS + name


DIRECT = {
    "byj_area": ("bo_next", "bo_start", "bp_swap"),
    "byj_sparse": ("bsz_cover_step", "bsz_scan_le", "bsz_cover_first"),
    "byj_cost": ("bor_stride_read", "byj_uniform_scan", "be_mono"),
    "byj_sum": ("bk_empty", "bk_next"),
    "byj_charge": ("byj_cost",),
    "byj_scale_all": ("byj_charge", "byj_scale", "byj_sum", "byj_sparse"),
    "byj_outer": ("byj_cost", "byj_sum", "bmd_slice_scan"),
    "byj_bound": ("byj_outer", "bsz_div_scan"),
    "byj_choose": ("byj_sparse", "byb_round", "byj_fit"),
    "byj_range": ("byj_choose", "byj_bound"),
    "byj_transfer": ("byj_rest", "bsm_shift", "bk_transfer", "bk_sum", "bcd_scale_scan"),
    "byj_together": ("byj_transfer", "byj_scale_all", "byj_compare"),
    "byj_core": ("byj_range", "byj_together", "byj_area", "bcv_linear", "bo_more"),
    "byj_direct": ("byj_core", "polar_select", MEMBER),
    "byj_inside": ("byj_bound", "byj_choose", "bsm_growth", "bsm_packet", "bsm_transfer"),
    "byj_layer": ("byj_core", "byj_inside", "byj_small", "bo_more", "bo_replace"),
    "byj_cell": ("byj_area", "byj_at_grid", "bq_grid"),
    "byj_mark": ("byj_mark_weight", "byj_modulus", "bv_cell_same"),
    "byj_observed": ("byj_cell", "byj_mark", "byj_core", "byj_small"),
    "byj_joint": ("bpy_step", "bv_join", "byj_observed"),
    "byj_picked": ("byj_joint", "bv_forget", "bu_closed"),
    "byj_two": ("byj_observed", "ba_two", "bpy_step", "bv_join"),
    "byj_pair": ("byj_two", "ba_alternative", "bv_forget"),
    "byj_start": ("byj_two", "bo_begin", "bv_empty"),
    "byj_return": ("byj_direct", "byj_layer", "byj_picked", "byj_pair", "byj_start",
                   "broot_result", "byi_core", "byi_layer", "byi_joint", MEMBER),
}
ROUTES = {
    "byj_direct": ("byj_area", "byj_transfer", "byj_sparse", "byj_cost", "byj_sum", "byj_outer",
                   "byj_choose", "byj_bound", "byj_fit", "byj_scale_all", "BYjRange", "BYjCut",
                   "BYjRest", "BYjTogether", "BUCoeff", "BORepeat", "bcv_linear", "bsm_shift"),
    "byj_return": ("BYiResult", "byj_observed", "byj_small", "byj_cell", "byj_mark", "byj_inside",
                   "byj_joint", "byj_two", "byj_pair", "byj_start", "byi_down", "BUClaim", "BUBSD",
                   "BUIndependent", "BOFades", "BUFree", "ba_alternative"),
}
CLAIMS = ("BUBSD", "BUClaim", "BUStep", "BOThin", "BOFades")
RANK = ("BUIndependent", "BUFree", "BUAdvance", "BUChain", "BZkStep", "BYgChain", "BVPick")
INDEPENDENT = {
    **{n: CLAIMS + RANK for n in ("byj_area", "byj_mark", "byj_cell", "byj_sparse", "byj_choose",
                                  "byj_bound", "byj_transfer", "BYjRest", "BYjWeight", "BYjCut",
                                  "BYjRange", "BYjCore", "BYjTogether", "byj_direct")},
    **{n: RANK + ("BUClaim", "BUBSD", "BUStep", "BOFades")
       for n in ("byj_joint", "byj_inside", "byj_small", "byj_observed")},
    "byj_layer": RANK + ("BUClaim", "BUBSD", "BUStep"),
    **{n: ("BUClaim", "BUBSD", "BUStep", "BUIndependent", "BOFades")
       for n in ("byj_picked", "byj_pair", "byj_two")},
}
STATEMENTS = {
    "BYjCore": ("CountRead", "BOTotal", "BUCoeff", "BORepeat", "BGrLinear", "BYjRange", "BYjTogether"),
    "BYjWeight": ("Within", "CountPrime"),
    "BYjRest": ("BODiv",),
    "BYjRange": ("BYjCut", "BOScan", "BSmSize", "CountPrime"),
    "BYjTogether": ("BYjWeight", "BYjRest", "BODiv", "BOTotal", "BSmSize", "BEBox"),
    "BYjLayer": ("BOFades", "BUCoeff", "BYjInside", "BYjRange", "BYjSmall", "BYjWeight"),
    "BYjObserved": ("BYjMark", "BYjWeight", "BYjCell", "BOThin", "BYjSmall"),
    "BYjTwo": ("BYjObserved", "BYjMark", "BYjSmall", "BARead", "BUFree"),
    "BYjPair": ("BVFresh", "BUFree", "BYjTwo"),
    "BYjStart": ("BUFree", "BUPoint", "BUCoeff", "BYjTwo"),
    "BYjResult": ("BYiResult", "BYjCore", "BYjStart", "BYjLayer", "BYjPair", "BVPick", "BORepeat",
                  "BUFree", "BYjObserved", "BUCoeff"),
    "byj_direct": ("BYjCore",),
    "byj_return": ("BYjResult",),
    "byj_model": ("BYjResult",),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed spacing sum reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed spacing sum files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byj_core without the byj_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed spacing sum kernel")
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
