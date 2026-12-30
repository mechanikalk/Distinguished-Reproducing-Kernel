"""Check opposite contributions to the same signed divisor total.

--build [BYiModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-joint-window"))
import check_joint_window as supplier
from check_joint_window import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-spacing-sum"
PREFIX = "BYi"
ENTRY, MODEL, RESULT = (NS + n for n in ("byi_return", "byi_model", "BYiResult"))
CORE_ENTRY = NS + "byi_direct"
LEDGER_KEY = "joint_window_summary_sha256"
BSD_LEDGER = "d36f7bbbff119536b132e73952bc88cc8a573ac90db756255a47bbd8e78de0b5"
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
    "byi_peak": ("bk_interpolate", "bk_empty", "be_mono"),
    "byi_filter": ("bxd_all", "bge_scan", "be_reduce"),
    "byi_top": ("bqh_back", "bds_bound", "bh_up"),
    "byi_band": ("bk_next", "bmo_hits", "bqh_back", "bds_harmonic_add"),
    "byi_pick": ("byi_peak",),
    "byi_extend": ("byi_pick", "byi_more", "be_mono"),
    "byi_pair": ("byi_extend", "byi_top", "byi_band", "bk_halves", "byf_blank", "byi_empty"),
    "byi_large": ("byi_pair", "be_order", "read_no_back"),
    "byi_rest": ("bds_split", "bo_total_iff", "bds_flip", "bds_orient", "bds_reverse"),
    "byi_force": ("byi_large", "byi_rest", "bds_sparse"),
    "byi_core": ("byi_force", "bu_reading", "bo_layer"),
    "byi_direct": ("byi_core", "polar_select", MEMBER),
    "byi_late": ("byi_filter", "byb_sign_start", "bds_bound"),
    "byi_fixed": ("bge_scan", "be_mono"),
    "byi_down": ("byi_late", "byi_force", "read_no_back", "bb_middle_after"),
    "byi_layer": ("byi_down", "byi_late", "byi_fixed", "bo_more", "bo_replace", "count_common_multiple"),
    "byi_joint": ("byi_core", "byi_layer", "bpy_steps", "bv_pick", "bxq_link", "bv_join"),
    "byi_return": ("byi_direct", "byi_layer", "byi_joint", "byh_core", "byh_together", "byh_down", MEMBER),
}
ROUTES = {
    "byi_direct": ("byi_top", "byi_band", "byi_extend", "byi_pair", "byi_force", "byi_large",
                   "byi_rest", "byi_peak", "bds_split", "bk_interpolate", "bds_sparse", "byf_blank",
                   "BYiPick", "BYiRun", "BYiFinite", "BORepeat", "BUCoeff"),
    "byi_return": ("BYhResult", "byi_joint", "byi_down", "byi_layer", "byi_fixed", "byi_late",
                   "bxd_all", "byh_together", "byg_rank", "BUClaim", "BUBSD", "BUIndependent", "BOFades"),
}
CLAIMS = ("BUBSD", "BUClaim", "BUStep", "BOThin", "BOFades")
RANK = ("BUIndependent", "BUFree", "BUAdvance", "BUChain", "BZkStep", "BYgChain", "BVPick")
INDEPENDENT = {
    **{n: CLAIMS + RANK + ("BVLeft", "BVMarked", "byf_swing", "byf_far", "BYhHit")
       for n in ("BYiRun", "BYiPick", "BYiFinite", "BYiCore", "BYiBound", "BYiFixed", "BYiLate",
                 "byi_pair", "byi_large", "byi_force", "byi_direct")},
    **{n: RANK + ("BUClaim", "BUBSD", "BUStep", "BOFades", "byf_far")
       for n in ("byi_filter", "byi_late", "byi_down")},
    "byi_layer": RANK + ("BUClaim", "BUBSD", "BUStep"),
    "byi_joint": ("BUClaim", "BUBSD", "BUStep", "BUIndependent"),
}
STATEMENTS = {
    "BYiPick": ("BKAt", "BSpAvoid", "CountDivision", "BOTotal", MUL, SUM, COUNT, "Within"),
    "BYiRun": ("BYiPick", SUM, "Within"),
    "BYiBound": ("BYiRun", "BACovers", "BOScan", "BSpRough", "Within"),
    "BYiLate": ("BYiRun", "BACovers", "BOScan", "BSpRough", "Box", "BOTotal", "Smaller"),
    "BYiFixed": ("BYiRun", "Box", "BOTotal", "Smaller"),
    "BYiFinite": ("BYiRun", "BOTotal", "BDsPass", "BSpRough", "BACovers", "Box", "Smaller"),
    "BYiCore": ("BORepeat", "BUCoeff", "BYiFinite"),
    "byi_peak": ("BOTotal", "BKAt", "CountDivision", "Within"),
    "byi_pair": ("BYiRun", "BOScan", "BLRest", "BACovers"),
    "byi_force": ("BYiFinite",),
    "byi_late": ("BOThin", "BODiv", "BYiFinite", "BYiLate"),
    "byi_down": ("BYiBound", "BOThin", "BODiv"),
    "byi_joint": ("BUChain", "BVPick", "BPySteps", "BYiFinite", "BYiLate", "BYiFixed",
                  "BOFades", "BUCoeff", "BORepeat", "BXqLink", "BXqGrid"),
    "byi_direct": ("BYiCore",),
    "BYiResult": ("BYhResult", "BYiCore", "BYiLate", "BYiBound", "BYiFixed", "BOFades", "BPySteps"),
    "byi_return": ("BYiResult",),
    "byi_model": ("BYiResult",),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed joint window reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed joint window files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byi_core without the byi_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed joint window kernel")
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
