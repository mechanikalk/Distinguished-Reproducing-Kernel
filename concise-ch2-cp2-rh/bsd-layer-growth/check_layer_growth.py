"""Audit the signed totals, original prime recurrence and common cutoffs.

--build [BYcModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-signed-growth"))
import check_signed_growth as supplier
from check_signed_growth import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-layer-growth"
PREFIX = "BYc"
ENTRY, MODEL, RESULT = (NS + n for n in ("byc_return", "byc_model", "BYcResult"))
CORE_ENTRY = NS + "byc_direct"
LEDGER_KEY = "signed_growth_summary_sha256"
BSD_LEDGER = "6879372b856605e54e1b79e1389ac92d4bc85c495dfa955f00487411fe91f20d"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
DIRECT = {
    "byc_align": ("be_walk", "byc_align_scan", "byc_align_stride"),
    "byc_upper": ("byc_upper_column", "byc_upper_multiple", "byc_upper_same"),
    "byc_mean": ("byc_mean_early", "byc_mean_first", "byc_mean_scan", "byc_mean_compare"),
    "byc_cap": ("bul_mass", "bds_finite", "bhw_box"),
    "byc_interval": ("byc_tail",),
    "byc_window": ("byc_cap", "byc_mean", "byc_big", "byc_interval", "byc_reserve",
                   "bmd_family", "byc_mono"),
    "byc_fresh": ("byc_align", "byc_read"),
    "byc_step": ("byc_upper", "byc_pass_upper", "byc_fresh", "byc_repeat", "be_keep"),
    "byc_ratio_step": ("byc_ratio_prime",),
    "byc_ratio_bound": ("byb_ratio_bound",),
    "byc_period": ("byc_pass_unit", "byc_step", "byc_ratio_step", "byb_ratio_step",
                   "bop_density", "count_prime_induction"),
    "byc_end": ("byc_compare", "ben_slice_bound", "bq_box_mul"),
    "byc_alternative": ("byb_sign", "byb_choose", "byb_mass", "bo_prime", "byc_window",
                        "byc_period", "byc_ratio_bound", "byc_end"),
    "byc_level": ("bxy_level", "byc_lift", "byc_keep", "bwy_step", "bwy_transfer_cut"),
    "byc_meet": ("byc_alternative", "byb_sign_jump", "byc_level"),
    "byc_joint": ("byc_meet", "bv_pick", "bpy_steps", "bxq_link", "bv_join"),
    "byc_core": ("byc_alternative", "byb_bound"),
    "byc_direct": ("byc_core", "polar_select"),
    "byc_return": ("byc_direct", "byc_joint", "byb_core", *supplier.DIRECT["byb_return"][1:]),
}
ROUTES = {
    **DIRECT,
    "byc_direct": ("polar_select", "byc_alternative", "byc_align", "byc_upper", "byc_mean",
                   "byc_period", "byc_window", "byc_end", "byb_choose", "byb_bound"),
    "byc_level": (*DIRECT["byc_level"], "bxy_choice"),
    "byc_return": (*DIRECT["byc_return"], "bya_axes", "bxz_delay", "bpo_eight"),
    "byc_model": ("byc_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "byc_align": ("BUCoeff", "CountPrime", "BORepeat", "BOScan", "BSpSlice", MUL, SUM),
    "byc_upper": ("BUCoeff", "BORepeat", "BSpSlice", "BSmSize", "Within", "BOScan", MUL, SUM),
    "byc_mean": ("BOTotal", "BSmSize", "BSpSlice", "BACovers", "BCnCovers", "BOScan", MUL),
    "BYcRate": ("BSpSlice", "BOScan", "Within", COUNT, MUL),
    "BYcRatio": ("Within", MUL),
    "BYcPass": ("BORepeat", "BUCoeff", "CountPrime", "BSpSlice", "BSmSize", "BYcRate", MUL),
    "byc_window": ("BUCoeff", "BORepeat", "BYcRate", "BSmSize", "BOTotal", "BYbSmall", "BXqSpike"),
    "byc_period": ("BYbRatio", "BYcRatio", "BYcRate", "BYcPass", "BUCoeff", "BOScan", "BSpRough"),
    "byc_alternative": ("BUMask", "BUCoeff", "BORepeat", "BYbSmall", "BXqSpike", "Whole", ROW),
    "byc_level": ("BUMask", "BUCoeff", "BORepeat", "BXyLevel", "BNpOnly", "BSpRough", "BXqSpike"),
    "BYcCore": ("BUMask", "BUCoeff", "BORepeat", "BYbSmall", "BXqSpike", "BEAfter", ROW),
    "byc_direct": ("BYcCore",),
    "byc_meet": ("BUCoeff", "BORepeat", "BUMask", "BYbMeet", "BXqSpike"),
    "BYcJoint": ("BUChain", "BVPick", "BORepeat", "BPySteps", "BXqGrid", "BXqLink",
                 "BUCoeff", "BYbMeet", "BXqSpike", "BUMask", "CountPrime"),
    "BYcResult": ("BYbResult", "BYcCore", "BYcJoint"),
    "byc_return": ("BYcResult",),
    "byc_model": ("BYcResult",),
}
NO_RANK = supplier.NO_RANK
NO_BOUND = supplier.NO_BOUND
INDEPENDENT = {
    "byc_align": NO_BOUND,
    "byc_window": NO_BOUND,
    "byc_period": NO_BOUND,
    "byc_alternative": NO_BOUND + ("byb_alternative",),
    "byc_level": NO_RANK + ("BEAfter", "bxy_mass"),
    "byc_meet": NO_RANK + ("BEAfter", "bxy_mass"),
    "byc_joint": ("BUBSD", "BUClaim", "BOFades", "BOThin", "BEAfter"),
    "byc_direct": NO_RANK + ("byb_core", "bya_core", "bya_example", "bxz_example"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed signed growth reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed signed growth files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byc_core without the byc_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed signed growth kernel")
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
