"""Audit the signed totals, original prime recurrence and common cutoffs.

--build [BYbModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-mirror"))
import check_mirror as supplier
from check_mirror import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-signed-growth"
PREFIX = "BYb"
ENTRY, MODEL, RESULT = (NS + n for n in ("byb_return", "byb_model", "BYbResult"))
CORE_ENTRY = NS + "byb_direct"
LEDGER_KEY = "mirror_summary_sha256"
BSD_LEDGER = "006b2630a22e8603dd047866b82c4f099ce1f915238e973b9e594c4614e52324"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
DIRECT = {
    "byb_align_stride": ("bsl_endpoint",),
    "byb_align": ("bfs_column", "byb_align_filter", "byb_align_stride", "be_total"),
    "byb_choose": ("bmc_ready", "bxy_period", "bmc_cover", "bmc_peaks"),
    "byb_sign_window": ("byb_sign_range",),
    "byb_sign_slope": ("byb_sign_range", "byb_sign_window"),
    "byb_sign_jump": ("bcv_linear", "bmd_family", "bcl_witness", "byb_sign_slope", "bsm_size"),
    "byb_sign": ("byb_sign_jump", "byb_sign_start", "byb_sign_step", "byb_sign_count"),
    "byb_mass": ("bk_upper", "bq_box_mul", "bo_sum_data"),
    "byb_ratio_step": ("byb_ratio_prime",),
    "byb_fresh": ("byb_align", "byb_gain"),
    "byb_period": ("byb_repeat", "byb_ratio_step", "byb_fresh", "count_prime_induction"),
    "byb_force": ("byb_round", "byb_mono", "byb_rough_box", "byb_sign_count"),
    "byb_double": ("byb_period", "byb_ratio_bound", "byb_force"),
    "byb_floor": ("row_count_descent", "byb_past"),
    "byb_grow": ("byb_past", "bds_harmonic_add"),
    "byb_spike": ("byb_grow", "bq_box_mul"),
    "byb_unit": ("byb_sign_count", "be_pos"),
    "byb_alternative": ("byb_sign", "byb_choose", "byb_mass", "byb_double", "byb_unit",
                        "byb_floor", "byb_spike"),
    "byb_meet": ("byb_alternative", "byb_sign_jump", "bxy_level"),
    "byb_joint": ("byb_meet", "bv_pick", "bpy_steps", "bxq_link", "bv_join"),
    "byb_bound": ("be_read",),
    "byb_core": ("byb_sign", "byb_alternative", "byb_bound"),
    "byb_direct": ("byb_core", "polar_select"),
    "byb_return": ("byb_direct", "byb_joint", "bya_core", *supplier.DIRECT["bya_return"][1:]),
}
ROUTES = {
    **DIRECT,
    "byb_direct": ("polar_select", "byb_alternative", "bfs_column", "be_total", "bcl_witness",
                   "bxy_period", "bmc_cover", "byb_gain", "byb_grow", "byb_bound"),
    "byb_return": (*DIRECT["byb_return"], "bya_axes", "bxz_delay", "bpo_eight"),
    "byb_model": ("byb_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BYbSmall": ("BOTotal", "BSmSize", "Box", "Within", MUL, COUNT, ROW),
    "byb_sign_jump": ("BORepeat", "BUCoeff", "BOScan", "BSmSize", "BOTotal", "Box", MUL),
    "byb_sign": ("BUCoeff", "BORepeat", "BOTotal", "BYbSmall", "BSmSize", "Smaller", MUL, SUM, ROW),
    "byb_choose": ("BORepeat", "BUCoeff", "BSpAvoid", "CountPrime", "BSpRough", "BOScan", "BMcJoint"),
    "byb_align": ("BUMask", "BUCoeff", "CountPrime", "BSpRough", "BOTotal", MUL, SUM),
    "BYbRate": ("BOTotal", "Within", COUNT, ROW, SUM, MUL),
    "BYbDouble": ("BOTotal", "Within", "BYbRate", COUNT, ROW, SUM, MUL),
    "BYbFloor": ("BOTotal", "Within", COUNT, SUM, MUL),
    "byb_period": ("BSpAvoid", "BSpRough", "BYbRatio", "BYbRate", "BUCoeff", "BOScan"),
    "byb_double": ("BSpAvoid", "BUCoeff", "BYbDouble", "BSmSize", "Smaller"),
    "byb_grow": ("BYbDouble", "BYbFloor", "Within", SUM),
    "byb_alternative": ("BUMask", "BUCoeff", "BYbSmall", "BXqSpike", "Whole", ROW),
    "byb_bound": ("BYbSmall", "BEAfter", "BXqSpike"),
    "BYbCore": ("BUMask", "BUCoeff", "BORepeat", "BOTotal", "BSmSize", "BYbSmall",
                "BXqSpike", "BEAfter", ROW),
    "byb_direct": ("BYbCore",),
    "BYbMeet": ("BOScan", "BACovers", "BACharge", "BSpRough", "BNpOnly", "BOTotal",
                "BSmSize", "Box", "BXqSpike", MUL),
    "BYbJoint": ("BUChain", "BVPick", "BORepeat", "BPySteps", "BXqGrid", "BXqLink",
                 "BUCoeff", "BYbMeet", "BUMask", "CountPrime"),
    "BYbResult": ("BYaResult", "BYbCore", "BYbJoint"),
    "byb_return": ("BYbResult",),
    "byb_model": ("BYbResult",),
}
NO_RANK = ("BUBSD", "BUClaim", "BOFades", "BOThin", "BUIndependent", "BUChain", "BUFree", "BWsRun")
NO_BOUND = NO_RANK + ("BEAfter", "bxy_mass", "bxy_choice")
INDEPENDENT = {
    "byb_sign": NO_BOUND,
    "byb_choose": NO_BOUND,
    "byb_align": NO_BOUND,
    "byb_period": NO_BOUND,
    "byb_grow": NO_BOUND + ("BUCoeff", "BUMask"),
    "byb_alternative": NO_BOUND,
    "byb_meet": NO_RANK + ("BEAfter",),
    "byb_joint": ("BUBSD", "BUClaim", "BOFades", "BOThin", "BEAfter"),
    "byb_direct": NO_RANK + ("bya_core", "bya_example", "bxz_example"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed mirror reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed mirror files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byb_core without the byb_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed mirror kernel")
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
