"""Check the two grid losses and the signed response at a full stride.

--build [BYoModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-common-sign"))
import check_common_sign as supplier
from check_common_sign import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-cell-loss"
PREFIX = "BYo"
ENTRY, MODEL, RESULT = (NS + n for n in ("byo_return", "byo_model", "BYoResult"))
CORE_ENTRY = NS + "byo_direct"
LEDGER_KEY = "common_sign_summary_sha256"
BSD_LEDGER = "cd6b1db604f3c1141e886a82e4aa8883b24c9d442be157b35917958fab968d84"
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
    "byo_less": ("be_reduce", "be_extend", "be_more", "be_mono"),
    "byo_bound": ("be_plus", "be_drop", "be_read", "be_both", "packet_commute"),
    "byo_scan": ("byj_cell",),
    "byo_forward": ("be_forward_stride", "be_after", "byd_loss", "bb_middle_after", "bk_at_data"),
    "byo_at": ("bsl_endpoint", "bk_at_data", "bds_harmonic_add"),
    "byo_response": ("byo_at", "byd_supply", "byd_loss"),
    "byo_cap": ("byo_response", "byo_bound", "bo_signed"),
    "byo_reverse": ("byo_less", "byo_cap", "be_reduce", "be_after"),
    "byo_chord": ("bwn_flat_price", "be_drop", "be_read", "bq_box_diff"),
    "byo_slope": ("byo_chord", "bwn_next", "bop_price", "be_drop"),
    "byo_core": ("byo_slope", "bwn_chord", "bwn_shift", "bwn_same", "bwn_flat", "bu_data"),
    "byo_direct": ("byo_core", "polar_select", MEMBER),
    "byo_peak": ("byd_peak", "byd_pair", "bv_witness", "bce_after"),
    "byo_failure": ("byo_bound", "byo_response", "be_drop", "be_read", "bce_after"),
    "byo_run": ("byo_scan", "bv_avoid", "bpy_step", "bsg_meet", "bpy_reach"),
    "byo_fixed": ("bo_replace", "bo_more", "byo_forward", "byo_reverse", "bv_witness", "bce_after"),
    "byo_joint": ("byo_cap", "byo_less", "byo_run", "byo_fixed", "byo_failure", "byo_peak", "bpy_steps"),
    "byo_return": ("byo_direct", "byo_joint", "byn_core", "byn_joint", MEMBER),
}
ROUTES = {
    "byo_direct": ("BUCoeff", "BORepeat", "BEAfter", "BWnSlope", "BWnFlat", "bwn_forward",
                   "bwn_inverse", "byo_chord", "bwn_flat_price", "bcv_linear", "bwn_shift"),
    "byo_reverse": ("byo_bound", "byd_supply", "byd_loss", "bsl_endpoint", "BYoScan", "BYoTest"),
    "byo_joint": ("BPySteps", "BSgMeet", "BVPick", "BWnSlope", "BYoFailure", "byj_cell",
                  "byd_loss", "byd_pair", "bsg_meet", "byo_response", "byo_reverse", "byo_forward"),
    "byo_return": ("BYnResult", "BYoJoint", "BYoCore", "BUIndependent", "BUBSD", "BOFades"),
}
CLAIMS = ("BUBSD", "BUClaim", "BUStep", "BOThin", "BOFades")
RANK = ("BUIndependent", "BUFree", "BUAdvance", "BUChain", "BVPick")
INDEPENDENT = {
    **{n: CLAIMS + RANK for n in ("byo_chord", "byo_slope", "byo_core", "BYoCore", "byo_direct",
                                  "BYoScan", "BYoTest", "byo_response", "byo_bound", "byo_cap",
                                  "BYoFailure", "byo_failure")},
    **{n: RANK + ("BUClaim", "BUBSD", "BUStep", "BOFades") for n in ("byo_reverse", "byo_forward")},
    **{n: ("BUClaim", "BUBSD", "BUStep", "BUAdvance", "BUIndependent")
       for n in ("byo_run", "byo_fixed", "byo_joint")},
}
STATEMENTS = {
    "BYoScan": ("BVCell", "BVLeft", "BVInsert", "BOTotal", "BFsKeep", "BAOnes", SUM, MUL, ROW, COUNT),
    "BYoTest": ("BMvRead", "BVInsert", "BEBox", SUM, "Within", COUNT),
    "BYoFailure": ("BKAt", "BYoScan", "BMvRead", "BVInsert", "BEBox", SUM, MUL, ROW, COUNT),
    "BYoRun": ("BPySteps", "BPyStep", "BUFree", "BUSpan", "BODiv", "BVInsert", "BYoScan"),
    "BYoCore": ("BUMask", "BUCoeff", "BORepeat", "BEAfter", "BWnSlope", "BWnFlat"),
    "BYoJoint": ("BYoRun", "BYoTest", "BYoScan", "BYoFailure", "BUCoeff", "BORepeat", "BOFades",
                 "BVPick", "BVFresh", "BUPoint", "BODiv", "BVOutside", "BOTotal", "BWnFlat", "BWnSlope"),
    "BYoResult": ("BYnResult", "BYoCore", "BYoJoint"),
    "byo_response": ("BYoScan", "BMvRead", "BOTotal", "BKAt", "BVInsert", SUM, MUL),
    "byo_bound": ("BEBox", "Within", SUM, MUL),
    "byo_slope": ("BEAfter", "BWnChord", "BWnSlope"),
    "byo_cap": ("BYoScan", "BYoTest", "BEAfter", SUM),
    "byo_fixed": ("BYoRun", "BUCoeff", "BODiv", "BORepeat", "BOFades", "BYoScan", "BYoTest"),
    "byo_direct": ("BYoCore",),
    "byo_return": ("BYoResult",),
    "byo_model": ("BYoResult",),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed common sign reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed common sign files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byo_core without the byo_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed common sign kernel")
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
