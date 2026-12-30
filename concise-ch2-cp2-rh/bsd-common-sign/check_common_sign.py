"""Check the common sign of complementary totals at a single endpoint.

--build [BYnModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-common-primes"))
import check_common_primes as supplier
from check_common_primes import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-common-sign"
PREFIX = "BYn"
ENTRY, MODEL, RESULT = (NS + n for n in ("byn_return", "byn_model", "BYnResult"))
CORE_ENTRY = NS + "byn_direct"
LEDGER_KEY = "common_primes_summary_sha256"
BSD_LEDGER = "7ba65bff33919e99857bf1a3f2fc1c029212ecca2b69962ee99e4728a40d9f38"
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
    "byn_bound": ("be_read", "be_neg"),
    "byn_orient": ("byb_sign_start", "bds_bound"),
    "byn_keep": ("byn_sub", "byn_bound"),
    "byn_peak": ("bic_parts", "byn_keep", "byn_orient", "byn_sub", "byn_bound"),
    "byn_scan": ("bqh_back", "bo_sum_data"),
    "byn_local": ("brc_shrink", "brc_nonunit"),
    "byn_window": ("brc_window",),
    "byn_start": ("bym_control", "byn_local", "byn_peak", "be_prefix", "byn_scan", "brc_late"),
    "byn_long": ("brc_length", "byn_zero"),
    "byn_error": ("bym_control", "bym_whole", "be_reduce"),
    "byn_lower": ("byn_long", "byn_scan", "byn_peak", "byn_local", "byn_window", "byn_error"),
    "byn_force": ("byn_start", "byn_lower", "be_reduce"),
    "byn_down": ("be_after", "read_no_back"),
    "byn_side": ("brc_forward", "byn_down", "bym_zero", "byn_bound"),
    "byn_read": ("bmv_read", "be_keep", "bu_omit", "bo_layers", "bo_total_iff"),
    "byn_marked": ("byn_read", "be_omit", "bmv_read", "byn_bound", "bym_zero"),
    "byn_core": ("brc_gap", "byn_force", "bu_mask"),
    "byn_joint": ("brc_corners", "byn_marked", "byn_side", "bpy_chain", "bv_forget"),
    "byn_direct": ("byn_core", "polar_select", MEMBER),
    "byn_return": ("byn_direct", "byn_joint", "bym_core", "bym_joint", MEMBER),
}
ROUTES = {
    "byn_direct": ("byn_force", "BYnForce", "BYnPeak", "BYnFound", "BYnStage", "byn_lower",
                   "byn_window", "brc_shrink", "brc_length", "bic_parts", "bym_control",
                   "BYmError", "BUCoeff", "byn_peak", "byn_long", "byn_error", "byn_keep"),
    "byn_joint": ("brc_corners", "bmv_read", "BYnSide", "BYnMarked", "BCuCorners",
                  "BCuTrace", "BPySteps", "byn_down", "byn_read", "bo_layers"),
    "byn_return": ("BYmResult", "BYnJoint", "BYnCore", "BUIndependent", "BUBSD", "BOFades"),
}
CLAIMS = ("BUBSD", "BUClaim", "BUStep", "BOThin", "BOFades")
RANK = ("BUIndependent", "BUFree", "BUAdvance", "BUChain", "BVPick", "BZkStep", "BYgChain")
INDEPENDENT = {
    **{n: CLAIMS + RANK for n in ("byn_peak", "byn_start", "byn_lower", "byn_force",
                                  "BYnCore", "byn_core", "byn_direct", "BYnSide")},
    "byn_read": CLAIMS + ("BUIndependent", "BUAdvance"),
    "BYnMarked": CLAIMS + ("BUIndependent", "BUAdvance", "BYmError"),
    "byn_down": RANK + ("BUClaim", "BUBSD", "BUStep", "BOFades"),
    "byn_side": RANK + ("BUClaim", "BUBSD", "BUStep"),
    **{n: ("BUClaim", "BUBSD", "BUStep", "BUAdvance", "BUIndependent")
       for n in ("byn_marked", "byn_joint")},
}
STATEMENTS = {
    "BYnKeep": ("BYmError", "Smaller", SUM, MUL),
    "BYnRange": ("Within", MUL),
    "BYnPeak": ("BRcProduct", "BORepeat", "BFsKeep", "CountDvd", "BYnRange",
                "BYnKeep", "BOTotal", SUM, ROW),
    "BYnFound": ("BYnPeak", "Within", COUNT, ROW),
    "BYnBand": ("BOTotal", "BEBox", "Within"),
    "BYnStage": ("BYnBand", "BYnFound", COUNT),
    "BYnForce": ("BYnFound", "BOTotal", "BEBox", MUL, SUM, ROW, COUNT),
    "BYnSide": ("BRcProduct", "BYnRange", "BFsKeep", "BOTotal", "BORepeat", "BYmError", MUL, SUM),
    "BYnMarked": ("BMvRead", "BPySteps", "CountPrime", "CountDvd", "Within", MUL, SUM),
    "BYnCore": ("BUMask", "BUCoeff", "BRcGap", "BORepeat", "BYnForce"),
    "BYnJoint": ("BUChain", "BYnSide", "BYnMarked", "BYnForce", "BOFades", "BUCoeff", "BRcGap",
                 "BCuCorners", "BCuGrid", "BCuTrace", "BRcProduct", "BPySteps", "BORepeat"),
    "BYnResult": ("BYmResult", "BYnCore", "BYnJoint"),
    "byn_force": ("BUCoeff", "BORepeat", "BRcGap", "BYnForce"),
    "byn_side": ("BYnSide", "BYnForce", "BOFades"),
    "byn_marked": ("BPySteps", "BYnSide", "BYnMarked", "BOFades"),
    "byn_read": ("BMvRead", "BOTotal", "BUCoeff", "BFsKeep", ROW),
    "byn_direct": ("BYnCore",),
    "byn_return": ("BYnResult",),
    "byn_model": ("BYnResult",),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed common primes reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed common primes files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byn_core without the byn_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed common primes kernel")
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
