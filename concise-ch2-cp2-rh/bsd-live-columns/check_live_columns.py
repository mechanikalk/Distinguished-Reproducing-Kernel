"""Audit signed cell responses at the endpoint of actual failures.

--build [BZfModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-full-support"))
import check_full_support as supplier
from check_full_support import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-live-columns"
PREFIX = "BZf"
ENTRY, MODEL, RESULT = (NS + n for n in ("bzf_return", "bzf_model", "BZfResult"))
CORE_ENTRY = NS + "bzf_direct"
LEDGER_KEY = "full_support_summary_sha256"
BSD_LEDGER = "54d9607b55ee0bb5de25b201f2f947ed1875a29b46713050d6e5f2cd1360fb49"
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
    "bzf_start": ("bu_omit", "bfs_column", "be_walk", "bfs_filter"),
    "bzf_walk": ("bzf_start", "bge_walk"),
    "bzf_gap": ("bzf_change", "bzf_lift", "bzf_same"),
    "bzf_step": ("bzf_lift_diff", "bzf_more"),
    "bzf_bound": ("bzf_gap", "bzf_step", "bzf_walk", "bfs_step"),
    "bzf_maximum": ("bzf_peak",),
    "bzf_read_iff": ("byy_local", "bzf_hit", "bzf_of_count"),
    "bzf_detect": ("bzf_maximum", "bzf_bound", "bzf_nonzero", "bzf_read", "bzf_of_count"),
    "bzf_cross": ("bzf_detect",),
    "bzf_copies": ("bcu_loss", "byd_count", "byd_multiple"),
    "bzf_union": ("byy_pair", "bzf_copies", "byy_move"),
    "bzf_scale": ("bzf_cross", "bzf_live", "bzf_layer"),
    "bzf_moment": ("bzc_moment", "bk_single", "count_remainder"),
    "bzf_seen": ("bzf_union", "bzf_moment", "bk_unit"),
    "bzf_fresh": ("count_prime_factor",),
    "bzf_mute": ("bzf_fresh", "bzf_scale", "bze_large", "bze_test"),
    "bzf_classify": ("bzf_mute", "bzf_union"),
    "bzf_full": ("bzf_classify",),
    "bzf_rank": ("bzf_seen", "byy_match", "byy_rank", "bsg_marks"),
    "bzf_obstruction": ("bzf_rank", "bzf_seen", "bzf_full"),
    "bzf_covered": ("bxz_prefix_div", "bzb_jump", "bl_prime", "bsz_power", "bmo_mul"),
    "bzf_window": ("bzf_covered", "bxz_prefix", "byo_less", "bzd_cross", "bzf_cross"),
    "bzf_challenge": ("bzf_window", "count_common_multiple", "bxz_make", "bxz_support",
                      "bxz_compare", "bv_witness"),
    "bzf_core": ("bzf_cross", "bzf_classify"),
    "bzf_direct": ("polar_select", "bzf_core", MEMBER),
    "bzf_joint": ("bzf_rank", "bzf_obstruction"),
    "bzf_return": ("bzf_direct", "bzf_joint", "bze_core", "bze_joint", "bxz_example",
                   "bzf_challenge", MEMBER),
}
ROUTES = {
    "bzf_direct": ("polar_select", "bzf_maximum", "bzf_step", "bzf_walk", "bzf_union",
                   "bzf_scale", "bzf_fresh", "bze_many", "bze_uniform", "bze_test"),
    "bzf_rank": ("bzf_moment", "bzf_union", "bzc_moment", "byy_rank"),
    "bzf_obstruction": ("bzf_mute", "bzf_detect", "bzf_moment", "bzf_live", "bze_large"),
}
STATEMENTS = {
    "BZfBound": (POWER, MUL, SUM, "Box"),
    "BZfPeak": ("BZfStride", "BKAt", "BZfBound", "BZfRead", "BZfHit", "BYyHit", "Within", "Box"),
    "BZfColumn": ("BZfPeak", "CountDvd", "BFsInside", "BFsKeep", "BOTotal", MUL, SUM, ROW),
    "BZfCopies": ("BMvRead", "BKAt", MUL, SUM),
    "BZfSignal": ("BZfStride", "BKAt", "BFsKeep", "BFsInside", "BZfCopies", "Within", SUM, ROW),
    "BZfMute": ("BZcMoment", "BLWeight", "BZdCross", "CountPrime", "CountDvd", "BZfSignal"),
    "BZfSeen": ("BZcMoment", "CountPrime", "CountDvd", "Smaller", "BKAt", "BZfHit"),
    "BZfCore": ("BUCoeff", "BORepeat", "BZdCross", "BZfColumn", "BCuList", "BZfMute", "BOFades"),
    "BZfJoint": ("BUCoeff", "BORepeat", "BUIndependent", "BVPick", "BYySub", "BZfSeen",
                 "BZfMute", "BOFades"),
    "BZfWindow": ("BZcMoment", "BUCoeff", "BODiv", "BOTotal", "BEBox", "BLWeight",
                  "BZdCross", "BZfColumn", "CountDvd", "CountPrime", MUL, SUM),
    "BZfChallenge": ("BUIndependent", "BXzAgreement", "BACovers", "BZfWindow",
                     "CountPrime", "Smaller", "BSpAvoid", "BUMask", "Within", SUM),
    "BZfResult": ("BZeResult", "BZfCore", "BZfJoint", "BZfChallenge"),
    "bzf_return": ("BZfResult",),
    "bzf_model": ("BZfResult",),
}
NO_TEST = supplier.NO_TEST
NO_RANK = supplier.NO_RANK
INDEPENDENT = {
    **{key: NO_TEST for key in ("BZfColumn", "BZfSeen", "BZfMute", "BZfSignal", "BZfCopies",
                               "bzf_bound", "bzf_detect", "bzf_cross", "bzf_scale", "bzf_union",
                               "bzf_moment", "bzf_seen")},
    "BZfWindow": NO_TEST,
    # BXzAgreement includes transfer of BUClaim in both directions.
    "BZfChallenge": ("BUBSD", "BUStep"),
    "bzf_covered": NO_TEST,
    "bzf_rank": ("BOFades", "BOThin", "BUBSD", "BUClaim"),
    "bzf_direct": NO_RANK,
    "bzf_joint": ("BUBSD", "BUClaim", "BUStep", "bze_joint"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed full_support reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed full_support files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bzf_core without the bzf_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed full_support kernel")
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
