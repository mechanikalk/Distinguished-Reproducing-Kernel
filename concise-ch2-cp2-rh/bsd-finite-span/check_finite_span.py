"""Audit the effect of finite line closure.

--build [BZkModule ...] compiles incrementally. --replay builds and rechecks
the full closure, --inventory compares saved evidence, and --record replaces
the ledger on an intentional source change.
"""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "bsd-spacing-density"))
import check_spacing_density as supplier
from check_spacing_density import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-finite-span"
PREFIX = "BZk"
ENTRY, MODEL, RESULT = (NS + n for n in ("bzk_return", "bzk_model", "BZkResult"))
LEDGER_KEY = "spacing_density_summary_sha256"
BSD_LEDGER = "55a9ce136047b2e1dcbe8bec6ae90ff3e5d19e3b75f1a545477cf8913f5aaf81"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
ROUTES = {
    "bzk_change": ("bce_seen", "bu_decide", "bce_hit", "bsq_delete", "ba_single", "bv_cut"),
    "bzk_mark": ("bzk_change", "bgb_list", "bsq_sum", "bsq_face", "bzk_point"),
    "bzk_face": ("bzk_mark", "bzk_extend", "bzk_seed"),
    "bzk_start": ("bce_clear", "bce_cover", "bzk_gather"),
    "bzk_closed": ("bce_clear", "bzk_on", "bzk_extend", "bzk_gather", "bzk_sound"),
    "bzk_fixed": ("bce_fit", "bzk_one", "bzk_point", "bzk_extend"),
    "bzk_now": ("bzk_fixed", "bce_fit", "bce_prime", "bu_mask"),
    "bzk_reverse": ("bzk_face", "bzk_seed", "bgb_list", "bsq_reverse"),
    "bzk_tail": ("bzk_now", "bzk_reverse", "bzk_face", "bsq_exact", "bgb_region"),
    "bzk_span": ("bu_span", "bzk_sound", "bzk_closed", "bzk_start"),
    "bzk_step": ("bzk_span", "bzk_closed", "bu_span"),
    "bzk_lift": ("bu_more", "bzk_step", "bzk_span", "bzk_empty"),
    "bzk_restore": ("bu_more", "bzk_step", "bzk_span", "bzk_empty"),
    "bzk_chain": ("bzk_transfer", "bzk_tail"),
    "bzk_rank": ("bzk_now", "bzk_lift", "bzk_restore", "bzk_chain"),
    "bzk_result": ("bxd_result", "bzk_face", "bzk_now", "bzk_fixed", "bzk_rank",
                   "bzk_tail", "bzk_chain", "bu_reading", "bgb_eight"),
    "bzk_return": ("polar_select", "bzk_result"),
    "bzk_model": ("bzk_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BZkOn": ("BCeIn", SUM, MUL),
    "BZkRead": ("BCeIn", "BZkOn", SUM, MUL, ROW),
    "BZkNow": ("BZkRead", "BCeFit", "BVInsert", "BOTotal", "BCeWide", "CountPrime", "CountDvd"),
    "BZkMark": ("BARead", "BSqAt", "BVInsert", ROW),
    "BZkTail": ("BZkRead", "BZkMark", "BCeWide", "CountPrime", "CountDvd", "Within", MUL),
    "BZkChain": ("BZkStep", SUM, ROW),
    "bzk_change": ("BARead", "BCuFresh", "BVInsert", "BUPoint", ROW),
    "bzk_face": ("BZkRead", "BUPoint", "BZkMark", "BSqFace", "BUCoeff", "BORepeat"),
    "bzk_span": ("BZkBox", "BUClosed", "BULive", "BUSpan"),
    "bzk_step": ("BZkStep", "BUFree", "BULive", "BUClosed"),
    "bzk_tail": ("BZkNow", "BZkTail", "BUCoeff", "BOFades", "BORepeat"),
    "bzk_rank": ("BZkChain", "BZkNow", "BZkTail", "BUIndependent", "BOFades", "BUCoeff"),
    "BZkResult": ("BXdResult", "BORepeat", "BUCoeff", "BUMask", "BOFades", "BUIndependent",
                  "BZkNow", "BZkTail", "BZkChain", "BZkMark", "BZkRead", "BSqFace", "BOTotal"),
}

# The two observations cannot use point membership, freedom or a fading
# conclusion. In particular the only local test in their grid is BUHit.
NO_RANK = ("BUPoint", "BULive", "BUOn", "BULine", "BUClosed", "BUSpan", "BUFree",
           "BUChain", "BUIndependent", "BVPick", "BCeTrial", "BOFades", "BOThin", "BUBSD")
INDEPENDENT = {
    "BZkOn": NO_RANK + ("BUHit", "BORepeat", "BUCoeff"),
    "BZkRead": NO_RANK + ("BUHit", "BORepeat", "BUCoeff"),
    "BZkStep": NO_RANK + ("BZkRead", "BZkNow", "BZkTail"),
    "BZkChain": NO_RANK + ("BZkRead", "BZkNow", "BZkTail"),
    "BZkNow": NO_RANK + ("BZkTail", "BZkBox", "BSqAt"),
    "BZkMark": NO_RANK + ("BZkNow", "BZkBox", "BSqFace"),
    "BZkTail": NO_RANK + ("BZkNow", "BZkBox", "BSqFace"),
    "BZkBox": ("BOFades", "BOThin", "BUIndependent", "BUFree", "BUSpan", "BUClosed"),
    "bzk_closed": ("BOFades", "BOThin", "BUIndependent", "BUFree"),
    "bzk_step": ("BOFades", "BOThin", "BUIndependent"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed spacing_density reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed spacing_density files")
    return sources


DIRECT = {n: deps for n, deps in ROUTES.items() if n not in ("bzk_return", "bzk_model")}
DIRECT["bzk_return"] = ("polar_select", "bzk_result")


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bzk_result without the bzk_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed spacing_density kernel")
    rows, proofs, *_ = json.loads(raw)
    # The new proof calls bxd_result directly. Compare every inherited
    # declaration and proof except the previous return and model wrappers,
    # which only occur in the pinned supplier's own kernel.
    pinned = {row[0]: row for row in rows}
    statements = {row[0]: row for row in proofs}
    wrappers = {supplier.ENTRY, supplier.MODEL}
    for table, previous in ((data, pinned), (records, statements)):
        require(previous.keys() - table.keys() == wrappers, "Changed inherited closure")
        for name in previous.keys() - wrappers:
            require(table[name] == previous[name], "Changed inherited declaration " + name)
    # Run the predecessor's direct-use checks on its actual entry, never
    # inserting pinned declarations into the fresh kernel's proof graph.
    supplier.check_predecessors(pinned, statements)


if __name__ == "__main__":
    points.main(BRANCH)
