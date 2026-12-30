"""Check unrestricted choices of polynomial support on the original coefficient.

--build [BZeModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-signed-support"))
import check_signed_support as supplier
from check_signed_support import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-full-support"
PREFIX = "BZe"
ENTRY, MODEL, RESULT = (NS + n for n in ("bze_return", "bze_model", "BZeResult"))
CORE_ENTRY = NS + "bze_direct"
LEDGER_KEY = "signed_support_summary_sha256"
BSD_LEDGER = "6b124df3aca3130723578ee08d78ac6cc6b69914d6b396676a241fc71592f3de"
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
    "bze_filter": ("bze_trace", "bze_forward", "bze_trace_step"),
    "bze_start": ("bu_omit", "bfs_column", "bze_filter", "be_walk", "bo_layers"),
    "bze_diff": ("bze_forward_part", "bze_shift", "bze_safe"),
    "bze_walk": ("bze_start", "bge_walk", "bze_diff", "bfs_stable"),
    "bze_strip": ("bzc_strip", "bsp_avoid_more"),
    "bze_add": ("bze_strip", "bzc_move", STATE + "rpow_product"),
    "bze_lift": ("count_prime_induction", "bze_add"),
    "bze_collect": ("bzc_walk", "bzc_unit"),
    "bze_all": ("bze_lift", "bze_primes", "bze_collect", "bze_walk", "bzc_walk"),
    "bze_uniform": ("bze_all", "bzc_end"),
    "bze_power": ("bze_entry", "bsp_avoid_unit"),
    "bze_fresh": ("bzd_needed",),
    "bze_length": ("bzd_needed", "bzd_cap"),
    "bze_many": ("bze_fresh", "bze_length", "bzd_length"),
    "bze_large": ("bze_many", "bze_uniform"),
    "bze_test": ("bzd_cross", "bzb_nonunit", "bcv_class", "bzc_moment", "bfs_thin"),
    "bze_cells": ("bzd_square",),
    "bze_pair": ("bze_cells",),
    "bze_core": ("bze_test", "bze_uniform", "bze_large", "bze_power", "bze_all"),
    "bze_direct": ("polar_select", "bze_core", MEMBER),
    "bze_joint": ("bze_large", "bze_test", "bzb_together", "bze_marked", "bze_pair",
                  "bze_cells", "byy_rank", "bzb_cells", "bv_witness"),
    "bze_return": ("bze_direct", "bze_joint", "bzd_core", "bzd_joint", MEMBER),
}
ROUTES = {
    "bze_direct": ("polar_select", "bze_filter", "bze_diff", "bze_lift", "bze_power",
                   "bze_all", "bze_uniform", "bze_large", "bze_many", "bze_test", "bzc_moment"),
    "bze_uniform": ("bze_walk", "bze_trace", "bze_forward", "bze_trace_step", "bze_primes"),
    "bze_power": ("bze_entry",),
    "bze_joint": ("bze_pair", "bze_marked", "bzd_square", "bze_fresh", "byy_rank", "bze_test"),
}
STATEMENTS = {
    "BZeRestore": ("BZcBand", "BFsKeep", "BFsInside", "BSpCut", MUL),
    "BZeCost": ("BSpAvoid", "BZcBand", "BFsKeep", "BFsInside", POWER, MUL, "Within"),
    "BZePower": ("BZcSize", COUNT, ROW),
    "BZeUniform": ("BOTotal", "BEBox", "BFsInside", "BFsKeep", POWER, "Within"),
    "BZeLarge": ("BZdCross", "BZeMany", "Within"),
    "BZeMany": ("CountLength", POWER, "CountDvd", MUL, "Smaller", "Within"),
    "BZeQuiet": ("BZcMoment", "BZdCross", "BLWeight", "BZeMany"),
    "BZeAt": ("BZcChange", "BZdCells", "BOTotal", "BFsKeep", "Smaller", "Within", MUL, SUM),
    "BZePair": ("BZdCross", "BZeAt", "CountDvd"),
    "BZeMarked": ("BZdCross", "BZeAt", "CountDvd", "CountLength", POWER, MUL, "Smaller"),
    "BZeCore": ("BUCoeff", "BORepeat", "BZeCost", "BZeUniform", "BZePower",
                "BZeLarge", "BOFades", "BZeQuiet"),
    "BZeJoint": ("BUCoeff", "BORepeat", "BUIndependent", "BVPick", "BYySub", "BZdCells",
                 "BZePair", "BZeMarked", "BZeLarge", "BOFades", "BZeQuiet"),
    "BZeResult": ("BZdResult", "BZeCore", "BZeJoint"),
    "bze_return": ("BZeResult",),
    "bze_model": ("BZeResult",),
}
NO_RANK = supplier.NO_RANK
NO_TEST = supplier.NO_TEST
INDEPENDENT = {
    **{key: NO_TEST + ("BSpRough",) for key in
       ("BZePower", "BZeUniform", "BZeMany", "BZeLarge", "BZeQuiet", "BZePair", "BZeMarked")},
    **{key: NO_TEST for key in ("bze_lift", "bze_power", "bze_uniform", "bze_large", "bze_many")},
    "bze_pair": NO_RANK + ("BOFades",),
    "bze_direct": NO_RANK + ("bzc_uniform", "bzd_large", "bzd_test"),
    "bze_joint": ("BUBSD", "BUClaim", "BUStep", "bzd_joint"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed signed_support reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed signed_support files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bze_core without the bze_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed signed_support kernel")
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
