"""Check the earlier double totals in the large prime contribution.

--build [BYlModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-strict-return"))
import check_strict_return as supplier
from check_strict_return import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-prime-tail"
PREFIX = "BYl"
ENTRY, MODEL, RESULT = (NS + n for n in ("byl_return", "byl_model", "BYlResult"))
CORE_ENTRY = NS + "byl_direct"
LEDGER_KEY = "strict_return_summary_sha256"
BSD_LEDGER = "1a62fe218aeaaec1be2dc5d6ca518bb2d3597c5dca94891ee184f9bd1bd1ed5e"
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
    "byl_price": ("bk_interpolate", "bk_stride"),
    "byl_outer": ("byl_price", "byj_sum", "bqr_scan"),
    "byl_bound": ("byl_outer", "byl_pay"),
    "byl_choose": ("bwn_root", "bpg_prime", "bo_exists"),
    "byl_range": ("byj_sparse", "bds_harmonic_add"),
    "byl_packet": ("bqr_cover", "bsm_size", "bqr_scan"),
    "byl_same": ("bqr_weight", "bk_same"),
    "byl_step": ("byl_cut", "byl_bound", "byl_contract", "byl_packet"),
    "byl_initial": ("bds_finite",),
    "byl_start": ("byl_initial", "byl_step"),
    "byl_lower": ("byl_initial", "byl_step", "byj_sparse"),
    "byl_limit": ("byl_start", "byl_lower"),
    "byl_value": ("byl_packet", "byl_same", "bk_same"),
    "byl_inside": ("byl_value", "bsm_transfer", "bo_cases"),
    "byl_tail": ("byl_limit", "byl_value", "byl_range", "bsm_absolute", "be_after"),
    "byl_marks": ("bqr_marks", "byl_range", "byl_choose", "byl_cut"),
    "byl_grid": ("byl_packet", "bqr_fold", "bqr_balance", "byl_same", "bk_same"),
    "byl_collect": ("bqr_scan",),
    "byl_joint": ("byl_marks", "byl_collect", "byl_grid", "bfs_thin", "byl_tail", "bsp_factor"),
    "byl_core": ("byl_unique", "byl_choose", "byl_range", "byl_inside", "byl_limit", "byl_tail"),
    "byl_direct": ("polar_select", "byl_core", MEMBER),
    "byl_return": ("byl_direct", "byl_joint", "byk_core", "byk_start", "byk_joint", MEMBER),
}
ROUTES = {
    "byl_direct": ("BYlAt", "BYlTail", "BYlValue", "BYlCut", "BYlPart", "byl_limit", "byl_inside",
                   "byl_lower", "byl_start", "byl_price", "byl_step", "byj_sparse", "bk_interpolate"),
    "byl_return": ("BYkResult", "BYlJoint", "BYlSmall", "BYlGrid", "BYlMarks", "byl_collect",
                   "bqr_marks", "bqr_balance", "BUIndependent", "BOFades", "BUBSD", "BUCoeff"),
}
CLAIMS = ("BUBSD", "BUClaim", "BUStep", "BOThin", "BOFades")
RANK = ("BUIndependent", "BUFree", "BUAdvance", "BUChain", "BZkStep", "BYgChain", "BVPick")
INDEPENDENT = {
    **{n: CLAIMS + RANK for n in ("byl_price", "byl_pay", "byl_outer", "byl_bound", "byl_cut",
                                  "byl_range", "byl_step", "byl_lower", "byl_start", "byl_limit",
                                  "byl_inside", "BYlGrid", "BYlSmall", "BYlTail", "BYlValue")},
    **{n: RANK + ("BUClaim", "BUBSD", "BUStep", "BOFades")
       for n in ("byl_tail", "byl_grid", "byl_direct", "BYlCore")},
    **{n: CLAIMS + ("BUIndependent", "BUChain", "BUAdvance", "BVPick")
       for n in ("BYlMarks", "byl_collect")},
    "byl_marks": CLAIMS + ("BUAdvance",),
    "byl_joint": ("BUClaim", "BUBSD", "BUStep", "BUAdvance"),
}
STATEMENTS = {
    "BYlCut": ("BWnRoot", "CountPrime", "BOScan", "BAOnes", SUM, MUL),
    "BYlPart": ("BOScan", "BLAt", "CountPrime", "Within", "BAOnes"),
    "BYlValue": ("BYlPart", "BOTotal", SUM),
    "BYlAt": ("BYlValue", "BYlCut", "BEBox"),
    "BYlTail": ("BYlAt", COUNT, ROW, "Within"),
    "BYlGrid": ("BOTotal", "BFsKeep", "BLIndex", "BLWeight", "BYlPart", "BOScan", SUM),
    "BYlMarks": ("BYlCut", "CountPrime", "BLWeight", "BGdPath", "CountRead", "BVLeft"),
    "BYlSmall": ("BYlCut", "BYlGrid", "BEBox"),
    "BYlJoint": ("BUIndependent", "BOFades", "BUCoeff", "BYlSmall", "BYlMarks", "BYlGrid",
                 "BYlValue", "BGdPath", "BVLeft", "CountRead"),
    "BYlCore": ("BYlCut", "BOData", "BOThin", "BYlTail", "BYlValue", "BODiv", "BKAt", "BEAfter"),
    "BYlResult": ("BYkResult", "BYlCore", "BYlJoint", "BUCoeff", "BORepeat"),
    "byl_step": ("BYlAt", "BOTotal", "BEBox", "Box"),
    "byl_limit": ("BYlAt", "BEAfter", "BOData"),
    "byl_direct": ("BYlCore",),
    "byl_return": ("BYlResult",),
    "byl_model": ("BYlResult",),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed strict return reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed strict return files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byl_core without the byl_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed strict return kernel")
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
