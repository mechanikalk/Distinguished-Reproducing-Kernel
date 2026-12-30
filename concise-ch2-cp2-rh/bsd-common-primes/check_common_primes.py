"""Check removal of the entire depth increment at large primes.

--build [BYmModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-prime-tail"))
import check_prime_tail as supplier
from check_prime_tail import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-common-primes"
PREFIX = "BYm"
ENTRY, MODEL, RESULT = (NS + n for n in ("bym_return", "bym_model", "BYmResult"))
CORE_ENTRY = NS + "bym_direct"
LEDGER_KEY = "prime_tail_summary_sha256"
BSD_LEDGER = "755b6f1abae1e2de667eb28c84a20e1644581312a3ec78d9621e862706452878"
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
    "bym_range": ("byj_sparse", "byl_range", "byl_cut"),
    "bym_prefix": ("byl_price", "byj_sum", "bqr_scan"),
    "bym_pay": ("bym_prefix", "be_drop", "bq_box_mul"),
    "bym_split": ("bk_at_data", "bqr_keep", "bo_next"),
    "bym_gain": ("bym_range", "bym_split", "bym_pay", "be_reduce"),
    "bym_control": ("bym_gain", "be_factor"),
    "bym_error": ("byl_packet", "byl_same"),
    "bym_start": ("byl_initial", "bym_control", "be_reduce"),
    "bym_limit": ("bym_start", "bym_control", "bym_whole", "be_diff", "be_reduce"),
    "bym_zero": ("byl_choose", "byl_packet"),
    "bym_every": ("bym_limit", "bym_zero", "be_after"),
    "bym_base": ("bqr_fold", "bqr_increment", "bk_same", "byl_same"),
    "bym_move": ("bqr_scan", "bqr_small", "bk_at_data", "bqr_cover"),
    "bym_read": ("bym_move", "bsm_test"),
    "bym_restore": ("bym_base", "bym_read", "bym_error", "byl_packet"),
    "bym_pass": ("bym_limit", "bym_restore", "bym_every"),
    "bym_marks": ("byl_marks", "bo_index", "bo_prime", "bl_prime", "byl_range", "bu_mask"),
    "bym_joint": ("bym_marks", "bym_restore", "bym_pass", "bym_every", "bsp_factor", "bfs_thin"),
    "bym_core": ("bym_gain", "bym_limit", "bym_pass", "bym_every", "bym_restore"),
    "bym_direct": ("bym_core", "polar_select", MEMBER),
    "bym_return": ("bym_direct", "bym_joint", "byl_core", "byl_joint", MEMBER),
}
ROUTES = {
    "bym_direct": ("BYmMass", "BYmGain", "BYmFit", "BYmPass", "BYmRead", "BYmEvery",
                   "bym_start", "bym_gain", "bym_split", "bym_limit", "bym_read", "bym_move",
                   "byl_price", "byj_sparse", "bk_interpolate", "bqr_increment"),
    "bym_return": ("BYlResult", "BYmJoint", "BYmMarks", "bym_marks", "BYlMarks", "bo_index",
                   "BUIndependent", "BOFades", "BUBSD", "BUCoeff"),
}
CLAIMS = ("BUBSD", "BUClaim", "BUStep", "BOThin", "BOFades")
RANK = ("BUIndependent", "BUFree", "BUAdvance", "BUChain", "BZkStep", "BYgChain", "BVPick")
INDEPENDENT = {
    **{n: CLAIMS + RANK for n in ("bym_range", "bym_split", "bym_prefix", "bym_pay", "bym_gain",
                                  "bym_control", "bym_start", "bym_limit", "BYmRead", "BYmPass",
                                  "BYmFit", "BYmError", "BYmEvery", "bym_read")},
    **{n: RANK + ("BUClaim", "BUBSD", "BUStep", "BOFades", "BUCoeff")
       for n in ("bym_base", "bym_restore", "bym_pass", "bym_every", "bym_direct", "BYmCore")},
    "BYmMarks": CLAIMS + ("BUIndependent", "BUChain", "BUAdvance", "BVPick", "BLWeight"),
    "bym_marks": CLAIMS + ("BUAdvance",),
    "bym_joint": ("BUClaim", "BUBSD", "BUStep", "BUAdvance"),
}
STATEMENTS = {
    "BYmMass": ("BOScan", "BSmSize", "BLAt", "BAOnes", "CountPrime", "Within"),
    "BYmGain": ("BYlCut", "BOData", "BOTotal", "BEBox", "BYmMass", MUL),
    "BYmError": ("BYlCut", "BYmMass", "Box", MUL),
    "BYmFit": ("BYmError", "BOTotal", "BEBox", SUM),
    "BYmEvery": ("BYmError", "BEBox", "BOTotal", COUNT, ROW, SUM),
    "BYmBase": ("BFsKeep", "CountPrime", "Within", "BOTotal", "BOScan", "BLAt", SUM),
    "BYmRead": ("BYmBase", "BFsKeep", "CountPrime", "Within"),
    "BYmPass": ("BYmRead", "BYlCut", "BEBox", COUNT, ROW),
    "BYmMarks": ("BUCoeff", "BYlCut", "CountPrime", "Within", "BGdPath", "BVLeft", "CountRead", SUM),
    "BYmJoint": ("BYmMarks", "BYmPass", "BYmEvery", "BOFades", "BUIndependent", "BUCoeff",
                 "BYmRead", "BYmError", "BYlPart", "BOTotal"),
    "BYmCore": ("BYmPass", "BYmGain", "BYmEvery", "BYmFit", "BYmRead", "BORepeat", "BOThin"),
    "BYmResult": ("BYlResult", "BYmCore", "BYmJoint", "BUCoeff", "BORepeat"),
    "bym_limit": ("BYmFit", "BOTotal", "BYmError", "BEBox"),
    "bym_gain": ("BYmGain",),
    "bym_direct": ("BYmCore",),
    "bym_return": ("BYmResult",),
    "bym_model": ("BYmResult",),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed prime tail reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed prime tail files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bym_core without the bym_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed prime tail kernel")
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
