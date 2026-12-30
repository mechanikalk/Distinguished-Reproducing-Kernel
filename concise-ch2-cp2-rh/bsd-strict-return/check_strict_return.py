"""Check the forced quotient in the signed total under strict span drops.

--build [BYkModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-grid-split"))
import check_grid_split as supplier
from check_grid_split import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-strict-return"
PREFIX = "BYk"
ENTRY, MODEL, RESULT = (NS + n for n in ("byk_return", "byk_model", "BYkResult"))
CORE_ENTRY = NS + "byk_direct"
LEDGER_KEY = "grid_split_summary_sha256"
BSD_LEDGER = "5f8de79f5c10fb8fd1e308f86102b920ec0de445c7357c9ec81bafe2dc210cf9"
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
    "byk_pole": ("bu_seed", "bsim_meet", "bu_replace", "bsim_pole", "bu_nested"),
    "byk_width": ("bv_map", "bor_proportion"),
    "byk_isolate_except": ("bqr_single", "bhc_prime"),
    "byk_isolate": ("byk_isolate_except",),
    "byk_first": ("bmag_small", "bsm_size", "bk_upper"),
    "byk_term": ("bo_next", "bq_box_diff"),
    "byk_round": ("bq_box_diff", "bcl_short"),
    "byk_force": ("byk_gap", "byk_round", "byk_term", "byk_isolate", "bv_witness", "bce_after"),
    "byk_split": ("byj_transfer", "byj_rest", "bge_sub", "bo_total_iff", "bfs_totals", "bds_fold"),
    "byk_output": ("byk_split", "bds_change"),
    "byk_mark": ("byk_width", "byk_force", "byk_split", "byj_mark_weight"),
    "byk_early": ("bo_prefix",),
    "byk_prefix": ("byk_pole", "byk_first", "byk_early", "byk_mark"),
    "byk_depth": ("bo_index", "bo_layers", "byk_output", "byk_first", "bcr_start", "bo_replace"),
    "byk_trial": ("byk_prefix", "byk_first", "byk_output", "byj_picked", "bcr_start", "bo_replace"),
    "byk_joint": ("byk_trial", "byk_prefix", "byk_shrink", "byk_depth", "byj_picked"),
    "byk_core": ("byk_first", "byk_split", "byk_prefix"),
    "byk_direct": ("byk_core", "polar_select", MEMBER),
    "byk_start": ("byk_joint", "bo_begin"),
    "byk_return": ("byk_direct", "byk_joint", "byk_start", "byj_core", "byj_layer", "byj_picked",
                   "byj_pair", "byj_start", "broot_result", MEMBER),
}
ROUTES = {
    "byk_direct": ("BUCoeff", "BORepeat", "BYkSplit", "BYkPrefix", "byk_pole", "byk_width",
                   "byk_isolate", "byk_force", "byk_mark", "byk_first", "byk_term", "byk_gap",
                   "byk_round", "byk_split", "byj_transfer", "bmag_small", "bor_proportion"),
    "byk_return": ("BYjResult", "byk_joint", "byk_trial", "byk_depth", "byk_start", "byk_output",
                   "BYjObserved", "BUClaim", "BUBSD", "BUIndependent", "BOFades", "bo_index"),
}
CLAIMS = ("BUBSD", "BUClaim", "BUStep", "BOThin", "BOFades")
RANK = ("BUIndependent", "BUFree", "BUAdvance", "BUChain", "BZkStep", "BYgChain", "BVPick")
INDEPENDENT = {
    **{n: CLAIMS + RANK for n in ("byk_width", "byk_isolate", "byk_first", "byk_term", "byk_force",
                                  "byk_gap", "byk_round", "BYkSplit", "BYkTrial", "BYkPrefix")},
    **{n: RANK + ("BUClaim", "BUBSD", "BUStep", "BOFades")
       for n in ("byk_split", "byk_early", "byk_mark", "byk_output")},
    **{n: ("BUClaim", "BUBSD", "BUStep", "BUIndependent", "BOFades", "BVPick", "BUAdvance")
       for n in ("byk_pole", "byk_direct", "byk_prefix", "BYkCore")},
    "byk_depth": RANK + ("BUClaim", "BUBSD", "BUStep"),
    **{n: ("BUClaim", "BUBSD", "BUStep", "BUIndependent", "BUAdvance")
       for n in ("byk_trial", "byk_joint", "byk_start")},
}
STATEMENTS = {
    "BYkCore": ("BUCoeff", "BORepeat", "BCrSmall", "BODiv", "BYkSplit", "BUFree", "BYkPrefix"),
    "BYkSplit": ("BGeAdd", "BDsPass", "BYjRest"),
    "BYkPrefix": ("BVCell", "Within", "BYjMark", "BYkSplit", "BODiv", "BCrSmall"),
    "BYkDepth": ("BUCoeff", "BORepeat", "BYkSplit", "BCrSmall", "BOThin", "BOFades", ROW),
    "BYkTrial": ("BUPoint", "BUSpan", "BYjMark", "BOData", "BYkSplit"),
    "BYkJoint": ("BVPick", "BUSpan", "BUFree", "BYjObserved", "BYkPrefix", "BYkDepth", "BYkTrial",
                 "BOAgree", "BCrSmall", "BOThin", "BOFades", "BUCoeff"),
    "BYkStart": ("BUPoint", "BUFree", "BUCoeff", "BYkJoint"),
    "BYkResult": ("BYjResult", "BYkCore", "BYkStart", "BYkJoint", "BUCoeff", "BORepeat", "BVPick"),
    "byk_direct": ("BYkCore",),
    "byk_return": ("BYkResult",),
    "byk_model": ("BYkResult",),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed grid split reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed grid split files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byk_core without the byk_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed grid split kernel")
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
