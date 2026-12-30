"""Check the aggregate signed prime reading and the column collisions.

--build [BYzModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-cross-difference"))
import check_cross_difference as supplier
from check_cross_difference import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-column-pairs"
PREFIX = "BYz"
ENTRY, MODEL, RESULT = (NS + n for n in ("byz_return", "byz_model", "BYzResult"))
CORE_ENTRY = NS + "byz_direct"
LEDGER_KEY = "cross_difference_summary_sha256"
BSD_LEDGER = "8fdf0ff79c9cb775748b71a1fe9b804f9b8bff2a6dd52758c0b765be6e40835f"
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
DIRECT = {
    "byz_prime": ("bcv_trace", "byz_columns"),
    "byz_diff": ("byz_sq_diagonal", "byz_sq_off"),
    "byz_mix": ("byz_diff", "byz_mix_grid", "byz_mix_count"),
    "byz_mass": ("byz_once", "byz_swap"),
    "byz_cost": ("byz_mix",),
    "byz_raw": ("byz_dot", "byz_charge", "byz_charge_row"),
    "byz_moment": ("byz_mass", "byz_raw", "byz_center"),
    "byz_band": ("byz_extra", "byz_fiber"),
    "byz_bound": ("byz_band", "byz_moment"),
    "byz_tight": ("byz_first", "byz_band", "byz_moment"),
    "byz_six": ("byz_six_block", "byz_six_sign", "byz_six_decide"),
    "byz_paid": ("byz_prime", "byz_nonzero", "byz_pack", "byz_six", "byz_scale_cube"),
    "byz_square": ("byz_tight", "byz_paid", "be_order"),
    "byz_core": ("byz_mix", "byz_bound", "byz_prime", "bo_prime", "byz_square"),
    "byz_direct": ("polar_select", "byz_core", MEMBER),
    "byz_save": ("byz_small", "byz_square"),
    "byz_shift": ("be_total", "be_short", "be_diff"),
    "byz_pick_start": ("bmv_hold", "be_prefix"),
    "byz_pick": ("byz_pick_start", "byz_save", "byz_shift", "bmv_filter", "bmv_gap"),
    "byz_uniform": ("byz_save", "byz_shift", "bmv_forward", "bmv_filter", "be_prefix"),
    "byz_tests": ("byz_pick", "byz_uniform", "bmv_some"),
    "byz_marks": ("byy_test", "be_read", "bo_supply"),
    "byz_meet": ("byz_tests", "byz_marks", "byy_rank", "byy_value"),
    "byz_joint": ("byz_tests", "byz_meet"),
    "byz_return": ("byz_direct", "byz_joint", "byy_core", "byy_joint", MEMBER),
}
ROUTES = {
    "byz_direct": ("polar_select", "byz_diff", "byz_mix", "byz_moment", "byz_band",
                   "byz_scale_cube", "byz_six", "byz_square", "byz_prime", "byz_first"),
    "byz_tests": ("byz_square", "byz_pick_start", "byz_shift", "byz_save", "byz_moment",
                  "byz_uniform", "byz_pick", "be_total", "be_short"),
    "byz_meet": ("byy_match", "byy_rank", "byy_value", "byz_marks", "byz_uniform", "byz_square"),
    "byz_return": ("byz_direct", "byz_joint", "byy_joint", "BUBSD", "BUClaim", "bu_step"),
    "byz_model": ("byz_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BYzTrace": ("BYzSum", "BYzCol", SUM),
    "byz_mix": ("BYzRoot", "BYzProd", "BYzSum", "BVAt", "CountPrime", "CountDvd", SUM),
    "byz_moment": ("BYzEqual", "BYzTrace", "BYzProd", "BYzSum", SUM, MUL),
    "byz_bound": ("BYzEqual", "BYzTrace", "Within", COUNT, SUM, MUL),
    "byz_square": ("BUMask", "CountPrime", "CountDvd", "BUCoeff", "Within", SUM, MUL),
    "BYzCore": ("BYzRoot", "BYzEqual", "BYzTrace", "BUCoeff", "BORepeat", "BUMask", "Within", SUM, MUL),
    "byz_direct": ("BYzCore",),
    "BYzOne": ("BMvPick", COUNT, ROW, "Within"),
    "BYzAll": ("BUCoeff", "BORepeat", "BOTotal", "BEBox", "Within", "CountDvd"),
    "byz_pick": ("BUCoeff", "BORepeat", "BMvPick", "BOThin", "BUMask"),
    "byz_uniform": ("BUCoeff", "BORepeat", "BOTotal", "BEBox", "BOThin", "BUMask"),
    "byz_tests": ("BUCoeff", "BORepeat", "BOFades", "BYzOne", "BYzAll"),
    "BYzMarks": ("BYyHit", "BCuList", "BMvRead", "Box", SUM, MUL),
    "byz_meet": ("BUIndependent", "BUCoeff", "BOFades", "BVPick", "BYyChecks", "BYzMarks"),
    "BYzJoint": ("BUIndependent", "BUCoeff", "BORepeat", "BOFades", "BYzOne", "BYzAll",
                 "BVPick", "BYyChecks", "BYzMarks"),
    "BYzResult": ("BYyResult", "BYzCore", "BYzJoint"),
    "byz_return": ("BYzResult",),
    "byz_model": ("BYzResult",),
}
NO_RANK = ("BUIndependent", "BUFree", "BUClaim", "BUStep", "BUBSD")
NO_GROWTH = ("BOFades", "BOThin", "BYySmall", "BYzMarks", "BEFilter")
INDEPENDENT = {
    "byz_moment": NO_RANK + NO_GROWTH + ("BUCoeff", "BORepeat", "BUMask"),
    "byz_square": NO_RANK + NO_GROWTH,
    "byz_direct": NO_RANK + NO_GROWTH,
    "byz_save": NO_RANK + NO_GROWTH,
    "BYzOne": NO_RANK + ("BOFades", "BOThin"),
    "BYzAll": NO_RANK + ("BOFades", "BOThin"),
    "BYzMarks": NO_RANK + ("BOFades", "BOThin"),
    "byz_tests": NO_RANK,
    "byz_meet": ("BUBSD", "BUClaim", "BUStep", "byy_together"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed cross_difference reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed cross_difference files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byz_core without the byz_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed cross_difference kernel")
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
