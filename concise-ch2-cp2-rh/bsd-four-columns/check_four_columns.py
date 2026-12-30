"""Check the complete four-column scan.

--build [BZaModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-column-pairs"))
import check_column_pairs as supplier
from check_column_pairs import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-four-columns"
PREFIX = "BZa"
ENTRY, MODEL, RESULT = (NS + n for n in ("bza_return", "bza_model", "BZaResult"))
CORE_ENTRY = NS + "bza_direct"
LEDGER_KEY = "column_pairs_summary_sha256"
BSD_LEDGER = "35fadb544546189fdf4404914fd45d5970d9b79c9d430eb5808f48df024a76d7"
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
    "bza_line": ("bza_zero", "bza_perm", "bza_line_at"),
    "bza_singleton": ("bza_line", "bza_separate", "bza_cancel", "bza_still"),
    "bza_unpaired": ("bza_singleton", "bza_unpaired_turn", "bza_unpaired_flip"),
    "bza_spread": ("bza_original", "bza_transfer", "bza_left", "bza_right"),
    "bza_upper": ("bza_pairs", "bza_unpaired", "bza_size", "bza_spread"),
    "bza_orbit": ("bza_orbit_expand", "bza_orbit_sign", "bza_perm", "bza_cells"),
    "bza_cost": ("bza_pay", "bza_all_cost", "bza_rest_cost", "bza_power_count"),
    "bza_axis": ("bza_axis_mask", "byz_prime", "byz_square", "bza_trace"),
    "bza_axis_four": ("bza_axis", "bza_three"),
    "bza_quartic": ("bza_axis_four", "bza_cost", "bza_upper", "bza_reduce", "byz_prime"),
    "bza_save": ("bza_small", "bza_quartic"),
    "bza_core": ("bza_unpaired", "bza_upper", "bza_quartic", "bza_save"),
    "bza_direct": ("polar_select", "bza_core", MEMBER),
    "bza_pick_start": ("bmv_hold", "be_prefix"),
    "bza_pick": ("bza_pick_start", "bza_save", "byz_shift", "bmv_filter", "bmv_gap"),
    "bza_uniform": ("bza_save", "byz_shift", "bmv_forward", "bmv_filter", "be_prefix"),
    "bza_tests": ("bza_pick", "bza_uniform", "bmv_some"),
    "bza_marks": ("byy_test", "be_read", "bo_supply"),
    "bza_meet": ("bza_tests", "bza_marks", "byy_rank", "byy_value"),
    "bza_last_prime": ("bpg_prime", "bpg_move", "bqh_back"),
    "bza_eventually": ("bza_last_prime", "count_primes_unbounded", "divisor_within"),
    "bza_edge": ("byy_match", "byy_test", "byy_spectrum", "bza_eventually", "bza_tests"),
    "bza_locked": ("bza_edge", "byy_rank", "bsg_marks"),
    "bza_joint": ("bza_tests", "bza_meet", "bza_last_unique", "bza_eventually", "bza_locked"),
    "bza_return": ("bza_direct", "bza_joint", "byz_core", "byz_joint", MEMBER),
}
ROUTES = {
    "bza_direct": ("polar_select", "bza_line", "bza_zero", "bza_singleton", "bza_spread",
                   "bza_unpaired", "bza_pairs", "bza_upper", "bza_orbit", "bza_four",
                   "bza_cost", "bza_axis", "byz_square", "bza_quartic", "bza_save"),
    "bza_tests": ("bza_quartic", "bza_pick_start", "byz_shift", "bza_save", "bza_upper",
                  "bza_uniform", "bza_pick", "be_total", "be_short"),
    "bza_meet": ("byy_match", "byy_rank", "byy_value", "bza_marks", "bza_uniform", "bza_quartic"),
    "bza_locked": ("byy_rank", "byy_spectrum", "byy_test", "bza_pick", "bza_uniform",
                   "bza_eventually", "bza_quartic", "bza_edge"),
    "bza_return": ("bza_direct", "bza_joint", "byz_joint", "BUBSD", "BUClaim", "bu_step"),
    "bza_model": ("bza_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BZaTrace": ("BYzSum", "BZaCell"),
    "BZaSum": ("BZaFold",),
    "BZaPower": ("BZaTimes", "BZaTrace"),
    "bza_unpaired": ("BZaPair", "BZaFour", "BZaSum", "CountPrime", ROW),
    "bza_upper": ("BZaPower", "BZaSum", "CountPrime", "Within", SUM, MUL),
    "bza_quartic": ("BUMask", "CountPrime", "CountDvd", "BUCoeff", "Within", SUM, MUL),
    "BZaCore": ("BZaFour", "BZaPair", "BZaPower", "BZaSum", "BUCoeff", "BUMask", "Within", SUM, MUL),
    "bza_direct": ("BZaCore",),
    "BZaOne": ("BMvPick", COUNT, ROW, "Within"),
    "BZaAll": ("BUCoeff", "BORepeat", "BOTotal", "BEBox", "Within", "CountDvd"),
    "bza_pick": ("BUCoeff", "BORepeat", "BMvPick", "BOThin", "BUMask"),
    "bza_uniform": ("BUCoeff", "BORepeat", "BOTotal", "BEBox", "BOThin", "BUMask"),
    "bza_tests": ("BUCoeff", "BORepeat", "BOFades", "BZaOne", "BZaAll"),
    "BZaMarks": ("BYyHit", "BCuList", "BMvRead", "Box", SUM, MUL),
    "bza_meet": ("BUIndependent", "BUCoeff", "BOFades", "BVPick", "BYyChecks", "BZaMarks"),
    "BZaLast": ("CountPrime", "Within"),
    "bza_last_unique": ("BZaLast", ROW),
    "bza_eventually": ("BZaLast", "Within", "CountDvd"),
    "BZaEdge": ("BZaLast", "BYyHit", "BMvRead", "BEBox", "CountDvd"),
    "bza_edge": ("BZaEdge", "BYyFit", "BCuList", "BOFades", "BUCoeff", "BORepeat"),
    "bza_locked": ("BZaEdge", "BYySub", "BVPick", "BUIndependent", "BOFades", "BUCoeff", "BORepeat"),
    "BZaJoint": ("BUIndependent", "BUCoeff", "BORepeat", "BOFades", "BZaOne", "BZaAll",
                 "BVPick", "BYyChecks", "BZaMarks", "BZaLast", "BYySub", "BZaEdge"),
    "BZaResult": ("BYzResult", "BZaCore", "BZaJoint"),
    "bza_return": ("BZaResult",),
    "bza_model": ("BZaResult",),
}
NO_RANK = ("BUIndependent", "BUFree", "BUClaim", "BUStep", "BUBSD")
NO_GROWTH = ("BOFades", "BOThin", "BYySmall", "BZaMarks", "BEFilter")
INDEPENDENT = {
    "bza_upper": NO_RANK + NO_GROWTH + ("BUCoeff", "BORepeat", "BUMask"),
    "bza_quartic": NO_RANK + NO_GROWTH,
    "bza_direct": NO_RANK + NO_GROWTH,
    "bza_save": NO_RANK + NO_GROWTH,
    "bza_eventually": NO_RANK + NO_GROWTH + ("BUCoeff", "BORepeat", "BUMask", "BCuList", "BYyHit"),
    "BZaOne": NO_RANK + ("BOFades", "BOThin"),
    "BZaAll": NO_RANK + ("BOFades", "BOThin"),
    "BZaMarks": NO_RANK + ("BOFades", "BOThin"),
    "BZaEdge": NO_RANK + ("BOFades", "BOThin"),
    "bza_tests": NO_RANK,
    "bza_meet": ("BUBSD", "BUClaim", "BUStep", "byy_together"),
    "bza_locked": ("BUBSD", "BUClaim", "BUStep", "byy_together", "bza_meet"),
}


def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed column_pairs reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed column_pairs files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bza_core without the bza_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed column_pairs kernel")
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
