"""Audit growth of the negative prime-power weights.

--build [BXyModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-column-test"))
import check_column_test as supplier
from check_column_test import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-column-weight"
PREFIX = "BXy"
ENTRY, MODEL, RESULT = (NS + n for n in ("bxy_return", "bxy_model", "BXyResult"))
CORE_ENTRY = NS + "bxy_direct"
LEDGER_KEY = "column_test_summary_sha256"
BSD_LEDGER = "0df27849a554c847079cb9b92aedd7e7fc99df02e37e1f6949eb3c2c98f5951f"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
DIRECT = {
    "bxy_period": ("bxy_blank", "bfs_keep", "bmc_period", "bmc_split"),
    "bxy_zero_sum": ("bop_density", "bws_pack_drop"),
    "bxy_zero_entry": ("be_column_pair", "bnp_power_prime"),
    "bxy_zero": ("bxy_zero_entry", "bxy_zero_sum", "bxy_zero_half", "bnp_charge"),
    "bxy_scale": ("bxy_period", "bxy_zero", "bmc_ready", "bmc_cover"),
    "bxy_twice": ("bws_harmonic",),
    "bxy_harmonic": ("bxy_twice", "bws_scale", "bsz_flat_mono"),
    "bxy_stop": ("be_order", "be_mono", "bhc_assoc"),
    "bxy_upper_part": ("be_read", "bq_box_mul"),
    "bxy_upper_mass": ("bxy_upper_part", "bmag_ones"),
    "bxy_upper_mean": ("bcn_lead", "bcn_mean", "bhs_end"),
    "bxy_upper": ("bxy_upper_mass", "bxy_upper_mean", "bcn_mass_read"),
    "bxy_force": ("bxy_harmonic", "bxy_stop", "bws_lower", "bws_clear", "bcn_average_read"),
    "bxy_choice": ("bxy_scale", "bxy_upper", "bxy_force", "bxq_pad", "bxq_transfer", "bsp_factor"),
    "bxy_block": ("bxy_choice", "bnp_interval"),
    "bxy_late": ("bxy_stack", "bsp_tail_prefix", "ba_supply"),
    "bxy_level": ("bxy_block", "bxy_late"),
    "bxy_mass": ("bxy_level", "be_read"),
    "bxy_core": ("bxy_level", "bxy_mass"),
    "bxy_direct": ("polar_select", "bxy_core"),
    "bxy_marks": ("bv_join", "bxq_link", "bxy_level", "bxy_mass", "bwy_transfer_mass", "bws_together"),
    "bxy_joint": ("bxy_marks", "bxy_mass", "bxw_below", "bwy_run", "bwy_transfer_mass"),
    "bxy_return": ("bxy_direct", "bxy_joint", "bxq_core", "bxq_together", "bxw_core", "bvu_core", "bvu_joint", "bdv_core", "bdv_drop",
                   "bkr_bounds", "bkr_across", "bkr_identity", "bkr_only", "bkr_result", "bcd_result",
                   "bcd_drift", "bwy_result", "bwy_bound", "blj_result", "blj_prime", "bdr_result", "blo_result"),
}
ROUTES = {
    **DIRECT,
    "bxy_direct": ("polar_select", "bxy_period", "bxy_zero_sum", "bxy_zero_entry", "bmc_cover",
                   "bxy_stop", "bxy_upper_mass", "bxy_harmonic", "bxq_transfer", "bnp_interval"),
    "bxy_return": (*DIRECT["bxy_return"], "bxy_level", "bxy_marks", "bxq_rank", "bxw_rank"),
    "bxy_model": ("bxy_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "bxy_period": ("BSpAvoid", "CountDvd", "CountPrime", "BSpRough", "BAOnes", "BOScan", ROW),
    "bxy_zero_sum": ("CountPrime", "CountDvd", "BSpRough", "BOScan", "Within", MUL),
    "bxy_zero": ("BSpAvoid", "BUCoeff", "BWsHit", "BSpRough", "BOScan", "Within", ROW),
    "bxy_scale": ("BUCoeff", "BSpRough", "BWsHit", "BMcCover", "BSmSize"),
    "bxy_harmonic": ("BACovers", "BOScan", "BNpPart", "BAOnes", MUL, SUM),
    "bxy_upper": ("BXqBudget", "BACovers", "BCnCovers", "BOScan", "BOTotal", "BSpSlice", MUL),
    "bxy_force": ("BXqBudget", "BSpRough", "BWsHit", "BMcCover", "BOTotal", "BSpSlice"),
    "bxy_choice": ("BWsHit", "BSpRough", "BUCoeff", "BXqSpike", "BUMask"),
    "bxy_block": ("BNpOnly", "BAInterval", "BSpRough", "BUCoeff", "BXqSpike"),
    "BXyLevel": ("Within", "BACovers", "BACharge", "BOScan", COUNT, ROW, MUL),
    "bxy_level": ("BXyLevel", "BXqSpike", "BUCoeff", "BNpOnly", "BSpRough"),
    "bxy_mass": ("BEAfter", "BAUnbounded", "BUCoeff", "BNpOnly", "BSpRough"),
    "BXyCore": ("BUMask", "BUCoeff", "BXyLevel", "BXqSpike", "BEAfter", "BAUnbounded"),
    "BXyMarks": ("BUSpan", "BVList", "BPoOrder", "BXwGrid", "BXqGrid", "BXqLink",
                 "BUCoeff", "BXyLevel", "BXqSpike", "BEAfter", "BAUnbounded", "BWsTogether"),
    "BXyJoint": ("BXyMarks", "BUFree", "BUIndependent", "BEAfter", "BAUnbounded", "BUCoeff", "BWsRun"),
    "bxy_direct": ("BXyCore",),
    "BXyResult": ("BXqResult", "BXyCore", "BXyJoint"),
    "bxy_return": ("BXyResult",),
    "bxy_model": ("BXyResult",),
}
NO_FADE = ("BUBSD", "BUClaim", "BOFades", "BOThin")
NO_RANK = NO_FADE + ("BUIndependent", "BUChain", "BUFree", "BWsRun")
INDEPENDENT = {
    "bxy_period": NO_RANK + ("BUCoeff", "BEAfter", "BWsHit", "BXqBudget"),
    "bxy_zero": NO_RANK + ("BEAfter", "BXqBudget"),
    "bxy_scale": NO_RANK + ("BEAfter", "BXqBudget"),
    "bxy_upper": NO_RANK + ("BEAfter", "BUCoeff"),
    "bxy_force": NO_RANK + ("BEAfter", "BUCoeff"),
    "bxy_level": NO_RANK + ("BEAfter", "BAUnbounded"),
    "bxy_direct": NO_RANK,
    "BXyMarks": NO_RANK,
    "bxy_joint": NO_FADE,
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed column_test reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed column_test files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bxy_core without the bxy_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed column_test kernel")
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
