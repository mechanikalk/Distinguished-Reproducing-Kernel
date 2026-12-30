"""Audit the sign criterion on each prime column.

--build [BXqModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-uniform-span"))
import check_uniform_span as supplier
from check_uniform_span import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-column-test"
PREFIX = "BXq"
ENTRY, MODEL, RESULT = (NS + n for n in ("bxq_return", "bxq_model", "BXqResult"))
CORE_ENTRY = NS + "bxq_direct"
LEDGER_KEY = "uniform_span_summary_sha256"
BSD_LEDGER = "4cecda7021487a9fdd9ba8822f22f7a2be0c94d207658e8b6e6e51b20ba495b9"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
DIRECT = {
    "bxq_square": ("bpf_twice", "be_skip", "bds_harmonic_add"),
    "bxq_scale": ("bxq_square", "be_mono"),
    "bxq_advance": ("be_order", "be_mono"),
    "bxq_descent": ("bxq_advance", "bxq_scale", "be_column_pair"),
    "bxq_large": ("bxq_positive", "be_column_pair", "blj_conflict"),
    "bxq_first": ("bxq_descent", "bxq_stop", "blj_first"),
    "bxq_test": ("bxq_first", "bxq_large", "bul_sign"),
    "bxq_grid": ("bu_mask", "bu_law", "bcv_trace", "bxq_test"),
    "bxq_link": ("bxq_grid", "blj_tail", "blj_pair", "blj_first", "bsp_earlier"),
    "bxq_live": ("bxq_split", "bmc_peaks", "bmc_period", "bmc_cover"),
    "bxq_total": ("bng_cut", "bsp_compare"),
    "bxq_either": ("bxq_live", "bxq_total", "bmd_extract_bound"),
    "bxq_filter": ("bxq_stride", "be_factor", "be_total"),
    "bxq_support": ("be_finite_compare", "bxq_agree"),
    "bxq_finite": ("bxq_filter", "bxq_support", "be_column"),
    "bxq_transfer": ("bxq_finite", "bxq_agree", "bu_omit", "bu_unique"),
    "bxq_find": ("bhw_box", "bqh_back"),
    "bxq_pad": ("bxq_find", "bds_finite"),
    "bxq_alternative": ("bxq_either", "bxq_transfer", "bxq_pad", "be_read"),
    "bxq_joint": ("bv_join", "bxq_link", "bxq_zero", "bxq_alternative"),
    "bxq_bound": ("bxq_joint", "be_read"),
    "bxq_core": ("bxq_link", "bxq_joint", "bxq_grid", "bxq_bound"),
    "bxq_direct": ("polar_select", "bxq_core"),
    "bxq_inside": ("bv_join", "bxq_link"),
    "bxq_out": ("bxw_read", "bcu_empty"),
    "bxq_span": ("bxq_inside", "bxw_below", "bxq_out", "bxw_drop"),
    "bxq_rank": ("bxq_span", "bu_advance", "bu_interval", "bu_more"),
    "bxq_together": ("bxq_rank", "bxq_span", "bxq_bound", "bxq_link", "blj_joint"),
    "bxq_return": ("bxq_direct", "bxq_together", "bxw_core", "bvu_core", "bvu_joint", "bdv_core", "bdv_drop",
                   "bkr_bounds", "bkr_across", "bkr_identity", "bkr_only", "bkr_result", "bcd_result",
                   "bcd_drift", "bwy_result", "bwy_bound", "blj_result", "blj_prime", "bdr_result", "blo_result"),
}
ROUTES = {
    **DIRECT,
    "bxq_direct": ("polar_select", "bxq_test", "bxq_square", "bxq_large", "bcv_trace",
                   "blj_pair", "bmc_peaks", "bmd_extract_bound", "bxq_transfer", "bxq_find"),
    "bxq_return": (*DIRECT["bxq_return"], "bxw_rank", "bvu_growth", "bxq_joint"),
    "bxq_model": ("bxq_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "BXqFall": (MUL, SUM, "Within"),
    "BXqFirst": ("BLjClear", "Smaller", "Within", SUM),
    "bxq_test": ("BULaw", "BUCoeff", "BSpRed", "Smaller", "BXqFirst", MUL, SUM),
    "BXqGrid": ("BUHit", "BUCoeff", "BSpRed", "Smaller", "BXqFirst", MUL, SUM),
    "BXqLink": ("BORepeat", "BLjPair", "BSpRed", "BXqFirst", "Within", SUM),
    "BXqBudget": ("BOTotal", "BEBox", "Within", COUNT, ROW),
    "bxq_transfer": ("BXqBudget", "BSpRough", "BUCoeff", "BUMask"),
    "BXqSpike": ("BOTotal", "Within", MUL, COUNT, ROW),
    "bxq_alternative": ("BUCoeff", "BSpRed", "BXqSpike", "BUMask"),
    "BXqWitness": ("BXqGrid", "BXqLink", "BUCoeff", "BSpRed", "BLjPair"),
    "bxq_joint": ("BXqWitness", "BXqSpike", "BUCoeff", "BUMask"),
    "bxq_bound": ("BEAfter", "BXqWitness", "BUCoeff", "BUMask"),
    "BXqCore": ("BUMask", "BUCoeff", "BXqGrid", "BXqLink", "BXqWitness", "BXqSpike", "BEAfter"),
    "bxq_direct": ("BXqCore",),
    "BXqSupply": ("BSpRed", "CountPrime", "CountDvd", COUNT, ROW),
    "BXqSpan": ("BUSpan", "BVList", "BPoOrder", "BXwGrid", "BXqGrid", "BXqLink", "BLjPair", "BUCoeff"),
    "bxq_span": ("BXqSpan", "BUFree", "BXqSupply", "BUCoeff"),
    "bxq_rank": ("BXqSpan", "BUIndependent", "BUChain", "BXqSupply", "BUCoeff"),
    "BXqTogether": ("BXqSupply", "BXqSpan", "BUIndependent", "BOFades", "BEAfter", "BUCoeff"),
    "BXqResult": ("BXwResult", "BXqCore", "BXqTogether"),
    "bxq_return": ("BXqResult",),
    "bxq_model": ("BXqResult",),
}
NO_RANK = ("BUBSD", "BUClaim", "BOFades", "BOThin", "BUIndependent", "BUChain", "BUFree")
INDEPENDENT = {
    "bxq_test": NO_RANK + ("BEAfter", "BXqBudget", "BXqLink", "BXqSpike"),
    "BXqGrid": NO_RANK + ("BORepeat", "BEAfter", "BXqBudget", "BXqLink", "BXqSpike"),
    "BXqLink": NO_RANK + ("BEAfter", "BXqBudget", "BXqSpike", "BSpRough"),
    "BXqSpike": NO_RANK + ("BSpRough", "BXqBudget", "BSpRed", "BEAfter"),
    "BXqWitness": NO_RANK + ("BSpRough", "BXqBudget", "BXqSpike", "BEAfter"),
    "BXqCore": NO_RANK + ("BSpRough", "BXqBudget"),
    "BXqSupply": NO_RANK + ("BORepeat", "BXqLink", "BEAfter", "BXqSpan"),
    "BXqSpan": NO_RANK + ("BEAfter", "BXqSupply", "BXqSpike"),
    "bxq_rank": ("BOThin", "BOFades", "BUClaim", "BUBSD"),
    "bxq_direct": NO_RANK,
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed uniform_span reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed uniform_span files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse bxq_core without the bxq_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed uniform_span kernel")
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
