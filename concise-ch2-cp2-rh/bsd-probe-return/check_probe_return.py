"""Check the common signed readings, independence, multiplicities and square tests.

--build [BYdModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-layer-growth"))
import check_layer_growth as supplier
from check_layer_growth import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-probe-return"
PREFIX = "BYd"
ENTRY, MODEL, RESULT = (NS + n for n in ("byd_return", "byd_model", "BYdResult"))
CORE_ENTRY = NS + "byd_direct"
LEDGER_KEY = "layer_growth_summary_sha256"
BSD_LEDGER = "cc47ae63c264af191731ec2e0f2848238a546838ac79c4c35badb833561a4132"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
DIRECT = {
    "byd_base": ("bpy_full", "bpy_column", "bo_prime", "bq_box_mul", "bq_box_diff"),
    "byd_pair": ("byd_base", "bce_after", "bhw_box"),
    "byd_peak": ("bk_next", "bq_box_diff", "bhw_box"),
    "byd_stride": ("byd_pair", "byd_peak", "bv_witness"),
    "byd_bound": ("byd_bound_scan", "byd_bound_shift", "bcv_trace", "bmv_gap", "be_order"),
    "byd_read": ("be_total", "ba_single"),
    "byd_supply": ("byd_read", "be_square_supply"),
    "byd_multiple": ("be_square_rows", "ba_single"),
    "byd_loss": ("byd_multiple",),
    "byd_count": ("byd_multiple",),
    "byd_skip": ("bmv_exchange", "bv_cut"),
    "byd_take": ("byd_loss", "byd_supply", "ba_take", "bv_cut"),
    "byd_hit": ("byd_take", "byd_skip", "bce_hit", "bce_seen"),
    "byd_late": ("byd_stride", "byd_supply"),
    "byd_window": ("byd_hit", "bzk_extend"),
    "byd_span": ("byd_window", "byd_late", "bce_prime"),
    "byd_rank": ("byd_span", "bzk_restore", "bzk_lift"),
    "byd_change": ("byd_take", "bsl_stride", "be_forward_stride", "byd_supply"),
    "byd_test": ("byd_change", "byd_skip", "bo_replace", "bce_hit"),
    "byd_at": ("byd_test", "byd_hit", "byd_late", "byd_window"),
    "byd_fixed": ("byd_read", "be_invert", "be_square_supply"),
    "byd_uniform": ("bmv_forward", "byd_read", "be_square_supply"),
    "byd_both": ("byd_bound", "byd_fixed", "byd_uniform", "byd_one", "bo_replace"),
    "byd_core": ("byd_both", "byd_rank", "byd_at"),
    "byd_seeds": ("bzk_step", "bzk_span", "bzk_empty", "byd_span"),
    "byd_joint": ("byd_seeds", "byd_core", "bpy_steps", "bmv_cells", "byd_count", "byd_supply"),
    "byd_direct": ("polar_select", "byd_core"),
    "byd_inside": ("bsr_single", "bcu_loss_count", "bcu_index"),
    "byd_recover": ("byd_count", "byd_multiple", "byd_late", "byd_both", "bcu_loss_count"),
    "byd_flat": ("byd_inside", "byd_recover"),
    "byd_return": ("byd_flat", "bcl_result", "byd_direct", "byd_joint", "byc_core", "byc_joint", "bkr_result"),
}
ROUTES = {
    **DIRECT,
    "byd_direct": ("polar_select", "byd_rank", "byd_late", "byd_bound", "byd_both",
                   "byd_change", "byd_stride", "byd_test", "bzk_step", "byd_hit"),
    "byd_model": ("byd_return", "polar_closed", "polar_recover"),
}
STATEMENTS = {
    "byd_base": ("BUCoeff", "BORepeat", "CountPrime", "Box", "Within", SUM, MUL),
    "byd_pair": ("BUMask", "BORepeat", "BUCoeff", "BVOutside", "Box", MUL),
    "byd_stride": ("BUMask", "BORepeat", "BUCoeff", "BKAt", "Box", "Within", COUNT, ROW),
    "byd_multiple": ("BARead", "BMvRead", "BKAt", SUM, MUL),
    "byd_count": ("BARead", "BMvRead", "BKAt", ROW, SUM, MUL),
    "byd_bound": ("BUMask", "BVOutside", "BARead", "Box", SUM),
    "BYdHit": ("BMvRead", "BVInsert", "Box", SUM),
    "BYdChange": ("BMvRead", "BVInsert", "BEBox", "Within", SUM),
    "byd_change": ("BYdChange", "BOThin", "BVCell", "BVLeft", "BQSeen"),
    "byd_test": ("BYdChange", "BUPoint", "BOFades", "BORepeat", "BUCoeff", "BCeWide", "BCeIn"),
    "BYdSpan": ("BYdHit", "BZkRead", "BCeWide", "BMvRead", "BKAt", "CountDvd"),
    "byd_rank": ("BUMask", "BORepeat", "BUCoeff", "BYdSpan", "BZkChain", "BUIndependent"),
    "BYdAt": ("BYdHit", "BYdChange", "BMvRead", "BZkRead", "BUPoint", "BKAt", "BOFades", "BUCoeff"),
    "BYdSmall": ("BMvRead", "Within", "BEBox", COUNT),
    "BYdAll": ("CountPrime", "CountDvd", "Within", "BMvRead", "BEBox", MUL),
    "BYdCore": ("BUCoeff", "BORepeat", "BUMask", "BYdAt", "BYdSpan", "BZkChain", "BUIndependent",
                "BOFades", "BYdAll", "BARead", "BYdSmall", ROW),
    "byd_seeds": ("BVPick", "BZkChain", "BYdSpan", "BZkStep", "BUFree", "BORepeat", "BUCoeff"),
    "BYdJoint": ("BZkStep", "BUFree", "BUChain", "BVPick", "BORepeat", "BUCoeff", "BPySteps", "BYdAt", "BYdSmall",
                 "BZkChain", "BYdSpan", "BOFades", "BYdAll", "BMvRead", "BKAt", ROW, MUL, SUM),
    "byd_direct": ("BYdCore",),
    "BYdRecover": ("BORepeat", "BUCoeff", "BYdSmall", "BOFades", "BMvRead", "BKAt", "Box", MUL, SUM),
    "BYdFlat": ("BCuList", "BUPoint", "BUFree", "BUSpan", "BSrPoles", "BYdRecover"),
    "BYdResult": ("BYdFlat", "BYcResult", "BYdCore", "BYdJoint"),
    "byd_return": ("BYdResult",),
    "byd_model": ("BYdResult",),
}
NO_RANK = supplier.NO_RANK
NO_BOUND = supplier.NO_BOUND
NO_CHAIN = ("BUBSD", "BUClaim", "BUIndependent", "BUChain", "BUFree", "BZkChain")
INDEPENDENT = {
    **{name: NO_BOUND for name in ("byd_pair", "byd_stride", "byd_late", "byd_bound",
                                   "byd_multiple", "byd_count", "byd_span", "byd_hit")},
    "byd_rank": ("BUBSD", "BUClaim", "BOThin", "BOFades", "BEAfter", "byd_test"),
    "BYdHit": NO_BOUND + ("BUPoint", "BUFree"),
    "BYdSpan": NO_BOUND + ("BUPoint", "BUFree"),
    "byd_both": NO_CHAIN,
    "byd_test": NO_CHAIN,
    "byd_seeds": ("BUBSD", "BUClaim", "BOFades", "BOThin", "BEAfter"),
    "byd_joint": ("BUBSD", "BUClaim"),
    "byd_recover": NO_CHAIN,
    "byd_flat": ("BUBSD", "BUClaim", "byd_seeds"),
    "byd_direct": ("BUBSD", "BUClaim", "byc_core", "byc_joint"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed layer growth reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed layer growth files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byd_core without the byd_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({NS + source for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed layer growth kernel")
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
