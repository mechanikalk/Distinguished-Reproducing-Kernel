"""Check opposite signed totals at adjacent depths.

--build [BYfModule ...] compiles incrementally. --replay builds and rechecks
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
sys.path.insert(0, str(ROOT / "bsd-grid-prefix"))
import check_grid_prefix as supplier
from check_grid_prefix import points
from check_points import NS, fingerprints, require, sha

CACHE = supplier.CACHE
SAVED = ROOT / "verification/bsd-doubling-tail"
PREFIX = "BYf"
ENTRY, MODEL, RESULT = (NS + n for n in ("byf_return", "byf_model", "BYfResult"))
CORE_ENTRY = NS + "byf_direct"
LEDGER_KEY = "grid_prefix_summary_sha256"
BSD_LEDGER = "8db0bffa7d161d5941c998bc940a945306da977da47ec40e50c515840bd098a9"
BRANCH = sys.modules[__name__]

PROFILE = "Concise.NativeIncidenceDiagram.LocalBook.Profile."
SUM = PROFILE + "IntrinsicSum"
MUL = NS.removesuffix("RH.") + "am_mul"

COUNT = NS.removesuffix("RH.") + "rc_count"
ROW = PROFILE.removesuffix("Profile.") + "SameRow"
MEMBER = NS.removesuffix("RH.") + "hs_member_rule"


def qualified(name):
    return name if "." in name else NS + name


POWER = NS.removesuffix("RH.") + "rpow_at"
DIRECT = {
    "byf_floor": ("bds_bound", "be_pos", "bds_harmonic_add"),
    "byf_at": ("byf_floor", "bk_interpolate", "bds_bound", "be_order", "bmo_live"),
    "byf_charge": ("byf_at", "bds_beyond"),
    "byf_blank": ("count_prime_factor",),
    "byf_scan": ("byf_charge", "bk_next", "bmo_hits"),
    "byf_band": ("byf_scan", "byf_blank", "bcd_order"),
    "byf_cost": ("row_count_descent", "byf_band"),
    "byf_swing": ("byf_cost", "bds_sparse", "bds_split", "bds_filter", "bds_reverse"),
    "byf_finite": ("byf_index", "bmo_mul"),
    "byf_far": ("byf_finite", "bds_finite", "bq_box_mul"),
    "byf_cover": ("bmo_pow", "bmo_live"),
    "byf_down": ("byf_side", "byf_cover", "bds_box", "bcd_order"),
    "byf_lower": ("byf_floor", "byf_peel", "bk_interpolate"),
    "byf_head": ("byf_lower", "bp_square_gap"),
    "byf_tail": ("bds_at", "bk_next"),
    "byf_square": ("byb_round", "bop_grid", "be_both"),
    "byf_early": ("bds_finite", "bq_box_mul"),
    "byf_push": ("byf_early", "byf_head", "byf_tail", "byf_square", "bk_transfer", "byf_peel"),
    "byf_start": ("byc_alternative", "byb_sign", "byb_rough_box", "byb_mono", "bsp_rough_unit"),
    "byf_later": ("byf_push", "byf_run", "bo_supply", "bo_layers", "bsp_join", "bo_total_iff"),
    "byf_stop": ("read_no_back",),
    "byf_all": ("byf_start", "byf_later", "bu_reading"),
    "byf_sample": ("byf_all", "byf_stop"),
    "byf_small": ("byc_core", "byf_sample", "be_after", "bo_replace"),
    "byf_pair": ("byf_small", "bb_middle_after", "bo_replace"),
    "byf_core": ("byf_all", "byf_pair", "byf_down", "byf_far", "byf_swing", "bo_replace"),
    "byf_direct": ("polar_select", "byf_core", MEMBER),
    "byf_return": ("byf_direct", "bye_core", "byd_core", "byd_joint", MEMBER),
}
ROUTES = {
    "byf_direct": ("byf_pair", "byf_stop", "byf_push", "byf_down", "byf_cost", "byf_all",
                   "byc_alternative", "byb_sign", "BOFades", "BYbSmall", "BODiv"),
    "byf_small": ("byf_push", "byf_tail", "byf_later", "byf_start", "byf_head", "bk_transfer"),
    "byf_return": ("BYeResult", "bye_rank", "bye_end", "BUIndependent", "byf_direct"),
}
STATEMENTS = {
    "BYfHigh": (COUNT, ROW, "BOTotal", "Within", "Smaller", MUL, SUM, POWER),
    "BYfWeight": ("Within", POWER, MUL, SUM),
    "BYfFar": ("BOTotal", "BYfWeight", "Within", "Smaller", COUNT, ROW, MUL, SUM),
    "BYfSide": ("BOTotal", "BYfWeight", "Within", COUNT, ROW, MUL, SUM),
    "BYfRun": ("BOTotal", "Within", COUNT, ROW, MUL),
    "BYfRise": ("BOTotal", "Within", COUNT, ROW, MUL),
    "BYfPair": ("BOTotal", "BSmSize", "Within", "Box", COUNT, ROW, MUL),
    "byf_push": ("BOData", "BYfRun", "BYfRise", "BODiv"),
    "byf_all": ("BYfRise", "BYbSmall", "BUCoeff", "BORepeat", "Smaller"),
    "byf_sample": ("BYbSmall", "BUCoeff", "BORepeat", "Smaller", "BOTotal", "Within"),
    "byf_small": ("BYbSmall", "BUCoeff", "BORepeat", "Within", "BOFades"),
    "BYfCore": ("BYfRise", "BYbSmall", "BYfPair", "BYfSide", "BYfFar", "BOFades",
                "BORepeat", "BUCoeff", "BUMask", "Whole", "Within", "Smaller", COUNT, SUM),
    "byf_direct": ("BYfCore",),
    "BYfResult": ("BYeResult", "BYfCore"),
    "byf_return": ("BYfResult",),
    "byf_model": ("BYfResult",),
}
CLAIMS = ("BUBSD", "BUClaim", "BUStep")
NO_RANK = CLAIMS + ("BUIndependent", "BUChain", "BUFree", "BUAdvance")
INDEPENDENT = {
    **{name: NO_RANK + ("BOThin", "BOFades", "BUCoeff") for name in
       ("BYfWeight", "BYfHigh", "BYfFar", "BYfSide", "BYfRun", "BYfRise", "BYfPair",
        "byf_at", "byf_scan", "byf_head", "byf_lower", "byf_tail", "byf_stop")},
    "byf_all": CLAIMS + ("byf_small", "byf_pair", "byf_swing", "byf_down"),
    "byf_small": CLAIMS + ("byf_side", "byf_down", "byf_swing", "byf_far"),
    "BYfCore": NO_RANK + ("BVPick", "BVLeft", "BVInsert", "BMvRead"),
    "byf_direct": CLAIMS + ("byd_core", "bye_core", "bye_joint", "bye_rank"),
}

def summary():
    raw = (supplier.SAVED / "summary.json").read_bytes()
    require(sha(raw) == BSD_LEDGER, "Changed grid prefix reference")
    return json.loads(raw)


def predecessors():
    sources = points.files(pkg=supplier)
    require(fingerprints(sources) == summary()["sources"], "Changed grid prefix files")
    return sources


def check_predecessors(data, records):
    for name, suppliers in DIRECT.items():
        # The caller verifies the presence of its own entry and model.
        # A later branch may reuse byf_core without the byf_return wrapper.
        if NS + name == ENTRY and ENTRY not in data:
            continue
        require({qualified(source) for source in suppliers} <= set(data[NS+name][3]),
                "Missing supplier for " + name + " in direct dependencies")
    if CORE_ENTRY in data:
        points.lock.validate(data, {n: r[1] for n, r in records.items()}, [CORE_ENTRY])
    raw = gzip.decompress((supplier.SAVED / "kernel.json.gz").read_bytes())
    require(sha(raw) == summary()["kernel_sha256"], "Changed grid prefix kernel")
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
